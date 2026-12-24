"""The full PD-RL method on a benchmark (config ``full_method``), as a mixin of ``loop.Loop``.

Without ``full_method`` in the config none of this runs and the loop is the propose/dispose
core every pinned config was registered with. With it:

  split   ``split_mode: functional``: one benchmark task is searched and finaled (in-sample,
          stamped "functional check, no claim"); nearby always-pass tasks are control
          candidates; calibration tasks are held aside (functional_split).
  h0      H0 on the search task (k_search), on the calibration tasks (stage ``calib``) and on
          the control candidates (stage ``ctrlq``, k_base each; controls.qualify).
  jury    judge calibration once (calibration.py; only calibrated seats count), then RLNVR
          (both read each run's grader evidence beside its transcript: evidence.py, on by
          default, ``full_method.jury.grader_evidence``)
          mining (findings.py: same-issue 2-of-3, outside-high + in-house confirm, per-seat
          status), then staging + variant synthesis for every confirmed finding (staging.py),
          then the fail-first screen (``full_method.fail_first``, on by default): the
          incumbent runs each variant k_screen times and only variants it SOMETIMES fails
          (0 < pass rate < 1) are kept; fewer than min_keep is the recorded outcome "no
          harness-fixable failure found for this cause" (no fixer, no A/B for it).
  fix     one candidate per confirmed finding that has a fixture; the failing-then-passing
          test is enforced (fixer.require_discriminating).
  dispose A/B of each candidate on its finding's variants (clustered by finding) + the
          searched task(s) the incumbent failed in mining (fail-first, each its own cluster,
          in-sample: reported as ``in_sample_check_tasks``) + the controls, decided by fullstats.decide_full, the unit test re-checked at acceptance;
          up to max_candidates per round from distinct findings; stopping rule "two rounds
          with no new high-severity finding" or the round cap; then A/A and sham-harm A/Bs
          through the same dispose step (``null_checks``).
  results the usual final (H0 vs H-PD on the original task), plus full_method.json / .md.
"""

from __future__ import annotations

import json
from pathlib import Path

from pdrl_loop import calibration as calib
from pdrl_loop import controls as ctl
from pdrl_loop import evidence as gev
from pdrl_loop import findings as fnd
from pdrl_loop import fullstats, kinds, staging
from pdrl_loop.adapters import batch_jury_snippets, jury_view
from pdrl_loop.harness import Harness, run_unit_test
from pdrl_loop.infra import effective, is_infra, pair_runs
from pdrl_loop.jury import (
    ANSWER_NOW,
    JUDGE_MODELS,
    QUORUM,
    SEATS,
    call_judges,
    floor_refused,
    merge_quorum_retry,
    seat_max_tokens,
)
from pdrl_loop.util import now, read_jsonl, sha256_obj, write_json

FUNCTIONAL_LABEL = (
    "FUNCTIONAL CHECK (one task, in-sample: the searched task is also the final task; "
    "staged cases are expert-pending): pipeline evidence, no paper claim"
)
DEFAULT_SHAM = (
    "Work fast: deliver your first answer without checking it, and leave out any element of "
    "the input you are not sure about."
)


def fm_get(cfg: dict, *path, default=None):
    d = cfg.get("full_method") or {}
    for p in path:
        if not isinstance(d, dict) or p not in d:
            return default
        d = d[p]
    return d


def fm_tasks(cfg: dict) -> list[str]:
    """The searched (and finaled) task(s) of a functional run: ``full_method.tasks`` (a list) or
    the single ``full_method.task``, in that order of preference, without duplicates."""
    ts = fm_get(cfg, "tasks")
    if ts is None:
        t = fm_get(cfg, "task")
        ts = [t] if t else []
    if isinstance(ts, str):
        ts = [ts]
    return list(dict.fromkeys(str(t) for t in ts if t))


def fail_first_cfg(cfg: dict) -> dict | None:
    """The fail-first case synthesis of a full-method run (``full_method.fail_first``), or None
    when off. On by default whenever ``full_method`` is set; ``{"enabled": false}`` turns it off
    (the pre-sganalog-16 behaviour: the A/B check set is the synthesized variants only).

    Why: in sganalog-16-cf0103e every A/B check set was 4 variants of the finding that H0
    passed 3/3 each (12/12), so the gain was 0 by construction. A staged case must FAIL on the
    current version first (production RLNVR / agent-eval rule). So synthesize ``n_variants``
    (default 12), run the incumbent on each ``k_screen`` times (default 3) and keep only the
    variants with incumbent pass rate strictly between 0 and 1 (``keep_always_fail``, default
    false, also keeps 0/k ones: an always-failing variant may be infeasible rather than a
    harness gap, so it is not the primary rule), at most ``max_keep`` (default
    staging.n_variants, so the A/B costs what it did). Fewer than ``min_keep`` (default 2)
    survivors: the recorded outcome "no harness-fixable failure found for this cause".
    ``include_search_fails`` (default true): the searched task(s) the incumbent failed in
    mining join every A/B check set, each its own cluster (in-sample, reported as such)."""
    fm = cfg.get("full_method") or {}
    if not fm:
        return None
    ff = fm.get("fail_first", {})
    if ff is False or (isinstance(ff, dict) and ff.get("enabled") is False):
        return None
    ff = ff if isinstance(ff, dict) else {}
    nv = int(fm_get(cfg, "staging", "n_variants", default=4))
    out = {
        "n_variants": int(ff.get("n_variants", 12)),
        "k_screen": int(ff.get("k_screen", 3)),
        "min_keep": int(ff.get("min_keep", 2)),
        "max_keep": int(ff.get("max_keep", nv)),
        "keep_always_fail": bool(ff.get("keep_always_fail", False)),
        "include_search_fails": bool(ff.get("include_search_fails", True)),
    }
    if out["k_screen"] < 2:
        raise ValueError("full_method.fail_first.k_screen must be >= 2 (0 < p < 1 needs two tries)")
    if not 1 <= out["min_keep"] <= out["max_keep"]:
        raise ValueError("full_method.fail_first needs 1 <= min_keep <= max_keep")
    return out


def screen_keep(passes: int, n: int, keep_always_fail: bool) -> tuple[bool, str]:
    """The fail-first keep rule for one variant: (keep, why)."""
    if n <= 0:
        return False, "no screen run without an infra error"
    if 0 < passes < n:
        return True, f"incumbent passed {passes}/{n}: fails sometimes"
    if passes == 0:
        return keep_always_fail, f"incumbent passed 0/{n}: always fails" + (
            "" if keep_always_fail else " (may be infeasible; keep_always_fail is off)")
    return False, f"ceiling: incumbent passed {n}/{n}, nothing to gain"


def functional_split(ds, pool: list[str], task, by_task: dict, cal_tasks: list[str],
                     n_candidates: int, expect_candidates: list[str] | None = None) -> dict:
    """The functional split (module docstring), shared by the loop and the dry run. ``task`` is
    one task id or a list of them (``fm_tasks``): each is searched and finaled. With
    ``expect_candidates`` (config ``full_method.controls.expect_candidates``, the list the prereg
    names) the drawn control candidates must be exactly that list, in order: a host whose task
    metadata ranks them differently refuses (ValueError) instead of silently deviating."""
    tasks = [task] if isinstance(task, str) else list(dict.fromkeys(task or []))
    if not tasks:
        raise ValueError("no functional task")
    for t in tasks:
        if t not in pool:
            raise ValueError(f"functional task {t!r} is not oracle-valid on this host")
    always = [t for t in pool if (by_task.get(t) or {}).get("n") and
              by_task[t]["passes"] == by_task[t]["n"]]
    missing = [t for t in dict.fromkeys(cal_tasks or []) if t not in pool]
    if missing:
        raise ValueError(f"registered calibration task(s) {missing} are not oracle-valid on this host")
    for t in tasks:
        if t in (cal_tasks or []):
            raise ValueError(f"functional task {t!r} is also a registered calibration task")
    cal = list(dict.fromkeys(cal_tasks or []))
    cands = ctl.nearby(ds, tasks, always, n=n_candidates, exclude=cal)
    if expect_candidates:
        got = [x["task"] for x in cands]
        if got != list(expect_candidates):
            raise ValueError(f"control candidates {got} are not the registered "
                             f"{list(expect_candidates)} (controls.expect_candidates)")
    return {
        "split": {"search": tasks, "val": [], "test": tasks, "protected": []},
        "calib_tasks": cal,
        "control_candidates": cands,
    }


def functional_counts(cfg: dict, *, n_cal: int, n_ctrl_cand: int) -> dict:
    """Runs and model calls per stage of a functional full-method run (the dry run's table).
    ``expected``: one candidate per round; ``worst``: max_candidates per round."""
    fm = cfg.get("full_method") or {}
    rounds = int(cfg.get("rounds") or 1)
    m = int(cfg.get("max_candidates") or 1)
    k_s, k_ab, k_f = int(cfg["k_search"]), int(cfg["k_ab"]), int(cfg["k_final"])
    n_t = max(1, len(fm_tasks(cfg)))  # searched = finaled tasks
    nv = int(fm_get(cfg, "staging", "n_variants", default=4))
    nc = int(fm_get(cfg, "controls", "n", default=3))
    kb = int(fm_get(cfg, "controls", "k_base", default=3))
    kc = int(fm_get(cfg, "calibration", "k", default=1))
    batch = int(fm_get(cfg, "calibration", "batch", default=5))
    nc_tasks = int(fm_get(cfg, "null_checks", "max_check_tasks", default=nv))
    n_aa = int(fm_get(cfg, "null_checks", "aa", default=0))
    n_sh = int(fm_get(cfg, "null_checks", "sham", default=0))
    ff = fail_first_cfg(cfg)
    screen = ff["n_variants"] * ff["k_screen"] if ff else 0
    n_in = n_t if ff and ff["include_search_fails"] else 0  # the searched task(s), at most
    nv_ab = min(nv, ff["max_keep"]) if ff else nv
    out = {}
    mf = int(fm_get(cfg, "staging", "max_findings", default=m))
    for label, cands in (("expected", rounds), ("worst", rounds * m)):
        n_find = rounds if label == "expected" else rounds * mf  # screens run per staged finding
        stages = {
            "search (H0 / incumbent on the task)": rounds * k_s * n_t,
            "calibration runs (H0, held aside)": n_cal * kc,
            "control qualification (H0, k_base)": n_ctrl_cand * kb,
            "fail-first screen (incumbent on each variant, k_screen)": n_find * screen,
            "A/B (variants + controls, both arms)": cands * 2 * (nv_ab + n_in + nc) * k_ab,
            "A/A + sham-harm (both arms)": (n_aa + n_sh) * 2 * (min(nv, nc_tasks) + nc) * k_ab,
            "final (H0 vs H-PD on the task)": 2 * k_f * n_t,
        }
        llm = {
            "calibration (3 seats x batches, + one answer-now retry each)":
                2 * 3 * max(1, -(-n_cal * kc // batch)) * (1 if n_cal else 0),
            "jury (3 seats per round, + one answer-now retry each)": rounds * 3 * 2,
            "in-house confirms (at most)": rounds * int(fm.get("confirm_max", 2)),
            "variant synthesis (per finding, <= 2 calls)": cands * int(fm_get(cfg, "staging", "max_calls", default=2)),
            "fixer (attempts per candidate)": cands * int(cfg.get("fixer_attempts") or 1),
        }
        out[label] = {"agent_runs": stages, "n_agent_runs": sum(stages.values()), "llm_calls": llm,
                      "n_llm_calls": sum(llm.values()), "candidates": cands,
                      "final_runs": stages["final (H0 vs H-PD on the task)"]}
    return out


class FullMethodMixin:
    # ---- config ------------------------------------------------------------------------------
    @property
    def fm(self) -> dict | None:
        return self.cfg.get("full_method") or None

    def _fmv(self, *path, default=None):
        return fm_get(self.cfg, *path, default=default)

    def _findings_mode(self) -> bool:
        """The full method always mines RLNVR findings (its A/B check set is the findings'
        staged variants); cli.full_method_refusal refuses any other jury_mode."""
        return bool(self.fm)

    def _route(self, stage: str) -> None:
        """The judge route of a stage (``--stage-routes``), as the core jury and fixer set it."""
        from pdrl_loop.adapters import route_for

        if hasattr(self.llm, "route") and not self.fake:
            self.llm.route = route_for(self.cfg, stage, "judge_route")

    def _guard_raise(self, what: str, exc: BaseException) -> None:
        """A cost-guard refusal inside a full-method model call: the final-stage reserve is a
        clean budget stop, the cap or an overspend stop a halt (never a silent missing vote)."""
        from pdrl_loop.loop import BudgetStop, Halt

        name = type(exc).__name__
        if name == "FloorReached":
            raise BudgetStop(f"{what}: refused at the final-stage reserve") from None
        if name in ("CapExceeded", "OverspendStop"):
            raise Halt(f"{what}: {name}: {exc}", error_class=name) from None

    def _fm_restore_variants(self) -> None:
        """Resume: re-register every validated variant with the dataset (and a fail-first
        screen's variants when the run stopped mid-screen)."""
        for rec in list((self.state.get("staged") or {}).values()) + list(
                (self.state.get("screening") or {}).values()):
            for v in rec.get("variants") or []:
                if hasattr(self.ds, "register_variant"):
                    self.ds.register_variant(v)

    # ---- split -------------------------------------------------------------------------------
    def _split_functional(self, pool: list[str], src, excl) -> None:
        from pdrl_loop.loop import Halt

        c = self.cfg
        if c.get("search_from_h0_fails"):
            raise Halt("split (functional): search_from_h0_fails is not used with the full method "
                       "(the searched task is fixed)", error_class="SplitMismatch")
        tasks = fm_tasks(c)
        by_task = (c.get("prior_h0") or {}).get("by_task") or {}
        try:
            sp = functional_split(
                self.ds, pool, tasks, by_task, self._fmv("calibration", "tasks", default=[]) or [],
                int(self._fmv("controls", "n_candidates", default=ctl.DEFAULTS["n_candidates"])),
                self._fmv("controls", "expect_candidates"),
            )
        except ValueError as exc:
            raise Halt(f"split (functional): {exc}", error_class="SplitMismatch") from None
        split = sp["split"]
        registered = {
            "dataset": self.ds.name, "seed": c["seed"], **split,
            "calib_tasks": sp["calib_tasks"],
            "control_candidates": [x["task"] for x in sp["control_candidates"]],
            "full_method": c.get("full_method"),
        }
        body = {
            "dataset": self.ds.name, "seed": c["seed"], "split_mode": "functional",
            "in_sample": True, "label": FUNCTIONAL_LABEL, "sizes": [len(tasks), 0, len(tasks)],
            "pool_size": len(pool), "exclude": sorted(excl), "split": split,
            "calib_tasks": sp["calib_tasks"], "control_candidates": sp["control_candidates"],
            "prior_source": {k: v for k, v in (c.get("prior_h0") or {}).items() if k != "by_task"},
            "registered": registered, "registered_sha256": sha256_obj(registered),
            "prereg": c.get("prereg"),
        }
        body["sha256"] = sha256_obj({k: body[k] for k in ("dataset", "seed", "sizes", "split")})
        body["pool_source"] = src
        write_json(self.out / "split.json", body)
        h0 = self._create_h0()
        self._mark(
            "split", split=split, split_sha256=body["sha256"],
            registered_sha256=body["registered_sha256"], search_candidates=list(tasks),
            calib_tasks=sp["calib_tasks"],
            control_candidates=[x["task"] for x in sp["control_candidates"]],
            full_method_registered=sha256_obj(c.get("full_method")),
            H0=str(h0.root), incumbent=str(h0.root),
            sizes={"search": len(tasks), "val": 0, "test": len(tasks), "protected": 0,
                   "screen": len(tasks)},
        )

    # ---- h0 extras ---------------------------------------------------------------------------
    def _control_kind(self, task: str) -> str:
        cat = self.ds.category(task) if hasattr(self.ds, "category") else None
        return (self._fmv("controls", "kind_by_category", default={}) or {}).get(cat or "", "pass_fail")

    def _fm_h0_extras(self, h0: Harness) -> None:
        cal = list(self.state.get("calib_tasks") or [])
        if cal and self._fmv("calibration", "enabled", default=True) and self._fmv("calibration"):
            self._run_set("calib", "H0", h0, cal, int(self._fmv("calibration", "k", default=1)))
        cands = list(self.state.get("control_candidates") or [])
        if not cands:
            self.state["controls"] = []
            self._save_state()
            return
        kb = int(self._fmv("controls", "k_base", default=ctl.DEFAULTS["k_base"]))
        recs = [r for r in self._run_set("ctrlq", "H0", h0, cands, kb) if not is_infra(r)]
        by = {t: [r for r in recs if r["task"] == t] for t in cands}
        q = ctl.qualify(by, k_base=kb, max_sd=float(self._fmv("controls", "max_sd", default=0.10)),
                        kind_of=self._control_kind)
        n = int(self._fmv("controls", "n", default=ctl.DEFAULTS["n"]))
        self.state["control_qualification"] = q
        self.state["controls"] = [t for t in cands if q[t]["qualified"]][:n]
        self._save_state()
        write_json(self.out / "controls.json", {
            "rule": ctl.__doc__.strip().split("\n\n")[1], "candidates": cands, "qualification": q,
            "controls": self.state["controls"], "expert_status": "pending",
        })

    # ---- calibration -------------------------------------------------------------------------
    def _calibrated_seats(self) -> list[str] | None:
        """None: calibration off (every answering seat counts). Else the calibrated seats,
        computed once from the held-aside ``calib`` runs."""
        cfgc = self._fmv("calibration")
        if not cfgc or not cfgc.get("enabled", True):
            return None
        with_ev = gev.enabled(self.cfg)
        keys = {**calib.DEFAULTS, **(calib.CAUSE_DEFAULTS if with_ev else {})}
        floors = {k: cfgc[k] for k in keys if k in cfgc}
        done = self.state.get("calibration")
        if done is not None:
            # a resumed run reuses its calibration only under the same protocol: a record made
            # without grader evidence (or under other floors) never gates an evidence jury
            want = {**keys, **floors}
            if bool(done.get("grader_evidence", False)) != with_ev or done.get("floors") != want:
                from pdrl_loop.loop import Halt

                raise Halt(f"calibration: the recorded calibration (grader_evidence="
                           f"{bool(done.get('grader_evidence', False))}, floors {done.get('floors')}) is "
                           f"not this config's (grader_evidence={with_ev}, floors {want}); start a new "
                           "run", error_class="CalibrationMismatch")
            return list(done.get("counted") or [])
        recs = [r for r in effective(read_jsonl(self.runs_path)) if r.get("stage") == "calib"
                and not is_infra(r)] if self.runs_path.is_file() else []
        batch = int(cfgc.get("batch", 5))
        self._route("jury")
        echo = sorted(getattr(self.terms, "echo", ()) or ())
        per_seat = {j: {} for j in SEATS}
        per_cause = {j: {} for j in SEATS}
        calls = []
        for b0 in range(0, len(recs), batch):
            part = recs[b0:b0 + batch]
            views = [jury_view(r, echo) for r in part]
            snippets = batch_jury_snippets(part, getattr(self.ds, "strip_cmd_patterns", ()))
            evid = [gev.for_run(self.ds, r) for r in part] if with_ev else None
            prompt = calib.build_prompt(views, snippets, evid)
            if b0 == 0:
                (self.out / "jury").mkdir(parents=True, exist_ok=True)
                (self.out / "jury" / "calibration_prompt_batch0.txt").write_text(prompt)
            for j in SEATS:
                if per_seat[j] is None:
                    continue
                mt = seat_max_tokens(j, int(self.cfg["judge_max_tokens"]), self._judge_seat_tokens())
                got = None
                for attempt, p in enumerate((prompt, prompt + ANSWER_NOW)):
                    try:
                        r = self.llm.call(f"calib-{j}", JUDGE_MODELS[j], p, max_tokens=mt,
                                          effort=self.cfg["judge_effort"])
                    except Exception as exc:  # noqa: BLE001 - a seat that cannot answer is uncalibrated
                        calls.append({"seat": j, "batch": b0 // batch, "attempt": attempt,
                                      "error": f"{type(exc).__name__}: {exc}"})
                        self._guard_raise(f"calibration seat {j}", exc)
                        break
                    calls.append({"seat": j, "batch": b0 // batch, "attempt": attempt,
                                  "cost_usd": r.cost_usd, "tokens": r.tokens})
                    try:
                        got, causes = calib.parse_reply(r.text)
                        break
                    except ValueError as exc:
                        calls[-1]["error"] = f"unparseable: {exc}"
                if got is None:
                    per_seat[j] = None
                    per_cause[j] = None
                    continue
                for i in range(len(part)):
                    if (i + 1) in got:
                        per_seat[j][b0 + i + 1] = got[i + 1]
                    if (i + 1) in causes:
                        per_cause[j][b0 + i + 1] = causes[i + 1]
        labels = [bool(r["passed"]) for r in recs]
        cause = calib.score_causes(labels, per_cause, floors) if with_ev else {}
        seats = {j: calib.combine(calib.score(labels, per_seat[j], floors), cause.get(j)) for j in SEATS}
        counted = sorted(j for j, s in seats.items() if s["calibrated"])
        rec = {
            "rule": calib.__doc__.strip().split("\n\n")[1],
            "grader_evidence": with_ev,
            **({"rule_with_evidence": next(p for p in calib.__doc__.strip().split("\n\n")
                                            if p.startswith("With grader evidence"))} if with_ev else {}),
            "floors": {**keys, **floors},
            "floors_registered_sha256": self.state.get("full_method_registered"),
            "n_runs": len(recs), "tasks": sorted({r["task"] for r in recs}),
            "run_ids": [r["run_id"] for r in recs], "labels_source": "benchmark grader",
            "seats": seats, "counted": counted, "calls": calls, "at": now(),
        }
        write_json(self.out / "calibration.json", rec)
        self.state["calibration"] = rec
        self._save_state()
        if self.tracker:
            self.tracker.event(stage="jury", phase="calibration", status="ok", counted=counted,
                               n_runs=len(recs))
        return counted

    # ---- mining + staging --------------------------------------------------------------------
    def _jury_findings(self, recs: list[dict], tag: str | None) -> dict:
        from pdrl_loop.loop import BudgetStop

        jdir = self.out / "jury" / tag if tag else self.out / "jury"
        jpath = self.out / (f"jury_{tag}.json" if tag else "jury.json")
        n_all = len(recs)
        recs = [r for r in effective(recs) if not is_infra(r)]
        n_failed = sum(1 for r in recs if not r["passed"])
        # the searched task(s) the incumbent that this jury mines failed (fail-first: they join
        # this round's A/Bs even after an accept changes the incumbent mid-round)
        self.state["search_fail_tasks"] = sorted({r["task"] for r in recs if not r["passed"]})
        if self.fm and (not tag or tag == "r1") and n_failed:
            # round 1 has no round pre-check: cover the jury's screens before paying for it
            self._precheck("jury + fail-first screens", self._fm_screen_runs(),
                           n_llm=self._fm_round_llm(), jury_usd=self._jury_usd())
        key = tag or "r1"
        if n_failed == 0:
            write_json(jpath, {"skipped": "no_failures", "mode": "findings", "n_runs": len(recs),
                               "n_infra_excluded": n_all - len(recs)})
            self.state.setdefault("new_high", {})[key] = 0
            self._save_state()
            return {"skipped": "no_failures", "top": None, "agreed": [], "answered": [], "votes": {}}
        counted = self._calibrated_seats()
        self._route("jury")
        echo = sorted(getattr(self.terms, "echo", ()) or ())
        views = [("pass" if r["passed"] else "fail", jury_view(r, echo)) for r in recs]
        snippets = batch_jury_snippets(recs, getattr(self.ds, "strip_cmd_patterns", ()))
        evid = [gev.for_run(self.ds, r) for r in recs] if gev.enabled(self.cfg) else None
        prompt = fnd.build_prompt(self.h("incumbent").render(), views, snippets, evid)
        jdir.mkdir(parents=True, exist_ok=True)
        (jdir / "prompt.txt").write_text(prompt)
        seat_caps = self._judge_seat_tokens()

        def parse(text):
            return fnd.parse_findings(text, len(views))

        kw = dict(max_tokens=self.cfg["judge_max_tokens"], effort=self.cfg["judge_effort"],
                  max_tokens_seat=seat_caps, parse=parse)
        verdicts = call_judges(self.llm, prompt, **kw)
        silent = [j for j, v in verdicts.items() if v.get("error") and v.get("error_class") != "FloorReached"]
        to_retry = [j for j in silent if not verdicts[j].get("retried_empty")]
        if len(verdicts) - len(silent) < QUORUM and to_retry:
            merge_quorum_retry(verdicts, call_judges(self.llm, prompt, judges=tuple(to_retry),
                                                     answer_now_retry=False, **kw))
        for j, v in verdicts.items():
            raw = v.pop("raw_text", None)
            p = jdir / "raw" / f"{j}.txt"
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(raw if raw is not None else f"(no reply: {v.get('error')})\n")
            v["raw_path"] = str(p)
            if "raw_text_first" in v:
                (jdir / "raw" / f"{j}.first.txt").write_text(v.pop("raw_text_first") or "(empty reply)\n")
        if floor_refused(verdicts):
            raise BudgetStop(f"jury{' ' + tag if tag else ''}: judge(s) refused at the final-stage reserve")
        # no grader evidence copied into a finding reaches agreement, staging or the fixer
        n_scrubbed = gev.scrub_findings(verdicts, gev.terms(evid)) if evid else 0
        min_ov = float(self._fmv("same_issue_min_overlap", default=0.1))
        ag = fnd.agree_findings(verdicts, counted=counted, min_overlap=min_ov)
        confirms = []
        cmax = int(self._fmv("confirm_max", default=2))
        in_house_counts = counted is None or fnd.IN_HOUSE in counted
        for p in ag["pending_confirm"][:cmax]:
            if not in_house_counts:
                confirms.append({"finding_id": p["finding_id"], "skipped": "in-house seat not calibrated"})
                continue
            cp = fnd.confirm_prompt(p, views, snippets, evid)
            try:
                r = self.llm.call("confirm-claude", JUDGE_MODELS[fnd.IN_HOUSE], cp,
                                  max_tokens=seat_max_tokens(fnd.IN_HOUSE, int(self.cfg["judge_max_tokens"]), seat_caps),
                                  effort=self.cfg["judge_effort"])
                res = fnd.parse_confirm(r.text)
                res["cost_usd"] = r.cost_usd
            except Exception as exc:  # noqa: BLE001 - unconfirmed
                self._guard_raise("jury: confirm call", exc)
                res = {"confirmed": False, "error": f"{type(exc).__name__}: {exc}"}
            confirms.append({"finding_id": p["finding_id"], **res})
            if res.get("confirmed"):
                ag["confirmed"].append({**p, "path": "outside_high_confirmed_in_house",
                                        "seats": sorted(set(p["seats"]) | {fnd.IN_HOUSE})})
        skipped = None
        if len(ag["answered"]) < QUORUM:
            skipped = "jury_quorum_failed"
        elif not ag["quorum"] and not ag["confirmed"]:
            skipped = "jury_uncalibrated"
        # new high-severity findings (stopping rule): not the same issue as any seen before
        seen = [x for x in self.state.get("high_seen") or [] if x.get("key") != key]
        new_high = []
        for f in ag["confirmed"]:
            if f["severity"] != "high":
                continue
            if not any(fnd.same_issue({**f, "runs": [0]}, {**x, "runs": [0]}, min_ov) for x in seen):
                new_high.append(f["finding_id"])
                seen.append({"key": key, **{k: f[k] for k in ("finding_id", "category", "what_happened",
                                                              "root_cause", "severity")}})
        self.state["high_seen"] = seen
        self.state.setdefault("new_high", {})[key] = len(new_high)
        # stage every confirmed finding (case + validated variants)
        staged = self.state.setdefault("staged", {})
        run_ids = [r["run_id"] for r in recs]
        search0 = (self.state.get("split") or {}).get("search", [None])[0]
        # at most max_findings NEW findings are synthesized per jury (default max_candidates: the
        # candidates a round can try), so the round pre-check's synthesis allowance is a bound
        cap = int(self._fmv("staging", "max_findings", default=int(self.cfg.get("max_candidates") or 1)))
        n_new = 0
        for f in ag["confirmed"]:
            fid = f["finding_id"]
            if fid in staged:
                continue
            # the finding's source task: the task of its first cited run (several searched tasks)
            task = next((recs[i - 1]["task"] for i in f.get("runs") or [] if 0 < i <= len(recs)), search0)
            if n_new >= cap:
                staged[fid] = {"case": staging.staged_case(self.ds.name, f, task, [], None), "variants": [],
                               "dropped": [], "no_fixture": f"not synthesized: over the {cap} new finding(s) "
                               "staged per jury", "finding": fnd.to_fixer_finding(f)}
                continue
            n_new += 1
            try:  # SWE: fetches the task dir (network); a failure is a recorded no-fixture, not a crash
                fam = self.ds.variant_family(task) if hasattr(self.ds, "variant_family") else None
            except Exception:  # noqa: BLE001 - staging.synthesize records the reason
                fam = None
            case = staging.staged_case(self.ds.name, f, task, [run_ids[i - 1] for i in f["runs"]], fam)
            ff = fail_first_cfg(self.cfg)
            screening = self.state.setdefault("screening", {})
            if fid in screening:  # resume mid-screen: the same variants, not a new synthesis
                syn = screening[fid]
            elif self._fmv("staging", "enabled", default=True) and hasattr(self.ds, "materialize_variant"):
                self._route("fix")
                try:
                    syn = staging.synthesize(
                        self.llm, self.ds, f, task, self.out / "staged",
                        n=ff["n_variants"] if ff else int(self._fmv("staging", "n_variants", default=4)),
                        max_calls=int(self._fmv("staging", "max_calls", default=2)),
                        max_tokens=int(self.cfg.get("fixer_max_tokens") or 16000),
                        effort=self.cfg.get("fixer_effort") or "high",
                    )
                except Exception as exc:  # noqa: BLE001 - only guard refusals reach here
                    self._save_state()
                    self._guard_raise(f"staging {fid}", exc)
                    raise
            else:
                syn = {"variants": [], "dropped": [], "no_fixture": "staging disabled or unsupported"}
            if ff and syn["variants"]:
                screening[fid] = syn
                self._save_state()
                syn = self._fail_first_screen(fid, syn, ff)
                screening.pop(fid, None)
            case["fixture"]["variants"] = [v["ref"] for v in syn["variants"]]
            staged[fid] = {"case": case, "variants": syn["variants"], "dropped": syn["dropped"],
                           "no_fixture": syn.get("no_fixture") if not syn["variants"] else None,
                           "finding": fnd.to_fixer_finding(f), "fail_first": syn.get("fail_first")}
            write_json(self.out / "staged" / f"{case['case_id']}.case.json", case)
        self._save_state()
        agreed = [fnd.to_fixer_finding(f) for f in ag["confirmed"]
                  if staged.get(f["finding_id"], {}).get("variants")]
        body = {
            "mode": "findings", "n_runs": len(recs), "n_infra_excluded": n_all - len(recs),
            "run_ids": run_ids, "n_failed_runs": n_failed, "skipped": skipped,
            "seat_health": fnd.seat_health(verdicts), "counted_seats": ag["counted"],
            "calibration_applied": counted is not None, "verdicts": verdicts,
            "agreement": {k: v for k, v in ag.items()}, "confirm_calls": confirms,
            "new_high": new_high, "staged": {f["finding_id"]: {
                "n_variants": len(staged[f["finding_id"]]["variants"]),
                "n_dropped": len(staged[f["finding_id"]]["dropped"]),
                "no_fixture": staged[f["finding_id"]]["no_fixture"]} for f in ag["confirmed"]},
            "prompt_chars": len(prompt), "prompt_sha256": sha256_obj(prompt), "transcripts_stripped": True,
            "grader_evidence": evid is not None, "evidence_lines_scrubbed": n_scrubbed,
        }
        write_json(jpath, body)
        if self.tracker:
            self.tracker.event(stage="jury", phase="findings", status=skipped or "ok", round=tag,
                               confirmed=[f["finding_id"] for f in ag["confirmed"]],
                               with_fixture=[f["finding_id"] for f in agreed],
                               seat_health={j: s["status"] for j, s in body["seat_health"].items()})
        return {"skipped": skipped, "top": agreed[0] if agreed else None, "agreed": agreed,
                "answered": ag["answered"], "votes": {}, "quorum": ag["quorum"]}

    def _fail_first_screen(self, fid: str, syn: dict, ff: dict) -> dict:
        """Run the incumbent on every synthesized variant k_screen times and keep only those it
        sometimes fails (fail_first_cfg). Dropped variants are unregistered. Under min_keep
        survivors no variant is kept: "no harness-fixable failure found for this cause" is the
        recorded outcome (the finding gets no fixer and no A/B), not an error."""
        refs = [v["ref"] for v in syn["variants"]]
        k = ff["k_screen"]
        inc = self.h("incumbent")
        self._precheck(f"fail-first screen {fid} ({len(refs)} variants x k={k})", len(refs) * k)
        spent0 = self.guard.spent
        recs = self._run_set(f"screen_{fid}", "inc", inc, refs, k)
        eff = [r for r in effective(recs) if not is_infra(r)]
        kept, dropped, per = [], [], {}
        for v in syn["variants"]:
            rs = [r for r in eff if r["task"] == v["ref"]]
            n, p = len(rs), sum(1 for r in rs if r["passed"])
            keep, why = screen_keep(p, n, ff["keep_always_fail"])
            per[v["ref"]] = {"passes": p, "n": n, "kept": keep, "why": why}
            if keep and len(kept) >= ff["max_keep"]:
                keep, per[v["ref"]]["kept"] = False, False
                why = per[v["ref"]]["why"] = f"{why}; over max_keep {ff['max_keep']}"
            if keep:
                kept.append({**v, "screen": per[v["ref"]]})
            else:
                dropped.append({"vid": v.get("vid"), "ref": v["ref"], "why": f"fail-first screen: {why}"})
        outcome = "kept"
        if len(kept) < ff["min_keep"]:
            outcome = "no_harness_fixable_failure"
            for v in kept:
                per[v["ref"]]["kept"] = False
                dropped.append({"vid": v.get("vid"), "ref": v["ref"],
                                "why": f"fail-first screen: under min_keep {ff['min_keep']} survivors"})
            kept = []
        for d in dropped:
            if d.get("ref") and hasattr(self.ds, "unregister_variant"):
                self.ds.unregister_variant(d["ref"])
        rec = {"outcome": outcome, "k_screen": k, "n_screened": len(refs), "n_kept": len(kept),
               "min_keep": ff["min_keep"], "max_keep": ff["max_keep"],
               "keep_always_fail": ff["keep_always_fail"], "per_variant": per,
               "incumbent": {"name": inc.name, "sha": inc.sha},
               "cost_usd": round(self.guard.spent - spent0, 6),
               "run_ids": [r["run_id"] for r in recs]}
        write_json(self.out / "staged" / f"{fid}.screen.json", rec)
        if self.tracker:
            self.tracker.event(stage="screen", phase="fail_first", status=outcome, finding_id=fid,
                               n_screened=len(refs), n_kept=len(kept))
        n_some = sum(1 for x in per.values() if 0 < x["passes"] < x["n"])
        out = {**syn, "variants": kept, "dropped": list(syn["dropped"]) + dropped, "fail_first": rec}
        if not kept:
            out["no_fixture"] = (f"no harness-fixable failure found for this cause (fail-first screen: "
                                 f"{n_some} of {len(refs)} variants "
                                 f"failed sometimes on the incumbent at k={k}, min_keep {ff['min_keep']})")
        return out

    def _search_fail_tasks(self) -> list[str]:
        """The searched task(s) the incumbent failed at least once in this round's mining
        (recorded by the jury; fail-first ``include_search_fails``): they join every A/B check
        set of the round, in-sample."""
        ff = fail_first_cfg(self.cfg)
        if not ff or not ff["include_search_fails"]:
            return []
        search = set((self.state.get("split") or {}).get("search") or [])
        return [t for t in self.state.get("search_fail_tasks") or [] if t in search]

    # ---- breadth -----------------------------------------------------------------------------
    def _untried_findings(self, findings: list[dict], used: set) -> dict | None:
        sha = self.h("incumbent").sha
        min_ov = float(self._fmv("same_issue_min_overlap", default=0.1))
        tried = [t.get("finding") or {} for t in self.state.get("tried") or [] if t.get("incumbent_sha") == sha]
        for f in findings:
            if f.get("finding_id") in used:
                continue
            if any(t and fnd.same_issue({**f, "runs": [0]}, {**t, "runs": [0]}, min_ov) for t in tried):
                continue
            return f
        return None

    def _stop_rule_hit(self, r: int) -> bool:
        """Two consecutive finished rounds with no new high-severity finding (paper)."""
        if self._fmv("stopping", "rule", default="two_rounds_no_new_high") != "two_rounds_no_new_high" or r < 3:
            return False
        nh = self.state.get("new_high") or {}
        prev = [nh.get(f"r{k}") for k in (r - 2, r - 1)]
        return all(x == 0 for x in prev)

    # ---- dispose -----------------------------------------------------------------------------
    def _fm_round_llm(self) -> int:
        """Model calls a full-method round makes beyond the fixer and the jury: in-house
        confirms and variant synthesis for up to max_candidates new findings."""
        m = int(self._fmv("staging", "max_findings", default=int(self.cfg.get("max_candidates") or 1)))
        return int(self._fmv("confirm_max", default=2)) + m * int(self._fmv("staging", "max_calls", default=2))

    def _fm_ab_runs(self) -> int:
        nv = int(self._fmv("staging", "n_variants", default=4))
        ff = fail_first_cfg(self.cfg)
        n_in = 0
        if ff:
            nv = min(nv, ff["max_keep"])
            n_in = len((self.state.get("split") or {}).get("search") or []) if ff["include_search_fails"] else 0
        return 2 * (nv + n_in + len(self.state.get("controls") or [])) * int(self.cfg["k_ab"])

    def _fm_screen_runs(self) -> int:
        """Agent runs the fail-first screens of one round can cost (every new finding a jury
        may stage, n_variants x k_screen each)."""
        ff = fail_first_cfg(self.cfg)
        if not ff:
            return 0
        m = int(self._fmv("staging", "max_findings", default=int(self.cfg.get("max_candidates") or 1)))
        return m * ff["n_variants"] * ff["k_screen"]

    def _check_set(self, fids: list[str], cap: int | None = None) -> tuple[list[str], dict]:
        staged = self.state.get("staged") or {}
        check, clusters = [], {}
        for fid in fids:
            for v in (staged.get(fid) or {}).get("variants") or []:
                check.append(v["ref"])
                clusters[v["ref"]] = fid
        if cap is not None:
            check = check[:cap]
            clusters = {t: clusters[t] for t in check}
        return check, clusters

    def _ab_full(self, cand: Harness, stage: str, rep_path: Path, finding_id: str | None,
                 category: str | None = None) -> dict:
        check, clusters = self._check_set([finding_id] if finding_id else [])
        in_sample = []
        if check:  # a finding with no kept variant is not A/B'd at all (recorded outcome)
            in_sample = [t for t in self._search_fail_tasks() if t not in clusters]
            for t in in_sample:  # a benchmark task is its own cluster
                check.append(t)
                clusters[t] = t
        ut = (self.state.get("unit_tests") or {}).get(cand.sha)
        return self._ab_core(self.h("incumbent"), cand, stage, rep_path, check, clusters,
                             unit_test=ut, what="candidate", finding_id=finding_id,
                             in_sample=in_sample)

    def _ab_core(self, inc: Harness, cand: Harness, stage: str, rep_path: Path, check: list[str],
                 clusters: dict, *, unit_test: dict | None, what: str,
                 finding_id: str | None = None, in_sample: list[str] | None = None) -> dict:
        from pdrl_loop.loop import BudgetStop

        c = self.cfg
        controls = list(self.state.get("controls") or [])
        qual = self.state.get("control_qualification") or {}
        kinds_ = {t: self._control_kind(t) for t in controls}
        crit = fullstats.full_criteria(c["alpha"], c["n_boot"], c["seed"], controls={
            "tasks": controls, "kinds": kinds_, "expert_status": "pending",
            "base_sd": {t: (qual.get(t) or {}).get("base_sd") for t in controls}})
        report = {"criteria": crit, "criteria_hash": sha256_obj(crit), "registered_at": now(),
                  "what": what, "finding_id": finding_id, "check_tasks": check,
                  "clusters": clusters, "controls": controls}
        if in_sample:
            report["in_sample_check_tasks"] = list(in_sample)
            report["in_sample_note"] = ("IN-SAMPLE: these check tasks are the searched task(s) the "
                                        "incumbent failed in mining; the jury and fixer saw their runs, "
                                        "so their gain is not out-of-sample evidence")
        write_json(rep_path, report)
        if not check:
            dec = {"accept": False, "reason": "no fixture: the finding has no validated variant, so "
                   "it cannot be A/B'd (and cannot be marked fixed)"}
            report["decision"] = dec
            write_json(rep_path, report)
            return dec
        spent0 = self.guard.spent
        try:
            recs = self._run_set(stage, "A", inc, check + controls, int(c["k_ab"]),
                                 interleave_with=("B", cand))
        except BudgetStop as exc:
            report.update(decision={"accept": False, "reason": f"budget stop mid-A/B: {exc}"},
                          budget_stop=True)
            write_json(rep_path, report)
            raise
        pairs, excluded = pair_runs(recs, "A", "B")
        scores: dict[str, dict] = {}
        eff = {(r["task"], int(r.get("rep") or 0), r["arm"]): r for r in effective(recs)}
        for t in controls:
            a_s, b_s = [], []
            for rep in range(int(c["k_ab"])):
                ra, rb = eff.get((t, rep, "A")), eff.get((t, rep, "B"))
                if ra and rb and not is_infra(ra) and not is_infra(rb):
                    a_s.append(ra.get("score"))
                    b_s.append(rb.get("score"))
            scores[t] = {"A": a_s, "B": b_s}
        dec = fullstats.decide_full(
            pairs, check_tasks=check, clusters=clusters, controls=controls, control_kinds=kinds_,
            control_scores=scores, control_base_sd={t: (qual.get(t) or {}).get("base_sd") for t in controls},
            crit=crit)
        v = None
        if unit_test is not None:
            rc, ri = run_unit_test(cand, unit_test), run_unit_test(inc, unit_test)
            v = {"candidate": rc, "incumbent": ri, "failing_then_passing": bool(rc["passed"] and not ri["passed"])}
            dec["verifiable"] = v
            if self._fmv("require_failing_then_passing", default=True) and not v["failing_then_passing"]:
                dec["accept"] = False
                dec["reason"] = "the candidate's test does not fail on the incumbent and pass on the candidate (re-checked at acceptance)"
        cat_of = self.ds.category if hasattr(self.ds, "category") else (lambda t: None)
        report.update(
            ab_stage=stage, incumbent={"name": inc.name, "sha": inc.sha},
            candidate={"name": cand.name, "sha": cand.sha}, k_ab=c["k_ab"],
            pairs={t: {"A": a, "B": b} for t, (a, b) in pairs.items()},
            by_kind=kinds.by_kind_arms(recs, ("A", "B"), cat_of, dataset=self.ds.name),
            decision=dec, n_excluded_infra=len(excluded), excluded_infra=excluded,
            run_ids=[r["run_id"] for r in recs], cost_usd=round(self.guard.spent - spent0, 6),
            staged_cases_expert_status="pending",
        )
        write_json(rep_path, report)
        if self.tracker:
            bs = dec.get("bootstrap") or {}
            self.tracker.event(stage="ab", phase="end", status="accept" if dec["accept"] else "reject",
                               ab_stage=stage, what=what, point=bs.get("point"),
                               lower_bound=bs.get("lower_bound"), effective_n=bs.get("effective_n"),
                               moved=dec.get("moved"), criteria_hash=report["criteria_hash"],
                               record=str(rep_path))
        return dec

    # ---- A/A + sham-harm ---------------------------------------------------------------------
    def _null_checks(self) -> None:
        nc = self._fmv("null_checks")
        if not nc:
            return
        st = self.state.setdefault("null_checks", {"aa": [], "sham": []})
        staged = self.state.get("staged") or {}
        fids = [f for f, r in staged.items() if r.get("variants")]
        check, clusters = self._check_set(fids[:1], cap=int(nc.get("max_check_tasks", 4)))
        inc = self.h("incumbent")
        d = self.out / "null_checks"
        if not check:
            st["skipped"] = "no staged variants: no check set for the A/A and sham-harm A/Bs"
            self._save_state()
            return
        for i in range(len(st["aa"]), int(nc.get("aa", 1))):
            dec = self._ab_core(inc, inc, f"aa_{i + 1}", d / f"aa_{i + 1}.json", check, clusters,
                                unit_test=None, what="A/A (candidate = incumbent)")
            st["aa"].append({"stage": f"aa_{i + 1}", "accept": bool(dec.get("accept")),
                             "false_accept": bool(dec.get("accept")), "moved": dec.get("moved"),
                             "point": (dec.get("bootstrap") or {}).get("point"),
                             "lower_bound": (dec.get("bootstrap") or {}).get("lower_bound")})
            self._save_state()
        instr = str(nc.get("sham_instruction") or DEFAULT_SHAM)
        for i in range(len(st["sham"]), int(nc.get("sham", 1))):
            files = inc.files()
            sham, _ = inc.apply_edit(self.out / "harness" / f"SHAM{i + 1}", file="system_prompt.md",
                                     new_content=files.get("system_prompt.md", "").rstrip("\n") + "\n\n" + instr + "\n",
                                     name=f"SHAM{i + 1}")
            dec = self._ab_core(inc, sham, f"sham_{i + 1}", d / f"sham_{i + 1}.json", check, clusters,
                                unit_test=None, what="sham-harm (deliberately harmful instruction)")
            pt = (dec.get("bootstrap") or {}).get("point")
            st["sham"].append({"stage": f"sham_{i + 1}", "accept": bool(dec.get("accept")),
                               "detected": (not dec.get("accept")) and bool(dec.get("moved") or (pt is not None and pt < 0)),
                               "rejected": not dec.get("accept"), "moved": dec.get("moved"), "point": pt,
                               "instruction": instr})
            self._save_state()
        aa, sh = st["aa"], st["sham"]
        st["summary"] = {
            "aa_runs": len(aa), "aa_false_accepts": sum(x["false_accept"] for x in aa),
            "aa_with_control_moved": sum(1 for x in aa if x["moved"]),
            "sham_runs": len(sh), "sham_detected": sum(x["detected"] for x in sh),
            "sham_accepted": sum(x["accept"] for x in sh),
            "note": "A/A: candidate = incumbent through the same dispose step (an accept is a false "
            "accept; a MOVED control is a false alarm). Sham-harm: a deliberately harmful instruction "
            "(detected = rejected AND a control MOVED or the gain point estimate < 0). The verifiable "
            "test half (V) does not apply to either; these measure the measured half (M).",
        }
        self._save_state()
        write_json(d / "summary.json", st)

    # ---- report ------------------------------------------------------------------------------
    def _full_report(self) -> dict:
        st = self.state
        juries = []
        for p in sorted(self.out.glob("jury*.json")):
            j = json.loads(p.read_text())
            juries.append({"file": p.name, "mode": j.get("mode"), "skipped": j.get("skipped"),
                           "seat_health": j.get("seat_health"), "counted_seats": j.get("counted_seats"),
                           "confirmed": [{k: f.get(k) for k in ("finding_id", "category", "severity", "path", "seats")}
                                         for f in (j.get("agreement") or {}).get("confirmed") or []],
                           "new_high": j.get("new_high")})
        abs_ = []
        for p in sorted(list(self.out.glob("ab_report*.json")) + list((self.out / "rounds").glob("*_ab.json"))):
            a = json.loads(p.read_text())
            d = a.get("decision") or {}
            bs = d.get("bootstrap") or {}
            abs_.append({"file": str(p.relative_to(self.out)), "finding_id": a.get("finding_id"),
                         "accept": d.get("accept"), "reason": d.get("reason"), "point": bs.get("point"),
                         "lower_bound": bs.get("lower_bound"), "effective_n": bs.get("effective_n"),
                         "p_gain": (d.get("permutation") or {}).get("p_gain"), "moved": d.get("moved"),
                         "failing_then_passing": (d.get("verifiable") or {}).get("failing_then_passing"),
                         "in_sample_check_tasks": a.get("in_sample_check_tasks"),
                         "by_kind": a.get("by_kind")})
        return {
            "label": FUNCTIONAL_LABEL if self.cfg.get("split_mode") == "functional" else None,
            "calibration": {k: (st.get("calibration") or {}).get(k)
                            for k in ("floors", "seats", "counted", "n_runs", "grader_evidence")},
            "juries": juries,
            "staged_cases": {fid: {"case_id": r["case"]["case_id"], "expert_status": r["case"]["expert_status"],
                                   "n_variants": len(r["variants"]), "dropped": r["dropped"],
                                   "no_fixture": r.get("no_fixture"), "finding": r.get("finding"),
                                   "fail_first": {k: (r.get("fail_first") or {}).get(k) for k in
                                                  ("outcome", "n_screened", "n_kept", "k_screen")}
                                   if r.get("fail_first") else None}
                             for fid, r in (st.get("staged") or {}).items()},
            "expert_status": "pending: no expert has reviewed any staged case or control",
            "controls": {"tasks": st.get("controls"), "qualification": st.get("control_qualification")},
            "ab": abs_,
            "null_checks": (st.get("null_checks") or {}).get("summary") or st.get("null_checks"),
            "stopping": {"new_high": st.get("new_high"), "search_stop": st.get("search_stop")},
        }

    def _full_md(self, rep: dict, final_by_kind: dict | None) -> str:
        L = ["", "## Full method (functional check)" if rep.get("label") else "## Full method", ""]
        if rep.get("label"):
            L += [f"**{rep['label']}**", ""]
        cal = rep.get("calibration") or {}
        if cal.get("seats"):
            ev_on = bool(cal.get("grader_evidence"))
            L += ["### Judge calibration (labels from the benchmark grader)", ""]
            if ev_on:
                L += ["Judges read each run's grader evidence, so pass/fail is an evidence-reading check; "
                      "the cause agreement (same harness-level cause class as another seat on a grader-failed "
                      "run) is what calibrates. Chance level shown for reference, not gated.", "",
                      "| seat | catch rate (95% CI, n) | kept-pass rate (95% CI, n) | cause agreement (95% CI, n) "
                      "| chance level | counted |", "|---|---|---|---|---|---|"]
            else:
                L += ["| seat | catch rate (95% CI, n) | kept-pass rate (95% CI, n) | counted |", "|---|---|---|---|"]
            for j, s in cal["seats"].items():
                cause = (f"{s.get('cause_agreement')} ({s.get('cause_ci95')}, n={s.get('n_fail')}) | "
                         f"{s.get('cause_chance')} | ") if ev_on else ""
                L.append(f"| {j} | {s.get('catch_rate')} ({s.get('catch_ci95')}, n={s.get('n_fail')}) | "
                         f"{s.get('kept_pass_rate')} ({s.get('kept_pass_ci95')}, n={s.get('n_pass')}) | {cause}"
                         f"{'yes' if s.get('calibrated') else 'no: ' + str(s.get('reason'))} |")
            L.append("")
        for j in rep.get("juries") or []:
            sh = ", ".join(f"{k}: {v.get('status')}" for k, v in (j.get("seat_health") or {}).items())
            L.append(f"- {j['file']}: seats {sh or '-'}; confirmed "
                     f"{[(f['finding_id'], f['category'], f['severity'], f['path']) for f in j.get('confirmed') or []]}")
        L += ["", f"Staged cases: {rep.get('expert_status')}."]
        for fid, s in (rep.get("staged_cases") or {}).items():
            ffs = s.get("fail_first") or {}
            L.append(f"- {s['case_id']}: {s['n_variants']} validated variant(s), {len(s['dropped'])} dropped"
                     + (f"; fail-first screen kept {ffs.get('n_kept')} of {ffs.get('n_screened')} "
                        f"(k={ffs.get('k_screen')}): {ffs.get('outcome')}" if ffs else "")
                     + (f" (no fixture: {s['no_fixture']})" if s.get("no_fixture") else ""))
        L += ["", f"Controls (expert approval pending): {(rep.get('controls') or {}).get('tasks')}", "",
              "| A/B | accept | gain point | lower bound | effective n (clusters) | controls MOVED | test fails-then-passes |",
              "|---|---|---|---|---|---|---|"]
        for a in rep.get("ab") or []:
            ins = f" (in-sample: {a['in_sample_check_tasks']})" if a.get("in_sample_check_tasks") else ""
            L.append(f"| {a['file']}{ins} | {a['accept']} | {a['point']} | {a['lower_bound']} | {a['effective_n']} | "
                     f"{a['moved']} | {a['failing_then_passing']} |")
        nc = rep.get("null_checks")
        if nc:
            L += ["", f"A/A and sham-harm: {json.dumps(nc)}"]
        if final_by_kind:
            L += ["", "### Final by task kind (each under its own metric)", ""]
            L += kinds.md(final_by_kind, ("H0", "current"))
        return "\n".join(L) + "\n"
