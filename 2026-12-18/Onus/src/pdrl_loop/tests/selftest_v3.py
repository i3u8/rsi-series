"""$0 self-checks for smoke v2 (0.3.0): the results stage (paired H0 vs H-PD final with
hierarchical-bootstrap CIs, results.json + results.md), the cross-run summary, earlier-H0
preferences for the search and protected splits, the smoke_v2 config, the Terminal-Bench
pin, the leak_check / ab events, calls.jsonl is_total and the cage placeholder. Offline:
no dataset, no paid call, no network."""

from __future__ import annotations

import io
import json
import re
import shutil
from contextlib import redirect_stdout
from pathlib import Path


def _check(name, cond, results):
    results.append((name, bool(cond)))


class _DS:
    """A stub dataset of ``n`` oracle-valid tasks t1..tn. H0 fails ``h0_fail``; the fixer's
    candidate H1 passes every task in ``h1_fix`` (so a real accept + gain can be exercised)."""

    kind = "stub"
    name = "ext:stub"
    default_exclude: list = []

    def __init__(self, n=20, h0_fail=(), h1_fix=()):
        self.ids = [f"t{i}" for i in range(1, n + 1)]
        self.h0_fail, self.h1_fix = set(h0_fail), set(h1_fix)

    def all_ids(self):
        return list(self.ids)

    def leak_terms(self):
        from pdrl_loop.leak import LeakTerms

        t = LeakTerms()
        t.ids.add("t1")
        return t

    def license(self):
        return "test"

    def base_system_prompt(self):
        return "BASE", {"source": "stub"}

    def oracle_pool(
        self, *, seed, need, exclude, work, oracle_run=None, pool=None, fake=False
    ):
        ids = [i for i in (pool or self.ids) if i not in set(exclude)]
        return ids, {"source": "stub", "asked": pool}

    def runner(self, *, fake, out, guard, cfg):
        ds = self

        class R:
            def run(self, ref, harness, *, stage, arm, rep):
                from pdrl_loop.adapters import save_transcripts

                ok = ref not in ds.h0_fail or (
                    harness.name == "H1" and ref in ds.h1_fix
                )
                rec = {
                    "stage": stage,
                    "arm": arm,
                    "harness": harness.name,
                    "harness_sha": harness.sha,
                    "task": ref,
                    "rep": rep,
                    "passed": ok,
                    "score": None,
                    "grade_error": None,
                    "cost_usd": 0.01,
                    "cost_metered": True,
                    "tokens": {
                        "input": 10,
                        "output": 5,
                        "cache_read": 100,
                        "cache_write": 1,
                        "thinking": 2,
                    },
                    "wall_s": 1.0,
                    "route": "fake",
                    "model": "fake",
                    "effort": None,
                    "error": None,
                    "grade_detail": {"log": "x"},
                }
                return save_transcripts(
                    out, rec, [json.dumps({"type": "result", "result": "done"})]
                )

        return R()


def _cfg(out: Path, **kw):
    from pdrl_loop.tests.selftest_v2 import _cfg as base

    c = base(
        out,
        n_search=3,
        n_val=3,
        n_test=3,
        n_screen=6,
        k_ab=2,
        k_final=2,
        k_protect=2,
        n_protected=1,
        protected_mode="all_pass",
        shrink_to_pool=True,
        profile="smoke-v2",
        ci_level=0.95,
        prefer_search=[],
        prefer_protected=[],
        n_boot=500,
    )
    c.update(kw)
    return c


def stats_tests(res, tmp: Path):
    from pdrl_loop.loop import fit_sizes
    from pdrl_loop.stats import (
        criteria,
        criteria_hash,
        decide,
        paired_final,
        protected_tasks,
    )

    gain = {f"t{i}": ([0, 0], [1, 1]) for i in range(5)}
    g = paired_final(gain, n_boot=300, seed=1)
    _check(
        "final: clear gain -> proven gain, +100 pp, CI [100, 100]",
        g["reading"] == "proven gain"
        and g["delta_pp"] == 100.0
        and g["delta_ci_pp"] == [100.0, 100.0]
        and g["h0"]["pass_rate"] == 0
        and g["hpd"]["pass_rate"] == 1
        and g["k_per_arm"] == 2,
        res,
    )
    loss = {f"t{i}": ([1, 1], [0, 0]) for i in range(5)}
    _check(
        "final: clear loss -> proven loss",
        paired_final(loss, n_boot=300, seed=1)["reading"] == "proven loss",
        res,
    )
    mixed = {"a": ([1, 0], [0, 1]), "b": ([1, 1], [1, 0]), "c": ([0, 0], [1, 0])}
    m1, m2 = (
        paired_final(mixed, n_boot=300, seed=3),
        paired_final(mixed, n_boot=300, seed=3),
    )
    _check(
        "final: noisy small sample -> not proven; seeded bootstrap is deterministic",
        m1["reading"] == "not proven"
        and m1 == m2
        and m1["delta_ci"][0] <= m1["delta"] <= m1["delta_ci"][1],
        res,
    )
    _check(
        "final: arm CIs bracket the point estimates",
        all(
            m1[a]["ci"][0] <= m1[a]["pass_rate"] <= m1[a]["ci"][1]
            for a in ("h0", "hpd")
        ),
        res,
    )
    _check(
        "final: no paired task -> not proven, n_tasks 0",
        paired_final({}, n_boot=10, seed=1)["n_tasks"] == 0,
        res,
    )
    c0 = criteria(0.05, 2000, 7, 0.0, 0.9)
    _check(
        "criteria: plan (wilson) rule unchanged, smoke relaxation recorded in the hash",
        "protected_mode" not in c0
        and criteria_hash(c0)
        != criteria_hash(criteria(0.05, 2000, 7, 0.0, 0.9, protected_mode="all_pass")),
        res,
    )
    pt = protected_tasks({"a": [1, 1], "b": [1, 0]}, 0.9, mode="all_pass")
    _check(
        "protected: all_pass mode qualifies 2/2 only; wilson mode does not qualify 2/2",
        pt["a"]["protected"]
        and not pt["b"]["protected"]
        and not protected_tasks({"a": [1, 1]}, 0.9)["a"]["protected"],
        res,
    )
    # 3 reps per val task: 6 differing pairs, so the sign-flip cross-check (exact p = 1/64)
    # agrees with the bootstrap; at 2 reps (p = 1/16) it would not
    pairs = {
        "v1": ([0, 0, 0], [1, 1, 1]),
        "v2": ([0, 0, 0], [1, 1, 1]),
        "p": ([1, 1], [1, 1]),
    }
    d = decide(pairs, ["p"], {**c0, "n_boot": 200}, gain_tasks=["v1", "v2"])
    _check(
        "decide: lower bound on val tasks only, protected task checked for non-inferiority",
        d["accept"] and d["bootstrap"]["n_tasks"] == 2 and d["protected"]["p"]["holds"],
        res,
    )
    _check(
        "fit_sizes: 6 tasks for 3/3/3 + 1 protected -> round robin; big pool -> as asked",
        fit_sizes({"search": 3, "val": 3, "test": 3, "protected": 1}, 6)
        == {"search": 1, "val": 2, "test": 2, "protected": 1}
        and fit_sizes({"search": 3, "val": 3, "test": 3, "protected": 1}, 50)
        == {"search": 3, "val": 3, "test": 3, "protected": 1},
        res,
    )


def calls_tests(res, tmp: Path):
    from pdrl_loop.tracking import Tracker, sum_calls

    t = Tracker(tmp / "calls", "stub-1-abcdef0", echo_markers=False)
    t.stage_start("h0", 0.0)
    for i in (1, 2):
        t.call(
            kind="agent_msg",
            role="agent:H0",
            model="m",
            tokens={"input": 1, "output": 10},
            cost_usd=0.1,
            latency_s=1,
            request_id=f"r{i}",
            run_id_short="run1",
        )
    t.call(
        kind="agent_run",
        role="agent:H0",
        model="m",
        tokens={"input": 2, "output": 20},
        cost_usd=0.25,
        latency_s=2,
        request_id="r1",
        run_id_short="run1",
        is_total=True,
    )
    t.call(
        kind="agent_run",
        role="agent:H0",
        model="m",
        tokens={"input": 5, "output": 7},
        cost_usd=0.05,
        latency_s=2,
        request_id=None,
        run_id_short="run2",
        is_total=False,
    )  # no message breakdown
    t.call(
        kind="llm",
        role="judge-claude",
        model="m",
        tokens={"input": 3, "output": 4},
        cost_usd=0.02,
        latency_s=1,
        request_id="j",
    )
    t.stage_end("h0", "ok", 0.32)
    rows = [json.loads(x) for x in (tmp / "calls/calls.jsonl").read_text().splitlines()]
    s = sum_calls(tmp / "calls/calls.jsonl")
    _check(
        "calls: every row has is_total; only the totalled agent_run is true",
        all("is_total" in r for r in rows)
        and [r["is_total"] for r in rows] == [False, False, True, False, False],
        res,
    )
    _check(
        "calls: plain sum over is_total=false rows is not double counted",
        s["tokens"] == {"input": 1 + 1 + 5 + 3, "output": 10 + 10 + 7 + 4}
        and s["n_counted"] == 4
        and s["cost_usd_metered"] == 0.32,
        res,
    )
    ev = [json.loads(x) for x in (tmp / "calls/events.jsonl").read_text().splitlines()][
        -1
    ]
    _check(
        "calls: stage tokens in events.jsonl use the same rule",
        ev["tokens"] == s["tokens"] and ev["n_calls"] == 4,
        res,
    )
    legacy = tmp / "legacy.jsonl"
    legacy.write_text(
        "\n".join(
            json.dumps(r)
            for r in [
                {
                    "kind": "agent_msg",
                    "run_id_short": "a",
                    "input_tokens": 1,
                    "cost_usd": 0.1,
                },
                {
                    "kind": "agent_run",
                    "run_id_short": "a",
                    "input_tokens": 1,
                    "cost_usd": 0.3,
                },
                {
                    "kind": "agent_run",
                    "run_id_short": "b",
                    "input_tokens": 4,
                    "cost_usd": 0.2,
                },
            ]
        )
        + "\n"
    )
    sl = sum_calls(legacy)
    _check(
        "calls: rows written before is_total are summed with the same rule",
        sl["tokens"] == {"input": 5} and sl["cost_usd_metered"] == 0.5,
        res,
    )


def _run(tmp: Path, name: str, ds, **kw):
    from pdrl_loop.loop import Loop
    from pdrl_loop.tracking import Tracker

    out = tmp / name
    tr = Tracker(out, name, echo_markers=False)
    tr.update_manifest(
        dataset="ext:stub", fake_model=True, models={"agent": "m"}, status="running"
    )
    lp = Loop(ds, _cfg(out, **kw), tracker=tr)
    r = lp.run()
    return out, r


def results_tests(res, tmp: Path):
    from pdrl_loop.results import SMOKE_LABEL

    allfail = [f"t{i}" for i in range(1, 21) if i != 2]
    # 1) a candidate that fixes every H0 failure: accepted, H-PD = H1, proven gain on test
    out, r = _run(
        tmp,
        "stub-1-abcdef0",
        _DS(h0_fail=allfail, h1_fix=allfail),
        prefer_search=["t5", "t7"],
        prefer_protected=["t2"],
    )
    sp = json.loads((out / "split.json").read_text())
    _check(
        "split: earlier-H0 failures lead the search candidates; earlier H0 pass is the protected task",
        sp["registered"]["search_candidates"][:2] == ["t5", "t7"]
        and sp["split"]["protected"] == ["t2"]
        and "t2" not in sp["split"]["val"] + sp["split"]["test"]
        and sp["split"]["search"][:2] == ["t5", "t7"]
        and sp["sizes"] == [3, 3, 3],
        res,
    )
    ab = json.loads((out / "ab_report.json").read_text())
    _check(
        "dispose: protected task qualified by fresh H0 runs (all_pass), A/B on val + protected, k=2 per arm",
        ab["protected"] == ["t2"]
        and set(ab["ab_tasks"]) == set(sp["split"]["val"]) | {"t2"}
        and all(len(v["A"]) == 2 and len(v["B"]) == 2 for v in ab["pairs"].values())
        and ab["decision"]["accept"]
        and ab["decision"]["bootstrap"]["n_tasks"] == 3
        and ab["criteria"]["protected_mode"] == "all_pass",
        res,
    )
    rb = r["results"] or {}
    f = rb.get("final") or {}
    _check(
        "results: stage done, paired final 3 tasks x k=2, proven gain, 1 accepted change (H1)",
        r["status"] == "complete"
        and r["stages_done"][-1] == "results"
        and f.get("n_tasks") == 3
        and f.get("k_per_arm") == 2
        and f.get("reading") == "proven gain"
        and rb.get("n_accepted") == 1
        and rb["accepted_changes"][0]["name"] == "H1"
        and not rb["arms"]["H-PD_is_H0"],
        res,
    )
    _check(
        "results: cost and tokens per arm from the final runs",
        rb["cost_by_arm"]["H0"]["n_runs"] == 6
        and abs(rb["cost_by_arm"]["H0"]["cost_usd"] - 0.06) < 1e-9
        and rb["cost_by_arm"]["H-PD"]["tokens"]["cache_read"] == 600,
        res,
    )
    md = (out / "results.md").read_text()
    _check(
        "results.md: SMOKE label + the table columns + one row",
        SMOKE_LABEL in md
        and "| dataset | model | effort | n test tasks x k | H0 pass% [CI] | H-PD pass% [CI] | "
        "delta pp [CI] | reading | accepted changes | cost |"
        in md
        and "| 3 x 2 |" in md
        and "proven gain" in md,
        res,
    )
    ev = [json.loads(x) for x in (out / "events.jsonl").read_text().splitlines()]
    lk = [e for e in ev if e["stage"] == "leak_check"]
    abe = [e for e in ev if e["stage"] == "ab"]
    _check(
        "events: leak_check has its own event (first fake reply leaks, retry clean)",
        len(lk) == 1
        and lk[0]["status"] == "leak_rejected_then_clean"
        and lk[0]["n_leak_rejected"] == 1,
        res,
    )
    _check(
        "events: ab has its own start + end events with the decision",
        [e["phase"] for e in abe] == ["start", "end"]
        and abe[1]["status"] == "accept"
        and abe[1]["lower_bound"] > 0
        and abe[0]["criteria_hash"] == ab["criteria_hash"],
        res,
    )
    man = json.loads((out / "manifest.json").read_text())
    _check(
        "manifest: results reading recorded",
        man["results"]["reading"] == "proven gain",
        res,
    )

    # 2) nothing accepted: H-PD = H0, both arms still run; not proven
    out2, r2 = _run(tmp, "stub-2-abcdef0", _DS(h0_fail=["t3", "t9"]))
    rb2 = r2["results"]
    _check(
        "results: no accepted change -> H-PD = H0, both arms run, not proven",
        rb2["n_accepted"] == 0
        and rb2["arms"]["H-PD_is_H0"]
        and rb2["final"]["reading"] == "not proven"
        and rb2["cost_by_arm"]["H-PD"]["n_runs"] == 6,
        res,
    )

    # 3) a small pool: sizes shrink and are recorded, the run still completes
    out3, r3 = _run(tmp, "stub-3-abcdef0", _DS(n=6, h0_fail=["t1"]))
    sp3 = json.loads((out3 / "split.json").read_text())
    _check(
        "split: 6 oracle-valid tasks -> sizes shrunk (recorded), run complete",
        sp3["sizes"] == [1, 2, 2]
        and sp3["n_protected"] == 1
        and "shrunk" in sp3["shrink_note"]
        and r3["status"] == "complete",
        res,
    )


def summary_tests(res, tmp: Path):
    from pdrl_loop import cli
    from pdrl_loop.results import SMOKE_LABEL, summarize, summary_md, verify_run

    store = tmp / "store"
    store.mkdir()
    src, _ = _run(
        tmp,
        "stub-4-abcdef0",
        _DS(
            h0_fail=[f"t{i}" for i in range(1, 21) if i != 2],
            h1_fix=[f"t{i}" for i in range(1, 21)],
        ),
    )

    def clone(name, *, fake=False, end="2026-11-06T10:00:00Z", status=None):
        d = store / name
        shutil.copytree(src, d)
        for fn in ("results.json", "manifest.json"):
            j = json.loads((d / fn).read_text())
            j["fake_model"] = fake
            if fn == "manifest.json":
                j["end_utc"] = end
                if status:
                    j["status"] = status
            (d / fn).write_text(json.dumps(j))
        return d

    clone("stub-1-abcdef0", end="2026-11-06T09:00:00Z")
    clone("stub-2-abcdef0", end="2026-11-06T11:00:00Z")
    clone("stub-3-abcdef0", fake=True, end="2026-11-06T12:00:00Z")
    clone("stub-5-abcdef0", end="2026-11-06T13:00:00Z", status="halted")
    t = clone("stub-6-abcdef0", end="2026-11-06T14:00:00Z")
    rows = [json.loads(x) for x in (t / "runs.jsonl").read_text().splitlines()]
    for r in rows:
        if r["stage"] == "final" and r["arm"] == "current":
            r["passed"] = not r[
                "passed"
            ]  # tampered: the stored numbers no longer re-derive
            break
    (t / "runs.jsonl").write_text("\n".join(json.dumps(r) for r in rows) + "\n")
    ok, why, _ = verify_run(t)
    _check(
        "summary: a run whose stored final does not re-derive from runs.jsonl is not verified",
        not ok and any("re-derivation" in w for w in why),
        res,
    )
    s = summarize(store)
    _check(
        "summary: latest verified-complete non-fake run per dataset (fake, halted, tampered skipped)",
        len(s["rows"]) == 1
        and s["rows"][0]["run_id"] == "stub-2-abcdef0"
        and s["rows"][0]["older_verified"] == ["stub-1-abcdef0"]
        and {x["run"] for x in s["skipped"]}
        == {"stub-3-abcdef0", "stub-5-abcdef0", "stub-6-abcdef0"},
        res,
    )
    md = summary_md(s)
    _check(
        "summary: SMOKE label, the table, cited context rows with their caveat",
        SMOKE_LABEL in md
        and "| dataset | model |" in md
        and "arXiv 2609.38349" in md
        and "86.1 +/- 2.0" in md
        and "74.1" in md
        and "78.6" in md
        and "cited, different start harness and protocol; not comparable as a paired arm"
        in md,
        res,
    )
    _check(
        "summary: fake runs only with --include-fake",
        summarize(store, include_fake=True)["rows"][0]["run_id"] == "stub-3-abcdef0",
        res,
    )
    buf = io.StringIO()
    with redirect_stdout(buf):
        rc = cli.main(
            ["summarize", "--runs", str(store), "--out", str(tmp / "sum" / "smoke.md")]
        )
    _check(
        "summary: CLI writes the .md and the .json",
        rc == 0
        and (tmp / "sum/smoke.md").is_file()
        and json.loads((tmp / "sum/smoke.json").read_text())["rows"][0]["run_id"]
        == "stub-2-abcdef0",
        res,
    )
    cites = json.loads((Path(cli.__file__).with_name("citations.json")).read_text())[
        "rows"
    ]
    _check(
        "citations: published numbers only, each with a source and the not-comparable label",
        {c["value_pct"] for c in cites} == {74.1, 86.1, 78.6, 80.2}
        and all(
            c["source"].startswith(("MILO, arXiv 2609.38349", "RRSI, arXiv 2609.24972"))
            and "not comparable" in c["label"]
            and c.get("spread")
            for c in cites
        ),
        res,
    )


def prior_tests(res, tmp: Path):
    from pdrl_loop import cli
    from pdrl_loop.results import prior_h0

    root = tmp / "prior"

    def mk(name, recs, *, fake=False, model="m"):
        d = root / name
        d.mkdir(parents=True)
        (d / "manifest.json").write_text(
            json.dumps({"fake_model": fake, "models": {"agent": model}})
        )
        (d / "runs.jsonl").write_text("".join(json.dumps(r) + "\n" for r in recs))

    def rec(task, passed, stage="h0", arm="H0", **kw):
        return {
            "task": task,
            "passed": passed,
            "stage": stage,
            "arm": arm,
            "driver": "ext-bench-bare-claude-p",
            "start_harness": {"name": "open-start-eda"},
            **kw,
        }

    mk(
        "stub-1-abcdef0",
        [
            rec("a", False),
            rec("b", True),
            rec("c", True, stage="final"),
            rec("a", True),
            rec("d", False, error="IsolationError"),
            rec("e", False, arm="B", stage="dispose"),
        ],
    )
    mk("stub-2-abcdef0", [rec("b", True), rec("f", False)])
    mk("stub-3-abcdef0", [rec("g", False)], fake=True)
    mk("stub-4-abcdef0", [rec("h", False)], model="other")
    mk("other-1-abcdef0", [rec("z", False)])
    # the product agent's H0 failures on the same dataset and model: another identity
    mk(
        "stub-5-abcdef0",
        [
            rec(
                "p",
                False,
                agent="AidaPlus",
                driver="product",
                start_harness={"name": "product-AidaPlus"},
            )
        ],
    )
    p = prior_h0(
        root,
        "stub",
        model="m",
        agent="bare",
        driver="ext-bench-bare-claude-p",
        start="open-start-eda",
    )
    _check(
        "prior H0: fails first by fail rate; passes; fake / other model / other dataset / "
        "errors / non-H0 / other agent+driver+start ignored",
        p["fail"] == ["f", "a"]
        and p["pass"] == ["b", "c"]
        and {r["run"] for r in p["runs_scanned"] if r["h0_records"]}
        == {"stub-1-abcdef0", "stub-2-abcdef0"}
        and prior_h0(
            root,
            "stub",
            model="m",
            agent="AidaPlus",
            driver="product",
            start="product-AidaPlus",
        )["fail"]
        == ["p"],
        res,
    )
    buf = io.StringIO()
    with redirect_stdout(buf):
        cli.main(
            [
                "prior-h0",
                "--runs",
                str(root),
                "--adapter",
                "ext:stub",
                "--model",
                "m",
                "--csv",
                "fail",
            ]
        )
    _check(
        "prior H0: CLI prints the comma list for --prefer-search",
        buf.getvalue().strip() == "f,a",
        res,
    )


def config_tests(res, tmp: Path):
    from pdrl_loop import cli

    p = cli.build_parser()
    a = p.parse_args(
        ["run", "--adapter", "ext:x", "--cap-usd", "0", "--config", "smoke_v2"]
    )
    valid = set(vars(a)) - {"cmd", "config"}
    cfg = cli.load_config("smoke_v2", valid, adapter="ext:x")
    _check(
        "config smoke_v2: run_ceiling_usd per adapter (ext 0.75)",
        cfg["run_ceiling_usd"] == 0.75
        and cli.load_config("smoke_v2", valid, adapter="ext:analogcoder")["run_ceiling_usd"]
        == 0.75,
        res,
    )
    p.run_parser.set_defaults(**cfg)
    b = p.parse_args(
        [
            "run",
            "--adapter",
            "ext:x",
            "--cap-usd",
            "0",
            "--config",
            "smoke_v2",
            "--k-final",
            "3",
        ]
    )
    _check(
        "config smoke_v2: 3/3/3, k_ab 2, 1 protected (all_pass, k 2), k_final 2; CLI flags win",
        b.sizes == "3/3/3"
        and b.k_ab == 2
        and b.n_protected == 1
        and b.protected_mode == "all_pass"
        and b.k_protect == 2
        and b.k_final == 3
        and b.shrink_to_pool
        and b.prior_runs == "auto"
        and b.profile == "smoke-v2",
        res,
    )
    bad = tmp / "bad.json"
    bad.write_text(json.dumps({"no_such_option": 1}))
    try:
        cli.load_config(str(bad), valid)
        _check("config: unknown option refused", False, res)
    except SystemExit:
        _check("config: unknown option refused", True, res)


def placeholder_tests(res, tmp: Path):
    from pdrl_loop import util
    from pdrl_loop.sandbox import cage_exec, linux_cage

    ph = linux_cage.PLACEHOLDER_KEY
    scanners = [
        re.compile(r"sk-[A-Za-z0-9_\-]{8,}"),
        re.compile(r"sk-ant-"),
        re.compile(r"[A-Za-z0-9]{32,}"),
    ]
    _check(
        "placeholder: does not look like a key to secret scanners",
        ph == "PDRL_CAGE_PLACEHOLDER"
        and not any(p.search(ph) for p in scanners + util._SECRET_RES[:5]),
        res,
    )
    src = Path(cage_exec.__file__).read_text() + Path(linux_cage.__file__).read_text()
    _check(
        "placeholder: no key-shaped placeholder left in the sandbox code",
        "sk-ant-pdrl" not in src,
        res,
    )


def run_v3(res, tmp: Path):
    for fn in (
        stats_tests,
        calls_tests,
        results_tests,
        summary_tests,
        prior_tests,
        config_tests,
        placeholder_tests,
    ):
        try:
            (tmp / fn.__name__).mkdir(parents=True, exist_ok=True)
            fn(res, tmp / fn.__name__)
        except Exception as exc:  # noqa: BLE001 - a crashing group is a failing check, not a crash
            import traceback

            traceback.print_exc()
            res.append((f"{fn.__name__} crashed: {type(exc).__name__}: {exc}", False))
