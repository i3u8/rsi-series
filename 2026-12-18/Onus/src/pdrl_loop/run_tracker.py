"""Live run tracker ($0, read-only on run dirs): one JSON with, per followed run, its stage,
spend, every round (jury finding, fixer change, A/B outcome and the followed-change measure),
the final numbers once results.json exists, and while the final stage runs its progress
(runs done, ETA). ``python -m pdrl_loop tracker --run [LABEL=]DIR ... --out FILE.json``;
``fleet/follow_run.sh`` refreshes it after every stage when ``PDRL_TRACKER_OUT`` is set.

Sources: rounds from ``fix.json`` / ``jury.json`` / ``ab_report.json`` (round 1) and
``rounds/r<N>c<M>_{fix,ab}.json`` + ``jury_r<N>.json`` + ``rounds.json`` (later rounds);
``final`` from ``results.json``; ``final_progress`` from the final-stage runs in
``runs.jsonl`` and the final ``plan`` / ``start`` events. ``--status`` / ``--note`` are kept
in the out file itself, so a refresh never loses them.
"""

from __future__ import annotations

import datetime as dt
import fcntl
import json
import math
import os
import re
from pathlib import Path


def _load(p: Path):
    try:
        return json.loads(Path(p).read_text())
    except (OSError, ValueError):
        return None


def finite(x):
    """``x`` with every NaN / Infinity float replaced by None (Python's json reads those
    literals from calls.jsonl or results.json; strict JSON readers cannot)."""
    if isinstance(x, float):
        return x if math.isfinite(x) else None
    if isinstance(x, dict):
        return {k: finite(v) for k, v in x.items()}
    if isinstance(x, (list, tuple)):
        return [finite(v) for v in x]
    return x


def _jsonl(p: Path) -> list[dict]:
    out = []
    try:
        text = Path(p).read_text()
    except OSError:
        return out
    for ln in text.splitlines():
        try:
            v = json.loads(ln)
        except ValueError:
            continue
        if isinstance(v, dict):
            out.append(v)
    return out


def _one_line(x, n: int = 240) -> str | None:
    if x is None:
        return None
    s = " ".join(str(x).split())
    return s if len(s) <= n else s[: n - 3] + "..."


def spent_usd(rd: Path) -> float | None:
    """The plain sum of the non-total rows of calls.jsonl (the README's cost-summing rule),
    fresher than the manifest between stages; else ``manifest.spent_usd``."""
    rows = [c for c in _jsonl(rd / "calls.jsonl") if not c.get("is_total")]
    if rows:
        return round(sum(float(c.get("cost_usd") or 0) for c in rows), 4)
    m = _load(rd / "manifest.json") or {}
    v = m.get("spent_usd")
    return round(float(v), 4) if isinstance(v, (int, float)) else None


def _ab_block(ab: dict | None) -> dict | None:
    if not ab or not isinstance(ab.get("decision"), dict):
        return None
    dec = ab["decision"]
    if not ab.get("pairs"):
        return {"accepted": dec.get("accept"), "reason": dec.get("reason")}
    pairs = ab["pairs"]
    tasks = ab.get("val_tasks") or list(pairs)
    a = [x for t in tasks for x in (pairs.get(t) or {}).get("A") or [] if x is not None]
    b = [x for t in tasks for x in (pairs.get(t) or {}).get("B") or [] if x is not None]
    perm = dec.get("permutation") if isinstance(dec.get("permutation"), dict) else {}
    return {
        "a_pass": f"{sum(map(bool, a))}/{len(a)}",
        "b_pass": f"{sum(map(bool, b))}/{len(b)}",
        "lower_bound": (dec.get("bootstrap") or {}).get("lower_bound"),
        "p_gain": perm.get("p_gain"),
        "accepted": dec.get("accept"),
        "reason": _one_line(dec.get("reason"), 200),
        "protected_deltas": ab.get("protected_deltas"),
    }


def one_round(n: int, fix: dict | None, ab: dict | None, jury: dict | None) -> dict:
    """One round's row: jury finding, fixer change, A/B and followed-change numbers."""
    fnd = (fix or {}).get("finding")
    if isinstance(fnd, dict):
        sup = (fnd.get("supporting") or [{}])[0] or {}
        finding = (
            f"{fnd.get('category')} ({'+'.join(fnd.get('judges') or [])}): "
            f"{fnd.get('summary') or sup.get('summary') or ''}"
        )
    elif (fix or {}).get("skipped"):
        finding = f"none: {fix.get('reason') or fix.get('skipped')}"
    elif jury:
        ag = jury.get("agreement") or {}
        finding = (
            f"agreed={ag.get('agreed_categories')} votes={ag.get('votes')}"
            if ag
            else jury.get("skipped")
        )
    else:
        finding = None
    att = ((fix or {}).get("attempts") or [{}])[-1] or {}
    change = None
    if (fix or {}).get("candidate"):
        change = f"{_one_line(att.get('rationale'), 260)} [file: {att.get('file')}]"
    elif att.get("error") or att.get("rejected"):
        change = (
            f"no candidate: {_one_line(att.get('error') or att.get('rejected'), 160)}"
        )
    fc = (ab or {}).get("followed_change") or {}
    silent = sorted(
        j for j, v in ((jury or {}).get("verdicts") or {}).items() if v.get("error")
    )
    return {
        "round": n,
        "jury_finding": _one_line(finding, 300),
        "jury_silent_seats": silent,
        "jury_retried_empty": (jury or {}).get("retried_empty") or [],
        "change": change,
        "spec_validation": ((fix or {}).get("spec_validation") or {}).get("status"),
        "in_context_rate": fc.get("in_context_rate"),
        "followed_rate": fc.get("rate"),
        "followed": f"{fc.get('n_followed')}/{fc.get('n_scored_b')}" if fc else None,
        "followed_null_reason": fc.get("null_reason"),
        "followed_unreliable_reason": fc.get("unreliable_reason"),
        "control_rate": fc.get("control_rate"),
        "fixer_note_next_round": (ab or {}).get("fixer_note_next_round"),
        "ab": _ab_block(ab),
    }


_ROUND_FILE = re.compile(r"^r(\d+)c(\d+)_fix\.json$")


def rounds_of(rd: Path) -> list[dict]:
    """Every round with a record, in order; a later round's last candidate wins its row."""
    out: dict[int, dict] = {}
    if (rd / "fix.json").is_file() or (rd / "jury.json").is_file():
        out[1] = one_round(
            1,
            _load(rd / "fix.json"),
            _load(rd / "ab_report.json"),
            _load(rd / "jury.json"),
        )
    files = []
    for p in (rd / "rounds").glob("r*c*_fix.json"):
        m = _ROUND_FILE.match(p.name)
        if m:
            files.append((int(m.group(1)), int(m.group(2)), p))
    for n, c, p in sorted(files):
        base = p.name[: -len("_fix.json")]
        row = one_round(
            n,
            _load(p),
            _load(rd / "rounds" / f"{base}_ab.json"),
            _load(rd / f"jury_r{n}.json"),
        )
        row["candidate"] = c
        out[n] = row
    rj = _load(rd / "rounds.json") or {}
    for r in rj.get("rounds") or [] if isinstance(rj.get("rounds"), list) else []:
        n = r.get("round") if isinstance(r, dict) else None
        if isinstance(n, int) and n not in out and (r.get("jury") or r.get("note")):
            row = one_round(n, None, None, _load(rd / f"jury_r{n}.json"))
            if r.get("note"):
                row["jury_finding"] = _one_line(
                    f"{row['jury_finding'] or ''} | {r['note']}", 300
                )
            out[n] = row
    return [out[k] for k in sorted(out)]


def _pct(x) -> float | None:
    return round(100 * float(x), 1) if isinstance(x, (int, float)) else None


def _final_block(f: dict) -> dict:
    perm = f.get("permutation") if isinstance(f.get("permutation"), dict) else {}
    return {
        "h0_pass_pct": _pct((f.get("h0") or {}).get("pass_rate")),
        "hpd_pass_pct": _pct((f.get("hpd") or {}).get("pass_rate")),
        "delta_pp": f.get("delta_pp"),
        "ci_pp": f.get("delta_ci_pp"),
        "p_gain": perm.get("p_gain"),
        "p_loss": perm.get("p_loss"),
        "reading": f.get("reading"),
    }


def final_of(rd: Path) -> dict | None:
    """The final numbers from results.json (None before the results stage)."""
    r = (_load(rd / "results.json") or {}).get("results") or {}
    f = r.get("final")
    if not isinstance(f, dict) or not f.get("h0"):
        return None
    out = {
        **_final_block(f),
        "n_tasks": f.get("n_tasks"),
        "k_per_arm": f.get("k_per_arm"),
        "n_accepted": r.get("n_accepted"),
        "n_excluded_infra": r.get("n_excluded_infra"),
    }
    for g, v in (r.get("breakdown") or {}).items():
        if (
            isinstance(v, dict)
            and isinstance(v.get("final"), dict)
            and v["final"].get("h0")
        ):
            out[f"{g}_breakdown"] = {
                "tasks": v.get("tasks"),
                **_final_block(v["final"]),
            }
    return out


def _utc(s) -> dt.datetime | None:
    try:
        return dt.datetime.fromisoformat(str(s).replace("Z", "+00:00"))
    except ValueError:
        return None


def final_progress(rd: Path, now: dt.datetime) -> dict | None:
    """Runs done in the final stage and an ETA (time since the final started divided by runs
    done, times the runs left: the observed throughput, so it holds for parallel tries too;
    with parallel tries runs.jsonl is committed in slot order, so "done" can lag a little). The total comes from the final ``plan``
    event (``n_runs_total``), else results.json's k_final x 2 x the test split."""
    runs = [r for r in _jsonl(rd / "runs.jsonl") if r.get("stage") == "final"]
    ev = [e for e in _jsonl(rd / "events.jsonl") if e.get("stage") == "final"]
    if not runs and not ev:
        return None
    done = len({(r.get("arm"), r.get("task"), r.get("rep")) for r in runs})
    total = next(
        (e.get("n_runs_total") for e in reversed(ev) if e.get("phase") == "plan"), None
    )
    if total is None:
        test = ((_load(rd / "split.json") or {}).get("split") or {}).get("test") or []
        k = ((_load(rd / "results.json") or {}).get("results") or {}).get("k_final")
        total = 2 * len(test) * int(k) if test and k else None
    starts = [e.get("t") for e in ev if e.get("phase") == "start"]
    t0 = _utc(starts[-1]) if starts else None
    eta = None
    if t0 and done and total:
        per = max(0.0, (now - t0).total_seconds()) / done
        eta = (now + dt.timedelta(seconds=per * max(0, total - done))).strftime(
            "%Y-%m-%dT%H:%MZ"
        )
    return {
        "runs_done": done,
        "runs_total": total,
        "eta_utc": eta,
        "basis": "throughput; elapsed since the final started / runs done (the Mac mirror "
        "lags the VM by up to one stage sync)",
    }


def last_marker(rd: Path) -> str | None:
    try:
        lines = [x.strip() for x in (rd / "stage_markers.log").read_text().splitlines()]
    except OSError:
        return None
    lines = [x for x in lines if x]
    return lines[-1] if lines else None


def entry(rd: Path, now: dt.datetime) -> dict:
    rd = Path(rd)
    m = _load(rd / "manifest.json") or {}
    ent = {
        "run_id": m.get("run_id") or rd.name,
        "run_dir": str(rd),
        "status": m.get("status"),
        "stage": last_marker(rd),
        "cap_usd": m.get("cap_usd"),
        "spent_usd": spent_usd(rd),
        "rounds": rounds_of(rd),
        "final": final_of(rd),
    }
    if ent["final"] is None:
        fp = final_progress(rd, now)
        if fp:
            ent["final_progress"] = fp
    return ent


def build(
    runs: dict[str, Path],
    *,
    prev: dict | None = None,
    status: dict | None = None,
    notes: dict | None = None,
    now: dt.datetime | None = None,
) -> dict:
    """The tracker JSON for ``runs`` ({label: run dir}). ``prev`` (the last tracker file)
    keeps earlier notes and status overrides, and every entry of a label not refreshed this
    time (two followers sharing one tracker each refresh only their own run); ``status`` /
    ``notes`` add new ones."""
    now = now or dt.datetime.now(dt.timezone.utc)
    stamp = now.strftime("%Y-%m-%dT%H:%MZ")
    old = (prev or {}).get("runs") or {}
    out = {
        "updated_utc": now.strftime("%Y-%m-%dT%H:%M:%SZ"),
        "runs": {k: v for k, v in old.items() if k not in runs},
    }
    for label, rd in runs.items():
        ent = entry(Path(rd), now)
        was = old.get(label) or {}
        ent["notes"] = list(was.get("notes") or [])
        ent["notes"] += [f"{stamp} {n}" for n in (notes or {}).get(label, [])]
        override = (status or {}).get(label) or was.get("status_override")
        if override:
            ent["status_override"] = override
        out["runs"][label] = ent
    return out


def parse_runs(items: list[str]) -> dict[str, Path]:
    """``LABEL=DIR`` or ``DIR`` (label: the dir name)."""
    out = {}
    for it in items:
        label, _, d = it.partition("=") if "=" in it else ("", "", it)
        p = Path(d).expanduser()
        out[label or p.name] = p
    return out


def _kv(items: list[str]) -> dict[str, list[str]]:
    out: dict[str, list[str]] = {}
    for it in items or []:
        k, sep, v = it.partition("=")
        if not sep:
            raise SystemExit(f"tracker: expected LABEL=TEXT, got {it!r}")
        out.setdefault(k, []).append(v)
    return out


def main(a) -> int:
    runs = parse_runs(a.run)
    out = Path(a.out).expanduser()
    unknown = sorted((set(_kv(a.status)) | set(_kv(a.note))) - set(runs))
    if unknown:
        raise SystemExit(f"tracker: --status/--note for unknown run label(s) {unknown}")
    out.parent.mkdir(parents=True, exist_ok=True)
    # two followers sharing one tracker: hold an exclusive lock on a STABLE side file (the
    # out file's inode changes on replace) from loading the previous snapshot to replacing
    # it, so neither update (a note, a status override) is lost to the other
    with open(out.with_name(out.name + ".lock"), "a") as lk:
        fcntl.flock(lk, fcntl.LOCK_EX)
        try:
            body = finite(
                build(
                    runs,
                    prev=_load(out),
                    status={k: v[-1] for k, v in _kv(a.status).items()},
                    notes=_kv(a.note),
                )
            )
            tmp = out.with_name(out.name + f".tmp{os.getpid()}")
            tmp.write_text(json.dumps(body, indent=2, allow_nan=False) + "\n")
            os.replace(tmp, out)
        finally:
            fcntl.flock(lk, fcntl.LOCK_UN)
    print(
        json.dumps(
            {
                k: {x: v.get(x) for x in ("run_id", "status", "stage", "spent_usd")}
                for k, v in body["runs"].items()
            }
        )
    )
    return 0
