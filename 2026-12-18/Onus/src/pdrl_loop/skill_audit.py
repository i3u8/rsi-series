"""Proof that a package-harness edit is what the product agent actually reads (Aida+ arm).

The A/B of a skill edit is meaningless when the agent reads the pristine tree instead of the
harness copy (an A/A). Two checks, both $0:

* :func:`verify_edits` -- per CANDIDATE, before its first run: every edited file, resolved
  through the SAME code path the agent uses (the CLI's local plugin dirs for the agent's own
  and shared skills; the skill-registry router -- ``capability_buckets.find_skill`` +
  ``skill_dir`` + ``open_skill``'s text -- for another package's skill), must resolve INSIDE the
  harness copy and its bytes must equal the edited text. The product child runs it against the
  real product modules (``product_child`` mode ``skill_probe``); a failure makes every run of
  that candidate an infra error ($0), so the candidate is never scored.
* :func:`skill_reads` -- per TURN: every skill / package file the transcript shows the agent
  reading (CLI ``Skill`` tool: "Base directory for this skill: <dir>"; registry ``open_skill``:
  "Skill dir: <dir>" + the served body; ``Read`` of a SKILL.md or of a file under a package
  root), with the sha256 of the file it resolves to and whether that file is in the copy. A
  read outside the copy, or a served body that differs from the copy's file, is an infra error.
"""

from __future__ import annotations

import difflib
import hashlib
import json
import os
import re
from pathlib import Path, PurePosixPath
from typing import Callable

_CLI_SKILL = re.compile(r"Base directory for this skill:\s*(\S+)")
_REG_SKILL = re.compile(r"Skill dir:\s*(\S+)\n\n")
#: open_skill appends the package's operating rules after the body (registry_rules_block).
_RULES_SPLIT = re.compile(r"\n\n---\n\n# \S+ operating rules ")
_FRONT_NAME = re.compile(r"(?ms)\A---\n.*?^name:\s*(\S+).*?^---\n")


def sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def sha256_file(p: Path) -> str | None:
    try:
        return hashlib.sha256(Path(p).read_bytes()).hexdigest()
    except OSError:
        return None


def _under(path: str, root: str) -> bool:
    return path == root or path.startswith(root.rstrip("/") + "/")


def skill_name(text: str) -> str | None:
    m = _FRONT_NAME.match(text or "")
    return m.group(1) if m else None


# ---- per candidate ----------------------------------------------------------------------
def verify_edits(
    edits: list[dict],
    copy: Path,
    *,
    agent: str,
    plugin_dirs: list[str],
    plugin_skills: list[str],
    registry: Callable[[str], tuple[str, str | None, str | None] | None] | None,
    prompt: str | None = None,
    opened: list[str] | None = None,
) -> dict:
    """Check each edit ``{"rel", "sha256", "name", "added"}`` resolves into ``copy`` with that
    content AND reaches the agent's context.

    ``plugin_dirs`` / ``plugin_skills``: the CLI plugin dirs and their skill names as the
    product runtime registers them (workspace_driver.product_runtime). ``registry(name)`` ->
    ``(bucket_id, skill_dir, served_text)`` as the product's router resolves and serves it (None
    when it does not know the name). ``prompt``: the system prompt the product assembles for
    the agent from ``copy`` (product_child ``assembled_prompt``). A prompt-fragment edit
    (``pkg_harness.is_prompt_fragment``) is live only when every line it adds is in that
    prompt; a skill edit only when it is also one the agent opened (``opened``: the skills it
    opened in the failing runs). With ``prompt`` None the reach check is skipped (the old
    file-level probe). Returns ``{"ok", "checks", "failed"}``."""
    from pdrl_loop.plugins import load

    is_prompt_fragment = load().is_prompt_fragment

    copy_r = os.path.realpath(str(copy))
    opened_set = set(opened or [])
    checks, failed = [], []
    for e in edits:
        rel = PurePosixPath(e["rel"])
        want = e["sha256"]
        parts = rel.parts
        if is_prompt_fragment(str(rel)):
            p = os.path.realpath(os.path.join(copy_r, *parts))
            r = {
                "route": "system_prompt",
                "path": p,
                "in_copy": True,
                "sha256": sha256_file(Path(p)),
            }
            bad = []
            if r["sha256"] != want:
                bad.append(f"system_prompt: content sha {r['sha256']} != edited {want}")
            if prompt is None:
                bad.append(
                    "system_prompt: no assembled prompt to check the edit against"
                )
            else:
                r["in_prompt"], missing = text_in(prompt, list(e.get("added") or []))
                if not r["in_prompt"]:
                    bad.append(
                        f"system_prompt: {len(missing)} added line(s) not in the assembled "
                        f"prompt, e.g. {missing[:1]!r}"
                    )
            checks.append({"rel": str(rel), "sha256": want, "routes": [r], "bad": bad})
            if bad:
                failed.append({"rel": str(rel), "why": bad})
            continue
        # <pkg>/skills/<name>/<file>  or  _shared|_gated/<plugin>/skills/<name>/SKILL.md
        name_dir, fname = parts[-2], parts[-1]
        owner = parts[:-3]  # the plugin / package dir the skills/ dir lives in
        expect = os.path.realpath(os.path.join(copy_r, *parts))
        routes: list[dict] = []
        owner_dir = os.path.realpath(os.path.join(copy_r, *owner))
        plugin_hit = [p for p in plugin_dirs if os.path.realpath(p) == owner_dir]
        if plugin_hit:  # the CLI loads this skill from a local plugin dir
            p = os.path.realpath(os.path.join(plugin_hit[0], "skills", name_dir, fname))
            r = {
                "route": "cli_plugin",
                "path": p,
                "in_copy": p == expect,
                "sha256": sha256_file(Path(p)),
            }
            if fname == "SKILL.md" and e.get("name"):
                r["registered"] = e["name"] in set(plugin_skills)
            routes.append(r)
        foreign = parts[0] not in (agent, "_shared", "_gated")
        if registry is not None and (foreign or not plugin_hit):
            hit = registry(e.get("name") or name_dir)
            if hit is None:
                routes.append(
                    {"route": "registry", "path": None, "error": "unknown skill"}
                )
            else:
                bucket, sdir, served = hit
                p = os.path.realpath(os.path.join(sdir, fname)) if sdir else None
                r = {
                    "route": "registry",
                    "bucket": bucket,
                    "path": p,
                    "in_copy": p == expect,
                    "sha256": sha256_file(Path(p)) if p else None,
                }
                if fname == "SKILL.md" and served is not None:
                    r["served_sha256"] = sha256_text(served)
                routes.append(r)
        bad = []
        if not routes:
            bad.append("no product code path resolves this file")
        for r in routes:
            if r.get("error") or not r.get("path"):
                bad.append(f"{r['route']}: {r.get('error') or 'unresolved'}")
                continue
            if not r["in_copy"]:
                bad.append(
                    f"{r['route']}: resolves to {r['path']}, not the harness copy"
                )
            if r["sha256"] != want:
                bad.append(f"{r['route']}: content sha {r['sha256']} != edited {want}")
            if r.get("registered") is False:
                bad.append(f"{r['route']}: skill {e.get('name')!r} not registered")
            if "served_sha256" in r and r["served_sha256"] != want:
                bad.append(f"{r['route']}: served text differs from the edited file")
        if prompt is not None and str(rel) not in opened_set:
            # a skill is in context only when opened: its listing line is not its text
            bad.append(
                "not in context: not in the assembled system prompt and not a skill the "
                "agent opened in the failing runs (smoke 2026-11-08: new skills were listed, "
                "never opened)"
            )
        checks.append({"rel": str(rel), "sha256": want, "routes": routes, "bad": bad})
        if bad:
            failed.append({"rel": str(rel), "why": bad})
    return {"ok": not failed, "checks": checks, "failed": failed}


def edits_of(overlay: dict[str, str], base: Path | None = None) -> list[dict]:
    """The probe spec of a harness overlay ({rel: text}); with ``base`` (the H0 tree) each
    edit also carries the lines it adds (``added``), which the reach check looks for."""
    out = []
    for rel, text in sorted(overlay.items()):
        e = {"rel": rel, "sha256": sha256_text(text), "name": skill_name(text)}
        if base is not None:
            p = Path(base) / rel
            old = p.read_text(encoding="utf-8") if p.is_file() else ""
            e["added"] = added_lines(old, text)
        out.append(e)
    return out


# ---- per turn ---------------------------------------------------------------------------
def _strings(obj):
    if isinstance(obj, str):
        yield obj
    elif isinstance(obj, dict):
        for v in obj.values():
            yield from _strings(v)
    elif isinstance(obj, list):
        for v in obj:
            yield from _strings(v)


def _tool_uses(obj):
    if isinstance(obj, dict):
        if obj.get("type") == "tool_use":
            yield obj
        for v in obj.values():
            yield from _tool_uses(v)
    elif isinstance(obj, list):
        for v in obj:
            yield from _tool_uses(v)


def skill_reads(lines: list[str], copy: Path, real: Path | None) -> dict:
    """Skill / package files the turn read (see module doc). ``copy``: the harness copy the
    turn ran on; ``real``: the repo's own agent_packages (a read there is a fallback that
    missed the copy). Returns ``{"reads": [...], "outside_copy": [...], "mismatch": [...]}``."""
    copy_r = os.path.realpath(str(copy))
    real_r = os.path.realpath(str(real)) if real else None
    reads: dict[tuple, dict] = {}

    def add(via: str, path: str, served: str | None = None) -> None:
        p = os.path.realpath(path)
        key = (via, p)
        if key in reads:
            return
        rec = {
            "via": via,
            "path": p,
            "in_copy": _under(p, copy_r),
            "in_repo_tree": bool(real_r and _under(p, real_r)),
            "rel": os.path.relpath(p, copy_r) if _under(p, copy_r) else None,
            "sha256": sha256_file(Path(p)),
        }
        if served is not None:
            rec["served_sha256"] = sha256_text(served)
            try:
                text = Path(p).read_text(encoding="utf-8")
            except (OSError, UnicodeDecodeError):
                text = None
            same = text is not None and served == text
            # a transcript may keep a long tool result cut short: a strict prefix still
            # identifies the file (the path check above is the primary one)
            cut = (
                text is not None
                and not same
                and len(served.rstrip()) >= 200
                and text.startswith(served.rstrip()[:-50])
            )
            rec["served_matches_file"] = bool(same or cut)
            rec["served_truncated"] = bool(cut)
        reads[key] = rec

    for ln in lines:
        try:
            obj = json.loads(ln)
        except (ValueError, TypeError):
            continue
        for s in _strings(obj):
            for m in _CLI_SKILL.finditer(s):
                add("cli_skill", os.path.join(m.group(1), "SKILL.md"))
            m = _REG_SKILL.search(s)
            if m:
                body = _RULES_SPLIT.split(s[m.end() :], maxsplit=1)[0]
                add("registry", os.path.join(m.group(1), "SKILL.md"), served=body)
        for tu in _tool_uses(obj):
            if tu.get("name") != "Read":
                continue
            fp = str((tu.get("input") or {}).get("file_path") or "")
            if not fp:
                continue
            rp = os.path.realpath(fp)
            if (
                fp.endswith("SKILL.md")
                or _under(rp, copy_r)
                or (real_r and _under(rp, real_r))
            ):
                add("read", fp)
    out = sorted(reads.values(), key=lambda r: (r["via"], r["path"]))
    return {
        "reads": out,
        "outside_copy": [
            r["path"]
            for r in out
            if not r["in_copy"]
            and (r["in_repo_tree"] or r["path"].endswith("SKILL.md"))
        ],
        "mismatch": [r["path"] for r in out if r.get("served_matches_file") is False],
    }


# ---- is the candidate in the agent's context? ------------------------------------------
# Smoke 2026-11-08: every Aida+ candidate was a NEW skill file. The agent saw its name and
# description in the CLI skill listing but never opened it (0 skill opens in all 8 A/B runs,
# H0 included), so H-PD == H0 in behaviour and each A/B was an A/A. What the agent always
# sees is its system prompt; the CLI keeps it in the transcript as a ``prompt_snapshot``
# attachment (``systemPrompt``). These checks read THAT, not the files.
def system_prompt_of(lines: list[str]) -> str | None:
    """The assembled system prompt the turn ran with (the first ``prompt_snapshot``
    attachment of the transcript), None when the transcript does not carry one."""
    for ln in lines:
        if "prompt_snapshot" not in ln:
            continue
        try:
            obj = json.loads(ln)
        except (ValueError, TypeError):
            continue
        att = obj.get("attachment") if isinstance(obj, dict) else None
        if not isinstance(att, dict) or att.get("type") != "prompt_snapshot":
            continue
        sp = att.get("systemPrompt")
        if isinstance(sp, list):
            sp = "\n".join(x for x in sp if isinstance(x, str))
        if isinstance(sp, str) and sp:
            return sp
    return None


def added_lines(old: str, new: str) -> list[str]:
    """The non-blank lines ``new`` adds to ``old`` (stripped), in order: the text a candidate
    puts in front of the agent."""
    return [
        ln[2:].strip()
        for ln in difflib.ndiff(old.splitlines(), new.splitlines())
        if ln.startswith("+ ") and ln[2:].strip()
    ]


def removed_lines(old: str, new: str) -> list[str]:
    """The non-blank lines ``new`` drops from ``old`` (stripped) that appear nowhere in
    ``new``: what a deletion-only candidate takes out of the agent's prompt."""
    return [
        ln[2:].strip()
        for ln in difflib.ndiff(old.splitlines(), new.splitlines())
        if ln.startswith("- ") and ln[2:].strip() and ln[2:].strip() not in new
    ]


def text_in(prompt: str, lines: list[str]) -> tuple[bool, list[str]]:
    """(every line is in ``prompt``, the missing ones). An empty ``lines`` is not in."""
    missing = [ln for ln in lines if ln not in prompt]
    return bool(lines) and not missing, missing


def fragments_in_prompt(prompt: str, tree: Path, candidates: list[str]) -> list[str]:
    """The fragment files (rel paths under ``tree``) whose whole stripped text is in
    ``prompt``: the always-loaded surface, as the turn itself proves it."""
    out = []
    for rel in candidates:
        try:
            t = (Path(tree) / rel).read_text(encoding="utf-8").strip()
        except (OSError, UnicodeDecodeError):
            continue
        if t and t in prompt:
            out.append(rel)
    return out


def context_audit(
    lines: list[str],
    tree: Path,
    added: dict[str, list[str]],
    reads: list[dict],
    fragment_rels: list[str],
    removed: dict[str, list[str]] | None = None,
) -> dict:
    """Per turn: was the harness's edit in front of the agent? ``added``: edited rel -> the
    lines the harness adds against H0 (``{}`` for H0). An edit is in context when every added
    line is in the turn's system prompt, or the agent opened the edited file (``reads`` from
    :func:`skill_reads`). An edit that adds no line (it only deletes) is in context when
    none of the lines it removes (``removed``: rel -> :func:`removed_lines` against H0) is in
    the prompt; one that neither adds nor removes a non-blank line (a blank-line or
    whitespace change) cannot be checked, is marked ``in_context_check: n/a_deletion_only``
    and counts only when the agent opened the file. ``candidate_in_context``: None without a
    checkable edit, else True when at least one edit is in context (``all_edits_in_context``
    when every one is), False when nothing proves it (no captured prompt and no open is
    False: fail closed)."""
    prompt = system_prompt_of(lines)
    opened = {r.get("rel") for r in reads if r.get("in_copy") and r.get("rel")}
    removed = removed or {}
    per: dict[str, dict] = {}
    for rel, want in sorted(added.items()):
        gone = list(removed.get(rel) or [])
        if want:
            check = "added_present"
            in_prompt, missing = text_in(prompt, want) if prompt else (False, want)
        elif gone:
            # deletion only: the removed lines must be absent from this arm's prompt
            check = "removed_absent"
            missing = [ln for ln in gone if prompt and ln in prompt]
            in_prompt = bool(prompt) and not missing
        else:
            check, in_prompt, missing = "n/a_deletion_only", None, []
        per[rel] = {
            "in_prompt": in_prompt,
            "opened": rel in opened,
            "in_context_check": check,
            "n_added_lines": len(want),
            "n_removed_lines": len(gone),
            "missing": missing[:5],
        }
    hits = [
        bool(v["in_prompt"]) or v["opened"]
        for v in per.values()
        if v["in_prompt"] is not None or v["opened"]
    ]
    return {
        "prompt_captured": prompt is not None,
        "prompt_sha256": sha256_text(prompt) if prompt else None,
        "prompt_chars": len(prompt) if prompt else None,
        "fragments_in_prompt": fragments_in_prompt(prompt, tree, fragment_rels)
        if prompt
        else [],
        "opened": sorted(opened),
        "edits": per,
        "candidate_in_context": any(hits) if hits else None,
        "all_edits_in_context": all(hits) if hits else None,
        "in_context_check": "n/a_deletion_only" if per and not hits else None,
    }


def candidate_context(records: list[dict]) -> dict:
    """A/B summary of one arm's records: ``applies`` when they carry a context audit of an
    edited harness; ``in_context`` when at least one scored (non-infra) run had the
    candidate's text in its system prompt or opened an edited file. A candidate that never
    reached the agent cannot be rejected on merit: the loop treats it as infra
    (``candidate_not_in_context``)."""
    audited = [
        r
        for r in records
        if isinstance(r.get("prompt_context"), dict)
        and r["prompt_context"].get("candidate_in_context") is not None
    ]
    scored = [r for r in audited if not r.get("infra_error")]
    n_in = sum(1 for r in scored if r["prompt_context"]["candidate_in_context"])
    return {
        "applies": bool(audited),
        "n_runs": len(audited),
        "n_scored": len(scored),
        "n_in_context": n_in,
        "in_context": n_in > 0,
        "runs": [
            {
                "run_id": r.get("run_id"),
                "task": r.get("task"),
                "rep": r.get("rep"),
                "infra_error": bool(r.get("infra_error")),
                "prompt_captured": r["prompt_context"].get("prompt_captured"),
                "in_context": r["prompt_context"].get("candidate_in_context"),
                "opened_edited": sorted(
                    rel
                    for rel, v in (r["prompt_context"].get("edits") or {}).items()
                    if v.get("opened")
                ),
            }
            for r in audited
        ],
    }
