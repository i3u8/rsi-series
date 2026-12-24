"""$0 offline checks for the PR #1 extraction decisions: upstream licence texts in LICENSES/,
the AnalogCoder harness-note switch (neutral by default, branded only under a pinned
pre-registration), the published results carrying only the plain-Claude arm, and the
kit/customer-name guard whose banned list comes from a CI secret."""

from __future__ import annotations

import hashlib
import json
import subprocess
import sys
import types
from pathlib import Path

import pytest

from pdrl_bench.analogcoder import adapter as ac
from pdrl_loop import cli

REPO = Path(__file__).resolve().parents[1]
GUARD = REPO / "scripts" / "check_banned_names.py"
PREREG_SHA = "42a148b822b3c51da537e86a64bbe6fb5bbf612c8874672849e8365ce749c489"

#: The wording the 2026-11-10 pre-registered run sent, byte for byte.
BRANDED_HEAD = (
    "Harness instructions (AIDAChip external-benchmark run; not part of the question above): "
)


# ---- 1. licences ------------------------------------------------------------------------------
@pytest.mark.parametrize(
    "name, marker",
    [
        ("analogcoder.MIT.txt", "Copyright (c) 2026 Yao Lai"),
    ],
)
def test_upstream_licence_texts_are_vendored(name, marker):
    text = (REPO / "LICENSES" / name).read_text()
    assert marker in text
    assert name in (REPO / "LICENSES" / "README.md").read_text()


def test_project_is_apache_2_and_upstream_licence_items_are_listed():
    text = (REPO / "LICENSE").read_text()
    assert "Apache License" in text and "Version 2.0, January 2004" in text
    assert 'license = "Apache-2.0"' in (REPO / "pyproject.toml").read_text()
    prov = (REPO / "src/pdrl_bench/PROVENANCE.md").read_text()
    assert "LICENSES/" in prov and "AnalogCoder (MIT)" in prov
    # one licence text per shipped benchmark adapter, and no text for an adapter not shipped
    shipped = {d.name for d in (REPO / "src/pdrl_bench").iterdir()
               if d.is_dir() and d.name not in ("ext_common", "__pycache__")}  # fmt: skip
    texts = {f.name.split(".")[0] for f in (REPO / "LICENSES").glob("*.txt")}
    assert texts == shipped == {"analogcoder"}


# ---- 2. AnalogCoder harness note --------------------------------------------------------------
def test_harness_note_is_neutral_by_default_and_branded_is_the_registered_wording():
    neutral, branded = ac.harness_note_text(), ac.harness_note_text("branded")
    assert ac.HARNESS_NOTE == neutral and "AIDAChip" not in neutral
    assert branded.startswith("\n\n---\n" + BRANDED_HEAD)
    assert neutral.replace(ac.HARNESS_NOTE_HEADS["neutral"], BRANDED_HEAD) == branded
    with pytest.raises(ValueError, match="unknown harness note style"):
        ac.harness_note_text("loud")
    with pytest.raises(ValueError):
        ac.AnalogCoderAdapter(harness_note="loud")


@pytest.mark.parametrize("style", [None, "neutral", "branded"])
def test_adapter_prompts_carry_the_chosen_note(style):
    ad = ac.AnalogCoderAdapter(harness_note=style)
    ad._rows = [{"id": 1, "prompt": "Q", "level": "Easy", "type": "Amp", "complex": False,
                 "skill": False}]  # fmt: skip
    (task,) = ad.load({})
    assert task.prompt == "Q" + ac.harness_note_text(style or "neutral")
    assert ad.harness_note_style == (style or "neutral")


def test_make_dataset_forwards_the_note_only_to_note_benchmarks(monkeypatch):
    from pdrl_loop.adapters import ext, make_dataset

    seen = {}

    class FakeAd:
        harness_note_style = "branded"

        def preflight(self):
            pass

        def load(self, spec):
            return []

    def fake_module(name):
        def make_adapter(**kw):
            seen[name] = kw
            return FakeAd()

        return types.SimpleNamespace(make_adapter=make_adapter)

    monkeypatch.setattr(ext.importlib, "import_module", fake_module)
    monkeypatch.setattr(ext, "recorded_exclusions", lambda b: [])
    monkeypatch.setattr(ext, "known_upstream_defects", lambda b: {})
    ds = make_dataset("ext:analogcoder", REPO, harness_note="branded")
    assert seen["pdrl_bench.analogcoder"] == {"harness_note": "branded"}
    assert ds.harness_note == "branded"
    make_dataset("ext:rtllm", REPO, harness_note="branded")
    assert seen["pdrl_bench.rtllm"] == {}


def test_branded_note_needs_a_pinned_preregistration():
    a = types.SimpleNamespace(harness_note="branded")
    assert "pinned pre-registration" in cli.harness_note_refusal(a, None)
    assert cli.harness_note_refusal(a, {"refused": "x"})
    assert cli.harness_note_refusal(a, {"path": "p", "sha256": "s", "verified": False})
    assert cli.harness_note_refusal(a, {"path": "p", "sha256": "s", "verified": True}) is None
    # on the VM the document is not shipped (verified None); the config's pin vouches
    assert cli.harness_note_refusal(a, {"path": "p", "sha256": "s", "verified": None}) is None
    for style in (None, "neutral"):
        assert cli.harness_note_refusal(types.SimpleNamespace(harness_note=style), None) is None


def test_cli_refuses_branded_without_prereg(capsys):
    rc = cli.main(
        ["run", "--adapter", "ext:analogcoder", "--config", "full_analogcoder",
         "--cap-usd", "1", "--dry-run", "--harness-note", "branded"]
    )  # fmt: skip
    err = capsys.readouterr().err
    assert rc == 2 and "--harness-note branded is only for a run under a pinned" in err


def test_paper_config_keeps_the_branded_note_and_the_prereg_is_unchanged():
    c = json.loads((REPO / "src/pdrl_loop/configs/paper_analogcoder_claude.json").read_text())
    assert c["harness_note"] == "branded" and c["prereg_sha256"] == PREREG_SHA
    doc = REPO / "prereg/analogcoder_2026-11-10.md"
    assert hashlib.sha256(doc.read_bytes()).hexdigest() == PREREG_SHA
    for other in ("full_analogcoder", "smoke_v2"):
        d = json.loads((REPO / f"src/pdrl_loop/configs/{other}.json").read_text())
        assert "harness_note" not in d


# ---- 3. published results: plain-Claude arm only ----------------------------------------------
@pytest.mark.parametrize("doc", ["README.md", "docs/results/analogcoder_2026-11-11.md"])
def test_public_docs_carry_no_product_arm_numbers(doc):
    text = (REPO / doc).read_text()
    for gone in ("analogcoder-12-6d1a2e8", "81.1%", "$134.01", "$132.28", "10/25",
                 "Product agent arm", "either agent"):  # fmt: skip
        assert gone not in text, gone
    assert "not published here" in " ".join(text.split())


def test_results_keep_the_plain_claude_aggregates():
    text = (REPO / "docs/results/analogcoder_2026-11-11.md").read_text()
    assert "78.9%" in text and "82.1%" in text and "analogcoder-14-d8caf4e" in text


# ---- 4. kit / customer-name guard -------------------------------------------------------------
def _git_repo(tmp_path: Path, files: dict[str, str]) -> Path:
    subprocess.run(["git", "init", "-q", str(tmp_path)], check=True)
    for rel, text in files.items():
        p = tmp_path / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text)
    subprocess.run(["git", "-C", str(tmp_path), "add", "-A"], check=True)
    return tmp_path


def _guard(root: Path, regex: str | None):
    env = {k: v for k, v in __import__("os").environ.items() if k != "PDRL_BANNED_NAMES_REGEX"}
    if regex is not None:
        env["PDRL_BANNED_NAMES_REGEX"] = regex
    return subprocess.run(
        [sys.executable, str(GUARD), "--root", str(root)],
        capture_output=True, text=True, env=env,
    )  # fmt: skip


def test_guard_skips_with_a_notice_without_the_secret(tmp_path):
    root = _git_repo(tmp_path, {"a.txt": "zorbkit everywhere\n"})
    for regex in (None, "", "  "):
        r = _guard(root, regex)
        assert r.returncode == 0 and "::notice::" in r.stdout and "skipped" in r.stdout


def test_guard_fails_on_a_hit_without_printing_the_name(tmp_path):
    root = _git_repo(
        tmp_path,
        {"ok.md": "nothing here\n", "src/x.py": "a = 1\nkit = 'ZorbKit-7'\n",
         "zorbkit_notes.txt": "clean\n"},
    )  # fmt: skip
    r = _guard(root, r"zorbkit")
    assert r.returncode == 1
    assert "src/x.py:2" in r.stdout and "zorbkit_notes.txt (path)" in r.stdout
    assert "ok.md" not in r.stdout
    assert "zorbkit" not in (r.stdout + r.stderr).lower().replace("zorbkit_notes.txt", "")


def test_guard_passes_clean_tree_and_rejects_a_bad_regex(tmp_path):
    root = _git_repo(tmp_path, {"a.txt": "clean\n"})
    r = _guard(root, r"zorbkit|quuxcorp")
    assert r.returncode == 0 and "no banned names" in r.stdout
    r = _guard(root, r"(unclosed")
    assert r.returncode == 2 and "not a valid regex" in r.stdout


def test_ci_wires_the_guard_to_the_secret():
    ci = (REPO / ".github/workflows/ci.yml").read_text()
    assert "PDRL_BANNED_NAMES_REGEX: ${{ secrets.PDRL_BANNED_NAMES_REGEX }}" in ci
    assert "scripts/check_banned_names.py" in ci
