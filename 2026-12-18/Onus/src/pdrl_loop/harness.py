"""A harness version = a directory of TEXT the agent sees (smoke scope: prompt/skill/tool text).

Layout::

    system_prompt.md        the system prompt
    skills/<name>.md        appended as "## Skill: <name>" sections
    tools.json              {"guidance": {"<tool>": "<usage note>"}} appended as tool notes
    manifest.json           {"name", "parent", "sha256", "start_harness", ...}  (not hashed)

``render()`` with no skills and no guidance returns system_prompt.md verbatim, so H0
built from the ext-bench bare driver's NEUTRAL_SYSTEM_PROMPT is byte-identical to the
bare baseline arm. ``apply_edit`` makes a child version from ONE file edit and returns
the unified diff.
"""

from __future__ import annotations

import difflib
import hashlib
import json
import shutil
from pathlib import Path

from pdrl_loop.util import write_json

EDITABLE = ("system_prompt.md", "tools.json")
EDITABLE_DIRS = ("skills/",)
MAX_ADDED_CHARS = 6000
#: the context audit's key for a text harness's one edited surface: the rendered prompt
RENDERED_KEY = "rendered_system_prompt"


class EditRejected(ValueError):
    """A proposed harness edit the loop refuses (shape, scope, size or no-op)."""


class Harness:
    """A text harness, or (any other manifest ``kind``) a harness owned by an agent plugin
    (plugins.py): ``Harness(root)`` returns the plugin's harness class for that kind, so the
    loop opens either kind the same way. Without the plugin such a harness cannot be opened."""

    def __new__(cls, root: Path = None, *a, **k):
        if cls is Harness and root is not None:
            p = Path(root) / "manifest.json"
            if p.is_file():
                try:
                    kind = json.loads(p.read_text()).get("kind")
                except ValueError:
                    kind = None
                if kind and kind != "text":
                    from pdrl_loop.plugins import harness_class

                    return super().__new__(harness_class(kind, Harness))
        return super().__new__(cls)

    def __init__(self, root: Path) -> None:
        self.root = Path(root)

    kind = "text"

    # ---- content ---------------------------------------------------------
    def files(self) -> dict[str, str]:
        out = {}
        for p in sorted(self.root.rglob("*")):
            if p.is_file() and p.name != "manifest.json" and not p.name.startswith("."):
                out[p.relative_to(self.root).as_posix()] = p.read_text()
        return out

    @property
    def sha(self) -> str:
        h = hashlib.sha256()
        for k, v in self.files().items():
            h.update(k.encode() + b"\0" + v.encode() + b"\0")
        return h.hexdigest()

    @property
    def manifest(self) -> dict:
        p = self.root / "manifest.json"
        return json.loads(p.read_text()) if p.is_file() else {}

    @property
    def name(self) -> str:
        return self.manifest.get("name") or self.root.name

    def render(self) -> str:
        f = self.files()
        parts = [f.get("system_prompt.md", "").rstrip("\n")]
        skills = sorted(k for k in f if k.startswith("skills/") and k.endswith(".md"))
        for k in skills:
            parts.append(f"## Skill: {Path(k).stem}\n{f[k].strip()}")
        guidance = {}
        if "tools.json" in f:
            try:
                guidance = json.loads(f["tools.json"]).get("guidance") or {}
            except ValueError:
                guidance = {}
        if guidance:
            parts.append(
                "## Tool notes\n"
                + "\n".join(f"- {t}: {g}" for t, g in sorted(guidance.items()))
            )
        if len(parts) == 1:
            return f.get("system_prompt.md", "")  # byte-identical to the base prompt
        return "\n\n".join(p for p in parts if p)

    def added(self) -> dict[str, list[str]]:
        """``{"rendered_system_prompt": lines}``: the non-blank lines this harness's rendered
        text adds against its root H0 (``manifest.base_root``), what the per-run context audit
        looks for in the agent's system prompt; ``{}`` for H0 itself (no edit to audit)."""
        from pdrl_loop.skill_audit import added_lines

        base = self.manifest.get("base_root")
        if not base or Path(base).resolve() == self.root.resolve():
            return {}
        b = Path(base)
        old = Harness(b).render() if b.is_dir() else ""
        return {RENDERED_KEY: added_lines(old, self.render())}

    def removed(self) -> dict[str, list[str]]:
        """``{"rendered_system_prompt": lines}``: the non-blank lines H0's rendered text has
        and this harness's does not (the deletion-only check of the context audit); ``{}``
        for H0."""
        from pdrl_loop.skill_audit import removed_lines

        base = self.manifest.get("base_root")
        if not base or Path(base).resolve() == self.root.resolve():
            return {}
        b = Path(base)
        old = Harness(b).render() if b.is_dir() else ""
        return {RENDERED_KEY: removed_lines(old, self.render())}

    # ---- versions --------------------------------------------------------
    @classmethod
    def create(
        cls, root: Path, *, system_prompt: str, name: str, start_harness: dict
    ) -> "Harness":
        root = Path(root)
        if root.exists():
            shutil.rmtree(root)
        (root / "skills").mkdir(parents=True)
        (root / "system_prompt.md").write_text(system_prompt)
        h = cls(root)
        write_json(
            root / "manifest.json",
            {
                "name": name,
                "parent": None,
                "sha256": h.sha,
                "start_harness": start_harness,
            },
        )
        return h

    def apply_edit(
        self, child_root: Path, *, file: str, new_content: str, name: str
    ) -> tuple["Harness", str]:
        file = file.strip().lstrip("/")
        if ".." in Path(file).parts:
            raise EditRejected(f"path escapes the harness: {file}")
        if not (
            file in EDITABLE
            or any(
                file.startswith(d) and file.endswith(".md") and file.count("/") == 1
                for d in EDITABLE_DIRS
            )
        ):
            raise EditRejected(
                f"{file} is not editable in smoke scope (prompt/skill/tool text only)"
            )
        if file == "tools.json":
            try:
                g = json.loads(new_content)
                assert isinstance(g.get("guidance"), dict)
                assert all(isinstance(v, str) for v in g["guidance"].values())
            except Exception as exc:  # noqa: BLE001
                raise EditRejected(
                    f"tools.json must be {{'guidance': {{tool: text}}}}: {exc}"
                ) from None
        old = self.files().get(file, "")
        if old == new_content:
            raise EditRejected("edit is a no-op")
        diff = "".join(
            difflib.unified_diff(
                old.splitlines(True),
                new_content.splitlines(True),
                fromfile=f"a/{file}",
                tofile=f"b/{file}",
            )
        )
        added = sum(
            len(ln)
            for ln in diff.splitlines()
            if ln.startswith("+") and not ln.startswith("+++")
        )
        if added > MAX_ADDED_CHARS:
            raise EditRejected(f"edit adds {added} chars > {MAX_ADDED_CHARS}")
        child_root = Path(child_root)
        if child_root.exists():
            shutil.rmtree(child_root)
        shutil.copytree(self.root, child_root)
        dest = child_root / file
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_text(new_content)
        child = Harness(child_root)
        m = dict(self.manifest)
        m.update(
            name=name,
            parent={"name": self.name, "sha256": self.sha},
            sha256=child.sha,
            edited_file=file,
            # the root (H0) the per-run context audit diffs against (manifest is not hashed)
            base_root=self.manifest.get("base_root") or str(self.root),
        )
        write_json(child_root / "manifest.json", m)
        (child_root.parent / f"{name}.diff").write_text(diff)
        return child, diff


def run_unit_test(h: Harness, test: dict) -> dict:
    """Declarative harness unit test (no model-written code is executed):
    {"file": path | "RENDERED", "must_contain": [...], "must_not_contain": [...]}"""
    target = test.get("file") or "RENDERED"
    text = h.render() if target == "RENDERED" else h.files().get(target)
    if text is None:
        return {"passed": False, "reason": f"file {target} missing"}
    missing = [s for s in test.get("must_contain") or [] if s not in text]
    present = [s for s in test.get("must_not_contain") or [] if s in text]
    if not (test.get("must_contain") or test.get("must_not_contain")):
        return {"passed": False, "reason": "empty test"}
    return {
        "passed": not missing and not present,
        "missing": missing,
        "forbidden_present": present,
    }
