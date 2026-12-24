"""Optional agent plugins: agents other than the bare CLI.

This package runs ONE agent on its own: ``--agent bare``, the Claude Code CLI (``claude -p``)
in the sandbox, with a TEXT harness (system prompt + skills + tool notes; ``harness.py``).
Every paper run uses it.

Any other agent (for example a product agent driven through its own runtime, whose harness is
a tree of agent-package files) is provided by a separate package that this repo does not
ship. It is found by name through the ``pdrl_loop.agents`` entry-point group, or by an
explicit module path in ``$PDRL_AGENT_PLUGIN``. Nothing here imports it unless a run asks
for a non-bare agent, so the loop and its tests never need it.

A plugin module provides (the loop calls nothing else):

* ``AGENT``: its default agent id; ``KIND``: the harness ``manifest.kind`` it owns.
* ``PRODUCT_MAX_OUTPUT_TOKENS``: the per-call output cap the plan prices one call at.
* ``PackageHarnessMixin``: mixed into :class:`pdrl_loop.harness.Harness` for that kind
  (``files``, ``render``, ``apply_edits`` ..., raising ``harness.EditRejected``).
* ``package_source(repo) -> Path`` and ``create_h0(root, *, source_tree, agent, name,
  start_harness, repo, snapshot) -> Harness``: the pristine tree H0 snapshots.
* ``tree_sha(path) -> str`` and ``_IGNORE`` (a ``shutil.ignore_patterns``): the snapshot hash
  ``--seed-from`` checks before it restores a seed's snapshot.
* ``run_child(spec, *, repo, tree, work, timeout_s) -> dict``: ``spec["mode"] == "model"``
  resolves the agent's production model at $0 (the dry-run plan).
* ``ExtRunner(ds, out, guard, cfg, fake=...)``: the runner (``run(...) -> record``,
  ``stage0_probe(harness)``) for an ``ext:`` dataset.
* ``propose_package(llm, incumbent, agreed, terms, out_dir, **kw) -> dict``, ``PKG_MARKER``
  and ``fake_package_reply(n, leak_example, prompt) -> str``: the fixer for that harness kind.
  ``**kw`` carries ``attempts``, ``max_tokens``, ``effort``, ``cand_name``, ``surface``,
  ``require_behaviour``, ``note`` and ``excerpts`` (the agent's own tool-call excerpts from the
  failing runs, ``behaviour.tool_excerpts``; show them with ``fixer.behaviour_block``).
* ``is_prompt_fragment(rel) -> bool``: which harness files are prompt fragments
  (``skill_audit.verify_edits``).
"""

from __future__ import annotations

import importlib
import os
from functools import lru_cache
from types import ModuleType

GROUP = "pdrl_loop.agents"
ENV = "PDRL_AGENT_PLUGIN"


class PluginMissing(RuntimeError):
    """A non-bare agent was asked for and no plugin provides it."""


def _entry_points() -> dict[str, object]:
    from importlib.metadata import entry_points

    try:
        eps = entry_points(group=GROUP)
    except TypeError:  # pragma: no cover - Python < 3.10 API
        eps = entry_points().get(GROUP, [])
    return {ep.name: ep for ep in eps}


@lru_cache(maxsize=None)
def load(agent: str | None = None) -> ModuleType:
    """The plugin for ``agent`` (any registered plugin when None). Raises PluginMissing."""
    path = os.environ.get(ENV)
    if path:
        return importlib.import_module(path)
    eps = _entry_points()
    ep = eps.get(agent) if agent else None
    if ep is None and len(eps) == 1:
        ep = next(iter(eps.values()))
    if ep is None:
        raise PluginMissing(
            f"agent {agent or '<plugin>'!r} needs an agent plugin, and none is installed "
            f"(entry-point group {GROUP!r}, or ${ENV}=<module>). This repository ships the "
            "bare CLI agent only: use --agent bare."
        )
    return ep.load()


def available() -> ModuleType | None:
    """The configured plugin, or None (never raises): for code paths that only check."""
    try:
        return load()
    except Exception:  # noqa: BLE001 - absent or broken plugin: the bare path continues
        return None


_HARNESS_CLASSES: dict[str, type] = {}


def harness_class(kind: str, base: type) -> type:
    """``base`` (pdrl_loop.harness.Harness) with the plugin's mixin for harness ``kind``."""
    if kind not in _HARNESS_CLASSES:
        mod = load()
        if getattr(mod, "KIND", None) != kind:
            raise PluginMissing(f"no agent plugin owns harness kind {kind!r}")
        _HARNESS_CLASSES[kind] = type(
            "PackageHarness", (mod.PackageHarnessMixin, base), {"kind": kind}
        )
    return _HARNESS_CLASSES[kind]
