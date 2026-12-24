"""$0 checks of the agent-plugin seam: without a plugin, a non-bare agent and a non-text harness
fail with a clear PluginMissing; with one (``$PDRL_AGENT_PLUGIN``), its harness mixin is used."""

from __future__ import annotations

import json
import sys
import types

import pytest

from pdrl_loop import plugins
from pdrl_loop.harness import Harness


@pytest.fixture(autouse=True)
def _fresh(monkeypatch):
    monkeypatch.delenv(plugins.ENV, raising=False)
    monkeypatch.setattr(plugins, "_entry_points", lambda: {})
    plugins.load.cache_clear()
    plugins._HARNESS_CLASSES.clear()
    yield
    plugins.load.cache_clear()
    plugins._HARNESS_CLASSES.clear()


def test_non_bare_agent_without_plugin_is_refused():
    with pytest.raises(plugins.PluginMissing, match="--agent bare"):
        plugins.load("SomeProductAgent")
    assert plugins.available() is None


def test_package_harness_without_plugin_is_refused(tmp_path):
    (tmp_path / "manifest.json").write_text(json.dumps({"kind": "agent_packages"}))
    with pytest.raises(plugins.PluginMissing):
        Harness(tmp_path)


def test_text_harness_needs_no_plugin(tmp_path):
    h = Harness.create(tmp_path / "H0", system_prompt="be careful", name="H0", start_harness={})
    assert type(Harness(h.root)) is Harness and h.render() == "be careful"


def test_plugin_from_env_provides_the_harness_kind(tmp_path, monkeypatch):
    mod = types.ModuleType("pdrl_test_plugin")

    class Mixin:
        def render(self):
            return "plugin-rendered"

    mod.KIND = "agent_packages"
    mod.PackageHarnessMixin = Mixin
    monkeypatch.setitem(sys.modules, "pdrl_test_plugin", mod)
    monkeypatch.setenv(plugins.ENV, "pdrl_test_plugin")
    (tmp_path / "manifest.json").write_text(json.dumps({"kind": "agent_packages"}))
    h = Harness(tmp_path)
    assert isinstance(h, Harness) and h.kind == "agent_packages"
    assert h.render() == "plugin-rendered"
