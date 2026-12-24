"""$0 offline checks for the jury leak guard on CVDP (paid smoke 2026-11-08, cvdp-7-7140564).

The CVDP grade detail carries ``found``: the deliverable files the grader found in the agent's
workspace (path -> the agent's own text). The deliverable path is named by the task prompt and
the agent writes it itself, so the jury view of every CVDP run contains it; taking it as a
grader snippet halted the jury as a leak ("grader output survived stripping"). It is now
skipped like the other keys that hold the agent's own output; real grader text (a service's
summary / log) is still checked."""

from __future__ import annotations

import pytest

from pdrl_loop.transcript import assert_clean, grade_snippets

PATH = "rtl/cvdp_copilot_apb_gpio.sv"
DETAIL = {
    "found": {PATH: PATH},
    "services": [
        {
            "name": "direct",
            "rc": 1,
            "summary": "FAILED test_gpio_interrupt_edge_mode - AssertionError: irq not set",
            "log_tail": "AssertionError: irq not set on rising edge of gpio_in[3]",
        }
    ],
}
VIEW = (
    '[tool_use Bash] {"command": "mkdir -p rtl && cat > ' + PATH + " <<'EOF'\\n"
    'module cvdp_copilot_apb_gpio ..."}\nOUTCOME: fail'
)


def test_found_paths_are_not_grader_snippets():
    sn = grade_snippets(DETAIL)
    assert PATH not in sn
    assert_clean(VIEW, sn)  # the agent's own heredoc no longer trips the guard


def test_found_answer_text_is_not_a_grader_snippet():
    text = "module cvdp_copilot_apb_gpio #(parameter GPIO_WIDTH = 8) ("
    assert text not in grade_snippets({"found": {PATH: text}})


def test_real_grader_output_is_still_caught():
    sn = grade_snippets(DETAIL)
    assert "AssertionError: irq not set on rising edge of gpio_in[3]" in sn
    with pytest.raises(RuntimeError, match="survived stripping"):
        assert_clean(
            VIEW + "\nAssertionError: irq not set on rising edge of gpio_in[3]", sn
        )
