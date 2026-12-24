"""String leak check for harness diffs (plan section 1: "a string check ...").

Rejects a diff whose ADDED lines (or unit test strings) name anything dataset-specific:
* any task id in the WHOLE dataset (not just the split), plus its numeric-prefix form
  (``Prob001_zero`` -> also ``Prob001``);
* any module / entity name declared in a task prompt, starter, reference or test file;
* any string literal (>= 8 chars) from a testbench / grader / test file;
* benchmark-specific names: Python subcircuit classes (``class X(SubCircuitFactory)``) and
  ``NAME = "..."`` subcircuit names (AnalogCoder, SGAnalog), the benchmark's own submodule names;
* expected spec values from grader files: the spec variable (``required_gain``) and its
  value when it is distinctive (``1e-5``; not 0, 1, 0.5, 10 ...).
Grader / testbench output strings (``echo``) are also redacted from the jury's tool-result
lines (transcript.strip ``redact_strings``): an agent that printed one learned nothing the
jury may see.
The jury-blind semantic audit (general vs benchmark-specific) is a separate, later stage.
"""

from __future__ import annotations

import re
from dataclasses import dataclass, field

# Declarations only (code context), not prose like "a module that ...".
_MODULE = re.compile(
    r"\b(?:module|interface|macromodule)\s+([A-Za-z_][A-Za-z0-9_$]*)\s*(?:#|\(|;)"
    r"|\bentity\s+([A-Za-z_]\w*)\s+is\b|^\s*\.subckt\s+([A-Za-z_]\S*)",
    re.I | re.M,
)
_STR = re.compile(r"\"([^\"\n]{8,200})\"")
_STR1 = re.compile(r"'([^'\n]{8,200})'")
#: Python-side subcircuit names (PySpice): ``class Foo(SubCircuitFactory)`` / ``NAME = 'Foo'``.
_PY_SUBCKT = re.compile(
    r"\bclass\s+([A-Za-z_]\w*)\s*\(\s*(?:SubCircuitFactory|SubCircuit)\b"
    r"|^\s*NAME\s*=\s*['\"]([A-Za-z_]\w*)['\"]",
    re.M,
)
#: A spec the grader checks: ``required_gain = 1e-5``, ``if gain > min_gain_db:`` ...
_SPEC = re.compile(
    r"\b((?:required|target|expected|spec|min|max|threshold|thresh|lower|upper|limit)"
    r"_?\w*)\s*(?:=|[<>]=?)\s*([-+]?\d[\d_]*(?:\.\d+)?(?:[eE][-+]?\d+)?)",
    re.I,
)
_TRIVIAL_NUM = {"0", "1", "2", "0.0", "1.0", "2.0", "0.5", "10", "100", "1000"}
#: placeholders a print/format string fills at run time (only the literal parts can echo)
_FMT = re.compile(r"\{[^{}]*\}|%[-+ #0-9.]*[sdifgexXr]|\\[ntr]")
_GENERIC = {
    "top",
    "dut",
    "tb",
    "test",
    "main",
    "uut",
    "testbench",
    "module",
    "design",
    "counter",
    "adder",
    "mux",
    "fsm",
    "alu",
    "register",
    "memory",
    "fifo",
    "decoder",
    "encoder",
    "shift",
    "clock",
    "reset",
    "input",
    "output",
    "logic",
    "wire",
    "reg",
}


@dataclass
class LeakTerms:
    ids: set = field(default_factory=set)
    modules: set = field(default_factory=set)
    strings: set = field(default_factory=set)
    #: grader spec variables and distinctive expected values (matched as whole tokens)
    specs: set = field(default_factory=set)
    #: literal fragments (>= 12 chars) of grader / testbench output strings: redacted from
    #: tool-result lines the jury sees (transcript.strip ``redact_strings``)
    echo: set = field(default_factory=set)

    def size(self) -> dict:
        return {
            "task_ids": len(self.ids),
            "module_names": len(self.modules),
            "testbench_strings": len(self.strings),
            "spec_values": len(self.specs),
            "grader_echo_strings": len(self.echo),
        }


def add_module(terms: LeakTerms, name: str) -> None:
    """A benchmark's own design / subcircuit name (e.g. AnalogCoder's submodule column)."""
    name = (name or "").strip()
    if len(name) >= 4 and name.lower() not in _GENERIC and re.fullmatch(r"\w+", name):
        terms.modules.add(name)


def add_task_id(terms: LeakTerms, ref: str) -> None:
    terms.ids.add(ref)
    m = re.match(r"^([A-Za-z]+\d{2,})[_-]", ref)
    if m:
        terms.ids.add(m.group(1))


def add_text(terms: LeakTerms, text: str, *, is_test: bool) -> None:
    for groups in _MODULE.findall(text or "") + _PY_SUBCKT.findall(text or ""):
        name = next((g for g in groups if g), "")
        if len(name) >= 4 and name.lower() not in _GENERIC:
            terms.modules.add(name)
    if is_test:
        for var, val in _SPEC.findall(text or ""):
            if len(var) >= 6 and "_" in var:
                terms.specs.add(var)
            v = val.replace("_", "").lstrip("+")
            if v not in _TRIVIAL_NUM and (
                "e" in v.lower() or len(re.sub(r"[^0-9]", "", v)) >= 3
            ):
                terms.specs.add(v)
        for s in _STR.findall(text or "") + _STR1.findall(text or ""):
            for frag in _FMT.split(s):
                frag = frag.strip(" .:,")
                if len(frag) >= 12 and re.search(r"[A-Za-z]{3}", frag):
                    terms.echo.add(frag)
        for s in _STR.findall(text or ""):
            s = s.strip()
            # A lone plain word ("overflow", "mismatch") is vocabulary, not a fingerprint of
            # one testbench: it is skipped. Identifiers with digits/underscores and phrases stay.
            if re.fullmatch(r"[A-Za-z]+", s):
                continue
            if len(s) >= 8 and not re.fullmatch(r"[%\\dbhxs\s.:,=/-]+", s):
                terms.strings.add(s)


def check(diff_text: str, terms: LeakTerms, extra_texts: list[str] = ()) -> dict:
    added = "\n".join(
        ln[1:]
        for ln in diff_text.splitlines()
        if ln.startswith("+") and not ln.startswith("+++")
    )
    blob = added + "\n" + "\n".join(extra_texts)
    low = blob.lower()
    hits = []
    for t in sorted(terms.ids | terms.modules):
        if re.search(
            r"(?<![A-Za-z0-9_])" + re.escape(t.lower()) + r"(?![A-Za-z0-9_])", low
        ):
            hits.append(
                {"kind": "task_id" if t in terms.ids else "module_name", "term": t}
            )
    for s in sorted(terms.strings):
        if s.lower() in low:
            hits.append({"kind": "testbench_string", "term": s[:80]})
    for t in sorted(terms.specs):
        if re.search(
            r"(?<![A-Za-z0-9_.])" + re.escape(t.lower()) + r"(?![A-Za-z0-9_])", low
        ):
            hits.append({"kind": "spec_value", "term": t})
    for e in sorted(terms.echo - terms.strings):
        if e.lower() in low:
            hits.append({"kind": "grader_output", "term": e[:80]})
    return {
        "clean": not hits,
        "hits": hits[:50],
        "n_hits": len(hits),
        "terms": terms.size(),
    }
