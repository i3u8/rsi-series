"""Hard USD cap for every paid call.

Protocol: before a paid call the caller RESERVES its worst-case cost (prompt tokens x
input rate + the hard output-token cap x output rate, or a per-run --max-budget-usd
ceiling the tool itself enforces). The reservation is refused when spent + open
reservations + this one would exceed the cap. After the call the caller SETTLES with
the metered cost (or the reservation itself when the call did not meter: conservative).
Agent runs reserve ``run_budget`` plus ``call_bound_usd``: the per-run ceiling (in the final
stage, the ONE fixed ceiling ``Loop._final_budget`` sets for every run of both arms from the
config's ``final_reserve_run_usd``; never shrunk to what is left under the cap) is the run's own
tool-enforced ceiling, and the tool checks it only after a call returns, so one more call's
worst case (``call_bound_usd``) is reserved on top; the cap is never exceeded. A run that does
not fit is refused (CapExceeded).
Final-stage floor: while ``floor_usd`` > 0 (the loop sets it for the search stages from the
config's per-run final reserve), a reservation that would leave less than the floor under the
cap is refused with FloorReached, a CapExceeded the loop turns into a clean budget stop of the
search; the final stage runs with the floor cleared.
Overspend stop: a call that settles ABOVE its reservation (the worst-case bound did not hold)
is recorded (ledger ``overspend``) and every later reservation is refused with
OverspendStop, so no further run or call is launched on a broken bound. A resume replays the
ledger and stays stopped until the cause is fixed and the run is resumed with
``clear_overspend`` (cli ``--clear-overspend``, recorded in the ledger).
A model with no price is refused (fail closed). Every event goes to ledger.jsonl.
"""

from __future__ import annotations

import json
import threading
from dataclasses import dataclass
from pathlib import Path

from pdrl_loop.util import append_jsonl, now

PRICES_PATH = Path(__file__).with_name("prices.json")


class CapExceeded(RuntimeError):
    """The reservation would take spend over the hard cap: the paid call is not made."""


class FloorReached(CapExceeded):
    """A search-stage reservation would eat into the budget kept back for the final stage
    (``CostGuard.floor_usd``): the paid call is not made, and the loop stops the search
    cleanly, then runs the final and results with what was accepted so far."""


class OverspendStop(CapExceeded):
    """An earlier call settled above its reservation: no further paid call is launched."""


class Unpriced(RuntimeError):
    """No price for this model: the cap cannot be enforced, so the call is refused."""


class CapUnenforceable(RuntimeError):
    """The transport has no hard cap (e.g. an agent CLI with no budget flag): refused."""


def load_prices(path: Path | None = None) -> dict:
    d = json.loads(Path(path or PRICES_PATH).read_text())
    return {k: v for k, v in d.items() if not k.startswith("_")}


def price_of(model: str, prices: dict | None = None) -> dict:
    prices = prices if prices is not None else load_prices()
    p = prices.get(model)
    if not p:
        raise Unpriced(
            f"model {model!r} has no entry in prices.json: paid call refused"
        )
    return p


def usd(
    model: str,
    *,
    uncached_in: int = 0,
    cache_read: int = 0,
    cache_write: int = 0,
    out: int = 0,
    prices: dict | None = None,
) -> float:
    p = price_of(model, prices)
    return (
        uncached_in * p["in"]
        + cache_read * p.get("cache_read", p["in"])
        + cache_write * p.get("cache_write", p["in"])
        + out * p["out"]
    ) / 1e6


#: Tokens a provider adds around a single-message prompt (chat template, role and special
#: tokens); counted on top of the prompt bound below.
PROMPT_OVERHEAD_TOKENS = 256
#: Output tokens a provider may bill past the requested cap: kimi-k3 billed 8003 completion
#: tokens for max_tokens 8000 (paid run analogcoder-13-6d1a2e8, 2026-11-11).
OUTPUT_SLACK_TOKENS = 64


def est_tokens(text: str) -> int:
    """Upper bound on a prompt's input tokens: a byte-level BPE token covers at least one
    UTF-8 byte, so the byte count bounds the token count, plus the template overhead. (The old
    estimate, 3 characters per token, was not a bound: kimi-k3 counted 36,172 tokens for a
    ~98k-character jury prompt, 2.7 characters per token, and the call settled above its
    reservation, which halted analogcoder-13-6d1a2e8 as an overspend.)"""
    return len(text.encode("utf-8")) + PROMPT_OVERHEAD_TOKENS


def worst_case_usd(
    model: str, prompt: str, max_out_tokens: int, prices: dict | None = None
) -> float:
    return usd(
        model,
        uncached_in=est_tokens(prompt),
        out=int(max_out_tokens) + OUTPUT_SLACK_TOKENS,
        prices=prices,
    )


#: The API's own input limit for one request (the standard context window): a request above it
#: is rejected unbilled, so it bounds the input of any single call.
CONTEXT_TOKENS = 200_000


def call_bound_usd(
    model: str,
    max_out_tokens: int,
    *,
    context_tokens: int = CONTEXT_TOKENS,
    prices: dict | None = None,
) -> float:
    """Proven upper bound on ONE model call: a full context window of fresh input at the dearer
    of the uncached and cache-write rates, plus the enforced output-token cap. This is what an
    agent CLI can spend past its own ``--max-budget-usd`` (checked only after a call returns).
    Unpriced model -> Unpriced; no output cap -> CapUnenforceable (fail closed)."""
    if not max_out_tokens or int(max_out_tokens) <= 0:
        raise CapUnenforceable(
            f"{model}: no output-token cap, the cost of one call cannot be bounded"
        )
    p = price_of(model, prices)
    in_rate = max(p["in"], p.get("cache_write", p["in"]))
    return (int(context_tokens) * in_rate + int(max_out_tokens) * p["out"]) / 1e6


@dataclass
class Reservation:
    rid: int
    label: str
    max_usd: float
    settled: bool = False


class CostGuard:
    def __init__(
        self,
        cap_usd: float,
        ledger_path: Path,
        *,
        fake: bool = False,
        clear_overspend: bool = False,
    ) -> None:
        self.cap_usd = float(cap_usd)
        self.ledger_path = Path(ledger_path)
        self.fake = bool(fake)
        self.spent = 0.0
        self.open: dict[int, Reservation] = {}
        #: USD kept back for the final stage: while > 0 a reservation that would leave less than
        #: this under the cap is refused with FloorReached (the loop sets it for search stages
        #: and clears it for the final). The cap itself stays hard either way.
        self.floor_usd = 0.0
        self._n = 0
        # re-entrant: ``committed`` takes it too, and reserve / search_headroom read it while
        # holding it. Parallel tries (Loop ``parallel``) reserve and settle from several threads.
        self._lock = threading.RLock()
        # Resume: replay a prior ledger so a restarted run keeps its spend. A reservation with no
        # settle (the process died mid-call: SIGKILL, preemption, OOM) counts as spent in full,
        # like an unmetered call: the call may have run and been billed. rid restarts at 1 after
        # every "open", so open reservations are tracked per session.
        self.spent_unsettled = 0.0
        #: the first settle above its reservation (None: none); reservations are refused after
        self.overspend: dict | None = None
        if self.ledger_path.is_file():
            pending: dict = {}
            for ln in self.ledger_path.read_text().splitlines():
                if ln.strip():
                    ev = json.loads(ln)
                    kind = ev.get("event")
                    if kind == "open":
                        self.spent_unsettled += sum(pending.values())
                        pending = {}
                    elif kind == "reserve":
                        pending[ev.get("rid")] = float(ev.get("max_usd") or 0.0)
                    elif kind == "settle":
                        pending.pop(ev.get("rid"), None)
                        self.spent += float(ev.get("actual_usd") or 0.0)
                    elif kind == "overspend" and self.overspend is None:
                        self.overspend = {
                            k: ev.get(k) for k in ("label", "max_usd", "actual_usd")
                        }
                    elif kind == "overspend_cleared":
                        self.overspend = None
            self.spent_unsettled += sum(pending.values())
            self.spent += self.spent_unsettled
        self._log(
            {
                "event": "open",
                "cap_usd": self.cap_usd,
                "spent_prior": round(self.spent, 6),
                "unsettled_prior": round(self.spent_unsettled, 6),
                "fake": self.fake,
                "overspend_prior": self.overspend,
            }
        )
        if clear_overspend and self.overspend is not None:
            self._log({"event": "overspend_cleared", "was": self.overspend})
            self.overspend = None

    def _log(self, ev: dict) -> None:
        append_jsonl(self.ledger_path, {"t": now(), **ev})

    @property
    def committed(self) -> float:
        """Spent + every open reservation: with N tries in flight, N reservations (each its run's
        ceiling + one call bound) are open at once, and a new one is refused when it does not fit
        on top of them all, so the cap stays hard whatever N is."""
        with self._lock:
            return self.spent + sum(r.max_usd for r in self.open.values())

    def remaining(self) -> float:
        return max(0.0, self.cap_usd - self.committed)

    def search_headroom(self) -> float:
        """What a search-stage call may still commit: the cap minus committed spend minus the
        final-stage floor."""
        with self._lock:
            return self.cap_usd - self.committed - self.floor_usd

    def run_budget(
        self, ceiling: float, fixed: float | None = None, overshoot: float = 0.0
    ) -> float:
        """Hard budget for one agent run whose tool enforces its own ceiling
        (``--max-budget-usd`` / harbor ``max_budget_usd``).

        The tool checks its budget only after each model call returns, so a run can end up to
        ONE call above it. ``overshoot`` is a proven bound on that call (:func:`call_bound_usd`)
        and the caller RESERVES ``budget + overshoot``, so the cap stays hard.

        The per-run ceiling, or ``fixed`` (the final stage's ONE ceiling for every run of both
        arms, decided and reserved up front by Loop._final_budget). It never depends on what is
        left under the cap: a budget that shrank as the cap ran down gave the later final runs
        (and so one arm more than the other) less room. A run that does not fit is refused
        (CapExceeded), never shrunk."""
        overshoot = float(overshoot)
        if overshoot < 0:
            raise ValueError("negative overshoot bound")
        return float(ceiling) if fixed is None else float(fixed)

    def reserve(self, label: str, max_usd: float) -> Reservation:
        max_usd = float(max_usd)
        if max_usd < 0:
            raise ValueError("negative reservation")
        with self._lock:
            if self.overspend is not None:
                self._log(
                    {
                        "event": "refused_overspend",
                        "label": label,
                        "max_usd": round(max_usd, 6),
                        "overspend": self.overspend,
                    }
                )
                raise OverspendStop(
                    f"{label}: refused, an earlier call settled above its reservation "
                    f"({self.overspend.get('label')}: ${self.overspend.get('actual_usd')} > "
                    f"${self.overspend.get('max_usd')} reserved); paid call NOT made"
                )
            if self.committed + max_usd > self.cap_usd + 1e-12:
                self._log(
                    {
                        "event": "refused",
                        "label": label,
                        "max_usd": round(max_usd, 6),
                        "committed": round(self.committed, 6),
                        "cap_usd": self.cap_usd,
                    }
                )
                raise CapExceeded(
                    f"{label}: worst case ${max_usd:.4f} + committed ${self.committed:.4f} "
                    f"> cap ${self.cap_usd:.2f}; paid call NOT made"
                )
            floor = float(self.floor_usd or 0.0)
            if (
                floor > 0
                and max_usd > 0
                and self.committed + max_usd > self.cap_usd - floor + 1e-12
            ):
                self._log(
                    {
                        "event": "refused_floor",
                        "label": label,
                        "max_usd": round(max_usd, 6),
                        "committed": round(self.committed, 6),
                        "floor_usd": round(floor, 6),
                        "cap_usd": self.cap_usd,
                    }
                )
                raise FloorReached(
                    f"{label}: worst case ${max_usd:.4f} + committed ${self.committed:.4f} "
                    f"would leave less than the ${floor:.2f} kept for the final stage "
                    f"(cap ${self.cap_usd:.2f}); paid call NOT made"
                )
            self._n += 1
            r = Reservation(self._n, label, max_usd)
            self.open[r.rid] = r
            self._log(
                {
                    "event": "reserve",
                    "rid": r.rid,
                    "label": label,
                    "max_usd": round(max_usd, 6),
                }
            )
            return r

    def settle(self, r: Reservation, actual_usd: float | None, **meta) -> float:
        """Record the metered cost; None (unmetered) charges the full reservation."""
        with self._lock:
            charged = r.max_usd if actual_usd is None else float(actual_usd)
            self.open.pop(r.rid, None)
            r.settled = True
            self.spent += charged
            over = charged > r.max_usd + 1e-9
            self._log(
                {
                    "event": "settle",
                    "rid": r.rid,
                    "label": r.label,
                    "actual_usd": round(charged, 6),
                    "metered": actual_usd is not None,
                    "over_reservation": over,
                    **meta,
                }
            )
            if over and self.overspend is None:
                self.overspend = {
                    "label": r.label,
                    "max_usd": round(r.max_usd, 6),
                    "actual_usd": round(charged, 6),
                }
                self._log({"event": "overspend", **self.overspend})
            return charged

    def summary(self) -> dict:
        return {
            "cap_usd": self.cap_usd,
            "spent_usd": round(self.spent, 6),
            "open_reservations": len(self.open),
            "overspend": self.overspend,
            "fake": self.fake,
            "ledger": str(self.ledger_path),
        }
