"""Single-shot LLM calls for the jury and the fixer, each under the cost guard.

Every call has a HARD output-token cap (max_tokens / max_completion_tokens, thinking
included), so its worst case is bounded: prompt estimate x input rate + cap x output
rate. That worst case is reserved before the call; the metered cost settles it.

Transports (stdlib urllib):
* anthropic direct  POST https://api.anthropic.com/v1/messages  (thinking adaptive + output_config.effort;
                    the budget_tokens form is rejected by Opus 5.5 / 4.8, see keys-openrouter preflight)
* anthropic via OpenRouter  POST https://openrouter.ai/api/v1/messages, provider pinned
                    (Amazon Bedrock by default: the account's ZDR setting filters the Anthropic host)
* openai            POST https://api.openai.com/v1/chat/completions  (gpt-6-sol)
* moonshot          POST https://api.moonshot.ai/v1/chat/completions (kimi-k3)
* cli (codex exec / kimi -p): no hard budget flag -> refused by design (CapUnenforceable).

``FakeLLM`` answers deterministically at $0 for --fake-model.
"""

from __future__ import annotations

import json
import os
import time
import urllib.error
import urllib.request
from dataclasses import dataclass, field
from typing import Callable

from pdrl_loop.cost import CapUnenforceable, CostGuard, load_prices, usd, worst_case_usd
from pdrl_loop.util import mask_secrets

OPENROUTER_MODEL = {
    "claude-opus-5-5": "anthropic/claude-opus-5.5",
    "claude-opus-4-8": "anthropic/claude-opus-4.8",
}


@dataclass
class LLMResult:
    text: str
    model: str
    route: str
    effort: str | None
    cost_usd: float
    tokens: dict = field(default_factory=dict)
    wall_s: float = 0.0
    metered: bool = True
    provider: str | None = None
    raw_usage: dict = field(default_factory=dict)
    request_id: str | None = None


class HTTPCallError(RuntimeError):
    def __init__(self, msg: str, request_id: str | None = None) -> None:
        super().__init__(msg)
        self.request_id = request_id


def _post(
    url: str, headers: dict, body: dict, timeout: float = 900
) -> tuple[dict, dict]:
    """POST JSON; returns (body, selected response headers). Errors carry the request id."""
    req = urllib.request.Request(
        url, data=json.dumps(body).encode(), headers=headers, method="POST"
    )
    try:
        with urllib.request.urlopen(req, timeout=timeout) as r:
            hdr = {
                k.lower(): v
                for k, v in r.headers.items()
                if k.lower()
                in (
                    "request-id",
                    "x-request-id",
                    "openai-processing-ms",
                    "x-generation-id",
                )
            }
            return json.loads(r.read().decode()), hdr
    except urllib.error.HTTPError as e:
        detail = e.read().decode(errors="replace")[:600]
        rid = (
            e.headers.get("request-id") or e.headers.get("x-request-id")
            if e.headers
            else None
        )
        raise HTTPCallError(
            f"HTTP {e.code} from {url}: {mask_secrets(detail)}", rid
        ) from None


class LLM:
    """Real transport. ``call(role, model, prompt, max_tokens, effort)``."""

    def __init__(
        self,
        guard: CostGuard,
        *,
        route: str = "direct",
        or_provider: str = "Amazon Bedrock",
        prices: dict | None = None,
        tracker=None,
    ) -> None:
        self.guard = guard
        self.route = route
        self.or_provider = or_provider
        self.prices = prices or load_prices()
        self.tracker = tracker

    def call(
        self,
        role: str,
        model: str,
        prompt: str,
        *,
        max_tokens: int,
        effort: str | None = "high",
        transport: str | None = None,
    ) -> LLMResult:
        prompt = mask_secrets(prompt)
        transport = transport or (
            "anthropic"
            if model.startswith("claude")
            else "openai"
            if model.startswith("gpt")
            else "moonshot"
            if model.startswith("kimi")
            else None
        )
        if transport == "cli":
            raise CapUnenforceable(
                f"{role}: CLI transport has no hard budget flag; use the HTTP transport"
            )
        price_model = model
        if transport == "anthropic" and self.route == "openrouter":
            price_model = OPENROUTER_MODEL.get(model, model)
        worst = worst_case_usd(price_model, prompt, max_tokens, self.prices)
        res = self.guard.reserve(f"{role}:{model}", worst)
        t0 = time.monotonic()
        try:
            if transport == "anthropic":
                out = self._anthropic(model, prompt, max_tokens, effort)
            elif transport in ("openai", "moonshot"):
                out = self._chat(transport, model, prompt, max_tokens, effort)
            else:
                raise ValueError(f"no transport for model {model!r}")
        except Exception as exc:
            # A failed request may still have been billed (rare): charge the reservation.
            charged = self.guard.settle(res, None, role=role, error=True)
            if self.tracker:
                self.tracker.call(
                    kind="llm",
                    role=role,
                    model=model,
                    tokens=None,
                    cost_usd=charged,
                    latency_s=round(time.monotonic() - t0, 2),
                    request_id=getattr(exc, "request_id", None),
                    route=self.route,
                    metered=False,
                    error=f"{type(exc).__name__}: {mask_secrets(str(exc))[:300]}",
                )
            raise
        out.wall_s = round(time.monotonic() - t0, 2)
        if out.metered is False or out.cost_usd is None:
            out.cost_usd = self._price(price_model, out.tokens)
            out.metered = out.cost_usd is not None
        self.guard.settle(
            res,
            out.cost_usd,
            role=role,
            model=model,
            route=out.route,
            tokens=out.tokens,
        )
        if self.tracker:
            self.tracker.call(
                kind="llm",
                role=role,
                model=out.model,
                tokens=out.tokens,
                cost_usd=out.cost_usd,
                latency_s=out.wall_s,
                request_id=out.request_id,
                route=out.route,
                metered=out.metered,
                effort=effort,
                max_tokens=max_tokens,
                thinking="adaptive" if (effort and transport == "anthropic") else None,
            )
        return out

    def _price(self, model: str, t: dict) -> float | None:
        try:
            return usd(
                model,
                uncached_in=t.get("input", 0),
                cache_read=t.get("cache_read", 0),
                cache_write=t.get("cache_write", 0),
                out=t.get("output", 0),
                prices=self.prices,
            )
        except Exception:  # noqa: BLE001
            return None

    def _anthropic(
        self, model: str, prompt: str, max_tokens: int, effort: str | None
    ) -> LLMResult:
        body = {
            "model": model,
            "max_tokens": int(max_tokens),
            "messages": [{"role": "user", "content": prompt}],
        }
        if effort:
            body["thinking"] = {"type": "adaptive"}
            body["output_config"] = {"effort": effort}
        if self.route == "openrouter":
            key = os.environ.get("OPENROUTER_API_KEY")
            if not key:
                raise RuntimeError("OPENROUTER_API_KEY not loaded")
            body["model"] = OPENROUTER_MODEL.get(model, model)
            body["provider"] = {"order": [self.or_provider], "allow_fallbacks": False}
            body["usage"] = {"include": True}
            d, hdr = _post(
                "https://openrouter.ai/api/v1/messages",
                {
                    "x-api-key": key,
                    "anthropic-version": "2023-06-01",
                    "content-type": "application/json",
                },
                body,
            )
        else:
            key = os.environ.get("ANTHROPIC_API_KEY")
            if not key:
                raise RuntimeError("ANTHROPIC_API_KEY not loaded")
            d, hdr = _post(
                "https://api.anthropic.com/v1/messages",
                {
                    "x-api-key": key,
                    "anthropic-version": "2023-06-01",
                    "content-type": "application/json",
                },
                body,
            )
        text = "".join(
            b.get("text", "") for b in d.get("content", []) if b.get("type") == "text"
        )
        u = d.get("usage") or {}
        tokens = {
            "input": int(u.get("input_tokens") or 0),
            "cache_read": int(u.get("cache_read_input_tokens") or 0),
            "cache_write": int(u.get("cache_creation_input_tokens") or 0),
            "output": int(u.get("output_tokens") or 0),
            "thinking": (u.get("output_tokens_details") or {}).get("thinking_tokens"),
        }
        cost = u.get("cost") if isinstance(u.get("cost"), (int, float)) else None
        return LLMResult(
            text=text,
            model=d.get("model") or model,
            route=self.route,
            effort=effort,
            cost_usd=cost,
            tokens=tokens,
            metered=cost is not None,
            provider=d.get("provider"),
            raw_usage={k: v for k, v in u.items() if k != "cost_details"},
            request_id=hdr.get("request-id")
            or hdr.get("x-generation-id")
            or d.get("id"),
        )

    def _chat(
        self,
        transport: str,
        model: str,
        prompt: str,
        max_tokens: int,
        effort: str | None,
    ) -> LLMResult:
        if transport == "openai":
            key = os.environ.get("OPEN_AI_API") or os.environ.get("OPENAI_API_KEY")
            url = "https://api.openai.com/v1/chat/completions"
            body = {
                "model": model,
                "messages": [{"role": "user", "content": prompt}],
                "max_completion_tokens": int(max_tokens),
            }
            if effort:
                body["reasoning_effort"] = {"max": "high", "xhigh": "high"}.get(
                    effort, effort
                )
        else:
            key = (
                os.environ.get("KIMI_API")
                or os.environ.get("KIMI_API_KEY")
                or os.environ.get("MOONSHOT_API_KEY")
            )
            url = "https://api.moonshot.ai/v1/chat/completions"
            body = {
                "model": model,
                "messages": [{"role": "user", "content": prompt}],
                "max_tokens": int(max_tokens),
                "temperature": 1,
            }
        if not key:
            raise RuntimeError(f"no API key loaded for {transport}")
        d, hdr = _post(
            url,
            {"Authorization": f"Bearer {key}", "content-type": "application/json"},
            body,
        )
        text = d["choices"][0]["message"].get("content") or ""
        u = d.get("usage") or {}
        cached = int(
            (u.get("prompt_tokens_details") or {}).get("cached_tokens")
            or u.get("cached_tokens")
            or 0
        )
        reasoning = int(
            (u.get("completion_tokens_details") or {}).get("reasoning_tokens") or 0
        )
        tokens = {
            "input": max(0, int(u.get("prompt_tokens") or 0) - cached),
            "cache_read": cached,
            "cache_write": 0,
            "output": int(u.get("completion_tokens") or 0),
            "reasoning": reasoning,
            "thinking": reasoning,
        }
        return LLMResult(
            text=text,
            model=d.get("model") or model,
            route="direct",
            effort=effort,
            cost_usd=None,
            tokens=tokens,
            metered=False,
            raw_usage=u,
            request_id=hdr.get("x-request-id") or hdr.get("request-id") or d.get("id"),
        )


class FakeLLM:
    """$0 deterministic stand-in: ``responder(role, prompt) -> text``."""

    def __init__(
        self, guard: CostGuard, responder: Callable[[str, str], str], tracker=None
    ) -> None:
        self.guard = guard
        self.responder = responder
        self.route = "fake"
        self.calls: list[dict] = []
        self.tracker = tracker

    def call(
        self,
        role: str,
        model: str,
        prompt: str,
        *,
        max_tokens: int,
        effort: str | None = "high",
        transport: str | None = None,
    ) -> LLMResult:
        prompt = mask_secrets(prompt)
        res = self.guard.reserve(f"{role}:{model}:fake", 0.0)
        text = self.responder(role, prompt)
        self.guard.settle(res, 0.0, role=role, model=model, route="fake")
        tokens = {
            "input": len(prompt) // 4,
            "cache_read": 0,
            "cache_write": 0,
            "output": len(text) // 4,
            "reasoning": 0,
            "thinking": 0,
        }
        self.calls.append({"role": role, "model": model, "prompt_chars": len(prompt)})
        rid = f"fake-{len(self.calls)}"
        if self.tracker:
            self.tracker.call(
                kind="llm",
                role=role,
                model=f"fake:{model}",
                tokens=tokens,
                cost_usd=0.0,
                latency_s=0.0,
                request_id=rid,
                route="fake",
                metered=True,
                effort=effort,
                max_tokens=max_tokens,
                thinking="adaptive" if effort else None,
            )
        return LLMResult(
            text=text,
            model=f"fake:{model}",
            route="fake",
            effort=effort,
            cost_usd=0.0,
            tokens=tokens,
            metered=True,
            request_id=rid,
        )


def parse_json_obj(text: str) -> dict:
    """First top-level JSON object in a model reply (fenced or bare)."""
    s = text.strip()
    if "```" in s:
        for chunk in s.split("```"):
            c = chunk.strip()
            if c.startswith("json"):
                c = c[4:].strip()
            if c.startswith("{"):
                try:
                    return json.loads(c)
                except ValueError:
                    pass
    start = s.find("{")
    while start != -1:
        depth = 0
        for i in range(start, len(s)):
            if s[i] == "{":
                depth += 1
            elif s[i] == "}":
                depth -= 1
                if depth == 0:
                    try:
                        return json.loads(s[start : i + 1])
                    except ValueError:
                        break
        start = s.find("{", start + 1)
    raise ValueError("no JSON object in reply")
