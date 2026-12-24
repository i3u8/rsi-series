"""(VM) Tiny paid preflight of the 3 jury transports + fixer model through the loop's LLM and
CostGuard (hard cap $0.20). Writes ledger + results to the given dir. No key is printed."""

import json
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path.home() / "pdrl/loop"))
from pdrl_loop.cost import CostGuard
from pdrl_loop.llm import LLM

out = Path(sys.argv[1])
out.mkdir(parents=True, exist_ok=True)
g = CostGuard(0.20, out / "ledger.jsonl")
llm = LLM(g)
res = {}
for role, model, mt in (
    ("pf-claude", "claude-opus-5-5", 400),
    ("pf-gpt", "gpt-6-sol", 400),
    ("pf-kimi", "kimi-k3", 400),
):
    t0 = time.time()
    try:
        r = llm.call(
            role,
            model,
            'Reply with the JSON {"ok": true} and nothing else.',
            max_tokens=mt,
            effort="high",
        )
        res[role] = {
            "ok": True,
            "model": r.model,
            "text": r.text[:200],
            "cost_usd": r.cost_usd,
            "tokens": r.tokens,
            "request_id": r.request_id,
            "wall_s": r.wall_s,
        }
    except Exception as e:
        res[role] = {
            "ok": False,
            "error": f"{type(e).__name__}: {str(e)[:500]}",
            "wall_s": round(time.time() - t0, 2),
        }
res["guard"] = g.summary()
(out / "preflight.json").write_text(json.dumps(res, indent=2))
print(json.dumps(res, indent=2))
# a failed transport fails the preflight (api_preflight.sh still pulls the record first)
sys.exit(0 if all(v["ok"] for k, v in res.items() if k != "guard") else 1)
