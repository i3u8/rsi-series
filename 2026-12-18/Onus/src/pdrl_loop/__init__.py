"""PD-RL loop driver: one full Propose/Dispose iteration for a dataset adapter.

Stages: split -> h0 -> jury -> fix -> dispose -> final. Stdlib only, so the package
copies to a VM as-is. Every paid call goes through ``cost.CostGuard`` with a hard USD
cap; ``--fake-model`` runs every stage at $0 with deterministic stand-ins for the agent,
the three judges and the fixer (grading still uses the real adapter).

0.2.0 (2026-11-06, GCP smoke prep): logging/tracking contract (tracking.py), one merged
Linux bubblewrap cage (sandbox/), clean halts that still write results, $0 settle for
runs that never reached the model, per-stage routes, TB id prefix / CLI pin / output
flags, search split drawn from tasks H0 fails, dataset hygiene (SGAnalog sz008/sz009,
AnalogCoder grading at concurrency 1).
"""

__version__ = "0.2.0"
