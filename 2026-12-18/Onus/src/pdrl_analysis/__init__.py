"""Field-study analysis of paired A/B experiments (base harness vs changed harness).

Input: one row per (experiment, case, rep) with the base and the branch outcome of that pair
(``README.md`` has the schema). Output: per experiment the paired delta with a hierarchical
bootstrap interval, the paired sign-flip permutation test, the accept rule with controls, and
the false-win simulator (naive keep-best-of-k, CI only, CI + controls, adapted RRSI and
propose / dispose on null comparisons and on real gains), and the change-level suite reading.

The statistics are the loop's own (``pdrl_loop.stats``): nothing is re-implemented here.
Standard library only. ``python -m pdrl_analysis --help``.
"""

from pdrl_analysis.false_win import false_win_study, rrsi_accept, rrsi_delta
from pdrl_analysis.paired import (
    ALPHA_SIDE,
    N_BOOT,
    SEED,
    TOLERANCE,
    accept,
    analyse,
    analyse_experiment,
    load_pairs,
    paired_reading,
    split_roles,
)
from pdrl_analysis.suites import suite_cluster_reading

__all__ = [
    "ALPHA_SIDE",
    "N_BOOT",
    "SEED",
    "TOLERANCE",
    "accept",
    "analyse",
    "analyse_experiment",
    "false_win_study",
    "load_pairs",
    "paired_reading",
    "rrsi_accept",
    "rrsi_delta",
    "split_roles",
    "suite_cluster_reading",
]
