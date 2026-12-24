"""Writes summary.md from the numbers analysis.py computes (called by analysis.py)."""


def _pc(x, signed=False):
    if x is None:
        return "n/a"
    return (f"{100 * x:+.0f}" if signed else f"{100 * x:.0f}") + ("" if signed else "%")


def _ci(c):
    return "n/a" if not c or c[0] is None else f"[{100 * c[0]:+.0f}, {100 * c[1]:+.0f}]"


def _row(*cells):
    return "| " + " | ".join(str(c) for c in cells) + " |"


def render(S, recs):
    L = []
    w = L.append
    order = ["proven gain", "no change", "not proven", "failed", "unclassified (no reported verdict found)"]
    w("# Field study: pre-registered paired A/B experiments on product agents\n")
    w("Every number below is produced by `analysis.py` from `ab_dataset.jsonl` and `pairs.csv`. "
      "\"Raw\" = recomputed from per-run files; \"reported\" = copied from the change-review text and not re-checked. "
      "Scores are in [0,1] (pass/fail checker, or judge-panel mean); deltas are in percentage points.\n")
    w("## 1. Inclusion and exclusion\n")
    w(f"- Candidates: **{S['candidates']}** (every A/B run directory found, plus every A/B run described in the review text of the changes searched).")
    w(f"- Included experiments: **{S['included']}** ({S['by_provenance'].get('raw', 0)} raw, {S['by_provenance'].get('reported', 0)} reported), covering **{S['changes']}** distinct harness changes. "
      "An experiment is one completed paired run (one registration round); a change can have several rounds.")
    w("\n| Excluded for | n |\n|---|---|")
    for k, v in sorted(S["flow"].items(), key=lambda x: -x[1]):
        if k != "included":
            w(_row(k.replace("excluded: ", ""), v))
    w("\nInclusion rule: both arms ran, at least 2 reps per arm, scored, linked to a change, not declared void by its authors, not a copy of another run.\n")
    w("## 2. Headline\n")
    w("Verdict = the registered rule as applied by the authors at the time (from the review text). \"no change\" = a no-regression rule that was met. "
      "\"failed\" = a control moved, the change was worse, or a registered criterion was missed.\n")
    w("| Verdict (as reported) | all experiments | raw | reported | last round of each change |\n|---|---|---|---|---|")
    for v in order:
        w(_row(v, S["by_verdict"].get(v, 0), S["by_verdict_and_provenance"].get(v + " | raw", 0), S["by_verdict_and_provenance"].get(v + " | reported", 0), S["final_round_verdicts"].get(v, 0)))
    q, qr = S["proven_gain_effect_quartiles_all"], S["proven_gain_effect_quartiles_raw_recomputed"]
    w(f"\n- Effect size among the {S['proven_gain_n']} reported proven gains: median {_pc(q[1], True)} points (IQR {_pc(q[0], True)} to {_pc(q[2], True)}); "
      f"raw-only, recomputed on the finding cases: median {_pc(qr[1], True)} points (IQR {_pc(qr[0], True)} to {_pc(qr[2], True)}).")
    w(f"- Uniform re-test (hierarchical bootstrap CI AND sign-flip permutation p < 0.025 AND controls hold) confirms "
      f"**{S['reported_proven_gain_confirmed_by_uniform_rule']} of {S['reported_proven_gain_raw_n']}** reported proven gains that have raw data. "
      "Most of the rest have one or two finding cases with 3 reps: the permutation test cannot reach p < 0.025 with fewer than 6 differing pairs, whatever the effect.")
    c = S["cost_per_experiment_quartiles_usd"]
    w(f"- Cost per experiment (agents + judges, {S['cost_known_n']} with a cost): median ${c[1]:.0f} (IQR ${c[0]:.0f} to ${c[2]:.0f}); total ${S['cost_total_usd']:.0f}.")
    w(f"- Outcome of the {S['changes']} changes: " + ", ".join(f"{k} {v}" for k, v in sorted(S["final_round_outcomes"].items(), key=lambda x: -x[1])) + ".")
    w("- Pre-registration (present / predates run): " + "; ".join(f"{k}: {v}" for k, v in sorted(S["prereg"].items(), key=lambda x: -x[1]))
      + ". \"predates run: True\" = a timestamp earlier than the run start was found (review-thread comment or file commit); \"None\" = registration text exists but its time cannot be checked against a run start (always the case for reported-only experiments); \"False\" = the earliest timestamp found is later than the run start.")
    w("- Judge calibration: " + ", ".join(f"{k} {v}" for k, v in sorted(S["judge_calibration"].items(), key=lambda x: -x[1])) + ".")
    w(f"- Amendments after registration: {S['amendments']['total']} recorded across {S['amendments']['experiments_with_amendments']} experiments.\n")
    w("## 3. Controls\n")
    C = S["controls"]
    w(f"- {C['experiments_with_controls']} of {S['included']} experiments ran at least one negative control; {C['experiments_without_controls']} ran none.")
    w(f"- A control moved in **{C['experiments_where_a_control_moved']}** experiments. Verdict of those rounds: " + ", ".join(f"{k} {v}" for k, v in sorted(C["moved_then_verdict"].items(), key=lambda x: -x[1]))
      + ". What happened to the change afterwards (change-level, usually after a fix and a new round): " + ", ".join(f"{k} {v}" for k, v in sorted(C["moved_then_outcome"].items(), key=lambda x: -x[1])) + ".")
    a3 = S["false_win"]["a3_controls_as_nulls"]
    w(f"- Raw data, control cases read as natural nulls: {a3['control_case_comparisons']} control comparisons in {a3['experiments_with_controls']} experiments; "
      f"{a3['control_delta_below_minus_0.2']} dropped by more than 20 points ({_pc(a3['rate_control_down'])}, 95% CI {_pc(a3['rate_control_down_wilson95'][0])} to {_pc(a3['rate_control_down_wilson95'][1])}), "
      f"{a3['control_delta_above_plus_0.2']} rose by more than 20 points; {a3['single_control_reads_proven_gain_or_loss']} read as a proven gain or loss on their own under the uniform test.\n")
    for title, key in (("## 4. By agent role", "by_role"), ("## 5. By change type", "by_change_type"), ("## 6. By checker type", "by_checker")):
        w(title + "\n")
        w("| | n | proven gain | no change | not proven | failed | unclassified |\n|---|---|---|---|---|---|---|")
        for k, v in sorted(S[key].items(), key=lambda x: -x[1]["_n"]):
            w(_row(k, v["_n"], *[v.get(o, 0) for o in order]))
        w("")
    w("## 7. Reported vs recomputed\n")
    R = S["reported_vs_recomputed"]
    w(f"{R['compared']} raw experiments have a reported delta on a comparable scale. {R['agree_within_0.02']} agree with a recomputed delta within 2 points "
      "(the reported delta is compared with the recomputed finding-case and all-case deltas, on the primary score and on the judge panel, and the closest is taken). The others:\n")
    w("| experiment | reported | closest recomputed | gap (points) | reported verdict | uniform re-test |\n|---|---|---|---|---|---|")
    for x, d in R["disagreements"]:
        w(_row(x, _pc(d["reported"], True), _pc(d["recomputed"], True) + " (" + d["recomputed_field"].replace("recomputed ", "") + ")", f"{100 * d['abs_diff']:.0f}", d["reported_verdict"], d["uniform_rule_reading"]))
    w("\nA gap can be a real disagreement or a different metric (for example a per-check pass rate in the text against an all-checks-pass score here). Verdict-level agreement of the uniform re-test with the reported verdict:\n")
    w("| reported verdict -> uniform re-test on raw data | n |\n|---|---|")
    for k, v in sorted(S["uniform_rule_reading_by_reported_verdict"].items(), key=lambda x: -x[1]):
        w(_row(k, v))
    w("\n## 8. Benchmark view: suites with gains\n")
    w("Suites group the raw experiments by the agent role their cases exercise. Pooling rule: only the last included round of each change enters a pooled row; each (experiment, case) is one cluster; "
      "the delta is the mean over clusters with the same hierarchical bootstrap and sign-flip test. No run is counted twice. "
      "Three case classes are kept apart: (a) finding cases, written for the change after the failure was seen (in-sample); (b) negative controls, not used to write the change; "
      "(c) cases recorded as existing before the change (closest to held-out). Cost = recorded agent + judge cost of the pooled rounds (whole suite, repeated on its three rows).\n")
    w("| suite | class | changes | distinct cases | reps | base | changed | delta (points) | 95% CI | reading | controls moved down / n | cost |\n|---|---|---|---|---|---|---|---|---|---|---|---|")
    for s, v in S["suites"].items():
        for cls, lab in (("finding", "(a) finding, in-sample"), ("control", "(b) controls"), ("preexisting", "(c) pre-existing")):
            p = v["pooled"][cls]
            if not p:
                w(_row(s, lab, v["n_changes"], 0, "-", "-", "-", "-", "-", "no data", "-", "-"))
                continue
            rd = p["reading"].replace("proven loss", "loss")
            w(_row(s, lab, v["n_changes"], p["distinct_cases"], "/".join(map(str, v["reps"])), _pc(p["base"]), _pc(p["branch"]), _pc(p["delta"], True), _ci(p["ci95"]), rd,
                   f"{v['controls_moved_down']} / {v['controls_n']}", f"${v['cost_usd_final_rounds']:.0f}"))
    w("\n### Each A/B, per suite (finding cases, or all non-control cases when none is marked)\n")
    w("| suite | experiment | change | last round | cases | reps | base | changed | delta | 95% CI | p (gain) | uniform reading | reported verdict | controls down / n | agent cost |\n|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|")
    for s, v in S["suites"].items():
        for e in v["experiments"]:
            g = e["gain"]
            cost = "n/a" if e["cost_usd"] is None else f"${float(e['cost_usd']):.0f}"
            if g:
                w(_row(s, e["experiment_id"], e["change_id"], "yes" if e["final_round"] else "no", e["n_cases"], e["reps"], _pc(g["base"]), _pc(g["branch"]), _pc(g["delta"], True), _ci(g["ci95"]),
                       f"{g['p_gain']:.3f}", g["reading"], e["verdict"], f"{e['controls_moved_down']} / {e['controls_n']}", cost))
            else:
                w(_row(s, e["experiment_id"], e["change_id"], "yes" if e["final_round"] else "no", e["n_cases"], e["reps"], "-", "-", "-", "-", "-", "controls only", e["verdict"], f"{e['controls_moved_down']} / {e['controls_n']}", cost))
    w("\n### Clean held-out re-run (not done; estimate only)\n")
    w("Design: original harness commit vs current harness, every distinct case of the suite, 5 reps per arm. Cost = runs x the suite's recorded mean cost per run (agents only; judges extra where a suite needs them). "
      "Every suite can be re-run this way in principle because cases and fixtures are versioned with the harness; whether each old case still runs unchanged on the current harness was not checked. "
      "The finding cases stay in-sample for the changes written against them, so only the pre-existing cases and the controls give a held-out reading.\n")
    w("| suite | distinct cases | runs | median $/run | mean $/run | est. agent cost |\n|---|---|---|---|---|---|")
    tr = tc = 0
    for s, h in S["heldout_plan"].items():
        tr += h["runs"]
        tc += h["est_agent_cost_usd"] or 0
        w(_row(s, h["distinct_cases"], h["runs"], f"${h['median_cost_per_run']:.2f}", f"${h['mean_cost_per_run']:.2f}", f"${h['est_agent_cost_usd']:.0f}"))
    w(_row("**all suites**", "", tr, "", "", f"${tc:.0f}"))
    F = S["false_win"]
    w("\n## 9. False-win study\n")
    w(f"Data: {F['n_experiments']} raw experiments with at least 2 reps on a gain case. Null comparisons are built from the BASE arm only, so any \"gain\" is noise by construction.\n")
    a1 = F["a1_split_half"]
    w(f"- (a) Split-half A/A (each case's base reps split into two halves, {a1['comparisons']} comparisons): the second half looks better than the first in **{_pc(a1['naive_positive_delta_rate'])}** of comparisons "
      f"(ties count as not better); a CI-only rule accepts {_pc(a1['ci_only_accept_rate'])}; the propose-dispose rule (CI + permutation) accepts **{100 * a1['pd_accept_rate']:.1f}%** (95% CI upper bound {100 * a1['pd_accept_wilson95'][1]:.1f}%).")
    w("- (b) Best of k noise candidates (both pseudo-arms resampled from the base arm at the experiment's own size; one shared incumbent; ranges are 95% CIs over experiments):\n")
    w("| k candidates | naive: keep the best if it beats the incumbent | CI-only on the best | propose-dispose (CI + permutation + controls) on the best |\n|---|---|---|---|")
    for k, d in F["b_best_of_k_null"].items():
        w(_row(k, f"{_pc(d['naive_keep_best_false_win_rate'])} ({_pc(d['naive_ci95_over_experiments'][0])} to {_pc(d['naive_ci95_over_experiments'][1])})", f"{100 * d['ci_only_false_win_rate']:.1f}%",
               f"{100 * d['pd_false_win_rate']:.2f}% ({100 * d['pd_ci95_over_experiments'][0]:.2f}% to {100 * d['pd_ci95_over_experiments'][1]:.2f}%)"))
    c3 = F["c_power_on_reported_proven_gains"]
    w(f"\n- (c) Power, on the {c3['n_experiments']} reported proven gains with raw data: naive accepts {c3['naive_accepts_real_data']} ({_pc(c3['naive_wilson95'][0])} to {_pc(c3['naive_wilson95'][1])}); "
      f"CI + controls accepts {c3['ci_plus_controls_accepts_real_data']} ({_pc(c3['ci_plus_controls_wilson95'][0])} to {_pc(c3['ci_plus_controls_wilson95'][1])}); "
      f"the full propose-dispose rule accepts {c3['pd_accepts_real_data']} ({_pc(c3['pd_wilson95'][0])} to {_pc(c3['pd_wilson95'][1])}). "
      f"On bootstrap replicates of the same experiments the mean acceptance is {_pc(c3['replicate_naive_accept_rate_mean'])} (naive) vs {_pc(c3['replicate_pd_accept_rate_mean'])} (propose-dispose).")
    w("\nAssumptions: reps of a case on one arm are exchangeable draws; the k candidates share one incumbent sample and are otherwise independent (real candidates are correlated, which lowers the naive rate); "
      "the dispose rule is applied to the same sample that selected the best candidate (a fresh sample would lower its false-win rate further); "
      "the split-half test uses half the reps, so its propose-dispose rate reflects tiny samples as much as the rule. "
      "Reading: at the sample sizes actually used the naive rule keeps noise often and more so as k grows, the full rule almost never does, "
      "and the price is power: most reported gains, including large ones, do not clear the permutation threshold at these sizes.\n")
    w("See `threats.md` for limits.\n")
    return "\n".join(L)
