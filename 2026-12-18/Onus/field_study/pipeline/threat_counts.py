#!/usr/bin/env python3
"""Counts quoted in the threats-to-validity section, computed from ab_dataset.jsonl and pairs.csv.

Writes threat_numbers.json next to this file. Pure standard library, no randomness.
Usage:  python3 threat_counts.py
"""
import csv
import json
import os
import statistics
from collections import Counter, defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))


def main():
    recs = [json.loads(l) for l in open(os.path.join(HERE, "ab_dataset.jsonl")) if l.strip()]
    rows = list(csv.DictReader(open(os.path.join(HERE, "pairs.csv"))))
    inc = [r for r in recs if r["included"]]
    raw = [r for r in inc if r["provenance"] == "raw"]
    T = {}
    T["included"] = len(inc)
    T["raw"] = len(raw)
    T["reported_only"] = len(inc) - len(raw)
    T["changes"] = len({r["change_id"] for r in inc})
    T["date_first"] = min(r["date"] for r in inc)
    T["date_last"] = max(r["date"] for r in inc)

    # sample size
    T["median_cases"] = int(statistics.median(r["design"]["n_cases"] for r in inc))
    T["median_reps"] = int(statistics.median(r["design"]["reps_per_arm"] for r in inc))
    T["reps_le3"] = sum(1 for r in inc if r["design"]["reps_per_arm"] <= 3)
    T["raw_le2_finding"] = sum(1 for r in raw if (r["design"]["n_finding"] or 0) <= 2)
    T["raw_gain_lt6_pairs"] = sum(1 for r in raw if (r["recomputed"] or {}).get("gain") and r["recomputed"]["gain"]["n_pairs"] < 6)
    T["raw_no_gain_case"] = sum(1 for r in raw if not (r["recomputed"] or {}).get("gain"))

    # judges
    judged = [r for r in inc if r["checker_type"] in ("judge", "both")]
    T["judge_scored"] = len(judged)
    T["judge_only"] = sum(1 for r in judged if r["checker_type"] == "judge")
    T["judge_plus_det"] = sum(1 for r in judged if r["checker_type"] == "both")
    cal = Counter((r["judge_calibration"] or "not stated") for r in judged)
    T["judge_calibrated"] = cal.get("calibrated", 0)
    T["judge_uncalibrated_stated"] = cal.get("uncalibrated-stated", 0)
    T["judge_calibration_not_stated"] = cal.get("not stated", 0)
    T["judge_no_stated_calibration"] = len(judged) - cal.get("calibrated", 0)

    # in-sample
    ins = Counter(str(r["cases_written_after_failure"]) for r in inc)
    T["insample_yes"] = ins.get("True", 0)
    T["insample_no"] = ins.get("False", 0)
    T["insample_unknown"] = ins.get("None", 0)
    inc_ids = {r["experiment_id"] for r in inc}
    suite_of = {r["experiment_id"]: r["suite"] for r in inc}
    pre = {(suite_of[x["experiment_id"]], x["case_id"]) for x in rows
           if x["experiment_id"] in inc_ids and x["case_preexisting"].strip().lower() in ("true", "yes", "1")}
    T["preexisting_distinct_cases_all_rounds"] = len(pre)
    T["case_preexisting_values"] = dict(Counter(x["case_preexisting"] for x in rows if x["experiment_id"] in inc_ids))

    # amendments and rounds
    T["amended_experiments"] = sum(1 for r in inc if r["amendments"]["count"])
    T["amendments_total"] = sum(r["amendments"]["count"] or 0 for r in inc)
    rounds = Counter(r["change_id"] for r in inc)
    T["changes_multi_round"] = sum(1 for v in rounds.values() if v > 1)
    T["max_rounds"] = max(rounds.values())
    last = {}
    for r in sorted(inc, key=lambda r: (r["date"] or "", r["experiment_id"])):
        last[r["change_id"]] = r
    T["changes_landed"] = sum(1 for r in last.values() if r["outcome"] == "landed")
    ex = Counter(r["exclusion_reason"] for r in recs if not r["included"])
    T["excluded_void_reported"] = sum(v for k, v in ex.items() if k.startswith("reported as void"))
    T["excluded_void_declared"] = sum(v for k, v in ex.items() if k.startswith("declared void"))

    # pre-registration timing
    T["prereg_before"] = sum(1 for r in inc if r["prereg"]["predates_run"] is True)
    T["prereg_after"] = sum(1 for r in inc if r["prereg"]["predates_run"] is False)
    unk = [r for r in inc if r["prereg"]["predates_run"] is None]
    T["prereg_unknown"] = len(unk)
    T["prereg_unknown_reported_only"] = sum(1 for r in unk if r["provenance"] == "reported")
    T["prereg_unknown_raw"] = sum(1 for r in unk if r["provenance"] == "raw")
    T["prereg_absent"] = sum(1 for r in inc if not r["prereg"]["present"])

    # checker bugs
    T["checker_bug_experiments"] = sum(1 for r in inc if r["checker_bugs_found"])
    T["checker_bugs_total"] = sum(len(r["checker_bugs_found"]) for r in inc)
    T["harness_flags_control_text_does_not"] = sum(
        1 for r in raw if (r["controls"].get("moved_n_harness_report") or 0) > 0 and not r["controls"]["any_moved"])

    # setting
    wr = Counter(r["where_run"] for r in inc)
    T["ran_local"] = wr.get("local machine", 0)
    T["ran_cloud"] = wr.get("fleet VM", 0)
    T["ran_unknown"] = wr.get("unknown", 0)
    T["two_input_forms"] = sum(1 for r in inc if not r["comparison_kind"].startswith("base harness"))

    # dataset construction
    T["hand_checked"] = sum(1 for r in inc if r["verification"]["hand_checked_sample"])
    T["hand_checked_all_candidates"] = sum(1 for r in recs if r["verification"]["hand_checked_sample"])
    T["with_corrections"] = sum(1 for r in recs if r["verification"]["corrections"])
    T["with_reextracted_fields"] = sum(1 for r in recs if r["verification"]["reextracted_fields"])
    T["included_reextracted"] = sum(1 for r in inc if r["verification"]["reextracted_fields"])
    T["included_not_reextracted"] = sum(1 for r in inc if not r["verification"]["reextracted_fields"])
    T["included_not_reextracted_changes"] = len({r["change_id"] for r in inc if not r["verification"]["reextracted_fields"]})
    T["unclassified"] = sum(1 for r in inc if r["verdict"]["class"].startswith("unclassified"))
    T["verdict_matched_by_hand"] = sum(1 for r in inc if "by hand" in (r["verdict"].get("source") or ""))

    json.dump(T, open(os.path.join(HERE, "threat_numbers.json"), "w"), indent=1, sort_keys=True)
    print(json.dumps(T, indent=1, sort_keys=True))


if __name__ == "__main__":
    main()
