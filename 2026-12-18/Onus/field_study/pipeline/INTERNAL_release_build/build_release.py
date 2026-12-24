#!/usr/bin/env python3
"""INTERNAL - builds release/ from the internal field-study files. Not for release
(the classifiers below key on internal wording). Usage: python3 build_release.py"""
import copy, csv, json, os, re, shutil, sys
from collections import Counter, defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.dirname(HERE)
OUT = os.path.join(SRC, "release")
os.makedirs(OUT, exist_ok=True)

# ---------------------------------------------------------------- change summaries (hand-written)
# change_id -> (neutral one-sentence summary, outcome_basis)
CH = {
1: ("Unified the approval policy per working mode (read-only work never gated, writes and tool runs gated) and added a tool-discovery procedure so a refused launch is not recorded as a missing tool.", "unspecified"),
2: ("Scoped the required setup values per working mode and allowed provisional stand-in values so early draft work is produced instead of blocked.", "criteria_met_with_caveats"),
3: ("Tool stages run by the user are read from the user's reports instead of being dispatched by the agent, and one always-loaded rule was added.", "unmet_criterion"),
4: ("Made several agent workflows reachable through conditional checklist items, placeholders, a hard final gate and new helper scripts.", "criteria_met_with_caveats"),
5: ("Added an opt-in approval contract: write provisional work first, ask for one review, and do not ask again after an explicit go.", "criteria_met_with_caveats"),
6: ("Removed needless approval stops for low-risk gates and added a script that checks a gate's pass message.", "criteria_met_with_caveats"),
7: ("Added runtime hooks that decide whether an approval gate stops the turn or proceeds, switchable per project.", "closed_no_gain"),
8: ("The timing-constraint procedure accepts an engineer's statement as confirmation of an exception instead of only a specification entry.", "criteria_met"),
9: ("The command guard refuses inline scripts that name a protected location, including read-only ones.", "criteria_met_with_caveats"),
10: ("A background job cancelled by the agent itself no longer wakes that agent.", "criteria_met_with_caveats"),
11: ("Before listing a check as owed by another owner, the agent looks up whether the needed tool is available and records the check as open if it is not.", "criteria_met_with_caveats"),
12: ("The tool-environment step takes one bounded inventory pass before probing versions of the tools it found.", "criteria_met"),
13: ("Restored role context and added two hard rules to the always-loaded prompt: every review finding carries a proposed action, and completeness is validated before a verdict.", "non_inferiority"),
14: ("Added a system-prompt rule on when to stop for approval (only for spend, irreversible or shared actions, or a real engineering choice) and updated three skills.", "closed_no_gain"),
15: ("The tool-environment table gains an installed-but-not-tested state and the agent probes every listed tool from a scratch folder.", "criteria_met"),
16: ("Added an error-handling rule: when a check rejects many inputs the same way, probe once, then log the problem and continue instead of retrying.", "criteria_met"),
17: ("The schematic generator draws titled section boxes from comment lines, with guidance telling the agent how to write them.", "criteria_met_with_caveats"),
18: ("The planning procedure honours an output location named by the engineer instead of treating it as a conflict.", "closed_other"),
19: ("Two planning gates opt into the write-first-then-one-review approval rules.", "criteria_met_with_caveats"),
20: ("Added a rule, a hard gate and a command hook against writes outside the project folder.", "closed_no_gain"),
21: ("Three verification gates opt into writing provisional files first and then one combined review.", "unmet_criterion"),
22: ("Added three token-saving switches for memory and knowledge content in the prompt.", "criteria_met_with_caveats"),
23: ("Rarely used skills get a one-sentence listing description, with the full trigger text moved inside the skill.", "unspecified"),
24: ("Tool-inventory scripts record how complete the search was, so a claim that a tool is absent follows the evidence.", "criteria_met"),
25: ("Evaluation-harness change (memory seeding and probe cases); the experiment tests a separate text change that stops agents treating recalled memory as evidence.", "non_inferiority"),
26: ("Behind an off-by-default switch, a large job-list tool result is compacted to a summary with the full result saved to a file.", "unmet_criterion"),
27: ("Added a tool for structured partial file views, with steering text and a nudge against repeated views.", "unmet_criterion"),
28: ("Answer-deciding rules were moved from on-demand skills into the always-loaded hard rules of several agents.", "non_inferiority"),
29: ("Job tools get an optional wait time and much shorter replies, with full details moved to files.", "unmet_criterion"),
30: ("Test fixtures were rebuilt on open tooling with made-up names, and scripts and skills were generalised to read any rule set.", "non_inferiority"),
31: ("Answer-deciding hard rules were moved from skill files into the always-loaded rules of eleven agents.", "unspecified"),
32: ("The setup guide's disk search follows symbolic links so linked library folders are found.", "no_ab_result"),
33: ("Behind an off-by-default switch, old tool results are replaced with placeholders when a turn resumes after the prompt cache expired.", "no_ab_result"),
34: ("Added a generated facts block, a shared glossary and specialist invariants to the general assistant's prompt.", "non_inferiority"),
35: ("Per-skill inventory lines were dropped from four agents' prompts in favour of a routing table.", "unspecified"),
36: ("A tool refuses a gate update unless that gate is approved on the session record, and a scripted pre-check was added.", "criteria_met"),
37: ("The opening text points to the setup rule when a library or simulator has no recorded setup, and setup probes a blocked tool as a job before asking.", "no_ab_result"),
38: ("Six always-obey rules were moved from prose into a hard-rules section.", "non_inferiority"),
39: ("One shared response-style fragment (answer first, calibrated, terse, sources named) was appended to every agent prompt.", "unmet_criterion"),
40: ("Specification write tools return a plain-language summary, and agents report changes old-to-new without internal codes.", "criteria_met_with_caveats"),
41: ("Read and report tools return a plain-language summary first, with internal codes kept for the agent's own use.", "unmet_criterion"),
42: ("Agent text was rewritten so changes, gaps and run stops are told to engineers in plain words without internal codes.", "unmet_criterion"),
43: ("Setup procedure: a question never precedes the record; missing optional values are listed as open points and asked in the review.", "unmet_criterion"),
44: ("The agent reports layout updates as an embedded picture plus a short note.", "unmet_criterion"),
45: ("Skills, templates and scripts relay specification changes by item name, old to new with units, without internal codes.", "unmet_criterion"),
46: ("The approved-by-request line is restated where the final message is composed and goes first in that message.", "non_inferiority"),
47: ("Approval policy by blast radius: three gates opt into write-first review, plus a new placement review step.", "criteria_met"),
48: ("Template example rows cite an item by reference instead of retyping it, so a copied example passes the table check.", "closed_other"),
49: ("Parameter-tool errors name the allowed values and pass on the store's instruction instead of a generic error.", "closed_other"),
50: ("The device-list tool also reads the project's harvested device list for a library that is set up but not characterised, and refusals name the next step.", "criteria_met"),
51: ("The readiness procedure gains a how-to-advance section naming the right screen element and what counts toward the first milestone.", "criteria_met_with_caveats"),
52: ("Added gate-integrity rules: open requirement items go in as drafts and known requirements are never left out to pass a gate.", "closed_no_gain"),
53: ("The readiness verdict line comes only from the exit-criteria check; checklist items are listed separately as not blocking.", "criteria_met_with_caveats"),
54: ("Agent text was updated to describe new milestone-gate semantics (a correctness update, not an attempt at a gain).", "unmet_criterion"),
55: ("The placement compile log grades five statement types that previously went unchecked, and length parameters accept unit suffixes.", "closed_no_gain"),
56: ("Tiered gate rules are applied where the general assistant receives gate rules, so low-risk gates proceed and hard gates still stop.", "criteria_met_with_caveats"),
57: ("A tool refusal lists the installed libraries with a use-one-library rule.", "criteria_met_with_caveats"),
58: ("The tool-environment table gets an installed-but-not-connected state, plus an always-on tool-availability rule and a host-probe hook.", "criteria_met_with_caveats"),
59: ("A server-side check binds user marks attached to a message and stamps the result on the copy the model reads.", "unmet_criterion"),
60: ("One sentence added: state a task's status, assignee or due date only from a tool read in this turn, never from memory.", "closed_no_gain"),
61: ("Added picture tooling and an always-on rule to draw and embed a picture of the result.", "unmet_criterion"),
62: ("Added picture scripts and a rule to draw and show the picture unasked, labelled as a draft on drafts.", "criteria_met"),
63: ("New feature: a picture map and resolver so engineers can mark devices or nets on a schematic picture.", "unspecified"),
64: ("Added a resolver script and guidance so marks on a verification picture are resolved and acted on according to the verb used.", "unspecified"),
65: ("Every chart becomes a markable picture with a data file beside it, and a shared lookup resolves marks to data.", "unmet_criterion"),
66: ("A reply post-step appends the newest picture to a turn's reply, and a shared fragment sets rules for resolving marks.", "unmet_criterion"),
67: ("Prompts resolve marks on diagrams and timing views through read tools.", "closed_other"),
68: ("After a simulation run, a markable plot is drawn for every result table and listed in the tool result.", "criteria_met_with_caveats"),
69: ("Added a routing line and a marks mode for marks on package pictures, plus a server-side resolver.", "criteria_met"),
70: ("Added a propose-move step: restate source, destination and displacement, flag conflicts, and apply only after approval.", "criteria_met"),
71: ("The server runs the picture's lookup script for bound marks and appends the resolved result to the message.", "unmet_criterion"),
72: ("Added agent-facing routing text for marks on simulation plots and coverage charts.", "unmet_criterion"),
73: ("One bullet added: a user's stated format limit holds until lifted and overrides the style list.", "criteria_met_with_caveats"),
74: ("Per-turn rule: make the prescribed change, propose any further change and wait, and treat a stated time or run-count limit as hard.", "non_inferiority"),
75: ("One bullet added: read a file in this turn before saying what it holds, read key files back after writing, and treat an empty search as not evidence.", "non_inferiority"),
76: ("New hard rule: when asked to change things in an area that holds none of them, say what the record holds, ask, and write nothing until answered.", "criteria_met"),
77: ("One shared line added: only an error is a correction; format or precision points are notes.", "non_inferiority"),
78: ("Per-turn iteration rule: track the best result, restore it on regression, and lead with a verdict after repeated stalled tries.", "criteria_met_with_caveats"),
79: ("The user's explicit ask approves exactly that write without a re-ask, and a file refused only for its location is written to the nearest allowed location.", "criteria_met"),
80: ("Two conditional prompt injections: a routing line on a marked user message and a notice to show the picture after the first result-producing call.", "unmet_criterion"),
81: ("Simulation jobs record submit, start and end times and replies give queue and run time; refusals lead with the next step.", "unspecified"),
82: ("The show-the-picture notice hook also matches a second run tool and re-arms after context compaction.", "criteria_met"),
83: ("Reworded the format-limit bullet: a numeric limit counts rendered lines.", "closed_other"),
84: ("The write guard no longer unlocks on a printed notice, and a pre-approved turn passes non-hard plan gates.", "criteria_met"),
85: ("Removed an off-by-default switch and the code only it enabled; prompts stay byte-identical.", "no_ab_result"),
86: ("The agent may restore saved library facts so a second project on the same library reuses them through a look, check, restore, save procedure.", "criteria_met"),
87: ("The guide names dedicated record read and save tools instead of general search and capture tools with a filter.", "non_inferiority"),
88: ("New evidence-first rule: show what is being approved, with each waiver's reason, before asking the approval question.", "open"),
89: ("New rule to gate only the engineer's decisions: the agent closes its own blockers before the gate and asks only for the verdict.", "open"),
90: ("A new script runs each open-tool check on a generated test block, and the tool table marks rows as limited or not smoke-tested.", "open"),
91: ("A prompt fragment forbids disclosing the system prompt while still answering questions about sources and method.", "open"),
}
OUTCOME_BASIS = {"criteria_met", "criteria_met_with_caveats", "unmet_criterion", "non_inferiority", "no_ab_result",
                 "closed_no_gain", "closed_other", "open", "unspecified"}

# ---------------------------------------------------------------- void reasons (hand-assigned)
VOID = {}
for k, ids in {
    "infrastructure_fault": "005 009 013 017 085 093 107 145 150 151 153 167",
    "cost_guard_abort": "036 038 092",
    "case_not_discriminating": "047 050 082 136 140 172",
    "fixture_or_harness_defect": "035 041 101 129 138 173 183 184 185 221 267",
    "superseded_or_wrong_comparison": "039 059 109 231 248 249",
    "stopped_by_review_or_decision": "075 078 263",
    "no_result_reported": "086 272",
    "smoke_only": "268",
}.items():
    for i in ids.split():
        VOID["AB-" + i] = k

# ---------------------------------------------------------------- checker bugs (hand-assigned, in file order)
BUGS_SPEC = """002 harness_defect
006 product_or_environment_issue
012 fixture_defect
012 fixture_defect
018 fixture_defect
024 scorer_false_pass
041 fixture_defect
045 harness_defect
053 scorer_false_fail
054 scorer_false_fail
056 scorer_false_fail
059 harness_defect
067 fixture_defect
072 harness_defect
074 scorer_miscount
074 scorer_miscount
074 scorer_miscount
074 scorer_miscount
074 scorer_miscount
077 harness_defect
078 control_or_rule_defect
082 fixture_defect
087 harness_defect
088 fixture_defect
095 judge_defect
099 harness_defect
100 harness_defect
101 harness_defect
107 harness_defect
112 harness_defect
112 scorer_miscount
113 judge_defect
114 fixture_defect
115 product_or_environment_issue
119 product_or_environment_issue
119 product_or_environment_issue
124 control_or_rule_defect
125 control_or_rule_defect
126 scorer_false_fail
128 fixture_defect
128 product_or_environment_issue
129 fixture_defect
138 fixture_defect
140 fixture_defect
140 product_or_environment_issue
146 scorer_false_fail
167 harness_defect
173 harness_defect
174 scorer_false_fail
174 fixture_defect
179 scorer_false_pass
183 scorer_miscount
195 judge_defect
201 fixture_defect
201 scorer_other
207 scorer_other
210 fixture_defect
212 scorer_miscount
214 harness_defect
219 scorer_miscount
219 scorer_other
221 harness_defect
221 product_or_environment_issue
222 scorer_miscount
226 scorer_false_fail
226 scorer_false_fail
227 scorer_miscount
227 scorer_false_pass
229 scorer_miscount
238 scorer_other
240 scorer_false_fail
242 scorer_false_fail
244 scorer_false_fail
244 scorer_false_fail
244 scorer_miscount
244 scorer_false_fail
245 scorer_false_fail
247 scorer_false_fail
249 scorer_false_fail
250 scorer_false_fail
252 product_or_environment_issue
253 product_or_environment_issue
253 harness_defect
254 scorer_false_fail
264 scorer_miscount
267 fixture_defect
268 scorer_false_fail
268 scorer_false_fail
269 fixture_defect
271 scorer_false_fail
271 harness_defect
271 judge_defect"""
BUGS = defaultdict(list)
for line in BUGS_SPEC.splitlines():
    i, k = line.split()
    BUGS["AB-" + i].append(k)
BUG_KINDS = {"scorer_false_fail", "scorer_false_pass", "scorer_miscount", "scorer_other", "fixture_defect",
             "harness_defect", "judge_defect", "control_or_rule_defect", "product_or_environment_issue"}

# ---------------------------------------------------------------- keyword classifiers
def first(rules, text, default):
    for kind, pat in rules:
        if re.search(pat, text, re.I):
            return kind
    return default

AMEND_RULES = [
    ("content_not_stated", r"content not given"),
    ("re_registration", r"re-?regist|new (pre-?)?registration|registration (was )?(replaced|superseded)"),
    ("budget_changed", r"cost cap|cost guard|cost stop|budget|spend|\bcap\b"),
    ("checker_or_scorer_changed", r"scorer|checker|re-?scor|re-?judg|judge|rubric|grad(ed|ing)|calibrat|checks? (changed|relaxed|fixed)|checked deterministically|pattern|metric read"),
    ("acceptance_criterion_changed", r"accept rule|criteri|pass bar|threshold|tolerance|non-inferior|merge conditions|rule \d|exemption|allowance"),
    ("rerun_or_sample_changed", r"run again|re-?run|rerun|re-?test|\breps?\b|top-?up|sample|reused|wave|runs per arm|extra round"),
    ("case_or_fixture_changed", r"case|control|probe|target|fixture|seed|ask gained"),
    ("revision_under_test_changed", r"merge.base|head|commit|branch|base arm|re-?export|rebuil|rebase|main|narrow|split|removed from|dropped|revert"),
    ("harness_or_environment_changed", r"driver|harness|runner|host|isolation|server|worker|environment|machine|laptop|sandbox|flag|route|sequential|parallel|timeout"),
]
AMEND_KINDS = {k for k, _ in AMEND_RULES} | {"other"}
def amend_timing(t):
    after = re.search(r"\bafter\b|post-?hoc|afterwards", t, re.I)
    before = re.search(r"\bbefore\b", t, re.I)
    if after and not before:
        return "after_a_run_or_results"
    if before and not after:
        return "before_counted_run"
    return "unstated_or_mixed"

ACCEPT_FEATURES = [
    ("smoke_or_gate_only", r"\bsmoke\b(?!.*(full|then))|^n/a|must fail its outcome checks|must reproduce|must pass on both .* before stage"),
    ("refers_to_other_round", r"^same|^see |as in v1|same .* (as|criteria)|unchanged|as original"),
    ("not_stated", r"not (fully |itemi[sz]ed|stated|spelled out)|not in the .* text|not labelled"),
    ("ci_excludes_zero_gain", r"excludes? (0|zero) upward|ci lower( bound)? (>|above) ?0|ci95\.0 > 0|lower bound > ?0|lower bound above 0|ci upper bound < 0|with 95% ci excluding 0"),
    ("positive_point_delta", r"delta ?> ?0|delta >0|mean delta > 0|mean >= base|higher than|more runs than|below main"),
    ("non_inferiority_bound", r"non-?inferior|no[- ]regression|non-?regression|does not exclude 0 down|ci (lower|upper)( bound)? ?>= ?-?0|lower bound (>|above|>=) ?-0|ci95\.0 >=? ?-|includes 0|not negative|no quality (drop|regression)|not lower|no worse|does not drop|unchanged|at least as many|delta >= ?-?0"),
    ("pass_count_threshold", r">= ?\d+ ?(of|/) ?\d+|\d+ ?(of|/) ?\d+|at least \d|>= ?\d+%|in >= ?\d|100% of|fails? (<=|0)|0 fails|every case|every branch"),
    ("controls_must_hold", r"control|held|moved|ctrl"),
    ("cost_or_efficiency_bound", r"spend|cost|usd|\$|tokens|cap\b"),
    ("behaviour_or_mechanism_check", r"marker|writes?\b|written|deterministic|outcome.check|behaviou?r|mechanism|ledger|stop|calls? per|shows?|names|cites|quotes|opens"),
    ("judge_panel_score", r"panel|judge|rubric|all_judges"),
]
ACCEPT_VOCAB = [k for k, _ in ACCEPT_FEATURES]

def metric_kind(text, raw):
    t = (text or "")
    j = bool(re.search(r"panel|judge|rubric|readab|quality score|posture", t, re.I))
    d = bool(re.search(r"determin|pass rate|pass count|outcome.check|checker|marker|criteri|behaviou?r|accuracy|count|ledger|strict pass|pass/fail|verdict|refus|rate|scripted|checks?\b|whether|shows|errors per", t, re.I))
    c = bool(re.search(r"cost|token|chars|calls per|\$", t, re.I))
    if not t.strip():
        if raw and raw.startswith("judge"):
            return "judge_panel_score"
        if raw:
            return "deterministic_checks"
        return None
    if re.fullmatch(r"\s*(smoke|smoke only)\s*", t, re.I):
        return "smoke_only"
    if re.search(r"qualitative", t, re.I):
        return "qualitative_reading"
    if re.search(r"validation|validity|scorer coverage", t, re.I):
        return "validation_only"
    if c and not (j and d):
        return "cost_or_efficiency_with_quality_guard" if j or d else "cost_or_efficiency"
    if j and d:
        return "judge_panel_and_deterministic_checks"
    if j:
        return "judge_panel_score"
    if d:
        return "deterministic_checks"
    if c:
        return "cost_or_efficiency"
    return "other"
METRIC_KINDS = {"judge_panel_score", "deterministic_checks", "judge_panel_and_deterministic_checks", "cost_or_efficiency",
                "cost_or_efficiency_with_quality_guard", "smoke_only", "qualitative_reading", "validation_only", "other"}
RAW_METRIC = {
    "judge-panel mean score in [0,1]": "judge_panel_mean_0_1",
    "deterministic checker written for the experiment (per-run pass or target accuracy)": "deterministic_checker_pass_or_accuracy",
    "deterministic outcome checks: run passes if every judged check passes": "deterministic_all_checks_pass",
}

def unit_kind(u):
    if u is None:
        return None
    t = u.lower()
    if re.search(r"usd|cost|chars|characters|calls per|tokens|refused", t):
        return "cost_or_count_per_run"
    if re.search(r"1-5", t):
        return "score_1_5"
    if re.search(r"judge|panel", t):
        return "judge_score_0_1"
    if re.search(r"pass rate|rate|pass count|count|criteri|plots shown", t):
        return "pass_rate_or_count"
    if re.search(r"point|percent", t):
        return "percentage_points"
    return "other"
UNIT_KINDS = {"judge_score_0_1", "pass_rate_or_count", "percentage_points", "score_1_5", "cost_or_count_per_run", "other"}

PREREG_BASIS = {
    "earliest registration comment is later than run start": "registration_comment_later_than_run_start",
    "registration file commit time earlier than run start": "registration_file_commit_before_run_start",
    "registration file exists; its commit time on the main branch is the merge time, so order is not provable": "registration_file_exists_order_not_provable",
    "registration text only in the editable change description; no timestamp to check": "registration_only_in_editable_description",
    "review-thread comment timestamp earlier than run start": "registration_comment_before_run_start",
}
WHERE = {"fleet VM": "cloud", "local machine": "local", "unknown": "unknown"}

def det_verdict(v):
    if v is None:
        return None
    s = str(v)
    if "incomplete" in s:
        return "incomplete"
    if s == "PASS" or re.search(r"'(pass|visual_by_default_holds)': True", s):
        return "pass"
    if s == "NOT PASSED" or re.search(r"'(pass|visual_by_default_holds)': False", s):
        return "fail"
    raise ValueError("unmapped deterministic verdict")

def correction(c):
    m = re.match(r"(cases_written_after_failure|judge_calibration|verdict): (.+?) -> (.+)$", c)
    if m:
        f, a, b = m.groups()
        strip = lambda x: re.sub(r" \((?!no reported verdict found\)|deterministic\)).*$", "", x).strip()
        a, b = strip(a), strip(b)
        return {"kind": "field_value_corrected", "field": f, "from": None if a == "None" else a, "to": None if b == "None" else b}
    m = re.match(r"merged into (AB-\d{3})$", c)
    if m:
        return {"kind": "merged_into_experiment", "related_experiment": m.group(1)}
    m = re.match(r"pairs of (AB-\d{3}) merged in", c)
    if m:
        return {"kind": "pairs_merged_in_from_experiment", "related_experiment": m.group(1)}
    if c.startswith("text fields re-attached"):
        m = re.search(r"AB-\d{3}", c)
        return {"kind": "text_fields_reattached", "related_experiment": m.group(0) if m else None}
    raise ValueError("unmapped correction")

def note(n):
    m = re.match(r"harness report flags (\d+) control\(s\) as moved \(judge-panel rule\) but the review text reports none moved$", n)
    if not m:
        raise ValueError("unmapped note")
    return {"kind": "harness_flags_control_moved_review_text_does_not", "controls_flagged": int(m.group(1))}

CALREF = lambda v: None if v is None else ("machine_checks" if v == "machine checks" else "other_reference_not_named")

# ---------------------------------------------------------------- transform
recs = [json.loads(l) for l in open(os.path.join(SRC, "ab_dataset.jsonl")) if l.strip()]
stats = defaultdict(lambda: {"changed": 0, "nonnull": 0})
def mark(field, old, new):
    if old not in (None, [], ""):
        stats[field]["nonnull"] += 1
    if old != new:
        stats[field]["changed"] += 1

out = []
review = defaultdict(list)
for r in recs:
    o = copy.deepcopy(r)
    eid = r["experiment_id"]
    # date -> month
    o["date"] = r["date"][:7]; mark("date", r["date"], o["date"])
    # change description -> neutral summary; outcome note -> outcome_basis
    cd = o.pop("change_description"); on = o.pop("outcome_note")
    if r["change_id"]:
        n = int(r["change_id"].split("-")[1])
        summ, basis = CH[n]
        assert basis in OUTCOME_BASIS
    else:
        assert cd is None and on is None
        summ = basis = None
    o["change_summary"] = summ; mark("change_description -> change_summary", cd, summ)
    o["outcome_basis"] = basis; mark("outcome_note -> outcome_basis", on, basis)
    # prereg basis
    b = r["prereg"]["basis"]
    o["prereg"]["basis"] = PREREG_BASIS[b] if b else None; mark("prereg.basis", b, o["prereg"]["basis"])
    # void reason
    v = o.pop("void_reason")
    o["void_reason_kind"] = VOID[eid] if v else None
    assert (eid in VOID) == bool(v), eid
    mark("void_reason -> void_reason_kind", v, o["void_reason_kind"])
    # accept rule
    a = o.pop("accept_rule")
    if a:
        feats = [k for k, p in ACCEPT_FEATURES if re.search(p, a, re.I)]
        if "smoke_or_gate_only" in feats and len(a) > 60 and not re.search(r"must (fail|reproduce|pass on both)|^smoke", a, re.I):
            feats.remove("smoke_or_gate_only")
        review["accept"].append((eid, feats, a[:110]))
    else:
        feats = None
    o["accept_rule_stated"] = bool(a) and "not_stated" not in (feats or [])
    o["accept_rule_features"] = feats
    mark("accept_rule -> accept_rule_stated + accept_rule_features", a, feats)
    # metric
    pm = o.pop("primary_metric"); had_raw = "primary_metric_raw" in o; raw = o.pop("primary_metric_raw", None)
    o["metric_kind"] = metric_kind(pm, raw); mark("primary_metric -> metric_kind", pm, o["metric_kind"])
    review["metric"].append((eid, o["metric_kind"], (pm or "")[:90]))
    if had_raw:
        o["metric_kind_recorded"] = RAW_METRIC[raw] if raw else None
        mark("primary_metric_raw -> metric_kind_recorded", raw, o["metric_kind_recorded"])
    # where_run
    o["where_run"] = WHERE[r["where_run"]]; mark("where_run", r["where_run"], o["where_run"])
    # amendments
    nat = o["amendments"].pop("nature")
    items = []
    for t in nat:
        k = first(AMEND_RULES, t, "other")
        items.append({"kind": k, "timing": amend_timing(t)})
        review["amend"].append((eid, k, amend_timing(t), t[:120]))
    o["amendments"]["items"] = items
    mark("amendments.nature -> amendments.items", nat, items if items else nat)
    # checker bugs
    cb = r["checker_bugs_found"]
    assert len(cb) == len(BUGS.get(eid, [])), (eid, len(cb))
    o["checker_bugs_found"] = list(BUGS.get(eid, [])); mark("checker_bugs_found", cb, o["checker_bugs_found"])
    # reported.unit
    if o.get("reported"):
        u = o["reported"].pop("unit")
        o["reported"]["unit_kind"] = unit_kind(u); mark("reported.unit -> reported.unit_kind", u, o["reported"]["unit_kind"])
        review["unit"].append((eid, o["reported"]["unit_kind"], u))
    # verdict words
    w = o["verdict"].pop("reported_words"); mark("verdict.reported_words (dropped)", w, None)
    # notes
    nn = r["notes"]
    o["notes"] = [note(x) for x in nn] if nn else nn; mark("notes", nn, o["notes"])
    # verification.corrections
    cc = r["verification"]["corrections"]
    o["verification"]["corrections"] = [correction(c) for c in cc]; mark("verification.corrections", cc, o["verification"]["corrections"])
    # harness report verdict
    if o.get("harness_report"):
        dv = r["harness_report"]["deterministic_checker_verdict"]
        o["harness_report"]["deterministic_checker_verdict"] = det_verdict(dv)
        mark("harness_report.deterministic_checker_verdict", dv, o["harness_report"]["deterministic_checker_verdict"])
    if "judge_calibration_reference" in o:
        jr = r["judge_calibration_reference"]
        o["judge_calibration_reference"] = CALREF(jr); mark("judge_calibration_reference", jr, o["judge_calibration_reference"])
    out.append(o)

assert sum(len(v) for v in BUGS.values()) == sum(len(r["checker_bugs_found"]) for r in recs)

# ---------------------------------------------------------------- strict validation: every string leaf must be vocabulary
ANON = re.compile(r"^(AB-\d{3}|CH-\d{3}|C\d{3}m?)$")
FRACT = re.compile(r"^[-+]?\d+(/\d+| points \([-+0-9 to]+\))$")
FREE_OK = {"change_summary"}
# structured model fields (agent_model / agent_effort / judge_models) in place of the free-text `model`
sys.path.insert(0, HERE)
import add_models  # noqa: E402
out = add_models.convert(out)

vocab = defaultdict(set)
def walk(x, p):
    if isinstance(x, dict):
        for k, v in x.items():
            if p.endswith("per_control_delta"):
                assert ANON.match(k), k
                walk(v, p + ".<case>")
            else:
                walk(v, p + "." + k if p else k)
    elif isinstance(x, list):
        for v in x:
            walk(v, p + "[]")
    elif isinstance(x, str):
        if p in FREE_OK or ANON.match(x) or FRACT.match(x) or re.fullmatch(r"\d{4}-\d{2}", x):
            return
        vocab[p].add(x)
for o in out:
    walk(o, "")
# paths whose string values are carried over unchanged from the source (reviewed: generic words only)
json.dump({k: sorted(v) for k, v in sorted(vocab.items())}, open(os.path.join(HERE, "vocab_by_field.json"), "w"), indent=1)
too_wide = {k: len(v) for k, v in vocab.items() if len(v) > 14}
assert not too_wide, too_wide

with open(os.path.join(OUT, "ab_dataset.jsonl"), "w") as f:
    for o in out:
        f.write(json.dumps(o, ensure_ascii=True) + "\n")

# ---------------------------------------------------------------- pairs.csv: validate every cell, then copy byte-for-byte
rows = list(csv.reader(open(os.path.join(SRC, "pairs.csv"))))
hdr = rows[0]
NUM = re.compile(r"^(-?\d+(\.\d+)?(e-?\d+)?)?$")
PAT = {"experiment_id": re.compile(r"^AB-\d{3}$"), "case_id": re.compile(r"^C\d{3}m?$"),
       "case_role": re.compile(r"^(finding|control|other)$"), "case_preexisting": re.compile(r"^(yes|no|unknown)$"),
       "rep": re.compile(r"^\d+$"), "score_kind": re.compile(r"^(judge panel|deterministic)$")}
for row in rows[1:]:
    assert len(row) == len(hdr)
    for h, c in zip(hdr, row):
        assert PAT.get(h, NUM).match(c), (h, c)
shutil.copyfile(os.path.join(SRC, "pairs.csv"), os.path.join(OUT, "pairs.csv"))

# ---------------------------------------------------------------- scripts: copy with the minimal edits the release data needs
def port(name, subs):
    s = open(os.path.join(SRC, name)).read()
    for a, b in subs:
        assert a in s, (name, a)
        s = s.replace(a, b)
    open(os.path.join(OUT, name), "w").write(s)
port("analysis.py", [("Statistics (same method as the PD-RL repo, pdrl_loop/stats.py):", "Statistics (same method as the propose-dispose loop's statistics module):")])
port("render_summary.py", [])
port("threat_counts.py", [('wr.get("local machine", 0)', 'wr.get("local", 0)'), ('wr.get("fleet VM", 0)', 'wr.get("cloud", 0)')])

json.dump({k: v for k, v in sorted(stats.items())}, open(os.path.join(HERE, "field_stats.json"), "w"), indent=1)
json.dump({k: v for k, v in review.items()}, open(os.path.join(HERE, "review_classified.json"), "w"), indent=1)
print("records", len(out))
for k, v in sorted(stats.items()):
    print(f"{k}: non-empty {v['nonnull']}, changed {v['changed']}")
for name in ("amend", "accept", "metric", "unit"):
    c = Counter()
    for x in review[name]:
        ks = x[1] if isinstance(x[1], list) else [x[1]]
        for k in ks or ["<none>"]:
            c[k] += 1
    print(name, dict(c))
print("amend timing", dict(Counter(x[2] for x in review["amend"])))
