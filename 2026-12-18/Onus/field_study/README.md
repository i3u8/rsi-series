# Field study: regenerating the paper's field-study numbers

`reproduce.sh` regenerates every field-study macro, table and figure block of the paper from inputs
that survive, with no model call, network or VM (about 6 minutes). Its output `macros_paper.tex`
matches the paper's macro block exactly (216 macros).

The inputs are internal run data and are never committed (see `CONTRIBUTING.md`). Point the script at
them with `FS_DATA`, `FS_RUN_ROOT`, `FS_ORIG_REPO`, `FS_PRODUCT_REPO` and `FS_PAPER_MACROS`; the header
of `reproduce.sh` lists what each holds. Output goes to `FS_OUT` (default `field_study/out/`, ignored).

- `pipeline/`: the dataset builder, verification step, analysis, threat counts and rule variants.
- `tools/`: re-keying of the verification inputs, macro, table and figure builders, the worked
  example, and the per-experiment check against the original table (step 9).

## Dataset definition

# Rescoped field-study dataset (2026-12-13)

**Paragraph the paper can cite.** The field study is restricted to experiments whose inputs still exist. A *raw* experiment has its per-run records on disk: the 4 surviving local run folders, the fleet runs (`~/pdrl-runs`, 80 folders), and 4 local folders rebuilt verbatim from the run reports posted in their change reviews (validated: the loader gives identical records from the rebuilt and the real file on all 8 surviving local folders). A *reported-only* experiment has no per-run records; its outcome is the one written in the change-review text, read into a fixed schema with a verbatim quote per number. The 65 local run folders that were deleted are not data: they are listed (`run/lost_dirs.json`) and are not candidates. The builder's inclusion rules are applied unchanged (completed, not void, at least two repetitions per arm, a paired base-vs-changed run, linked to a change), followed by the 2026-11-18 verification pass re-keyed to stable keys (change number plus run folder, or change number plus extraction index). Of **262** candidates, **126** experiments on **78** changes are included: **33 raw** (487 base/changed pair records, 454 of them with both scores) and **93 reported-only**. For 47 of the 93 reported-only experiments, the same change also had a local run folder that was lost. Those experiments had raw data in the original analysis and are now counted from their review text.

## Counts, and how they relate to the original 130

| | original paper | rescoped | why it moved |
|---|---|---|---|
| candidates | 272 | 262 | 65 lost folders are no longer candidates. Their review-text entries (one per experiment) are now candidates instead. |
| included before verification | 134 | 130 | |
| included | 130 | 126 | 4 leg experiments merged into their parents (same as the original pass) |
| raw | 83 | 33 | 50 raw experiments lost their run folder |
| reported-only | 47 | 93 | 46 reported-only experiments from changes that lost no folder, plus 47 from changes that lost one |
| raw pairs (pairs.csv) | 1,090 | 487 | |

The prior rebuild's "130 included" matched the paper only because reported-only entries took the place of lost raw ones. Total: 37 raw + 93 reported = 130 before the verification pass. The honest split is the one above.

## Verification pass, re-keyed (tools/rekey.py, pipeline/INTERNAL_apply_verification.py)

- The original ids (AB-nnn) were rank numbers over 272 sorted candidates. They are mapped to stable keys, change by change, when a change has the same number of included experiments before and after (72 of 79 changes).
- The mapping is checked against independent anchors:
  - the hand-check sample's accept rule picks the same experiment in 33 of 33 decidable cases (34th: no claimed rule);
  - the verdict class agrees in 34 of 34;
  - every run id named verbatim in the hand-matching file points at the mapped fleet folder (8 of 8; one names its parent leg by launch time).
- Negative control: reversing the order inside each change drops the anchors to 18/34, 22/34 and 3/8.
- Matched: 123 of 134 verification entries (plus the AB-201 label entry). Dropped and counted:
  - 12 field re-extractions, from 7 changes whose experiment count changed;
  - 5 verdict corrections: 3 not matched, and 2 whose target raw run is now reported-only;
  - 0 of the 4 leg merges and 0 of the 2 label re-attachments.

## What is outside the dataset but still computed

| Item | Source | Note |
|---|---|---|
| Worked example (Fig. 1, Appendix A, `OLEx*`) | The gate-notice change's registration, round-1 report and retest report, committed on the product repo's main branch | Its run folders are lost, so it is a reported-only experiment in the dataset. Per-run pass is the reports' panel score >= 0.6, a stand-in for the lost deterministic checks. It reproduces all 18 original values. |
| Stage-0 headroom (`FSHead*`) | `stage0_headroom.md` per-case tables | The json and run folders are lost. Reproduces all 4 original values. |
| Agent model (`FSModel*`) | `report.json` meta of the surviving raw folders | |
| Hand-check tallies (`Ver*`) | `out/batch*.json` | Reproduces the original tallies exactly. |
| `PubAcDelta` | public PD-RL repo, `scripts/reproduce.sh check --only analogcoder` (18/18 PASS) | |
