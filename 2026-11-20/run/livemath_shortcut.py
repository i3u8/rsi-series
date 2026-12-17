"""Count the 'stronger result can be proven' option in SkillOpt-Lite's LiveMath splits."""
import json, re, collections
D = "data/ablation_splits/livemathematicianbench/2-2-6_seed42"
PAT = re.compile(r"stronger result can be proven", re.I)
tot = collections.Counter()
for split in ("train", "val", "test"):
    items = json.load(open(f"{D}/{split}/items.json"))
    n = len(items); has = correct = 0
    for it in items:
        hit = [c for c in it["choices"] if PAT.search(c["text"])]
        if hit:
            has += 1
            if it["correct_choice"]["label"] == hit[0]["label"]:
                correct += 1
    tot.update(n=n, has=has, correct=correct)
    print(f"{split:5s} questions={n:3d}  with_option={has:3d}  option_is_answer={correct:3d}")
print(f"total questions={tot['n']}  with_option={tot['has']}  option_is_answer={tot['correct']}")
# "always pick that option, else guess A" policy on test
items = json.load(open(f"{D}/test/items.json"))
hit_n = sum(1 for it in items if any(PAT.search(c["text"]) for c in it["choices"]))
print(f"test: rule 'pick the stronger-result option when present' answers {hit_n}/{len(items)} = {hit_n/len(items):.1%} correct without reading the math")
ex = next(it for it in items if any(PAT.search(c["text"]) for c in it["choices"]))
print("example id:", ex["id"], "paper:", ex["paper_link"])
for c in ex["choices"]:
    print(f"  {c['label']}: {c['text'][:90]!r}")
print("  correct:", ex["correct_choice"]["label"])
