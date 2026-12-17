"""Mutation tests for check_load.py (Lemmas 7 to 11 of README.md): each mutant breaks one ingredient (the side
check in the merge of Lemma 10, the threshold representation of Lemma 11, the free opening of a later bin) and
must be caught."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check_load as cl

def caught(trials=400, seed=5):
    try: cl.run(trials, seed); return False
    except AssertionError: return True

orig_merge, orig_rep, orig_step = cl.merge_ok, cl.rep, cl.Inst.step
# 1. merge without the side constraint
cl.merge_ok = lambda I, p, q: (p[0] < I.K + 1 - q[0]) or (p[0] == I.K + 1 - q[0] and p[1] + q[1] <= I.C[p[0]])
m1 = caught(); cl.merge_ok = orig_merge
# 2. frontier collapsed to one lexmin point (ignores side loads)
def rep1(I, F):
    if not F: return set()
    m = min(F, key=lambda p: (p[0], p[1])); return {(m[0], m[1], tuple(I.cs_max))}
cl.rep = rep1; m2 = caught(); cl.rep = orig_rep
# 3. a new bin may be opened only when the item does not fit (forced next fit) and only the first later bin
def step3(self, st, i):
    out = orig_step(self, st, i); join = {q for q in out if q[0] == st[0]}
    if join: return join
    return {min(out)} if out else set()
cl.Inst.step = step3; m3 = caught(); cl.Inst.step = orig_step
print("mutants caught:", m1, m2, m3); assert m1 and m2 and m3
