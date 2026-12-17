"""Brute-force check of the composed recurrence behind the bound implied by [11] (README.md, Results and Scope),
for the load model without side dimensions: with g(X, st) the single minimal state of Reach(X from st) (Lemma 8(b)),
  g(X, st) = min over i in X of step(g(X - i, st), i)                      (one-item recurrence)
  g(X, st) = min over |Y| = p of g(X \\ Y, g(Y, st))  for every p             (composition, Lemma 8(c))
from EVERY start state (j, l) with 0 <= l <= C_j, also states that no run reaches (the table of the bound implied by
[11] is indexed by all of them, including the closed-bin states (j, C_j) of Lemma 9). step is next fit with skips."""
import itertools, random, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check_load as cl

def g(I, X, st):
    M = cl.mins(cl.reach(I, X, st)); assert len(M) <= 1
    return min(M) if M else None

def step(I, st, i):
    M = cl.mins(I.step(st, i)); return min(M) if M else None

def run(trials, seed):
    rng = random.Random(seed); cnt = 0
    while cnt < trials:
        I = cl.instance(rng)
        if I.e: continue
        U = list(range(I.n))
        states = [(0, 0, ())] + [(j, l, ()) for j in range(1, I.K + 1) for l in range(I.C[j] + 1)]
        for st in rng.sample(states, min(6, len(states))):
            X = [i for i in U if rng.random() < .85]; tgt = g(I, X, st)
            if X:
                c = []
                for i in X:
                    q = g(I, [x for x in X if x != i], st)
                    v = step(I, q, i) if q is not None else None
                    if v is not None: c.append(v)
                assert (min(c) if c else None) == tgt, "one-item recurrence"
            for p in range(len(X) + 1):
                c = []
                for Y in itertools.combinations(X, p):
                    q = g(I, list(Y), st)
                    v = g(I, [x for x in X if x not in Y], q) if q is not None else None
                    if v is not None: c.append(v)
                assert (min(c) if c else None) == tgt, ("composition", p)
            cnt += 1
    return cnt

if __name__ == "__main__":
    t = run(int(sys.argv[1]) if len(sys.argv) > 1 else 1000, 3)
    print(f"ok: {t} (instance, start state, set) triples, start states drawn from all (j, l), every split size")
