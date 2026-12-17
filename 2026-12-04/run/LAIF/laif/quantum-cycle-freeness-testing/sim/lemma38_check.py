"""Check of Lemma 3.8 of [5] (README references) as used in Theorem 3: W_F(M, l) = l^beta(F) B_F / D_q for colored patterns
with several components (3 colours, each a partial matching), which sim/mobius_patterns.py (c) does not reach.
 (1) W_F is built symbolically over set partitions of the components (a falling factorial of l for distinct blocks);
 (2) it is compared with brute-force enumeration of block assignments at three numeric (M, l);
 (3) the multiplicity of l in the reduced numerator is asserted >= beta(F) (and its equality is counted), and no
     denominator factor vanishes at l = 0.
Random patterns with at most 6 vertices only; this is a numerical check of the stated lemma, not a proof."""
import itertools, random
from fractions import Fraction
import sympy as sp
import networkx as nx

M, L = sp.symbols("M l")


def set_partitions(xs):
    if not xs:
        yield []
        return
    a, rest = xs[0], xs[1:]
    for p in set_partitions(rest):
        yield [[a]] + p
        for i in range(len(p)):
            yield p[:i] + [[a] + p[i]] + p[i + 1:]


def comps(vs, es):
    g = nx.MultiGraph(); g.add_nodes_from(vs); g.add_edges_from((u, v) for (u, v), _ in es)
    return [sorted(c) for c in nx.connected_components(g)]


def beta(vs, es):
    return len(es) - len(vs) + len(comps(vs, es))


def R(r):
    return sp.prod([L / (M - (2 * a - 1) * L) for a in range(1, r + 1)])


def W_sym(vs, es):
    cs = comps(vs, es)
    tot = 0
    for part in set_partitions(list(range(len(cs)))):
        k = len(part)
        fall = sp.prod([L - i for i in range(k)])
        term = fall / L ** len(vs)
        for cls in part:
            cv = set().union(*[cs[i] for i in cls])
            for j in range(3):
                term *= R(sum(1 for (u, v), jj in es if jj == j and u in cv))
        tot += term
    return sp.factor(sp.together(tot))


def W_brute(vs, es, Mv, lv):
    s = Mv // lv; tot = Fraction(0)
    for bl in itertools.product(range(lv), repeat=len(vs)):
        b = dict(zip(vs, bl))
        if any(b[u] != b[v] for (u, v), _ in es):
            continue
        p = Fraction(1, lv ** len(vs))
        for blk in range(lv):
            for j in range(3):
                r = sum(1 for (u, v), jj in es if jj == j and b[u] == blk)
                for a in range(1, r + 1):
                    p *= Fraction(1, s - 2 * a + 1)
        tot += p
    return tot


def random_pattern(rng, nv):
    vs = list(range(nv)); es = []
    for j in range(3):
        free = vs[:]; rng.shuffle(free)
        for i in range(0, len(free) - 1, 2):
            if rng.random() < 0.45:
                es.append(((free[i], free[i + 1]), j))
    used = sorted({x for (u, v), _ in es for x in (u, v)})
    return used, es


rng = random.Random(3); n_checked = 0; tight = 0
for trial in range(160):
    vs, es = random_pattern(rng, rng.choice([4, 5, 6]))
    if not es:
        continue
    W = W_sym(vs, es)
    num, den = sp.fraction(W)
    for Mv, lv in [(24, 2), (24, 3), (36, 4)]:
        assert Fraction(str(W.subs({M: Mv, L: lv}))) == W_brute(vs, es, Mv, lv), (vs, es)
    mult = 0
    pn = sp.Poly(num, L)
    while pn.eval(0) == 0:
        pn = sp.Poly(sp.cancel(pn.as_expr() / L), L); mult += 1
    assert sp.Poly(den, L).eval(0) != 0
    b = beta(vs, es)
    assert mult >= b, (vs, es, mult, b)
    tight += (mult == b); n_checked += 1
print(f"Lemma 3.8: {n_checked} random patterns (<= 6 vertices, 3 colours, multi-component allowed): "
      f"brute force agrees, l-multiplicity >= beta in all, = beta in {tight}")
