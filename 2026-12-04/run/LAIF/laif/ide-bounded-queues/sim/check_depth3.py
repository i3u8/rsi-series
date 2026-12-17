"""Theorems 6c and 6d (PROOFS.md, Sections 14 and 15): trees of depth 3, simple leaves and queue-capable segments,
strictly loose queue-capable segments, u = kappa; class 6c (one queue-capable segment per route) and class 6d
(two queue-capable segments on some route, strict (B') and condition (C): lam pi_max < 1). Exact simulation from
the empty network. Constants: abar_v (rate bound at node v), queue-capable segments (c < abar at their start),
route constants beta_k, e_k, node constants b_w, E_w, Lipschitz constant rho, S = sum of root beta, C = sum beta e.
  (N*)  every inner node w:   l_w + th - A_w/b_w            has drawdown <= E_w     (A_w = cumulative arrivals)
  (R*)  every segment k:      R_k + th - X_k/beta_k         has drawdown <= e_k     (R_k = label_k + l_{w_k})
  (Ab)  every phase start b:  kappa (b - y) <= S (A(b) + b - y - l_s(y)) + C  for all y <= b,
        A(b) := max_{th <= b} (l_s(th) + th) - b
  (W*)  every queue-capable q, every arrival time tau at w_q (phase midpoints), y_s = entry time at s of that flow:
        l_{w_q}(tau) <= l_s(y_s) + (rho - 1)(tau - y_s)
  (TT)  same tau:  gap := (tau - y_s) - l_s(y_s) <= rho (y_q - y_s)  (y_q = entry time into q), all trees;
        in class Q (q the only queue-capable segment on its route) y_q - y_s = H_q, the transit time above q.
  (TT*) same tau: tau - y_s <= pi (l_s(y_s) + rho H_dl), pi = prod over queue-capable sigma above q of (1 + rho_{w_sigma}),
        H_dl = transit time of the delay lines above q; if lam pi < 1 (lam = 1 - kappa/S), also
        l_s(y_s) <= (A(b) + C/S + lam (b - tau) + lam pi rho H_dl)/(1 - lam pi) at the first phase start b >= tau;
  (OLB) queue-capable u with b_w < c_u, every phase start b: Psi_u(b) <= c_u T_u + abar (T_u + (b_w A_w + C_w)/(c_u - b_w)),
        A_w = min over children k of w_u of R_k(b) + e_k, C_w = sum of beta_k e_k (Lemma OLB);
Usage: check_depth3.py seed N T   (N trees of each class)"""
import sys, random, bisect
from fractions import Fraction as F
from check_tree import info, edges_of, rand_tree
from check_depth2 import simple, interp, run


def consts(tree):
    c, kids, cut, kappa = info(tree)
    n = len(tree)
    T = [sum(F(t) for t, _ in p) for _, _, p in tree]
    par = {m: next((k for k in range(n) if tree[k][1] == tree[m][0]), None) for m in range(n)}
    abar, qc = {}, {}
    def down(m):
        a = kappa if par[m] is None else min(c[par[m]], abar[par[m]])   # rate bound at the start node of m
        abar[m] = a
        qc[m] = tree[m][1] != "t" and c[m] < a
        for k in kids[m]: down(k)
    for m in range(n):
        if par[m] is None: down(m)
    beta, e, bw, Ew, rho, okB = {}, {}, {}, {}, {}, True
    def up(m):
        nonlocal okB
        if tree[m][1] == "t":
            beta[m], e[m] = c[m], F(0)
            rho[m] = max(F(0), abar[m] / c[m] - 1)
            return
        for k in kids[m]: up(k)
        b = sum(beta[k] for k in kids[m]); E = 2 * max(e[k] for k in kids[m])
        bw[m], Ew[m] = b, E
        rw = max(rho[k] for k in kids[m])
        if qc[m]:
            if b > c[m]: okB = False
            g = c[m] / abar[m]
            beta[m] = 1 / (1 / c[m] + g * (1 / b - 1 / c[m]))
            e[m] = c[m] * T[m] / b + E
            rho[m] = max(F(0), abar[m] / c[m] - 1) + rw
        else:
            beta[m] = b
            e[m] = abar[m] * T[m] / b + E
            rho[m] = rw
    roots = [m for m in range(n) if par[m] is None]
    for m in roots: up(m)
    S = sum(beta[m] for m in roots); C = sum(beta[m] * e[m] for m in roots)
    rhobar = max(rho[m] for m in roots)
    def nq(m):  # number of queue-capable segments on the route from s to the end of m
        return (1 if qc[m] else 0) + (nq(par[m]) if par[m] is not None else 0)
    inQ = all(nq(m) <= 1 for m in range(n))
    return dict(c=c, kids=kids, kappa=kappa, T=T, par=par, abar=abar, qc=qc, beta=beta, e=e, bw=bw, Ew=Ew,
                S=S, C=C, rho=rhobar, rhoseg=rho, okB=okB, inQ=inQ, nq=nq, roots=roots)


def drawdown(vals):
    best, hi = F(0), None
    for v in vals:
        hi = v if hi is None else max(hi, v)
        best = max(best, hi - v)
    return best


def make_Q(tree):
    """raise every edge of an inner segment below a queue-capable one to the rate bound at its start,
    so that it is a delay line and every route has at most one queue-capable segment."""
    for _ in range(len(tree)):
        K = consts(tree)
        bad = [m for m in range(len(tree)) if K["qc"][m] and K["nq"](m) >= 2]
        if not bad: return tree
        m = bad[0]; a = K["abar"][m]
        tree = list(tree); s, w, p = tree[m]
        tree[m] = (s, w, [(t, max(F(nu), a)) for t, nu in p])
    return tree


def check(tree, T, tb, strict):
    K = consts(tree)
    assert not strict or in_class(K)[0] or in_class(K)[1], "tree outside the classes of Theorems 6c and 6d"
    c, kids, kappa, Tseg, par = K["c"], K["kids"], K["kappa"], K["T"], K["par"]
    n = len(tree)
    E, first, last = edges_of(tree)
    ts, lab, W, X, Ex = [], [], [[] for _ in range(n)], [[] for _ in range(n)], [[] for _ in range(n)]
    Xc, Ec = [F(0)] * n, [F(0)] * n
    q = [F(0)] * len(E)
    for th, th2, psi, x, exr, lb, Sm in run(tree, T, tb):
        ts.append(th); lab.append(lb)
        for m in range(n):
            W[m].append(sum(q[k] / E[k][3] for k in range(first[m], last[m] + 1)))
            X[m].append(Xc[m]); Ex[m].append(Ec[m])
            Xc[m] += (th2 - th) * x[m]; Ec[m] += (th2 - th) * exr[m]
        q = list(Sm.q)
    L = lambda i, v: F(0) if v == "t" else lab[i][v]
    tol = F(1, 10**9)
    rep = {"N": F(0), "N0": 0, "R": F(0), "R0": 0, "Ab": F(10**9), "W": F(-10**9), "TT": F(-10**9), "gap": F(-10**9), "drain": F(0), "TTq": F(0), "Nk": 0, "TTs": F(0), "Lc": F(0), "Lc_n": 0, "Lc_skip": 0, "TT2": F(0), "OLB": F(0), "OLB_n": 0, "OLB0": F(0), "Lc0": F(0)}
    inner = [m for m in range(n) if tree[m][1] != "t"]
    # (N*)
    for m in inner:
        w = tree[m][1]
        f = [L(i, w) + ts[i] - Ex[m][i] / K["bw"][m] for i in range(len(ts))]
        d = drawdown(f)
        rep["N"] = max(rep["N"], d / K["Ew"][m] if K["Ew"][m] else d)
        if d > tol: rep["N0"] += 1
        if strict: assert d <= K["Ew"][m] + tol, ("N*", m, float(d), float(K["Ew"][m]))
    for m in inner:   # report: Lemma N with the cut kappa_w in place of b_w
        w = tree[m][1]
        kw = info(tree)[2][m]
        f = [L(i, w) + ts[i] - Ex[m][i] / kw for i in range(len(ts))]
        if drawdown(f) > K["Ew"][m] + tol: rep["Nk"] += 1
    rep["G2raw"] = F(0)   # report: drawdown of Gamma_sigma = l_w + th - A_w/c_sigma for queue-capable sigma
    for m in inner:
        if K["qc"][m]:
            rep["G2raw"] = max(rep["G2raw"], drawdown([L(i, tree[m][1]) + ts[i] - Ex[m][i] / c[m] for i in range(len(ts))]))
    # (R*)
    for m in range(n):
        f = [Tseg[m] + W[m][i] + L(i, tree[m][1]) + ts[i] - X[m][i] / K["beta"][m] for i in range(len(ts))]
        d = drawdown(f)
        rep["R"] = max(rep["R"], d / K["e"][m] if K["e"][m] else (d if d > tol else F(0)))
        if d > tol: rep["R0"] += 1
        if strict: assert d <= K["e"][m] + tol, ("R*", m, float(d), float(K["e"][m]))
    # (Ab): h(y) = S (y + l_s(y)) - kappa y, prefix maximum <= S (A(b) + b) + C - kappa b
    S, C = K["S"], K["C"]
    hmax, pmax = None, None
    for i, b in enumerate(ts):
        ls = lab[i]["s"]
        h = S * (b + ls) - kappa * b
        hmax = h if hmax is None else max(hmax, h)
        pmax = ls + b if pmax is None else max(pmax, ls + b)
        A = pmax - b
        slack = S * (A + b) + C - kappa * b - hmax
        rep["Ab"] = min(rep["Ab"], slack)
        if strict: assert slack >= -tol, ("Ab", float(b), float(slack))
    # (W*), (TT): trace back from phase midpoints with an arrival at w_q
    arrive = {m: [ts[i] + Tseg[m] + W[m][i] for i in range(len(ts))] for m in range(n)}   # exit time of entry at ts[i]
    def entry(m, t):
        a = arrive[m]
        j = bisect.bisect_left(a, t)
        if j == 0: return ts[0]
        if j >= len(ts): return None
        if a[j] == a[j - 1]: return ts[j - 1]
        return ts[j - 1] + (t - a[j - 1]) * (ts[j] - ts[j - 1]) / (a[j] - a[j - 1])
    lsv = [lab[i]["s"] for i in range(len(ts))]
    pmx, cur = [], None                      # prefix max of l_s + th (piecewise linear: phase starts suffice)
    for i in range(len(ts)):
        cur = lsv[i] + ts[i] if cur is None else max(cur, lsv[i] + ts[i]); pmx.append(cur)
    rs = K["rhoseg"]
    lam = 1 - kappa / S
    # (OLB) queue-capable u with b_w < c_u: Psi_u(b) <= c_u T_u + abar (T_u + (b_w A_w + C_w)/(c_u - b_w)),
    #       A_w := min over children k of w_u of R_k(b) + e_k  (pin at w_u through any child route)
    for m in inner:
        if not K["qc"][m] or not K["okB"] or K["bw"][m] >= c[m]: continue
        bw = K["bw"][m]; Cw = sum(K["beta"][k] * K["e"][k] for k in kids[m])
        for i in range(len(ts)):
            Aw = min(Tseg[k] + W[k][i] + L(i, tree[k][1]) + K["e"][k] for k in kids[m])
            slack = K["abar"][m] * (Tseg[m] + (bw * Aw + Cw) / (c[m] - bw))
            psi = X[m][i] - Ex[m][i] - c[m] * Tseg[m]
            rep["OLB_n"] += 1
            rep["OLB"] = max(rep["OLB"], psi / slack)
            Aw0 = min(Tseg[k] + W[k][i] + L(i, tree[k][1]) for k in kids[m])     # report: without the error terms e_k, C_w
            rep["OLB0"] = max(rep["OLB0"], psi / (K["abar"][m] * (Tseg[m] + bw * Aw0 / (c[m] - bw))))
            if strict: assert psi <= slack + tol, ("OLB", m, float(ts[i]), float(psi), float(slack))
    rho = K["rho"]
    for m in inner:
        if not K["qc"][m]: continue
        H = F(0); p = par[m]
        while p is not None: H += Tseg[p]; p = par[p]
        wq = tree[m][1]
        lwq = [L(i, wq) for i in range(len(ts))]
        for i in range(len(ts) - 1):
            if Ex[m][i + 1] == Ex[m][i]: continue
            tau = (ts[i] + ts[i + 1]) / 2
            y = entry(m, tau); yq = y; k = par[m]
            while y is not None and k is not None:
                y = entry(k, y); k = par[k]
            if y is None or y < 0: continue
            ly = interp(ts, lsv, y)
            lw = interp(ts, lwq, tau)
            rw = lw - (ly + (rho - 1) * (tau - y))
            rep["W"] = max(rep["W"], rw)
            if strict: assert rw <= tol, ("W*", m, float(tau), float(rw))
            gap = (tau - y) - ly
            rep["drain"] = max(rep["drain"], tau - y)
            if K["nq"](m) == 1: rep["gap"] = max(rep["gap"], gap)
            if K["nq"](m) == 1:
                rep["TT"] = max(rep["TT"], gap - rho * H)
                if strict: assert gap <= rho * H + tol, ("TT", m, float(tau), float(gap), float(rho * H))
            else:
                rep["TTq"] = max(rep["TTq"], gap)
            if strict: assert gap <= rho * (yq - y) + tol, ("TT general", m, float(gap), float(rho * (yq - y)))
            pi, Hd, k = F(1), F(0), par[m]          # (TT*) tau - y_s <= pi (l_s(y_s) + rho H_dl)
            while k is not None:
                if K["qc"][k]: pi *= 1 + max(rs[j] for j in kids[k])
                else: Hd += Tseg[k]
                k = par[k]
            bound = pi * (ly + rho * Hd)
            rep["TTs"] = max(rep["TTs"], (tau - y) / bound if bound else F(0))
            if strict: assert tau - y <= bound + tol, ("TT*", m, float(tau), float(tau - y), float(bound))
            jb = bisect.bisect_left(ts, tau)       # first phase start b >= tau
            if jb < len(ts) and K["okB"]:
                b = ts[jb]; A = pmx[jb] - b
                rep["TT2"] = max(rep["TT2"], gap / (1 + A + b - tau))
                if lam * pi < 1:                  # condition (C): l_s(y_s) <= (A + C/S + lam (b - tau) + lam pi rho H_dl)/(1 - lam pi)
                    Lb = (A + C / S + lam * (b - tau) + lam * pi * rho * Hd) / (1 - lam * pi)
                    rep["Lc"] = max(rep["Lc"], ly / Lb if Lb else F(0)); rep["Lc_n"] += 1
                    rep["Lc0"] = max(rep["Lc0"], ly / (A + C / S))   # report: constant pin (lam = 0)
                    if strict: assert ly <= Lb + tol, ("Lcond", m, float(tau), float(ly), float(Lb))
                else: rep["Lc_skip"] += 1
    return len(ts), K, rep


def in_class(K):
    """(class 6c, class 6d) membership: strict (B') and lam * pi_max < 1 for 6d"""
    c, qc, kids, par, bw, rho = K["c"], K["qc"], K["kids"], K["par"], K["bw"], K["rhoseg"]
    strictB = all(bw[m] < c[m] for m in qc if qc[m])
    def pi(m):  # product of (1 + rho_{w_sigma}) over the queue-capable sigma strictly above m
        p, k = F(1), par[m]
        while k is not None:
            if qc[k]:
                p *= 1 + max(rho[j] for j in kids[k])
            k = par[k]
        return p
    lam = 1 - K["kappa"] / K["S"]
    pimax = max(pi(m) for m in qc if qc[m])
    return K["inQ"] and K["okB"], K["okB"] and strictB and lam * pimax < 1 and not K["inQ"]


if __name__ == "__main__":
    seed, N, T = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    rng = random.Random(seed)
    for cls in ("6c", "6d"):
        done = 0
        while done < N:
            tree = simple(rand_tree(rng, 3, True, "hard"))
            if cls == "6c":
                tree = make_Q(tree)
            K = consts(tree)
            depth3 = any(K["par"][m] is not None and K["par"][K["par"][m]] is not None for m in range(len(tree)))
            if not depth3 or not any(K["qc"].values()) or not in_class(K)[0 if cls == "6c" else 1]:
                continue
            tb = ["first", "last", "prop"][done % 3]
            ph, K, rep = check(tree, T, tb, True)
            done += 1
            print("class %s tree %d: %d segments, %d queue-capable, %s, %d phases | R* max drawdown/e %.3f | "
                  "Ab min slack %.2f | TT* max ratio %.3f | (C)-bound max ratio %.3f | OLB max ratio %.3f"
                  % (cls, done, len(tree), sum(K["qc"].values()), tb, ph, float(rep["R"]), float(rep["Ab"]),
                     float(rep["TTs"]), float(rep["Lc"]), float(rep["OLB"])), flush=True)
    print("seed %d: %d trees of each class OK" % (seed, N))
