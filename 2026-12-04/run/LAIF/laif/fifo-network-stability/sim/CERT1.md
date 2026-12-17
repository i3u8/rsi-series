# One diverge junction: the free-flow equilibrium is not globally attractive (computer-assisted proof)

Script: `certify1.py` (1 core, about 5 minutes, prints `PASS`). Needs Python 3.9+,
numpy, numba and mpmath. The network is that of Theorem 4 of the README and of `cex1div.py`.

## 1. Statement

**Model.** Continuous-time FIFO network model: for a link i with tail junction v and head junction u,

    x_i' = F_i(x) = in_i − out_i,
    y_v   = min( Σ_{k into v} φ_k(x_k),  min_{l out of v} s_l(x_l)/β_l ),
    in_i  = β_i y_v            (entry link: in_i = min(d, s_i(x_i))),
    out_i = φ_i(x_i) y_u / Σ_{k into u} φ_k(x_k)     (link into the sink: out_i = φ_i(x_i)),

with φ_i(x) = g_i (1 − exp(−v_i x)) and s_i(x) = w_i (x̄_i − x).

**Network and parameters** (those of `cex1div.py`, read as exact real numbers).
Links e: entry → u, a: u → v, b1: u → p, b2: p → v, c: v → sink. Demand d = 1. The junction u is the only
diverge; the graph is acyclic. With f^e = (1, 0.02, 0.98, 0.98, 1):

| link | β | κ | ρ | v | w |
|---|---|---|---|---|---|
| e  | none | 5    | 2    | 0.5   | 0.15  |
| a  | 0.02 | 2.3  | 1.03 | 600   | 0.022 |
| b1 | 0.98 | 3    | 1.6  | 0.007 | 0.24  |
| b2 | 1    | 16   | 1.45 | 0.2   | 0.6   |
| c  | 1    | 1.05 | 1.15 | 12    | 0.058 |

g_i = ρ_i κ_i f^e_i and x̄_i = −ln(1 − 1/ρ_i)/v_i + κ_i f^e_i / w_i. For this network the model reads

    y_u = min(φ_e, s_a/β_a, s_b1/β_b1),   y_p = min(φ_b1, s_b2),   y_v = min(φ_a + φ_b2, s_c),
    F_e  = min(d, s_e) − y_u,
    F_a  = β_a y_u  − φ_a y_v/(φ_a + φ_b2),
    F_b1 = β_b1 y_u − y_p,
    F_b2 = y_p − φ_b2 y_v/(φ_a + φ_b2),
    F_c  = y_v − φ_c.

Hypotheses (checked in the script with intervals): g, v, w, β > 0, so φ is strictly increasing and Lipschitz with
φ(0) = 0 and s is strictly decreasing with s(x̄) = 0; β_b1 = 1 − β_a (by definition); strict feasibility
f^e_i < min(φ_i, s_i)(x) at one point x per link. x^e is the free-flow equilibrium, φ_i(x^e_i) = f^e_i; the
script encloses every x^e_i in an interval of relative width 2e-9 (sign change of φ_i − f^e_i), x^e_e ≈ 0.2107.

**Theorem (computer-assisted).** Let Σ = {x_b1 = 37} and

    B = { x_b1 = 37,  x_e ∈ [18.2627, 18.4027],  x_a ∈ [0.64482125, 0.64782125],
          x_b2 ∈ [0.37201593, 0.38201593],  x_c ∈ [0.16973902, 0.16974102] }  ⊂ Σ.

(i) Every solution of x' = F(x) that starts in B is in B again at some time τ ∈ (125.92, 126.47).
(ii) There is a compact set S ⊂ ∏(0, x̄_i) with B ⊂ S that is forward invariant, and |x − x^e|_∞ ≥ 8.068 for
every x ∈ S. So every solution that starts in S stays at sup-distance at least δ = 8.068 from x^e for all t ≥ 0,
and x^e is not globally attractive.
The statement holds for every parameter vector in the (few-ulp wide) intervals that the script uses.

Not certified: existence, uniqueness or attractivity of a periodic orbit inside S, the direction of the crossing
at time τ, that τ is the first return, and the size of the basin of S.

## 2. Method

**Lemma 1 (mixed monotonicity, this network).** On {0 < x < x̄}, for j ≠ i the function F_i is monotone in x_j
with the sign in row i, column j of the table (+ nondecreasing, − nonincreasing, 0 no dependence):

| F_i \ x_j | e | a | b1 | b2 | c |
|---|---|---|---|---|---|
| e  | · | + | + | 0 | 0 |
| a  | + | · | − | + | + |
| b1 | + | − | · | + | 0 |
| b2 | 0 | + | + | · | + |
| c  | 0 | + | 0 | + | · |

Proof. φ_k is increasing in x_k and s_k decreasing, and min is nondecreasing in each argument.
Row e: −y_u is nondecreasing in x_a and x_b1 (through s_a, s_b1). Rows a and b1: y_u is nondecreasing in x_e
(through φ_e) and nonincreasing in the sibling density (s_b1 for a, s_a for b1). out_a = φ_a min(1, s_c/(φ_a + φ_b2))
with φ_a > 0 is nonincreasing in φ_b2 and nondecreasing in s_c, so −out_a is nondecreasing in x_b2 and x_c.
−y_p = −min(φ_b1, s_b2) is nondecreasing in x_b2. Row b2: y_p is nondecreasing in x_b1;
out_b2 = φ_b2 min(1, s_c/(φ_a + φ_b2)) is nonincreasing in φ_a and nondecreasing in s_c. Row c: y_v is
nondecreasing in φ_a and φ_b2. No other dependence occurs. ∎
The script derives the table from the general rule (j enters the tail of i, enters the head of i or leaves the
head of i: +; j leaves the tail of i: −), asserts that the two index sets are disjoint and that the result equals
the table above.

Hence the maximum of F_i over the face {x_i = hi_i} of a box [lo, hi] is attained at the corner c^{i,+} with
c_j = hi_j for the + and 0 columns and c_j = lo_j for the − columns, and the minimum over the face {x_i = lo_i}
at the opposite corner c^{i,−}.

**Lemma 2 (moving box).** Let lo(t) ≤ hi(t) be C¹ on [0, h] with values in the set of Lemma 1, F Lipschitz
(constant L, sup norm) near the boxes, and

    (N)   F_i(c^{i,+}(t)) ≤ hi_i'(t),   F_i(c^{i,−}(t)) ≥ lo_i'(t)    for all i and all t ∈ [0, h].

Then a solution with x(0) ∈ [lo(0), hi(0)] has x(t) ∈ [lo(t), hi(t)] on [0, h].
Proof. Let e(t) = max_i max(x_i − hi_i, lo_i − x_i, 0) and x̂ the componentwise projection of x(t) onto the box,
|x − x̂|_∞ ≤ e. If e(t) > 0 is attained by x_i − hi_i, then x̂_i = hi_i and
x_i' − hi_i' = F_i(x) − hi_i' ≤ F_i(x̂) + L e − hi_i' ≤ F_i(c^{i,+}) − hi_i' + L e ≤ L e; the lower faces are
symmetric. So the upper Dini derivative of e is at most L e, e(0) = 0, and e ≡ 0 by Gronwall. ∎
F is Lipschitz on compact subsets of ∏(0, x̄_i): there φ_e, φ_b1 and φ_a + φ_b2 are positive, and F is built
from Lipschitz functions by +, ×, min and division by these sums.

**Sub-boxes.** B is cut into 24 × 24 sub-boxes along x_a and x_b2 (the full intervals in x_e and x_c). Adjacent
sub-boxes share their end points, so they cover B.

**The tube of a sub-box.** Starting from box(0) = sub-box the script builds breakpoints t_0 = 0 < t_1 < … < t_K
and on each segment bounds hi_i(t_k + t) = hi_i + A_i t + Q_i t²/2, lo_i(t_k + t) = lo_i + B_i t + P_i t²/2
(floating-point numbers A, B, Q, P chosen by the script; the next breakpoint values are rounded outwards, which
only enlarges the box). For each of the 10 faces it verifies (N) as follows. With c(t) the moving corner,
G(t) = F_i(c(t)) is Lipschitz, built from smooth operations and min. The script evaluates F_i in an arithmetic of
pairs (interval enclosing the value on the whole segment, interval enclosing the derivative for almost every t
of the segment); for min(u, v) it takes the pair of u when u < v on the whole segment, of v in the opposite
case, and otherwise the hull of both derivative intervals (the a.e. derivative of a min of two Lipschitz
functions equals the derivative of one of them). It verifies

    G(0) ≤ A_i   (point evaluation, rounded up)   and   G'(t) ≤ Q_i for a.e. t ∈ [0, h],

so G(t) ≤ A_i + Q_i t = hi_i'(t) on the segment; the lower faces use ≥, B, P. A step is accepted only if these
inequalities hold and hi − lo ≥ 0 on the segment (a lower bound of the width polynomial, rounded down); the
script asserts that the boxes stay inside ∏(0, x̄_i). Where a box has become narrower than 1e-9 in a coordinate
(link c sits at a state that depends on x_c only, and its interval contracts to a point), A_i is raised and B_i
lowered by 1e-9, which (N) permits. Step sizes are chosen so that the tube widens by at most 5e-6 per unit time
through the slack in Q, P.

**Return.** Along the tube of a sub-box let T1 be the last breakpoint with hi_b1 < 37 and T2 the first later
breakpoint with lo_b1 > 37. By Lemma 2 every solution from the sub-box has x_b1(T1) < 37 < x_b1(T2), so
x_b1(τ) = 37 for some τ ∈ (T1, T2). The script asserts that for all segments in [T1, T2] and all j ≠ b1 the
interval [lo_j, hi_j] of the segment hull lies in the interval of coordinate j of B. Hence x(τ) ∈ B. This is (i);
the times T1, T2 of all sub-boxes lie in [125.92, 126.47].

**The set S.** Let Tube be the union over the 576 sub-boxes of the segment hulls up to T2, a finite union of
compact boxes inside ∏(0, x̄_i). A solution from B stays in Tube until its time τ > 0, is then in B again, hence
in some sub-box, and so on; since τ > 125, these times tend to infinity and the whole forward orbit lies in Tube.
S is the closure of the forward orbit of B. A forward orbit is forward invariant and so is its closure
(continuity of the flow, F Lipschitz near Tube). S ⊂ Tube is compact. For every segment hull [hl, hh] the script
asserts

    max_i max( hl_i − x^e_i,  x^e_i − hh_i ) > 8      (with the enclosure of x^e_i, rounded against the claim),

so every point of the hull differs from x^e by more than 8 in some coordinate; the smallest value over all
segments is 8.068 (attained in x_e, whose minimum on the tube is about 8.28). This is (ii).

## 3. Why each numerical step is rigorous

- Interval end points are IEEE doubles; after every +, −, ×, ÷ (round to nearest) the result is moved one float
  outwards with `nextafter`, which encloses the exact result.
- exp is not taken from a library. `exp_pt(x)` for x ≤ 0 returns [0, 2^-57] if x < −40 (e^-40 < 2^-57), and
  [1 − 2^-53, 1] if x > −2^-60; otherwise r = x/64 (exact), e^r = Σ_{k<18} r^k/k! + (r^18/18!) e^ξ with
  ξ ∈ [r, 0], written as 1 + r/1 (1 + r/2 (… (1 + r/18 θ))) with θ = e^ξ ∈ [0, 1] and evaluated in intervals,
  followed by six interval squarings. The script compares 4000 values with 60-digit mpmath (enclosure, relative
  width below 1e-12).
- The decimal parameters are entered as strings; products, quotients and the logarithms in x̄ are computed with
  mpmath intervals at 200 bits and then widened by one double outwards.
- The interval code is compiled with numba. The script asserts on random inputs that the compiled φ, s, F_i
  and exp return bit for bit the same as the same source run by the Python interpreter.
- The start box, the number of sub-boxes, the step sizes and the numbers A, B, Q, P are chosen by floating-point
  computations; only the asserted inequalities are used. The centre of B is a floating-point approximation of the point of the
  periodic orbit on Σ.
- The interval code of F is compared with the scalar code `cex1div.F` at 300 random points of the state space and
  at box centres along every tube (agreement within 1e-11).

## 4. Margins

Hull of all return windows against B (script output): x_e 75 %, x_a 77 %, x_b2 53 %, x_c 2 % of the width of B.
Widest boxes on the tubes: 0.17 in x_e, 0.038 in x_b1, 0.012 in x_b2, 0.0023 in x_a, 0.0039 in x_c.
5,489,112 segments.

Why sub-boxes are needed: the return map on Σ contracts (floating-point Jacobian: eigenvalues 0.20
and 0.16, the others near 0), but the box enclosure of Lemma 2 expands a single box by a factor of about 11 over
one return, since the loop a → b1 → b2 → a has a − sign and the network is not monotone in any orthant. With
m × m sub-boxes the hull of the images has relative width about 0.32 + 10.4/m in x_a. The section {x_e = const}
is worse: x_e integrates s_a over the period and does not feed back, so its width sets the width of the return
window.

## 5. Scope

1. Lemmas 1 and 2 and the reductions in "Return" and "The set S" are written proofs; the script checks the
   inequalities they need.
2. The arithmetic relies on IEEE-754 round-to-nearest for doubles, `nextafter`, the code generated by numba/LLVM
   (compiled without fast-math and without caching, and compared bit for bit with the interpreter on random
   inputs), and mpmath interval arithmetic at 200 bits for the parameters.
3. The theorem is about the function `Fi` in `certify1.py` with the exact parameters of the table; it is compared
   with the scalar code of `cex1div.py` pointwise. The exact parameters differ from the doubles of `cex1div.py` by
   rounding (for instance β_b1 = 1 − 0.02 exactly).
4. The certificate gives a forward-invariant set away from x^e. That the limit set is a periodic orbit is a
   numerical observation (`cex1div.py`).
