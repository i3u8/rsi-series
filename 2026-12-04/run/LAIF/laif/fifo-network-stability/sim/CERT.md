# Crossed diverges: the free-flow equilibrium is not globally attractive (computer-assisted proof)

Script: `certify.py` (1 core, about 75 s, prints `PASS`). Needs Python 3.9+ and mpmath. The model and the
network are those of the README and of [../PROOFS.md](../PROOFS.md).

## 1. Statement

**Model.** Continuous-time FIFO network model: for a link i with tail junction v and head junction u,

    x_i' = F_i(x) = in_i − out_i,
    y_v   = min( Σ_{k into v} φ_k(x_k),  min_{l out of v} s_l(x_l)/β_l ),
    in_i  = β_i y_v            (entry link: in_i = min(d_i, s_i(x_i))),
    out_i = φ_i(x_i) y_u / Σ_{k into u} φ_k(x_k)     (link into a sink: out_i = φ_i(x_i)),

with φ_i(x) = g_i (1 − exp(−v_i x)) and s_i(x) = w_i (x̄_i − x).

**Network and parameters** (those of `cex.py`, read as exact real numbers).
Links e1 → u1, e2 → u2, a1: u1 → v1, b1: u1 → v2, a2: u2 → v2, b2: u2 → v1, c1: v1 → sink, c2: v2 → sink.

| link | β | g | v | w | x̄ | f^e |
|---|---|---|---|---|---|---|
| e1, e2 | (d = 1) | 6 | 1 | 1 | 8 | 1 |
| a1, a2 | 1/10 | 1.13 · 0.1 · 1.15 | 3 | 1/10 | −ln(1 − 1/1.13)/3 + 1.15 | 0.1 |
| b1, b2 | 9/10 | 14 | 1 | 2 | 8 | 0.9 |
| c1, c2 | 1 | 3 | 1 | 1 | −ln(1 − 1.05/3) + 1.05 | 1 |

Hypotheses (checked in the script with intervals): g, v, w, β > 0, so φ is strictly increasing and Lipschitz with
φ(0) = 0 and s is strictly decreasing with s(x̄) = 0; splits 1/10 + 9/10 = 1 at u1 and u2 (by definition); strict feasibility
f^e_i < min(φ_i, s_i)(x) at one point x per link (hence f^e_i below the capacity of the link).
x^e is the free-flow equilibrium, φ_i(x^e_i) = f^e_i; in particular x^e_e1 = x^e_e2 = ln(6/5) < 0.1824.

**Theorem (computer-assisted).** There is a compact set S ⊂ ∏(0, x̄_i) that is forward invariant under x' = F(x)
and satisfies max(x_e1, x_e2) > 1 on S, so |x − x^e|_∞ ≥ 3.69 for every x ∈ S. Every solution that starts in S
stays at sup-distance at least 3.69 from x^e for all t ≥ 0; x^e is not globally attractive. S contains the box

    Σ0 = { x_e1 = 0.4 } × [LO0, HI0]     (the numbers LO0, HI0 in `certify.py`, widths 3e-5 to 4e-3),

and every solution from Σ0 hits the mirror image σΣ0 after a time in (70.80, 70.85), so the motion in S recurs
with half period about 70.8 (the numerical period is 141.66). The statement holds for every parameter vector in
the (few-ulp wide) intervals that the script uses for the parameters and that is invariant under the symmetry σ
below.

Not certified: existence, uniqueness or attractivity of a periodic orbit inside S, and the size of the basin of S.

## 2. Method

σ swaps the indices 1 and 2 (e1 ↔ e2, a1 ↔ a2, b1 ↔ b2, c1 ↔ c2). The parameters are σ-invariant, so
F(σx) = σF(x) and σ maps solutions to solutions (asserted in the script on the data).

**Lemma 1 (mixed monotonicity).** On {0 ≤ x ≤ x̄, Σ φ > 0 at the merges}, for j ≠ i the function F_i is
nondecreasing in x_j when j enters the tail of i, enters the head of i, or leaves the head of i, and
nonincreasing in x_j when j leaves the tail of i (a sibling). It does not depend on other x_j.
Proof. in_i = β_i min(Σ_{k into v} φ_k, min_l s_l/β_l) is nondecreasing in the φ_k (φ increasing) and
nonincreasing in sibling densities (s decreasing). out_i = φ_i min(1, m_u / (φ_i + Σ_{k≠i} φ_k)) with
m_u = min_{l out of u} s_l/β_l ≥ 0 and φ_i ≥ 0 is nonincreasing in the other φ_k and nondecreasing in m_u, hence
nonincreasing in x_k (k ≠ i into u) and in x_l (l out of u). In the butterfly the four index sets are disjoint
(asserted). ∎

Hence the maximum of F_i over the face {x_i = hi_i} of a box [lo, hi] is attained at the corner c^{i,+} with
c_j = hi_j for the "nondecreasing" j and c_j = lo_j for the siblings, and the minimum over the face
{x_i = lo_i} at the opposite corner c^{i,−}.

**Lemma 2 (moving box).** Let lo(t) ≤ hi(t) be C¹ on [0, h] with values in the set of Lemma 1, F Lipschitz
(constant L, sup norm) near the boxes, and

    (N)   F_i(c^{i,+}(t)) ≤ hi_i'(t),   F_i(c^{i,−}(t)) ≥ lo_i'(t)    for all i and all t ∈ [0, h].

Then a solution with x(0) ∈ [lo(0), hi(0)] has x(t) ∈ [lo(t), hi(t)] on [0, h].
Proof. Let e(t) = max_i max(x_i − hi_i, lo_i − x_i, 0) and x̂ the componentwise projection of x(t) onto the box,
|x − x̂|_∞ ≤ e. If e(t) > 0 is attained by x_i − hi_i, then x̂_i = hi_i and
x_i' − hi_i' = F_i(x) − hi_i' ≤ F_i(x̂) + L e − hi_i' ≤ F_i(c^{i,+}) − hi_i' + L e ≤ L e; the lower faces are
symmetric. So the upper Dini derivative of e is at most L e, e(0) = 0, and e ≡ 0 by Gronwall. ∎

**The tube.** Starting from box(0) = Σ0 the script builds breakpoints t_0 = 0 < t_1 < … < t_K and on each
segment bounds hi_i(t_k + t) = hi_i + A_i t + Q_i t²/2, lo_i(t_k + t) = lo_i + B_i t + P_i t²/2 (floating-point
numbers A, B, Q, P chosen by the script; the next breakpoint values are rounded outwards, which only enlarges
the box). For each of the 16 faces it verifies (N) as follows. With c(t) the moving corner, G(t) = F_i(c(t)) is
Lipschitz, built from smooth operations and min. The script evaluates F_i in an arithmetic of pairs
(interval enclosing the value on the whole segment, interval enclosing the derivative for almost every t of the
segment); for min(u, v) it takes the pair of u when u < v on the whole segment, of v in the opposite case, and
otherwise the hull of both derivative intervals (the a.e. derivative of a min of two Lipschitz functions equals
the derivative of one of them). It asserts

    G(0) ≤ A_i   (point evaluation, rounded up)   and   G'(t) ≤ Q_i for a.e. t ∈ [0, h],

so G(t) ≤ A_i + Q_i t = hi_i'(t) on the segment; the lower faces use ≥, B, P. It also asserts that the boxes
stay non-empty (exact rational check of the width polynomial) and inside ∏(0, x̄_i). Step sizes are chosen so
that the tube widens by at most 2e-6 per unit time through the slack in Q, P.

**Return.** Let T1 be the last breakpoint with lo_e2 > 0.4 and T2 the first with hi_e2 < 0.4. By Lemma 2 every
solution from Σ0 has x_e2(T1) > 0.4 > x_e2(T2), so it meets {x_e2 = 0.4} at some τ ∈ (T1, T2). The script
asserts that for all segments in [T1, T2] and all j ≠ e2 the interval [lo_j, hi_j] lies in the interval of
coordinate σ(j) of Σ0. Hence x(τ) ∈ σΣ0. By the symmetry the solution then follows the mirrored tube and meets
Σ0 again, and so on.

**The set S.** S is the closure of the forward orbit of Σ0 ∪ σΣ0. A forward orbit is forward invariant and so
is its closure (continuity of the flow). By the above it lies in Tube ∪ σTube, a finite union of compact sets
inside ∏(0, x̄_i). On every segment the script asserts max(inf x_e1, inf x_e2) > 1, and
φ_e(0.1824) > 1 = f^e_e gives x^e_e < 0.1824; the printed bound is
min over segments of max(inf x_e1, inf x_e2) − 0.1824 ≥ 3.690.

## 3. Why each numerical step is rigorous

- Interval endpoints are IEEE doubles; after every +, −, ×, ÷ (round to nearest) the result is moved one float
  outwards with `math.nextafter`, which encloses the exact result.
- exp comes from mpmath's interval exponential (`libmp.mpi_exp`) at 53 bits, and both endpoints are moved one
  float outwards; the two logarithms in the parameters are computed with mpmath intervals at 200 bits and the
  endpoints moved one float outwards after rounding to double. The decimal parameters are entered as strings.
- The update of the breakpoint values and the non-emptiness check use exact `Fraction` arithmetic.
- The start box, the step sizes and the numbers A, B, Q, P are chosen by floating-point computations; only the
  asserted inequalities are used.
- The interval code of F is compared with the scalar code `cex.F` at the centre of the box every 200 steps
  (agreement within 1e-12).

## 4. Margins

Return: the hull in the window is at least 5 times narrower than the target box in every coordinate (script output).
Widest boxes seen in the progress output: about 0.02 in x_e1 while e1 refills, below 0.01 elsewhere. 18,493 segments.

## 5. Scope

1. Lemmas 1 and 2 and the reduction in "Return" and "The set S" are written proofs; the script checks the
   inequalities they need.
2. The arithmetic relies on IEEE-754 round-to-nearest for Python floats, `math.nextafter`, and mpmath.
3. The theorem is about the function `Fi` in `certify.py` with the exact parameters; it is compared with the
   scalar code of `cex.py` at the centre of the box every 200 steps.
4. The certificate gives a forward-invariant set away from x^e. That the limit set is a periodic orbit is a
   numerical observation (`cex.py`).
