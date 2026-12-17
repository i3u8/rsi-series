import Mathlib

/-!
# Pointwise core of a separable Lyapunov function on an acyclic traffic network

Links `ι` and junctions `κ`. Link `l` ends at junction `head l` and starts at junction `tail l`, with
`tail l = none` for an entry link; a sink is a junction with no out-links. With inflows `inn`, outflows
`out`, equilibrium flows `f` and prices `p`, the derivative of the Lyapunov function is `∑ l, p l * F l`
with `F = inn - out`.

* `pivot`: at one junction with throttling factor `lam ≥ 1`, prices that are at least `P0` on links with
  demand ratio above `lam` and at most `P0` on links with ratio below `lam` give `∑ (p k - P0) * e k ≥ 0`.
* `junction_term_le`, `junction_term_nonpos`: the junction term `q * E - ∑ p k * e k` is at most
  `(q - P0) * E`, hence non-positive when `(q - P0) * E ≤ 0`.
* `regroup`: `∑ l, p l * F l` equals the sum of the entry terms plus the sum of the junction terms.
* `lyap_nonpos`: non-positive entry and junction terms give `∑ l, p l * F l ≤ 0`.
* `pivot_satisfiable`, `lyap_nonpos_satisfiable`: the hypotheses hold on concrete instances with some
  `e k ≠ 0` and with some `F l ≠ 0`.
-/

open Finset

namespace FifoNetwork

/-- Pivot inequality at one junction. With `out k = D k / lam` and `e k = out k - f k`, the sign of `e k`
is the sign of `D k / f k - lam`, and the price condition makes every summand non-negative. -/
theorem pivot {α : Type*} (s : Finset α) (D f out e p : α → ℝ) (lam P0 : ℝ)
    (hf : ∀ k ∈ s, 0 < f k) (hlam : 1 ≤ lam)
    (hout : ∀ k ∈ s, out k = D k / lam) (he : ∀ k ∈ s, e k = out k - f k)
    (hhi : ∀ k ∈ s, lam < D k / f k → P0 ≤ p k) (hlo : ∀ k ∈ s, D k / f k < lam → p k ≤ P0) :
    0 ≤ ∑ k ∈ s, (p k - P0) * e k := by
  refine Finset.sum_nonneg fun k hk => ?_
  have hl : 0 < lam := by linarith
  have hfk := hf k hk
  rw [he k hk, hout k hk]
  rcases lt_trichotomy (D k / f k) lam with h | h | h
  · have h1 : D k < lam * f k := (div_lt_iff₀ hfk).1 h
    have h2 : D k / lam < f k := (div_lt_iff₀ hl).2 (by linarith)
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hlo k hk h]) (by linarith)
  · have h1 : D k = lam * f k := (div_eq_iff hfk.ne').1 h
    rw [h1, mul_div_cancel_left₀ _ hl.ne']
    simp
  · have h1 : lam * f k < D k := (lt_div_iff₀ hfk).1 h
    have h2 : f k < D k / lam := (lt_div_iff₀ hl).2 (by linarith)
    exact mul_nonneg (by linarith [hhi k hk h]) (by linarith)

/-- The junction term `q * E - ∑ p k * e k`, with `E = ∑ e k`, is at most `(q - P0) * E`. -/
theorem junction_term_le {α : Type*} (s : Finset α) (D f out e p : α → ℝ) (lam P0 q : ℝ)
    (hf : ∀ k ∈ s, 0 < f k) (hlam : 1 ≤ lam)
    (hout : ∀ k ∈ s, out k = D k / lam) (he : ∀ k ∈ s, e k = out k - f k)
    (hhi : ∀ k ∈ s, lam < D k / f k → P0 ≤ p k) (hlo : ∀ k ∈ s, D k / f k < lam → p k ≤ P0) :
    q * ∑ k ∈ s, e k - ∑ k ∈ s, p k * e k ≤ (q - P0) * ∑ k ∈ s, e k := by
  have hp := pivot s D f out e p lam P0 hf hlam hout he hhi hlo
  have hid : ∑ k ∈ s, (p k - P0) * e k = ∑ k ∈ s, p k * e k - P0 * ∑ k ∈ s, e k := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have key : q * ∑ k ∈ s, e k - ∑ k ∈ s, p k * e k
      = (q - P0) * ∑ k ∈ s, e k - ∑ k ∈ s, (p k - P0) * e k := by
    rw [hid]; ring
  linarith

/-- The junction term is non-positive whenever `(q - P0) * E ≤ 0`. -/
theorem junction_term_nonpos {α : Type*} (s : Finset α) (D f out e p : α → ℝ) (lam P0 q : ℝ)
    (hf : ∀ k ∈ s, 0 < f k) (hlam : 1 ≤ lam)
    (hout : ∀ k ∈ s, out k = D k / lam) (he : ∀ k ∈ s, e k = out k - f k)
    (hhi : ∀ k ∈ s, lam < D k / f k → P0 ≤ p k) (hlo : ∀ k ∈ s, D k / f k < lam → p k ≤ P0)
    (hsign : (q - P0) * ∑ k ∈ s, e k ≤ 0) :
    q * ∑ k ∈ s, e k - ∑ k ∈ s, p k * e k ≤ 0 :=
  (junction_term_le s D f out e p lam P0 q hf hlam hout he hhi hlo).trans hsign

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Excess `E v = ∑_{head k = v} (out k - f k)` of the outflow into junction `v` over equilibrium. -/
def junctionExcess (head : ι → κ) (out f : ι → ℝ) (v : κ) : ℝ :=
  ∑ k ∈ univ.filter (fun k => head k = v), (out k - f k)

/-- Split-weighted price `q v = ∑_{tail l = v} β l * p l` of the out-links of `v` (zero at a sink). -/
def junctionPrice (tail : ι → Option κ) (β p : ι → ℝ) (v : κ) : ℝ :=
  ∑ l ∈ univ.filter (fun l => tail l = some v), β l * p l

/-- Junction term `T v = q v * E v - ∑_{head k = v} p k * (out k - f k)`. -/
def junctionTerm (head : ι → κ) (tail : ι → Option κ) (β p out f : ι → ℝ) (v : κ) : ℝ :=
  junctionPrice tail β p v * junctionExcess head out f v
    - ∑ k ∈ univ.filter (fun k => head k = v), p k * (out k - f k)

/-- Regrouping identity: if every non-entry link takes the share `β l` of the excess at its tail, then
`∑ l, p l * (inn l - out l)` is the sum of the entry terms and of the junction terms. -/
theorem regroup (head : ι → κ) (tail : ι → Option κ) (inn out f p β : ι → ℝ)
    (hint : ∀ l u, tail l = some u → inn l - f l = β l * junctionExcess head out f u) :
    ∑ l, p l * (inn l - out l)
      = ∑ l ∈ univ.filter (fun l => tail l = none), p l * (inn l - f l)
        + ∑ v, junctionTerm head tail β p out f v := by
  have h1 : ∑ l, p l * (inn l - out l) = ∑ l, p l * (inn l - f l) - ∑ l, p l * (out l - f l) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have h2 : ∑ l, p l * (out l - f l)
      = ∑ v, ∑ k ∈ univ.filter (fun k => head k = v), p k * (out k - f k) :=
    (Finset.sum_fiberwise univ head _).symm
  have h3 : ∑ l, p l * (inn l - f l)
      = ∑ o : Option κ, ∑ l ∈ univ.filter (fun l => tail l = o), p l * (inn l - f l) :=
    (Finset.sum_fiberwise univ tail _).symm
  rw [Fintype.sum_option] at h3
  have h4 : ∀ v, ∑ l ∈ univ.filter (fun l => tail l = some v), p l * (inn l - f l)
      = junctionPrice tail β p v * junctionExcess head out f v := by
    intro v
    unfold junctionPrice
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [hint l v (Finset.mem_filter.1 hl).2]
    ring
  simp only [h4] at h3
  unfold junctionTerm
  rw [Finset.sum_sub_distrib, h1, h2, h3]
  ring

/-- Network bound: non-positive entry terms and non-positive junction terms give
`∑ l, p l * (inn l - out l) ≤ 0`. -/
theorem lyap_nonpos (head : ι → κ) (tail : ι → Option κ) (inn out f p β : ι → ℝ)
    (hint : ∀ l u, tail l = some u → inn l - f l = β l * junctionExcess head out f u)
    (hent : ∀ l, tail l = none → p l * (inn l - f l) ≤ 0)
    (hT : ∀ v, junctionTerm head tail β p out f v ≤ 0) :
    ∑ l, p l * (inn l - out l) ≤ 0 := by
  rw [regroup head tail inn out f p β hint]
  have hE : ∑ l ∈ univ.filter (fun l => tail l = none), p l * (inn l - f l) ≤ 0 :=
    Finset.sum_nonpos fun l hl => hent l (Finset.mem_filter.1 hl).2
  have hS : ∑ v, junctionTerm head tail β p out f v ≤ 0 :=
    Finset.sum_nonpos fun v _ => hT v
  linarith

/-- The hypotheses of `pivot` hold on two links with `lam = 3/2`, demands `2` and `1`, unit equilibrium
flows and prices `1` and `-1` around `P0 = 0`; here `e 0 = 1/3 ≠ 0`. -/
theorem pivot_satisfiable :
    let D : Fin 2 → ℝ := ![2, 1]
    let f : Fin 2 → ℝ := ![1, 1]
    let out : Fin 2 → ℝ := fun k => D k / (3 / 2)
    let e : Fin 2 → ℝ := fun k => out k - f k
    let p : Fin 2 → ℝ := ![1, -1]
    (∀ k ∈ univ, 0 < f k) ∧ (1 : ℝ) ≤ 3 / 2 ∧ (∀ k ∈ univ, out k = D k / (3 / 2)) ∧
      (∀ k ∈ univ, e k = out k - f k) ∧ (∀ k ∈ univ, (3 / 2 : ℝ) < D k / f k → 0 ≤ p k) ∧
      (∀ k ∈ univ, D k / f k < 3 / 2 → p k ≤ 0) ∧ e 0 ≠ 0 := by
  intro D f out e p
  refine ⟨?_, by norm_num, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro k _; fin_cases k <;> simp [f]
  · intro k _; fin_cases k <;> norm_num [D, f, p]
  · intro k _; fin_cases k <;> norm_num [D, f, p]
  · norm_num [e, out, D, f]

/-- The hypotheses of `lyap_nonpos` hold with a nonzero flow derivative: entry link `0` into junction `0`,
link `1` from junction `0` to the sink `1`, unit equilibrium flows, `β 1 = 1`, inflows `1, 2`,
outflows `2, 3/2`, prices `1, 1/2`. Then `F 0 = -1`. -/
theorem lyap_nonpos_satisfiable :
    let head : Fin 2 → Fin 2 := ![0, 1]
    let tail : Fin 2 → Option (Fin 2) := ![none, some 0]
    let inn : Fin 2 → ℝ := ![1, 2]
    let out : Fin 2 → ℝ := ![2, 3 / 2]
    let f : Fin 2 → ℝ := ![1, 1]
    let p : Fin 2 → ℝ := ![1, 1 / 2]
    let β : Fin 2 → ℝ := ![0, 1]
    (∀ l u, tail l = some u → inn l - f l = β l * junctionExcess head out f u) ∧
      (∀ l, tail l = none → p l * (inn l - f l) ≤ 0) ∧
      (∀ v, junctionTerm head tail β p out f v ≤ 0) ∧ inn 0 - out 0 ≠ 0 := by
  intro head tail inn out f p β
  refine ⟨?_, ?_, ?_, by norm_num [inn, out]⟩
  · intro l u h
    fin_cases l <;> fin_cases u <;>
      simp_all [tail, head, inn, out, f, β, junctionExcess, Finset.sum_filter, Fin.sum_univ_two]
  · intro l h
    fin_cases l <;> simp_all [tail, inn, f, p]
  · intro v
    fin_cases v <;>
      simp [junctionTerm, junctionPrice, junctionExcess, Finset.sum_filter, Fin.sum_univ_two,
        head, tail, out, f, p, β] <;>
      norm_num

end FifoNetwork
