import PartialSearch.AngleBound

/-!
# Partial search: one query in the isotypic coordinates, and Theorem 1 end to end

The joint state after `t` queries is a family `Ψ : Fin K × Fin b → H` (item `x = (k, i)` lies in block
`k`) in a complex inner product space `H`, with `Ψ x = ψ_x / √N`, `N = K b`. A query is
`Ψ' x = Ψ x - 2 E_x (Ψ x)` with mutually orthogonal orthogonal projectors `E_x` (`IsQuery`).
The three isotypic projectors on the item factor are `Π₁` (the overall mean, `P1`), `Π₂` (block mean
minus overall mean, `P2`) and `Π₃` (deviation from the block mean, `P3`), and
`p = ‖Π₁Ψ‖`, `s = ‖Π₂Ψ‖ / √(K - 1)`, `r = ‖Π₃Ψ‖` (`pp`, `ss`, `rr`), with `‖·‖` the `ℓ²` norm `l2`.

* `l2_sq_decomp`: `‖Ψ‖² = p² + (K - 1) s² + r²`.
* Lemma A (a) `query_part_sq`: `‖Π₁ΠΨ‖² = h / N`, `‖Π₂ΠΨ‖² = (K - 1) h / N`, `‖Π₃ΠΨ‖² = (N - K) h / N`,
  `h = ‖ΠΨ‖²`.
* Lemma A (b) `sqrt_h_le_g`: `√h ≤ g(p, s, r)`, for every state, hence at `Ψ` and at `Ψ'`
  (`hq_query`: `h` is the same at `Ψ'`).
* Lemma A (c) `pp_query_step`, `ss_query_step`: `|p' - p| ≤ 2 √(h / N)` and `|s' - s| ≤ 2 √(h / N)`.
* `pp_applyU`, `ss_applyU`, `rr_applyU`: a unitary on `H` alone leaves `p`, `s`, `r` unchanged;
  `l2_query`: a query preserves the norm.
* Lemma B: `start_values` (`p = 1`, `s = r = 0` at the start) and `exact_end` (`s = p` when the
  states of different blocks are orthogonal).
* `exact_search_lower_bound`: Theorem 1 (a) end to end: every exact `T`-query algorithm (unitaries on
  `H` between queries) has `T ≥ arccos (1 / √K) / (2 arcsin (1 / √N))`.
-/

open Real Finset
open scoped InnerProductSpace ComplexConjugate

namespace PartialSearch

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ## Finite families: `ℓ²` norm, inner product, mean -/

/-- The `ℓ²` norm of a finite family. -/
noncomputable def l2 {ι : Type*} [Fintype ι] (f : ι → H) : ℝ := √(∑ i, ‖f i‖ ^ 2)

/-- The inner product of two finite families. -/
noncomputable def ip {ι : Type*} [Fintype ι] (f g : ι → H) : ℂ := ∑ i, ⟪f i, g i⟫_ℂ

/-- The mean of a finite family. -/
noncomputable def mean {ι : Type*} [Fintype ι] (v : ι → H) : H :=
  (1 / (Fintype.card ι : ℂ)) • ∑ i, v i

section Families

variable {ι : Type*} [Fintype ι]

lemma l2_nonneg (f : ι → H) : 0 ≤ l2 f := sqrt_nonneg _

lemma l2_sq (f : ι → H) : l2 f ^ 2 = ∑ i, ‖f i‖ ^ 2 :=
  sq_sqrt (sum_nonneg fun _ _ => by positivity)

lemma l2_sq_eq_re_ip (f : ι → H) : l2 f ^ 2 = RCLike.re (ip f f) := by
  rw [l2_sq, ip, map_sum]
  exact sum_congr rfl fun i _ => (inner_self_eq_norm_sq (𝕜 := ℂ) (f i)).symm

lemma re_ip_le (f g : ι → H) : RCLike.re (ip f g) ≤ l2 f * l2 g := by
  rw [ip, map_sum]
  calc ∑ i, RCLike.re ⟪f i, g i⟫_ℂ ≤ ∑ i, ‖f i‖ * ‖g i‖ :=
        sum_le_sum fun i _ => re_inner_le_norm _ _
    _ ≤ l2 f * l2 g := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

lemma l2_add_le (f g : ι → H) : l2 (fun i => f i + g i) ≤ l2 f + l2 g := by
  have hsq : l2 (fun i => f i + g i) ^ 2 ≤ (l2 f + l2 g) ^ 2 := by
    have e : l2 (fun i => f i + g i) ^ 2 = l2 f ^ 2 + 2 * RCLike.re (ip f g) + l2 g ^ 2 := by
      rw [l2_sq, l2_sq, l2_sq, ip, map_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => norm_add_sq (𝕜 := ℂ) _ _
    rw [e]; nlinarith [re_ip_le f g]
  exact (pow_le_pow_iff_left₀ (l2_nonneg _) (by linarith [l2_nonneg f, l2_nonneg g])
    two_ne_zero).1 hsq

lemma l2_smul (c : ℂ) (f : ι → H) : l2 (fun i => c • f i) = ‖c‖ * l2 f := by
  unfold l2
  simp_rw [norm_smul, mul_pow, ← mul_sum]
  rw [sqrt_mul (by positivity), sqrt_sq (norm_nonneg _)]

lemma l2_sub_two_smul (f g : ι → H) :
    |l2 (fun i => f i - (2 : ℂ) • g i) - l2 f| ≤ 2 * l2 g := by
  have h2 : l2 (fun i => (2 : ℂ) • g i) = 2 * l2 g := by rw [l2_smul]; norm_num
  have hn : l2 (fun i => -((2 : ℂ) • g i)) = 2 * l2 g := by
    rw [show (fun i => -((2 : ℂ) • g i)) = fun i => (-2 : ℂ) • g i from
      funext fun i => by rw [neg_smul]]
    rw [l2_smul]; norm_num
  have a1 := l2_add_le f (fun i => -((2 : ℂ) • g i))
  have a2 := l2_add_le (fun i => f i - (2 : ℂ) • g i) (fun i => (2 : ℂ) • g i)
  simp only [← sub_eq_add_neg, sub_add_cancel] at a1 a2
  rw [abs_sub_le_iff]; constructor <;> linarith

lemma sum_eq_card_smul_mean [Nonempty ι] (v : ι → H) :
    ∑ i, v i = (Fintype.card ι : ℂ) • mean v := by
  have : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [mean, smul_smul, mul_one_div_cancel this, one_smul]

/-- Splitting a sum of inner products into the mean part and the deviation part. -/
lemma inner_sum_decomp [Nonempty ι] (v w : ι → H) :
    ∑ i, ⟪v i, w i⟫_ℂ = (Fintype.card ι : ℂ) * ⟪mean v, mean w⟫_ℂ +
      ∑ i, ⟪v i - mean v, w i - mean w⟫_ℂ := by
  have hv := sum_eq_card_smul_mean v
  have hw := sum_eq_card_smul_mean w
  have e1 : ∑ i, ⟪v i, mean w⟫_ℂ = (Fintype.card ι : ℂ) * ⟪mean v, mean w⟫_ℂ := by
    rw [← sum_inner, hv, inner_smul_left]; simp
  have e2 : ∑ i, ⟪mean v, w i⟫_ℂ = (Fintype.card ι : ℂ) * ⟪mean v, mean w⟫_ℂ := by
    rw [← inner_sum, hw, inner_smul_right]
  have e3 : ∑ _i : ι, ⟪mean v, mean w⟫_ℂ = (Fintype.card ι : ℂ) * ⟪mean v, mean w⟫_ℂ := by
    simp
  simp only [inner_sub_left, inner_sub_right, sum_sub_distrib, e1, e2, e3]
  ring

lemma mean_sub_smul (v w : ι → H) (c : ℂ) :
    mean (fun i => v i - c • w i) = mean v - c • mean w := by
  unfold mean
  rw [sum_sub_distrib, ← smul_sum, smul_sub, smul_comm]

lemma mean_const [Nonempty ι] (c : H) : mean (fun _ : ι => c) = c := by
  have : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [mean, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    one_div_mul_cancel this, one_smul]

lemma inner_mean_mean_of_orth (v w : ι → H) (h : ∀ i j, ⟪v i, w j⟫_ℂ = 0) :
    ⟪mean v, mean w⟫_ℂ = 0 := by
  simp [mean, inner_smul_left, inner_smul_right, sum_inner, inner_sum, h]

lemma norm_sum_sq_of_orth [DecidableEq ι] (v : ι → H) (h : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℂ = 0) :
    ‖∑ i, v i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner]
  simp only [inner_sum]
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i (fun j _ hji => h i j (Ne.symm hji)) (by simp), inner_self_eq_norm_sq]

lemma norm_mean_sq_of_orth [DecidableEq ι] (v : ι → H) (h : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℂ = 0) :
    ‖mean v‖ ^ 2 = (1 / (Fintype.card ι : ℝ)) ^ 2 * ∑ i, ‖v i‖ ^ 2 := by
  rw [mean, norm_smul, mul_pow, norm_sum_sq_of_orth v h]
  congr 2
  simp

lemma mean_applyU (U : H →ₗᵢ[ℂ] H) (v : ι → H) : mean (fun i => U (v i)) = U (mean v) := by
  simp [mean, map_sum, map_smul]

lemma l2_applyU (U : H →ₗᵢ[ℂ] H) (f : ι → H) : l2 (fun i => U (f i)) = l2 f := by
  simp [l2, U.norm_map]

end Families

/-! ## The isotypic coordinates -/

variable {K b : ℕ}

/-- Mean of block `k`. -/
noncomputable def bavg (Φ : Fin K × Fin b → H) (k : Fin K) : H := mean fun i => Φ (k, i)

/-- Overall mean. -/
noncomputable def gavg (Φ : Fin K × Fin b → H) : H := mean Φ

/-- `Π₁`: the overall mean. -/
noncomputable def P1 (Φ : Fin K × Fin b → H) : Fin K × Fin b → H := fun _ => gavg Φ

/-- `Π₂`: block mean minus overall mean. -/
noncomputable def P2 (Φ : Fin K × Fin b → H) : Fin K × Fin b → H := fun x => bavg Φ x.1 - gavg Φ

/-- `Π₃`: deviation from the block mean. -/
noncomputable def P3 (Φ : Fin K × Fin b → H) : Fin K × Fin b → H := fun x => Φ x - bavg Φ x.1

/-- `p = ‖Π₁Ψ‖`. -/
noncomputable def pp (Φ : Fin K × Fin b → H) : ℝ := l2 (P1 Φ)

/-- `s = ‖Π₂Ψ‖ / √(K - 1)`. -/
noncomputable def ss (Φ : Fin K × Fin b → H) : ℝ := l2 (P2 Φ) / √((K : ℝ) - 1)

/-- `r = ‖Π₃Ψ‖`. -/
noncomputable def rr (Φ : Fin K × Fin b → H) : ℝ := l2 (P3 Φ)

section Coordinates

variable [NeZero K] [NeZero b]

lemma mean_bavg (Φ : Fin K × Fin b → H) : mean (bavg Φ) = gavg Φ := by
  simp only [mean, bavg, gavg, Fintype.card_prod, Fintype.card_fin, Fintype.sum_prod_type,
    smul_sum, smul_smul]
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
  congr 1; push_cast; ring

lemma decomp_D1 (Φ Χ : Fin K × Fin b → H) :
    ip Φ Χ = (b : ℂ) * ∑ k, ⟪bavg Φ k, bavg Χ k⟫_ℂ + ip (P3 Φ) (P3 Χ) := by
  have hk : ∀ k, ∑ i, ⟪Φ (k, i), Χ (k, i)⟫_ℂ = (b : ℂ) * ⟪bavg Φ k, bavg Χ k⟫_ℂ +
      ∑ i, ⟪Φ (k, i) - bavg Φ k, Χ (k, i) - bavg Χ k⟫_ℂ := fun k => by
    have h := inner_sum_decomp (fun i => Φ (k, i)) (fun i => Χ (k, i))
    rw [Fintype.card_fin] at h
    exact h
  simp only [ip, P3, Fintype.sum_prod_type]
  rw [sum_congr rfl fun k _ => hk k, sum_add_distrib, mul_sum]

lemma decomp_D3 (Φ Χ : Fin K × Fin b → H) :
    ip (P1 Φ) (P1 Χ) = ((K : ℂ) * b) * ⟪gavg Φ, gavg Χ⟫_ℂ := by
  simp only [ip, P1, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

lemma decomp_D2 (Φ Χ : Fin K × Fin b → H) :
    (b : ℂ) * ∑ k, ⟪bavg Φ k, bavg Χ k⟫_ℂ = ip (P1 Φ) (P1 Χ) + ip (P2 Φ) (P2 Χ) := by
  have h := inner_sum_decomp (bavg Φ) (bavg Χ)
  rw [Fintype.card_fin, mean_bavg, mean_bavg] at h
  rw [decomp_D3, h]
  simp only [ip, P2, Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_sum]
  ring

/-- The orthogonal decomposition of the inner product along `Π₁ + Π₂ + Π₃ = 1`. -/
theorem ip_decomp (Φ Χ : Fin K × Fin b → H) :
    ip Φ Χ = ip (P1 Φ) (P1 Χ) + ip (P2 Φ) (P2 Χ) + ip (P3 Φ) (P3 Χ) := by
  rw [decomp_D1, decomp_D2]

lemma l2_sq_decomp_raw (Φ : Fin K × Fin b → H) :
    l2 Φ ^ 2 = l2 (P1 Φ) ^ 2 + l2 (P2 Φ) ^ 2 + l2 (P3 Φ) ^ 2 := by
  simp only [l2_sq_eq_re_ip]
  rw [ip_decomp, map_add, map_add]

lemma re_natCast_mul (n : ℕ) (z : ℂ) : RCLike.re ((n : ℂ) * z) = n * RCLike.re z := by
  simp [Complex.mul_re]

lemma l2_P1_P2_sq (Φ : Fin K × Fin b → H) :
    l2 (P1 Φ) ^ 2 + l2 (P2 Φ) ^ 2 = b * ∑ k, ‖bavg Φ k‖ ^ 2 := by
  simp only [l2_sq_eq_re_ip]
  rw [← map_add, ← decomp_D2, re_natCast_mul, map_sum]
  congr 1
  exact sum_congr rfl fun k _ => inner_self_eq_norm_sq (𝕜 := ℂ) _

lemma l2_P1_sq (Φ : Fin K × Fin b → H) : l2 (P1 Φ) ^ 2 = (K * b) * ‖gavg Φ‖ ^ 2 := by
  rw [l2_sq_eq_re_ip, decomp_D3, ← inner_self_eq_norm_sq (𝕜 := ℂ)]
  rw [show ((K : ℂ) * b) = ((K * b : ℕ) : ℂ) by push_cast; ring, re_natCast_mul]
  push_cast; ring

lemma ss_sq (hK : 1 < K) (Φ : Fin K × Fin b → H) :
    ((K : ℝ) - 1) * ss Φ ^ 2 = l2 (P2 Φ) ^ 2 := by
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (1 : ℝ) < K := by exact_mod_cast hK
    linarith
  rw [ss, div_pow, sq_sqrt hK1.le]
  field_simp

lemma l2_P2_eq (hK : 1 < K) (Φ : Fin K × Fin b → H) : l2 (P2 Φ) = √((K : ℝ) - 1) * ss Φ := by
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (1 : ℝ) < K := by exact_mod_cast hK
    linarith
  rw [ss, mul_div_cancel₀ _ (sqrt_pos.2 hK1).ne']

/-- `‖Ψ‖² = p² + (K - 1) s² + r²`. -/
theorem l2_sq_decomp (hK : 1 < K) (Φ : Fin K × Fin b → H) :
    l2 Φ ^ 2 = pp Φ ^ 2 + ((K : ℝ) - 1) * ss Φ ^ 2 + rr Φ ^ 2 := by
  rw [ss_sq hK, l2_sq_decomp_raw, pp, rr]

lemma P1_sub_smul (Φ Χ : Fin K × Fin b → H) (c : ℂ) :
    P1 (fun x => Φ x - c • Χ x) = fun x => P1 Φ x - c • P1 Χ x := by
  funext x; simp only [P1, gavg, mean_sub_smul]

lemma bavg_sub_smul (Φ Χ : Fin K × Fin b → H) (c : ℂ) (k : Fin K) :
    bavg (fun x => Φ x - c • Χ x) k = bavg Φ k - c • bavg Χ k :=
  mean_sub_smul (fun i => Φ (k, i)) (fun i => Χ (k, i)) c

lemma P2_sub_smul (Φ Χ : Fin K × Fin b → H) (c : ℂ) :
    P2 (fun x => Φ x - c • Χ x) = fun x => P2 Φ x - c • P2 Χ x := by
  funext x
  simp only [P2, gavg, bavg_sub_smul, mean_sub_smul, smul_sub]
  abel

lemma P3_sub_smul (Φ Χ : Fin K × Fin b → H) (c : ℂ) :
    P3 (fun x => Φ x - c • Χ x) = fun x => P3 Φ x - c • P3 Χ x := by
  funext x
  simp only [P3, bavg_sub_smul, smul_sub]
  abel

/-! ## Unitaries on `H` -/

lemma P1_applyU (U : H →ₗᵢ[ℂ] H) (Φ : Fin K × Fin b → H) :
    P1 (fun x => U (Φ x)) = fun x => U (P1 Φ x) := by
  funext x; simp only [P1, gavg, mean_applyU]

lemma bavg_applyU (U : H →ₗᵢ[ℂ] H) (Φ : Fin K × Fin b → H) (k : Fin K) :
    bavg (fun x => U (Φ x)) k = U (bavg Φ k) := mean_applyU U fun i => Φ (k, i)

lemma P2_applyU (U : H →ₗᵢ[ℂ] H) (Φ : Fin K × Fin b → H) :
    P2 (fun x => U (Φ x)) = fun x => U (P2 Φ x) := by
  funext x; simp only [P2, gavg, bavg_applyU, mean_applyU, map_sub]

lemma P3_applyU (U : H →ₗᵢ[ℂ] H) (Φ : Fin K × Fin b → H) :
    P3 (fun x => U (Φ x)) = fun x => U (P3 Φ x) := by
  funext x; simp only [P3, bavg_applyU, map_sub]

/-- A unitary on `H` alone leaves `p` unchanged. -/
theorem pp_applyU (U : H →ₗᵢ[ℂ] H) (Φ : Fin K × Fin b → H) : pp (fun x => U (Φ x)) = pp Φ := by
  rw [pp, P1_applyU, l2_applyU, pp]

/-- A unitary on `H` alone leaves `s` unchanged. -/
theorem ss_applyU (U : H →ₗᵢ[ℂ] H) (Φ : Fin K × Fin b → H) : ss (fun x => U (Φ x)) = ss Φ := by
  rw [ss, P2_applyU, l2_applyU, ss]

/-- A unitary on `H` alone leaves `r` unchanged. -/
theorem rr_applyU (U : H →ₗᵢ[ℂ] H) (Φ : Fin K × Fin b → H) : rr (fun x => U (Φ x)) = rr Φ := by
  rw [rr, P3_applyU, l2_applyU, rr]

end Coordinates

/-! ## The query -/

/-- Mutually orthogonal orthogonal projectors `E_x`. -/
structure IsQuery {ι : Type*} (E : ι → H →ₗ[ℂ] H) : Prop where
  idem : ∀ x v, E x (E x v) = E x v
  selfadj : ∀ x v w, ⟪E x v, w⟫_ℂ = ⟪v, E x w⟫_ℂ
  orth : ∀ x y v, x ≠ y → E x (E y v) = 0

/-- The query `Ψ' x = Ψ x - 2 E_x (Ψ x)`. -/
def query {ι : Type*} (E : ι → H →ₗ[ℂ] H) (Ψ : ι → H) : ι → H := fun x => Ψ x - (2 : ℂ) • E x (Ψ x)

/-- `ΠΨ`. -/
def piPsi {ι : Type*} (E : ι → H →ₗ[ℂ] H) (Ψ : ι → H) : ι → H := fun x => E x (Ψ x)

/-- `h = ‖ΠΨ‖²`. -/
noncomputable def hq {ι : Type*} [Fintype ι] (E : ι → H →ₗ[ℂ] H) (Ψ : ι → H) : ℝ :=
  l2 (piPsi E Ψ) ^ 2

section Query

variable {ι : Type*} {E : ι → H →ₗ[ℂ] H}

lemma IsQuery.inner_self_E (hE : IsQuery E) (x : ι) (v : H) :
    ⟪v, E x v⟫_ℂ = ⟪E x v, E x v⟫_ℂ := by
  rw [hE.selfadj, hE.idem]

lemma IsQuery.inner_orth (hE : IsQuery E) {x y : ι} (hxy : x ≠ y) (v w : H) :
    ⟪E x v, E y w⟫_ℂ = 0 := by
  rw [hE.selfadj, hE.orth x y w hxy, inner_zero_right]

lemma IsQuery.norm_query (hE : IsQuery E) (x : ι) (v : H) : ‖v - (2 : ℂ) • E x v‖ = ‖v‖ := by
  have h0 : ⟪E x v, v - E x v⟫_ℂ = 0 := by
    rw [inner_sub_right, hE.selfadj, hE.selfadj x v (E x v), hE.idem, sub_self]
  have := norm_sub_eq_norm_add h0
  rw [sub_add_cancel] at this
  rw [← this, two_smul, sub_sub]

variable [Fintype ι]

/-- A query preserves the norm of the joint state. -/
theorem l2_query (hE : IsQuery E) (Ψ : ι → H) : l2 (query E Ψ) = l2 Ψ := by
  simp only [l2, query, hE.norm_query]

/-- `h` is the same before and after the query: `ΠΨ' = -ΠΨ`. -/
theorem hq_query (hE : IsQuery E) (Ψ : ι → H) : hq E (query E Ψ) = hq E Ψ := by
  have : piPsi E (query E Ψ) = fun x => (-1 : ℂ) • piPsi E Ψ x := by
    funext x
    simp only [piPsi, query, map_sub, map_smul, hE.idem]
    rw [two_smul, sub_add_cancel_left, neg_one_smul]
  rw [hq, hq, this, l2_smul]; simp

lemma re_ip_piPsi (hE : IsQuery E) (Ψ : ι → H) : RCLike.re (ip Ψ (piPsi E Ψ)) = hq E Ψ := by
  rw [hq, l2_sq_eq_re_ip]
  congr 1
  exact sum_congr rfl fun x _ => hE.inner_self_E x (Ψ x)

lemma piPsi_orth [DecidableEq ι] (hE : IsQuery E) (Ψ : ι → H) :
    ∀ x y, x ≠ y → ⟪piPsi E Ψ x, piPsi E Ψ y⟫_ℂ = 0 := fun _ _ hxy => hE.inner_orth hxy _ _

end Query

section LemmaA

variable [NeZero K] [NeZero b] {E : Fin K × Fin b → H →ₗ[ℂ] H}

/-- Pairwise orthogonal states: `‖Π₁Χ‖² = h / N` and `‖Π₁Χ‖² + ‖Π₂Χ‖² = h / b`. -/
lemma orth_parts (Χ : Fin K × Fin b → H) (h : ∀ x y, x ≠ y → ⟪Χ x, Χ y⟫_ℂ = 0) :
    l2 (P1 Χ) ^ 2 = l2 Χ ^ 2 / (K * b) ∧
      l2 (P1 Χ) ^ 2 + l2 (P2 Χ) ^ 2 = l2 Χ ^ 2 / b := by
  classical
  have hK : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  have hb : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne b)
  constructor
  · rw [l2_P1_sq, gavg, norm_mean_sq_of_orth Χ h, l2_sq]
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    field_simp
  · rw [l2_P1_P2_sq, l2_sq, Fintype.sum_prod_type]
    have hk : ∀ k, ‖bavg Χ k‖ ^ 2 = (1 / (b : ℝ)) ^ 2 * ∑ i, ‖Χ (k, i)‖ ^ 2 := fun k => by
      have := norm_mean_sq_of_orth (fun i => Χ (k, i))
        (fun i j hij => h _ _ (fun he => hij (Prod.ext_iff.1 he).2))
      rw [Fintype.card_fin] at this
      exact this
    simp only [hk, ← mul_sum]
    field_simp

/-- Lemma A (a): `‖Π₁ΠΨ‖² = h / N`, `‖Π₂ΠΨ‖² = (K - 1) h / N`, `‖Π₃ΠΨ‖² = (N - K) h / N`. -/
theorem query_part_sq (hE : IsQuery E) (Ψ : Fin K × Fin b → H) :
    l2 (P1 (piPsi E Ψ)) ^ 2 = hq E Ψ / (K * b) ∧
      l2 (P2 (piPsi E Ψ)) ^ 2 = ((K : ℝ) - 1) * hq E Ψ / (K * b) ∧
      l2 (P3 (piPsi E Ψ)) ^ 2 = ((K : ℝ) * b - K) * hq E Ψ / (K * b) := by
  classical
  have hK : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  have hb : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne b)
  obtain ⟨h1, h12⟩ := orth_parts (piPsi E Ψ) (piPsi_orth hE Ψ)
  have hall := l2_sq_decomp_raw (piPsi E Ψ)
  rw [hq]
  refine ⟨h1, ?_, ?_⟩
  · have : l2 (P2 (piPsi E Ψ)) ^ 2 = l2 (piPsi E Ψ) ^ 2 / b - l2 (piPsi E Ψ) ^ 2 / (K * b) := by
      linarith
    rw [this]; field_simp
  · have : l2 (P3 (piPsi E Ψ)) ^ 2 = l2 (piPsi E Ψ) ^ 2 - l2 (piPsi E Ψ) ^ 2 / b := by
      linarith
    rw [this]; field_simp

/-- Lemma A (a), square-root form. -/
theorem query_part_norm (hK : 1 < K) (hE : IsQuery E) (Ψ : Fin K × Fin b → H) :
    l2 (P1 (piPsi E Ψ)) = √(hq E Ψ) / √((K : ℝ) * b) ∧
      l2 (P2 (piPsi E Ψ)) = √(hq E Ψ) * √((K : ℝ) - 1) / √((K : ℝ) * b) ∧
      l2 (P3 (piPsi E Ψ)) = √(hq E Ψ) * √(1 - (K : ℝ) / (K * b)) := by
  have hKr : (1 : ℝ) < K := by exact_mod_cast hK
  have hb : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne b)
  have hN : (0 : ℝ) < K * b := by positivity
  have hh : 0 ≤ hq E Ψ := by rw [hq]; positivity
  obtain ⟨a1, a2, a3⟩ := query_part_sq hE Ψ
  refine ⟨?_, ?_, ?_⟩
  · rw [← sqrt_sq (l2_nonneg _), a1, sqrt_div hh]
  · rw [← sqrt_sq (l2_nonneg _), a2, mul_comm ((K : ℝ) - 1), mul_div_assoc, sqrt_mul hh,
      sqrt_div (by linarith)]
    ring
  · rw [← sqrt_sq (l2_nonneg _), a3, mul_comm _ (hq E Ψ), mul_div_assoc, sqrt_mul hh]
    congr 2
    field_simp

/-- Lemma A (b): `√h ≤ g(p, s, r) = (p + (K - 1) s) / √N + √(1 - K / N) r`, for every state. -/
theorem sqrt_h_le_g (hK : 1 < K) (hE : IsQuery E) (Ψ : Fin K × Fin b → H) :
    √(hq E Ψ) ≤ gq K ((K : ℝ) * b) (pp Ψ) (ss Ψ) (rr Ψ) := by
  have hKr : (1 : ℝ) < K := by exact_mod_cast hK
  have hb : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne b)
  have hN : (0 : ℝ) < K * b := by positivity
  obtain ⟨n1, n2, n3⟩ := query_part_norm hK hE Ψ
  set a := √(hq E Ψ) with ha
  have ha0 : 0 ≤ a := sqrt_nonneg _
  have hh : hq E Ψ = a ^ 2 := by rw [ha, sq_sqrt (by rw [hq]; positivity)]
  have hKK : √((K : ℝ) - 1) * √((K : ℝ) - 1) = (K : ℝ) - 1 := mul_self_sqrt (by linarith)
  have hss : 0 ≤ ss Ψ := div_nonneg (l2_nonneg _) (sqrt_nonneg _)
  have hg0 : 0 ≤ gq K ((K : ℝ) * b) (pp Ψ) (ss Ψ) (rr Ψ) := by
    unfold gq
    have := l2_nonneg (P1 Ψ); have := l2_nonneg (P3 Ψ)
    have : 0 ≤ ((K : ℝ) - 1) * ss Ψ := mul_nonneg (by linarith) hss
    unfold pp rr; positivity
  -- `h = re ⟪Ψ, ΠΨ⟫ = ∑_j re ⟪Π_jΨ, Π_jΠΨ⟫ ≤ ∑_j ‖Π_jΨ‖ ‖Π_jΠΨ‖`
  have key : a ^ 2 ≤ a * gq K ((K : ℝ) * b) (pp Ψ) (ss Ψ) (rr Ψ) := by
    have e := re_ip_piPsi hE Ψ
    rw [ip_decomp, map_add, map_add] at e
    have b1 := re_ip_le (P1 Ψ) (P1 (piPsi E Ψ))
    have b2 := re_ip_le (P2 Ψ) (P2 (piPsi E Ψ))
    have b3 := re_ip_le (P3 Ψ) (P3 (piPsi E Ψ))
    rw [n1] at b1; rw [n2, l2_P2_eq hK] at b2; rw [n3] at b3
    have hsum : a ^ 2 ≤ l2 (P1 Ψ) * (a / √((K : ℝ) * b)) +
        √((K : ℝ) - 1) * ss Ψ * (a * √((K : ℝ) - 1) / √((K : ℝ) * b)) +
        l2 (P3 Ψ) * (a * √(1 - (K : ℝ) / (K * b))) := by
      rw [← hh, ← e]; linarith
    refine hsum.trans (le_of_eq ?_)
    unfold gq pp rr
    linear_combination (ss Ψ * a / √((K : ℝ) * b)) * hKK
  rcases eq_or_lt_of_le ha0 with h0 | hpos
  · rw [← h0]; exact hg0
  · nlinarith

/-- Lemma A (b) at the state after the query. -/
theorem sqrt_h_le_g_after (hK : 1 < K) (hE : IsQuery E) (Ψ : Fin K × Fin b → H) :
    √(hq E Ψ) ≤ gq K ((K : ℝ) * b) (pp (query E Ψ)) (ss (query E Ψ)) (rr (query E Ψ)) := by
  rw [← hq_query hE Ψ]; exact sqrt_h_le_g hK hE _

/-- Lemma A (c) for `p`: `|p' - p| ≤ 2 √(h / N)`. -/
theorem pp_query_step (hE : IsQuery E) (Ψ : Fin K × Fin b → H) :
    |pp (query E Ψ) - pp Ψ| ≤ 2 * √(hq E Ψ / ((K : ℝ) * b)) := by
  have hb : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne b)
  have := l2_sub_two_smul (P1 Ψ) (P1 (piPsi E Ψ))
  rw [← P1_sub_smul] at this
  rw [← (query_part_sq hE Ψ).1, sqrt_sq (l2_nonneg _)]
  exact this

/-- Lemma A (c) for `s`: `|s' - s| ≤ 2 √(h / N)`. -/
theorem ss_query_step (hK : 1 < K) (hE : IsQuery E) (Ψ : Fin K × Fin b → H) :
    |ss (query E Ψ) - ss Ψ| ≤ 2 * √(hq E Ψ / ((K : ℝ) * b)) := by
  have hKr : (1 : ℝ) < K := by exact_mod_cast hK
  have hb : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne b)
  have hS : 0 < √((K : ℝ) - 1) := sqrt_pos.2 (by linarith)
  have h1 := l2_sub_two_smul (P2 Ψ) (P2 (piPsi E Ψ))
  have h2 := (query_part_norm hK hE Ψ).2.1
  have hd : ss (query E Ψ) - ss Ψ = (l2 (P2 (query E Ψ)) - l2 (P2 Ψ)) / √((K : ℝ) - 1) := by
    rw [ss, ss, sub_div]
  rw [hd, abs_div, abs_of_pos hS, div_le_iff₀ hS, sqrt_div (by rw [hq]; positivity)]
  have : l2 (P2 (query E Ψ)) = l2 (P2 (fun x => Ψ x - (2 : ℂ) • piPsi E Ψ x)) := rfl
  rw [this, P2_sub_smul]
  calc _ ≤ 2 * l2 (P2 (piPsi E Ψ)) := h1
    _ = 2 * (√(hq E Ψ) / √((K : ℝ) * b)) * √((K : ℝ) - 1) := by rw [h2]; ring

/-! ## Lemma B -/

/-- Lemma B (start): if all states are equal, then `s = r = 0` and `p = ‖Ψ‖`. -/
theorem start_values (c : H) :
    pp (fun _ : Fin K × Fin b => c) = l2 (fun _ : Fin K × Fin b => c) ∧
      ss (fun _ : Fin K × Fin b => c) = 0 ∧ rr (fun _ : Fin K × Fin b => c) = 0 := by
  have hb : bavg (fun _ : Fin K × Fin b => c) = fun _ => c := funext fun k => mean_const c
  have hg : gavg (fun _ : Fin K × Fin b => c) = c := mean_const c
  refine ⟨?_, ?_, ?_⟩
  · show l2 (fun _ => gavg (fun _ : Fin K × Fin b => c)) = _
    rw [hg]
  · simp [ss, P2, hb, hg, l2]
  · simp [rr, P3, hb, l2]

/-- Lemma B (end): if the states of different blocks are orthogonal, then
`(K - 1) p² = ‖Π₂Ψ‖²`, that is `s = p`, and `K p² = p² + (K - 1) s²`. -/
theorem exact_end (hK : 1 < K) (Ψ : Fin K × Fin b → H)
    (horth : ∀ k l i j, k ≠ l → ⟪Ψ (k, i), Ψ (l, j)⟫_ℂ = 0) :
    ss Ψ = pp Ψ ∧ (K : ℝ) * pp Ψ ^ 2 = pp Ψ ^ 2 + ((K : ℝ) - 1) * ss Ψ ^ 2 := by
  classical
  have hKr : (1 : ℝ) < K := by exact_mod_cast hK
  have hb : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne b)
  have hbo : ∀ k l, k ≠ l → ⟪bavg Ψ k, bavg Ψ l⟫_ℂ = 0 := fun k l hkl =>
    inner_mean_mean_of_orth _ _ fun i j => horth k l i j hkl
  have h1 : l2 (P1 Ψ) ^ 2 = (b / K) * ∑ k, ‖bavg Ψ k‖ ^ 2 := by
    rw [l2_P1_sq, ← mean_bavg, norm_mean_sq_of_orth _ hbo, Fintype.card_fin]
    field_simp
  have h12 := l2_P1_P2_sq Ψ
  have hP2 : l2 (P2 Ψ) ^ 2 = ((K : ℝ) - 1) * l2 (P1 Ψ) ^ 2 := by
    rw [h1] at h12 ⊢
    have : l2 (P2 Ψ) ^ 2 = b * ∑ k, ‖bavg Ψ k‖ ^ 2 - b / K * ∑ k, ‖bavg Ψ k‖ ^ 2 := by linarith
    rw [this]; field_simp
  have hs := ss_sq hK Ψ
  have hss : ss Ψ ^ 2 = pp Ψ ^ 2 := by
    rw [pp]
    have : ((K : ℝ) - 1) * (ss Ψ ^ 2 - l2 (P1 Ψ) ^ 2) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  have hs0 : 0 ≤ ss Ψ := div_nonneg (l2_nonneg _) (sqrt_nonneg _)
  have hp0 : 0 ≤ pp Ψ := l2_nonneg _
  refine ⟨?_, by rw [hss]; ring⟩
  nlinarith [sq_nonneg (ss Ψ - pp Ψ), sq_nonneg (ss Ψ + pp Ψ)]

end LemmaA

/-! ## Theorem 1 end to end -/

/-- Theorem 1 (a), end to end. An algorithm on a complex inner product space `H` starts in
`Ψ_0 x = v / √N` with a unit vector `v`, and alternates unitaries `U_t` on `H` with queries
`Ψ_{t+1} = query E (U_t Ψ_t)`, where the `E_x` are mutually orthogonal orthogonal projectors. If after
`T` queries the states of different blocks are orthogonal (the block is named exactly), then
`T ≥ arccos (1 / √K) / (2 arcsin (1 / √N))`, `N = K b`. -/
theorem exact_search_lower_bound {K b T : ℕ} (hK : 1 < K) (hb : 0 < b)
    {E : Fin K × Fin b → H →ₗ[ℂ] H} (hE : IsQuery E) (U : ℕ → H →ₗᵢ[ℂ] H) {v : H}
    (hv : ‖v‖ = 1) (Ψ : ℕ → Fin K × Fin b → H)
    (h0 : ∀ x, Ψ 0 x = (((1 / √((K : ℝ) * b) : ℝ)) : ℂ) • v)
    (hstep : ∀ t < T, Ψ (t + 1) = query E (fun x => U t (Ψ t x)))
    (hexact : ∀ k l i j, k ≠ l → ⟪Ψ T (k, i), Ψ T (l, j)⟫_ℂ = 0) :
    arccos (1 / √(K : ℝ)) / (2 * arcsin (1 / √((K : ℝ) * b))) ≤ T := by
  have : NeZero K := ⟨by omega⟩
  have : NeZero b := ⟨by omega⟩
  have hKr : (1 : ℝ) < K := by exact_mod_cast hK
  have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hN : (0 : ℝ) < K * b := by positivity
  -- the norm of the joint state stays `1`
  have hl0 : l2 (Ψ 0) = 1 := by
    have : Ψ 0 = fun _ => (((1 / √((K : ℝ) * b) : ℝ)) : ℂ) • v := funext h0
    rw [this, l2]
    simp only [norm_smul, hv, mul_one, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), div_pow, one_pow,
      sq_sqrt hN.le]
    push_cast
    rw [mul_one_div_cancel hN.ne', sqrt_one]
  have hl : ∀ t ≤ T, l2 (Ψ t) = 1 := by
    intro t ht
    induction t with
    | zero => exact hl0
    | succ n ih =>
      rw [hstep n (by omega), l2_query hE, l2_applyU]
      exact ih (by omega)
  have hnorm : ∀ t < T, pp (Ψ t) ^ 2 + ((K : ℝ) - 1) * ss (Ψ t) ^ 2 + rr (Ψ t) ^ 2 = 1 := by
    intro t ht
    rw [← l2_sq_decomp hK, hl t ht.le, one_pow]
  have hp0 : pp (Ψ 0) = 1 := by
    have : Ψ 0 = fun _ => (((1 / √((K : ℝ) * b) : ℝ)) : ℂ) • v := funext h0
    rw [← hl0, this]; exact (start_values _).1
  have hst : ∀ t < T, pp (Ψ t) - 2 / √((K : ℝ) * b) *
      gq K ((K : ℝ) * b) (pp (Ψ t)) (ss (Ψ t)) (rr (Ψ t)) ≤ pp (Ψ (t + 1)) := by
    intro t ht
    set Φ : Fin K × Fin b → H := fun x => U t (Ψ t x)
    have e1 := pp_query_step hE Φ
    have e2 := sqrt_h_le_g hK hE Φ
    rw [pp_applyU, ss_applyU, rr_applyU] at e2
    rw [pp_applyU] at e1
    rw [hstep t ht]
    have hsq : √(hq E Φ / ((K : ℝ) * b)) = √(hq E Φ) / √((K : ℝ) * b) :=
      sqrt_div (by rw [hq]; positivity) _
    rw [hsq] at e1
    have hsN : 0 < √((K : ℝ) * b) := sqrt_pos.2 hN
    have : 2 * (√(hq E Φ) / √((K : ℝ) * b)) ≤
        2 / √((K : ℝ) * b) * gq K ((K : ℝ) * b) (pp (Ψ t)) (ss (Ψ t)) (rr (Ψ t)) := by
      rw [div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right e2 hsN.le) (by norm_num)
    linarith [(abs_le.1 e1).1]
  have hend : pp (Ψ T) ≤ 1 / √(K : ℝ) := by
    obtain ⟨_, hK2⟩ := exact_end hK (Ψ T) hexact
    have hd := l2_sq_decomp hK (Ψ T)
    rw [hl T le_rfl] at hd
    have hr := sq_nonneg (rr (Ψ T))
    have hpK : pp (Ψ T) ^ 2 ≤ 1 / K := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    rw [← sqrt_one, ← sqrt_div' 1 (by linarith : (0 : ℝ) ≤ K)]
    exact le_sqrt_of_sq_le hpK
  exact exact_query_bound hKr.le (by nlinarith) hnorm hp0 hst hend

/-! ## Non-vacuity -/

/-- Rank-one projectors `E_x w = ⟪e_x, w⟫ e_x` onto an orthonormal family form a query. -/
theorem isQuery_rankOne {ι : Type*} [DecidableEq ι] (e : ι → H) (he : Orthonormal ℂ e) :
    IsQuery (fun x => (innerₛₗ ℂ (e x)).smulRight (e x)) := by
  have hii : ∀ i j, ⟪e i, e j⟫_ℂ = if i = j then 1 else 0 := orthonormal_iff_ite.1 he
  refine ⟨fun x v => ?_, fun x v w => ?_, fun x y v hxy => ?_⟩
  · simp only [LinearMap.smulRight_apply, innerₛₗ_apply_apply, inner_smul_right, hii, if_pos,
      mul_one]
  · simp only [LinearMap.smulRight_apply, innerₛₗ_apply_apply, inner_smul_left, inner_smul_right,
      inner_conj_symm]
    ring
  · simp only [LinearMap.smulRight_apply, innerₛₗ_apply_apply, inner_smul_right, hii,
      if_neg hxy, mul_zero, zero_smul]

/-- Two states after one Grover query are orthogonal when every `‖E_x v‖² = 1/4`. -/
lemma grover_orth {ι : Type*} {E : ι → H →ₗ[ℂ] H} (hE : IsQuery E) {v : H} (hvv : ⟪v, v⟫_ℂ = 1)
    (hz : ∀ z, ⟪E z v, E z v⟫_ℂ = 1 / 4) {x y : ι} (hxy : x ≠ y) :
    ⟪v - (2 : ℂ) • E x v, v - (2 : ℂ) • E y v⟫_ℂ = 0 := by
  have h1 : ⟪v, E y v⟫_ℂ = 1 / 4 := by rw [hE.inner_self_E, hz]
  have h2 : ⟪E x v, v⟫_ℂ = 1 / 4 := by rw [hE.selfadj, hE.inner_self_E, hz]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hvv, h1, h2,
    hE.inner_orth hxy, map_ofNat]
  norm_num

/-- Non-vacuity of `exact_search_lower_bound`: Grover search with `N = K = 4` (`b = 1`) and one query
on `H = ℂ^4` is exact, so it satisfies every hypothesis with `T = 1`. -/
theorem exact_search_instance :
    ∃ (E : Fin 4 × Fin 1 → EuclideanSpace ℂ (Fin 4 × Fin 1) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4 × Fin 1))
      (v : EuclideanSpace ℂ (Fin 4 × Fin 1)) (Ψ : ℕ → Fin 4 × Fin 1 → EuclideanSpace ℂ (Fin 4 × Fin 1)),
      IsQuery E ∧ ‖v‖ = 1 ∧
      (∀ x, Ψ 0 x = (((1 / √(((4 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) : ℝ)) : ℂ) • v) ∧
      (∀ t < 1, Ψ (t + 1) = query E (fun x => (LinearIsometry.id :
        EuclideanSpace ℂ (Fin 4 × Fin 1) →ₗᵢ[ℂ] _) (Ψ t x))) ∧
      (∀ k l i j, k ≠ l → ⟪Ψ 1 (k, i), Ψ 1 (l, j)⟫_ℂ = 0) := by
  classical
  set e : Fin 4 × Fin 1 → EuclideanSpace ℂ (Fin 4 × Fin 1) := fun i => EuclideanSpace.single i 1
  have he : Orthonormal ℂ e := EuclideanSpace.orthonormal_single
  have hii : ∀ i j, ⟪e i, e j⟫_ℂ = if i = j then 1 else 0 := orthonormal_iff_ite.1 he
  set E : Fin 4 × Fin 1 → EuclideanSpace ℂ (Fin 4 × Fin 1) →ₗ[ℂ] _ :=
    fun x => (innerₛₗ ℂ (e x)).smulRight (e x)
  have hE : IsQuery E := isQuery_rankOne e he
  set v : EuclideanSpace ℂ (Fin 4 × Fin 1) := ∑ y, (1 / 2 : ℂ) • e y
  have hev : ∀ z, ⟪e z, v⟫_ℂ = 1 / 2 := fun z => by
    simp [v, inner_sum, inner_smul_right, hii]
  have hEv : ∀ z, E z v = (1 / 2 : ℂ) • e z := fun z => by
    simp only [E, LinearMap.smulRight_apply, innerₛₗ_apply_apply, hev]
  have hvv : ⟪v, v⟫_ℂ = 1 := by
    calc ⟪v, v⟫_ℂ = ⟪∑ y, (1 / 2 : ℂ) • e y, v⟫_ℂ := rfl
      _ = ∑ y, (starRingEnd ℂ) (1 / 2) * ⟪e y, v⟫_ℂ := by
        rw [sum_inner]; simp only [inner_smul_left]
      _ = 1 := by
        simp only [hev, map_div₀, map_one, map_ofNat, sum_const, card_univ, Fintype.card_prod,
          Fintype.card_fin, nsmul_eq_mul]
        norm_num
  have hv : ‖v‖ = 1 := by
    have h := inner_self_eq_norm_sq (𝕜 := ℂ) v
    rw [hvv, RCLike.one_re] at h
    nlinarith [norm_nonneg v]
  have hq4 : ∀ z, ⟪E z v, E z v⟫_ℂ = 1 / 4 := fun z => by
    rw [hEv, inner_smul_left, inner_smul_right, hii, if_pos rfl, map_div₀, map_one, map_ofNat]
    norm_num
  set c : ℂ := (((1 / √(((4 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) : ℝ)) : ℂ)
  refine ⟨E, v, fun t x => if t = 0 then c • v else c • v - (2 : ℂ) • E x (c • v), hE, hv,
    fun x => by simp, fun t ht => ?_, fun k l i j hkl => ?_⟩
  · obtain rfl : t = 0 := by omega
    funext x; simp [query]
  · have hx : (k, i) ≠ (l, j) := fun h => hkl (Prod.ext_iff.1 h).1
    simp only [one_ne_zero, ite_false, map_smul]
    rw [show c • v - (2 : ℂ) • c • E (k, i) v = c • (v - (2 : ℂ) • E (k, i) v) by
          rw [smul_sub, smul_comm],
        show c • v - (2 : ℂ) • c • E (l, j) v = c • (v - (2 : ℂ) • E (l, j) v) by
          rw [smul_sub, smul_comm],
        inner_smul_left, inner_smul_right, grover_orth hE hvv hq4 hx]
    ring

end PartialSearch
