import SelfPred.Turn

/-!
# Linear self-predictive learning: the value of `f` under a sign pattern of the predictor

For a symmetric `T : n × n` and an orthonormal frame `Φ : n × k`, the predictor `Q = Φᵀ T Φ` is a compression of `T`.
If `Q` has at most `p` positive and at most `k - p` negative eigenvalues, then `f(Φ) = tr Q²` is at most the sum `F`
of the squares of the `p` largest and the `k - p` smallest eigenvalues of `T` (Theorem 3 (i)). The inputs are:

* `CauchyInterlacing`: the interlacing theorem for compressions, a classical result taken as a hypothesis;
* `trace_sq_eq`: `tr A² = Σᵢ λᵢ(A)²` for a symmetric `A`, from the spectral theorem;
* `sum_sq_le`: the bound for sequences with this sign pattern that interlace with two others.

The main statement is `f_le_of_signs`.
-/

set_option linter.unusedSectionVars false

open Matrix Finset

namespace SelfPred

/-- The eigenvalues of a symmetric matrix in decreasing order, as a sequence (zero beyond the size). -/
noncomputable def sortedEig {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℝ} (hA : A.IsHermitian)
    (i : ℕ) : ℝ :=
  if h : i < Fintype.card m then hA.eigenvalues₀ ⟨i, h⟩ else 0

/-- The interlacing theorem for compressions (R. A. Horn and C. R. Johnson, Matrix Analysis, 2nd ed., Corollary 4.3.37,
the separation theorem): if `Φ : n × k` has orthonormal columns and `T` is symmetric, the eigenvalues of `Φᵀ T Φ` in
decreasing order satisfy `λᵢ(T) ≥ λᵢ(Φᵀ T Φ) ≥ λ_{n-k+i}(T)` for `i < k`. -/
def CauchyInterlacing : Prop :=
  ∀ (n k : ℕ) (T : Matrix (Fin n) (Fin n) ℝ) (Φ : Matrix (Fin n) (Fin k) ℝ) (hT : T.IsHermitian)
    (hQ : (Φᵀ * T * Φ).IsHermitian), Φᵀ * Φ = 1 → ∀ i < k,
    sortedEig hQ i ≤ sortedEig hT i ∧ sortedEig hT (n - k + i) ≤ sortedEig hQ i

/-- `tr A² = Σᵢ λᵢ(A)²` for a symmetric real matrix. -/
theorem trace_sq_eq {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℝ} (hA : A.IsHermitian) :
    trace (A * A) = ∑ i, hA.eigenvalues i ^ 2 := by
  conv_lhs => rw [hA.spectral_theorem]
  rw [← map_mul, Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul,
    diagonal_mul_diagonal, trace_diagonal]
  simp [sq]

/-- The sum of the squared eigenvalues over the sorted sequence. -/
lemma sum_eig_sq {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsHermitian) :
    ∑ i, hA.eigenvalues i ^ 2 = ∑ i ∈ range k, sortedEig hA i ^ 2 := by
  have e : ∑ i, hA.eigenvalues i ^ 2 = ∑ j, hA.eigenvalues₀ j ^ 2 := by
    unfold IsHermitian.eigenvalues
    exact Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin _)).symm (fun j => hA.eigenvalues₀ j ^ 2)
  rw [e]
  have h2 := Fin.sum_univ_eq_sum_range (fun i => sortedEig hA i ^ 2) (Fintype.card (Fin k))
  rw [Fintype.card_fin] at h2
  rw [← h2]
  refine Fintype.sum_equiv (finCongr (Fintype.card_fin k)) _ _ ?_
  intro j
  simp only [sortedEig, finCongr_apply, Fin.val_cast]
  rw [dif_pos (by simpa using j.2)]

/-- **The bound for interlacing sequences.** If `μ₀, …, μ_{k-1}` has its first `p` entries nonnegative and the others
nonpositive, `μᵢ ≤ dᵢ` and `uⱼ ≤ μ_{k-1-j}`, then `Σ μᵢ² ≤ Σ_{i<p} dᵢ² + Σ_{j<k-p} uⱼ²`. -/
theorem sum_sq_le {k p : ℕ} (hp : p ≤ k) (μ d u : ℕ → ℝ) (hpos : ∀ i < p, 0 ≤ μ i)
    (hneg : ∀ i, p ≤ i → i < k → μ i ≤ 0) (hd : ∀ i < k, μ i ≤ d i) (hu : ∀ j < k, u j ≤ μ (k - 1 - j)) :
    ∑ i ∈ range k, μ i ^ 2 ≤ ∑ i ∈ range p, d i ^ 2 + ∑ j ∈ range (k - p), u j ^ 2 := by
  rw [← sum_range_add_sum_Ico _ hp, sum_Ico_eq_sum_range, ← sum_range_reflect (fun j => μ (p + j) ^ 2) (k - p)]
  beta_reduce
  have hre : ∀ j ∈ range (k - p), μ (p + (k - p - 1 - j)) ^ 2 = μ (k - 1 - j) ^ 2 := by
    intro j hj
    rw [mem_range] at hj
    congr 2
    omega
  rw [sum_congr rfl hre]
  apply add_le_add
  · refine sum_le_sum fun i hi => ?_
    rw [mem_range] at hi
    have h0 := hpos i hi
    have h1 := hd i (by omega)
    nlinarith
  · refine sum_le_sum fun j hj => ?_
    rw [mem_range] at hj
    have h1 := hneg (k - 1 - j) (by omega) (by omega)
    have h2 := hu j (by omega)
    nlinarith

/-- **Theorem 3 (i), the bound.** Let `T` be symmetric, `Φ : n × k` orthonormal with `k ≤ n`, and let the predictor
`Q = Φᵀ T Φ` have its `p` largest eigenvalues nonnegative and the others nonpositive. Then `f(Φ) = tr Q²` is at most
the sum of the squares of the `p` largest and of the `k - p` smallest eigenvalues of `T`. -/
theorem f_le_of_signs (hI : CauchyInterlacing) {n k : ℕ} (hkn : k ≤ n) {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T.IsHermitian) {Φ : Matrix (Fin n) (Fin k) ℝ} (hΦ : Φᵀ * Φ = 1) (hQ : (Qm T Φ).IsHermitian) {p : ℕ}
    (hp : p ≤ k) (hpos : ∀ i < p, 0 ≤ sortedEig hQ i) (hneg : ∀ i, p ≤ i → i < k → sortedEig hQ i ≤ 0) :
    fobj T Φ ≤ ∑ i ∈ range p, sortedEig hT i ^ 2 + ∑ j ∈ range (k - p), sortedEig hT (n - 1 - j) ^ 2 := by
  have hI' := hI n k T Φ hT hQ hΦ
  rw [fobj, trace_sq_eq hQ, sum_eig_sq hQ]
  refine sum_sq_le hp _ _ _ hpos hneg (fun i hi => (hI' i hi).1) ?_
  intro j hj
  have h := (hI' (k - 1 - j) (by omega)).2
  rwa [show n - k + (k - 1 - j) = n - 1 - j by omega] at h

/-- The bound is attained: if `T Φ = Φ M` with `M` diagonal, then `f(Φ) = Σᵢ Mᵢᵢ²`. -/
theorem f_of_invariant {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    {T : Matrix n n ℝ} {Φ : Matrix n k ℝ} (hΦ : Φᵀ * Φ = 1) {m : k → ℝ} (hTΦ : T * Φ = Φ * diagonal m) :
    fobj T Φ = ∑ i, m i ^ 2 := by
  have hQ : Qm T Φ = diagonal m := by
    rw [Qm, Matrix.mul_assoc, hTΦ, ← Matrix.mul_assoc, hΦ, Matrix.one_mul]
  rw [fobj, hQ, diagonal_mul_diagonal, trace_diagonal]
  simp [sq]

/-! ### Non-vacuity -/

lemma sortedEig_of_lt {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℝ} (hA : A.IsHermitian) {i : ℕ}
    (h : i < Fintype.card m) : sortedEig hA i = hA.eigenvalues₀ ⟨i, h⟩ := dif_pos h

/-- Sums of any function of the eigenvalues over the sorted sequence. -/
lemma sum_eig_fun {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsHermitian) (g : ℝ → ℝ) :
    ∑ i, g (hA.eigenvalues i) = ∑ i ∈ range k, g (sortedEig hA i) := by
  have e : ∑ i, g (hA.eigenvalues i) = ∑ j, g (hA.eigenvalues₀ j) := by
    unfold IsHermitian.eigenvalues
    exact Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin _)).symm (fun j => g (hA.eigenvalues₀ j))
  rw [e]
  have h2 := Fin.sum_univ_eq_sum_range (fun i => g (sortedEig hA i)) (Fintype.card (Fin k))
  rw [Fintype.card_fin] at h2
  rw [← h2]
  refine Fintype.sum_equiv (finCongr (Fintype.card_fin k)) _ _ ?_
  intro j
  simp only [sortedEig, finCongr_apply, Fin.val_cast]
  rw [dif_pos (by simpa using j.2)]

/-- `tr A = Σᵢ λᵢ(A)` over the sorted sequence. -/
lemma trace_eq_sum_sorted {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsHermitian) :
    trace A = ∑ i ∈ range k, sortedEig hA i := by
  rw [hA.trace_eq_sum_eigenvalues]
  simpa using sum_eig_fun hA id

/-- The example `T = diag(2, -1)`. -/
def exT : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, -1]
/-- The frame along the first coordinate. -/
def exΦ : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]

lemma exT_herm : exT.IsHermitian :=
  IsHermitian.ext fun i j => by fin_cases i <;> fin_cases j <;> simp [exT]

lemma exQ_eq : Qm exT exΦ = !![2] := by
  ext i j; fin_cases i; fin_cases j; simp [Qm, exT, exΦ, Matrix.mul_apply, Fin.sum_univ_two]

lemma exQ_herm : (Qm exT exΦ).IsHermitian := by
  rw [exQ_eq]; exact IsHermitian.ext fun i j => by fin_cases i; fin_cases j; simp

/-- The sorted eigenvalues of `diag(2, -1)` are `2` and `-1`. -/
lemma exT_eig : sortedEig exT_herm 0 = 2 ∧ sortedEig exT_herm 1 = -1 := by
  have hs := trace_eq_sum_sorted exT_herm
  have hq := trace_sq_eq exT_herm
  rw [sum_eig_sq exT_herm] at hq
  have h01 : sortedEig exT_herm 1 ≤ sortedEig exT_herm 0 := by
    rw [sortedEig_of_lt exT_herm (by simp : 1 < Fintype.card (Fin 2)),
      sortedEig_of_lt exT_herm (by simp : 0 < Fintype.card (Fin 2))]
    exact exT_herm.eigenvalues₀_antitone (Fin.mk_le_mk.2 (by norm_num))
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hs hq
  have tr1 : trace exT = 1 := by simp [exT, trace_fin_two]; norm_num
  have tr2 : trace (exT * exT) = 5 := by
    simp [exT, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  rw [tr1] at hs; rw [tr2] at hq
  set a := sortedEig exT_herm 0; set b := sortedEig exT_herm 1
  have hb : b = 1 - a := by linarith
  rw [hb] at hq h01 ⊢
  have : (a - 2) * (a + 1) = 0 := by nlinarith
  rcases mul_eq_zero.1 this with h | h
  · constructor <;> linarith
  · exfalso; linarith

/-- The eigenvalue of the compression `Q = (2)`. -/
lemma exQ_eig : sortedEig exQ_herm 0 = 2 := by
  have hs := trace_eq_sum_sorted exQ_herm
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hs
  rw [← hs, exQ_eq]; simp

/-- **Content of Theorem 3 (i).** For `T = diag(2, -1)`, `k = 1` and the frame `Φ = e₁`, the hypotheses of
`f_le_of_signs` hold with `p = 1`, the bound is attained, and the bound for the other sign pattern `p = 0` fails, so
the sign hypothesis cannot be dropped. -/
theorem f_le_of_signs_content :
    exΦᵀ * exΦ = 1 ∧ (∀ i < 1, 0 ≤ sortedEig exQ_herm i) ∧ (∀ i, 1 ≤ i → i < 1 → sortedEig exQ_herm i ≤ 0) ∧
    fobj exT exΦ = ∑ i ∈ range 1, sortedEig exT_herm i ^ 2 + ∑ j ∈ range (1 - 1), sortedEig exT_herm (2 - 1 - j) ^ 2 ∧
    ∑ i ∈ range 0, sortedEig exT_herm i ^ 2 + ∑ j ∈ range (1 - 0), sortedEig exT_herm (2 - 1 - j) ^ 2 <
      fobj exT exΦ := by
  have hf : fobj exT exΦ = 4 := by
    rw [fobj, exQ_eq]; simp [trace_fin_one] <;> norm_num
  obtain ⟨h0, h1⟩ := exT_eig
  refine ⟨?_, ?_, fun i h1i hi => absurd hi (by omega), ?_, ?_⟩
  · ext i j; fin_cases i; fin_cases j; simp [exΦ, Matrix.mul_apply, Fin.sum_univ_two]
  · intro i hi
    have : i = 0 := by omega
    subst this; rw [exQ_eig]; norm_num
  · rw [hf]; simp [h0] <;> norm_num
  · rw [hf]; simp [h1] <;> norm_num

end SelfPred
