import Mathlib

/-!
# A JEPA world model in a linear world: the prediction loss of a whitened latent

In whitened coordinates the world is given by `At : d × d`, `Bt : d × m`, `Qt : d × d` with
`At Atᵀ + Bt Btᵀ + Qt = 1` (the stationary covariance is the identity). A latent with unit covariance is `z = Uᵀ s`
with `Uᵀ U = 1`. With `M = Uᵀ At U` and `G = Uᵀ Bt`, the second moments are `Cov(z', z) = M`, `Cov(z', a) = G`,
`Cov(z) = Cov(z') = 1`, `Cov(a) = 1`, `Cov(z, a) = 0`, so the error of the linear predictor `P z + R a` is
`predErr M G P R = tr(1 - P Mᵀ - M Pᵀ - R Gᵀ - G Rᵀ + P Pᵀ + R Rᵀ)`.

* `predErr_eq`: `predErr = ‖P - M‖² + ‖R - G‖² + (K - ‖M‖² - ‖G‖²)`, so the best predictor is `P = M`, `R = G`
  (`predErr_min`).
* `loss_eq`: `K - ‖M‖² - ‖G‖² = tr(Uᵀ Qt U) + tr(Uᵀ At (1 - U Uᵀ) Atᵀ U)`: fresh noise plus leakage (Theorem 1).
* `leak_nonneg`, `noise_le_loss`: the leakage is nonnegative, so the noise share is at most the loss.
* `response_le`: if `Qt - σ² Bt Btᵀ` is positive semidefinite, `σ² ‖G‖² ≤ loss` (Theorem 2).
-/

set_option linter.unusedSectionVars false

open Matrix

namespace LewmLinear

variable {d m k : Type*} [Fintype d] [Fintype m] [Fintype k] [DecidableEq d] [DecidableEq m] [DecidableEq k]

/-- The latent transition matrix `M = Uᵀ At U`. -/
def Mm (At : Matrix d d ℝ) (U : Matrix d k ℝ) : Matrix k k ℝ := Uᵀ * At * U

/-- The action response `G = Uᵀ Bt`. -/
def Gm (Bt : Matrix d m ℝ) (U : Matrix d k ℝ) : Matrix k m ℝ := Uᵀ * Bt

/-- The error of the linear predictor `P z + R a`, from the second moments. -/
def predErr (M : Matrix k k ℝ) (G : Matrix k m ℝ) (P : Matrix k k ℝ) (R : Matrix k m ℝ) : ℝ :=
  trace ((1 : Matrix k k ℝ) - P * Mᵀ - M * Pᵀ - R * Gᵀ - G * Rᵀ + P * Pᵀ + R * Rᵀ)

/-- The loss of the latent: `K - ‖M‖² - ‖G‖²`. -/
def loss (At : Matrix d d ℝ) (Bt : Matrix d m ℝ) (U : Matrix d k ℝ) : ℝ :=
  (Fintype.card k : ℝ) - trace (Mm At U * (Mm At U)ᵀ) - trace (Gm Bt U * (Gm Bt U)ᵀ)

/-- Completing the square in the predictor. -/
theorem predErr_eq (M : Matrix k k ℝ) (G : Matrix k m ℝ) (P : Matrix k k ℝ) (R : Matrix k m ℝ) :
    predErr M G P R = trace ((P - M) * (P - M)ᵀ) + trace ((R - G) * (R - G)ᵀ) +
      ((Fintype.card k : ℝ) - trace (M * Mᵀ) - trace (G * Gᵀ)) := by
  unfold predErr
  simp only [Matrix.sub_mul, Matrix.mul_sub, transpose_sub, trace_sub, trace_add, trace_one]
  ring

lemma trace_mul_transpose_nonneg {a b : Type*} [Fintype a] [Fintype b] (X : Matrix a b ℝ) :
    0 ≤ trace (X * Xᵀ) := by
  rw [trace, Finset.sum_congr rfl (fun i _ => by rw [diag_apply, Matrix.mul_apply])]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
    rw [Matrix.transpose_apply]; exact mul_self_nonneg _

/-- The best linear predictor is `P = M`, `R = G`, with error `K - ‖M‖² - ‖G‖²`. -/
theorem predErr_min (M : Matrix k k ℝ) (G : Matrix k m ℝ) (P : Matrix k k ℝ) (R : Matrix k m ℝ) :
    predErr M G M G ≤ predErr M G P R ∧
      predErr M G M G = (Fintype.card k : ℝ) - trace (M * Mᵀ) - trace (G * Gᵀ) := by
  constructor
  · rw [predErr_eq, predErr_eq]
    simp only [sub_self, Matrix.zero_mul, trace_zero, zero_add]
    linarith [trace_mul_transpose_nonneg (P - M), trace_mul_transpose_nonneg (R - G)]
  · rw [predErr_eq]; simp

/-- **Theorem 1.** The loss is the noise share plus the leakage from the discarded directions. -/
theorem loss_eq {At : Matrix d d ℝ} {Bt : Matrix d m ℝ} {Qt : Matrix d d ℝ}
    (hW : At * Atᵀ + Bt * Btᵀ + Qt = 1) {U : Matrix d k ℝ} (hU : Uᵀ * U = 1) :
    loss At Bt U = trace (Uᵀ * Qt * U) + trace (Uᵀ * At * (1 - U * Uᵀ) * Atᵀ * U) := by
  have h1 : Uᵀ * (At * Atᵀ + Bt * Btᵀ + Qt) * U = 1 := by rw [hW, Matrix.mul_one, hU]
  have h2 : trace (Uᵀ * At * Atᵀ * U) + trace (Uᵀ * Bt * Btᵀ * U) + trace (Uᵀ * Qt * U) = (Fintype.card k : ℝ) := by
    have := congrArg trace h1
    simp only [Matrix.mul_add, Matrix.add_mul, trace_add, trace_one, ← Matrix.mul_assoc] at this
    linarith
  have hM : trace (Mm At U * (Mm At U)ᵀ) = trace (Uᵀ * At * (U * Uᵀ) * Atᵀ * U) := by
    simp only [Mm, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have hG : trace (Gm Bt U * (Gm Bt U)ᵀ) = trace (Uᵀ * Bt * Btᵀ * U) := by
    simp only [Gm, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have hL : trace (Uᵀ * At * (1 - U * Uᵀ) * Atᵀ * U) =
      trace (Uᵀ * At * Atᵀ * U) - trace (Uᵀ * At * (U * Uᵀ) * Atᵀ * U) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, trace_sub]
  rw [loss, hM, hG, hL]
  linarith

/-- The leakage is nonnegative. -/
theorem leak_nonneg (At : Matrix d d ℝ) {U : Matrix d k ℝ} (hU : Uᵀ * U = 1) :
    0 ≤ trace (Uᵀ * At * (1 - U * Uᵀ) * Atᵀ * U) := by
  have hP : (1 - U * Uᵀ) = (1 - U * Uᵀ) * (1 - U * Uᵀ)ᵀ := by
    have : U * Uᵀ * (U * Uᵀ) = U * Uᵀ := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul]
    simp only [transpose_sub, transpose_one, transpose_mul, transpose_transpose, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, Matrix.one_mul, this]
    abel
  have : Uᵀ * At * (1 - U * Uᵀ) * Atᵀ * U = (Uᵀ * At * (1 - U * Uᵀ)) * (Uᵀ * At * (1 - U * Uᵀ))ᵀ := by
    conv_lhs => rw [hP]
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [this]
  exact trace_mul_transpose_nonneg _

/-- The noise share of a latent is at most its loss. -/
theorem noise_le_loss {At : Matrix d d ℝ} {Bt : Matrix d m ℝ} {Qt : Matrix d d ℝ}
    (hW : At * Atᵀ + Bt * Btᵀ + Qt = 1) {U : Matrix d k ℝ} (hU : Uᵀ * U = 1) :
    trace (Uᵀ * Qt * U) ≤ loss At Bt U := by
  rw [loss_eq hW hU]; linarith [leak_nonneg At hU]

/-- **Theorem 2.** With actuator noise, `Qt - σ² Bt Btᵀ` positive semidefinite, the action response of every
whitened latent is bounded by its loss: `σ² ‖G‖² ≤ loss`. -/
theorem response_le {At : Matrix d d ℝ} {Bt : Matrix d m ℝ} {Qt : Matrix d d ℝ}
    (hW : At * Atᵀ + Bt * Btᵀ + Qt = 1) {σ2 : ℝ} (hQ : (Qt - σ2 • (Bt * Btᵀ)).PosSemidef)
    {U : Matrix d k ℝ} (hU : Uᵀ * U = 1) :
    σ2 * trace (Gm Bt U * (Gm Bt U)ᵀ) ≤ loss At Bt U := by
  have hpsd : (Uᵀ * (Qt - σ2 • (Bt * Btᵀ)) * U).PosSemidef := by
    have := hQ.conjTranspose_mul_mul_same U
    simpa [conjTranspose_eq_transpose_of_trivial] using this
  have htr := hpsd.trace_nonneg
  have hG : trace (Gm Bt U * (Gm Bt U)ᵀ) = trace (Uᵀ * (Bt * Btᵀ) * U) := by
    simp only [Gm, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, trace_sub, trace_smul,
    smul_eq_mul] at htr
  rw [hG]
  linarith [noise_le_loss hW hU]

/-- A latent with zero loss under actuator noise with `σ² > 0` has no action response. -/
theorem response_zero_of_loss_zero {At : Matrix d d ℝ} {Bt : Matrix d m ℝ} {Qt : Matrix d d ℝ}
    (hW : At * Atᵀ + Bt * Btᵀ + Qt = 1) {σ2 : ℝ} (hσ : 0 < σ2) (hQ : (Qt - σ2 • (Bt * Btᵀ)).PosSemidef)
    {U : Matrix d k ℝ} (hU : Uᵀ * U = 1) (h0 : loss At Bt U = 0) :
    trace (Gm Bt U * (Gm Bt U)ᵀ) = 0 := by
  have h1 := response_le hW hQ hU
  have h2 := trace_mul_transpose_nonneg (Gm Bt U)
  rw [h0] at h1
  nlinarith

/-- The noise hypothesis passes to whitened coordinates: if `Q - σ² B Bᵀ` is positive semidefinite, so is
`S Q Sᵀ - σ² (S B)(S B)ᵀ` for every `S` (in particular `S = Σ^{-1/2}`). -/
theorem whiten_noise {Q : Matrix d d ℝ} {B : Matrix d m ℝ} {σ2 : ℝ} (S : Matrix d d ℝ)
    (h : (Q - σ2 • (B * Bᵀ)).PosSemidef) :
    (S * Q * Sᵀ - σ2 • ((S * B) * (S * B)ᵀ)).PosSemidef := by
  have := h.mul_mul_conjTranspose_same S
  have e : S * (Q - σ2 • (B * Bᵀ)) * Sᴴ = S * Q * Sᵀ - σ2 • ((S * B) * (S * B)ᵀ) := by
    simp only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, transpose_mul, Matrix.mul_assoc]
  rwa [e] at this

/-! ### Non-vacuity

A scalar world with noise: `At = Bt = 1/2`, `Qt = 1/2`, `σ² = 1`. The hypotheses of `response_le` hold, the bound is
`1/4 ≤ 1/2`, and the loss is positive. Without actuator noise (`At = 0`, `Bt = 1`, `Qt = 0`) the bound fails. A
two-dimensional world (a static direction and a noisy actuated one) meets the hypotheses of
`response_zero_of_loss_zero` with `Bt ≠ 0`. -/

/-- The scalar world with noise meets the hypotheses of `response_le` with `σ² = 1`, and there `σ² ‖G‖² = 1/4` and
`loss = 1/2`. -/
theorem response_le_nonvacuous :
    (!![(1 / 2 : ℝ)] * (!![(1 / 2 : ℝ)])ᵀ + !![(1 / 2 : ℝ)] * (!![(1 / 2 : ℝ)])ᵀ + !![(1 / 2 : ℝ)] = 1) ∧
    (!![(1 / 2 : ℝ)] - (1 : ℝ) • (!![(1 / 2 : ℝ)] * (!![(1 / 2 : ℝ)])ᵀ)).PosSemidef ∧
    ((1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * 1 = 1) ∧
    (1 : ℝ) * trace (Gm !![(1 / 2 : ℝ)] (1 : Matrix (Fin 1) (Fin 1) ℝ) *
      (Gm !![(1 / 2 : ℝ)] (1 : Matrix (Fin 1) (Fin 1) ℝ))ᵀ) = 1 / 4 ∧
    loss !![(1 / 2 : ℝ)] !![(1 / 2 : ℝ)] (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 / 2 := by
  refine ⟨?_, ?_, by simp, ?_, ?_⟩
  · ext i j; fin_cases i; fin_cases j; simp [Matrix.vecMul, dotProduct] <;> norm_num
  · have : (!![(1 / 2 : ℝ)] - (1 : ℝ) • (!![(1 / 2 : ℝ)] * (!![(1 / 2 : ℝ)])ᵀ)) =
        (!![(1 / 2 : ℝ)])ᴴ * !![(1 / 2 : ℝ)] := by
      ext i j; fin_cases i; fin_cases j; simp [Matrix.vecMul, dotProduct, Matrix.mul_apply] <;> norm_num
    rw [this]; exact posSemidef_conjTranspose_mul_self _
  · simp [Gm, trace_fin_one, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] <;> norm_num
  · simp [loss, Mm, Gm, trace_fin_one, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] <;> norm_num

/-- Without actuator noise the bound of `response_le` fails: for `At = 0`, `Bt = 1`, `Qt = 0` (which meet
`At Atᵀ + Bt Btᵀ + Qt = 1`) and `U = 1`, `‖G‖² = 1` but `loss = 0`. -/
theorem response_le_fails_without_noise :
    ((0 : Matrix (Fin 1) (Fin 1) ℝ) * 0ᵀ + 1 * 1ᵀ + 0 = 1) ∧
    ¬ ((1 : ℝ) * trace (Gm (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) *
        (Gm (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ))ᵀ) ≤
      loss (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  refine ⟨by simp, ?_⟩
  simp [loss, Mm, Gm, trace_fin_one]

/-- A world with `d = 2`, `k = 1` and positive leakage: `At = [[0, 1/2], [0, 0]]`, `Bt = (1/2, 0)`,
`Qt = diag(1/2, 1)`. -/
noncomputable def lkA : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1 / 2; 0, 0]
/-- Its action matrix. -/
noncomputable def lkB : Matrix (Fin 2) (Fin 1) ℝ := !![1 / 2; 0]
/-- Its noise. -/
noncomputable def lkQ : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 0; 0, 1]
/-- The latent along the first coordinate. -/
noncomputable def lkU : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]

/-- With `d = 2 > k = 1`: the hypotheses of `response_le` hold with `σ² = 1`, the latent has action response
`‖G‖² = 1/4 ≠ 0`, leakage `1/4 > 0` and loss `3/4`, so the bound reads `1/4 ≤ 3/4`. -/
theorem response_le_nonvacuous_leak :
    lkA * lkAᵀ + lkB * lkBᵀ + lkQ = 1 ∧ (lkQ - (1 : ℝ) • (lkB * lkBᵀ)).PosSemidef ∧ lkUᵀ * lkU = 1 ∧
    trace (Gm lkB lkU * (Gm lkB lkU)ᵀ) = 1 / 4 ∧ trace (lkUᵀ * lkA * (1 - lkU * lkUᵀ) * lkAᵀ * lkU) = 1 / 4 ∧
    loss lkA lkB lkU = 3 / 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [lkA, lkB, lkQ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] <;> norm_num
  · have : lkQ - (1 : ℝ) • (lkB * lkBᵀ) = (!![(1 / 2 : ℝ), 0; 0, 1])ᴴ * !![(1 / 2 : ℝ), 0; 0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [lkQ, lkB, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] <;> norm_num
    rw [this]; exact posSemidef_conjTranspose_mul_self _
  · ext i j; fin_cases i; fin_cases j; simp [lkU, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] <;> norm_num
  · simp [Gm, lkB, lkU, trace_fin_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] <;> norm_num
  · simp [lkA, lkU, trace_fin_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] <;> norm_num
  · simp [loss, Mm, Gm, lkA, lkB, lkU, trace_fin_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] <;> norm_num

/-- The world of the two-dimensional example: a static direction and an actuated direction with noise. -/
noncomputable def exA : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
/-- Its action matrix, nonzero. -/
noncomputable def exB : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1 / 2]
/-- Its noise. -/
noncomputable def exQ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 3 / 4]
/-- The latent along the static direction. -/
noncomputable def exU : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]

/-- The hypotheses of `response_zero_of_loss_zero` hold with `σ² = 2` for a world whose action matrix is nonzero: the
latent along the static direction has loss `0` (and, as the theorem says, no action response). -/
theorem response_zero_nonvacuous :
    exA * exAᵀ + exB * exBᵀ + exQ = 1 ∧ (exQ - (2 : ℝ) • (exB * exBᵀ)).PosSemidef ∧ exUᵀ * exU = 1 ∧
    loss exA exB exU = 0 ∧ exB ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [exA, exB, exQ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] <;> norm_num
  · have : exQ - (2 : ℝ) • (exB * exBᵀ) = (!![(0 : ℝ), 0; 0, 1 / 2])ᴴ * !![(0 : ℝ), 0; 0, 1 / 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [exQ, exB, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] <;> norm_num
    rw [this]; exact posSemidef_conjTranspose_mul_self _
  · ext i j; fin_cases i; fin_cases j; simp [exU, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] <;> norm_num
  · simp [loss, Mm, Gm, exA, exB, exU, trace_fin_one, Matrix.mul_apply, Fin.sum_univ_two]
  · intro h; have := congrFun (congrFun h 1) 0; simp [exB] at this

end LewmLinear
