import ShadowInversion.Basic

/-!
# Exact positivity certificates from integer lists

A symmetric integer matrix `f` of size `n` is positive semidefinite if `c f = V diag(e) Vᵀ` with an
integer matrix `V` and natural numbers `c > 0`, `e_k`. The Boolean `check` tests this identity
entrywise on integer lists, and `psd_of_check` turns a successful test into `PosSemidef` over `ℂ`.

Index encoding: a register appended on the right is the least significant bit, `encP e (s, x) =
2 e(s) + x`, matching the Kronecker order of the numerical certificate.
-/

open Matrix
open scoped ComplexOrder Kronecker

namespace ShadowInversion

/-- Entry `(a, b)` of a matrix given as a list of rows, `0` outside. -/
def get (L : List (List ℤ)) (a b : ℕ) : ℤ := (L.getD a []).getD b 0

/-- `∑ₖ eₖ xₖ yₖ`, stopping at the shortest list. -/
def dot3 : List ℕ → List ℤ → List ℤ → ℤ
  | [], _, _ => 0
  | _ :: _, [], _ => 0
  | _ :: _, _ :: _, [] => 0
  | e :: es, x :: xs, y :: ys => (e : ℤ) * x * y + dot3 es xs ys

lemma dot3_eq (e : List ℕ) (x y : List ℤ) :
    dot3 e x y = ∑ k ∈ Finset.range e.length, (e.getD k 0 : ℤ) * x.getD k 0 * y.getD k 0 := by
  induction e generalizing x y with
  | nil => simp [dot3]
  | cons a es ih =>
    rcases x with _ | ⟨u, xs⟩ <;> rcases y with _ | ⟨v, ys⟩ <;>
      simp [dot3, ih, Finset.sum_range_succ', add_comm]

/-- Test of `c f(a, b) = ∑ₖ eₖ W(a, k) W(b, k)` for all `a, b < n`, with `c > 0`. -/
def check (n : ℕ) (f : ℕ → ℕ → ℤ) (c : ℕ) (e : List ℕ) (W : List (List ℤ)) : Bool :=
  decide (0 < c) && (List.range n).all fun a => (List.range n).all fun b =>
    (c : ℤ) * f a b == dot3 e (W.getD a []) (W.getD b [])

lemma check_spec {n : ℕ} {f : ℕ → ℕ → ℤ} {c : ℕ} {e : List ℕ} {W : List (List ℤ)}
    (h : check n f c e W = true) :
    0 < c ∧ ∀ a < n, ∀ b < n, (c : ℤ) * f a b = dot3 e (W.getD a []) (W.getD b []) := by
  simpa [check, List.all_eq_true, List.mem_range] using h

lemma inv_natCast_nonneg (c : ℕ) : (0 : ℂ) ≤ (c : ℂ)⁻¹ := by
  have : (0 : ℂ) ≤ (((c : ℝ)⁻¹ : ℝ) : ℂ) := Complex.zero_le_real.mpr (by positivity)
  simp

/-- A successful `check` proves positive semidefiniteness. -/
theorem psd_of_check {n : ℕ} {f : ℕ → ℕ → ℤ} {c : ℕ} {e : List ℕ} {W : List (List ℤ)}
    (h : check n f c e W = true) : (Matrix.of fun a b : Fin n => (f a b : ℂ)).PosSemidef := by
  obtain ⟨hc, hf⟩ := check_spec h
  let V : Matrix (Fin n) (Fin e.length) ℂ := Matrix.of fun a k => (((W.getD a []).getD k 0 : ℤ) : ℂ)
  let D : Matrix (Fin e.length) (Fin e.length) ℂ := diagonal fun k => ((e.getD k 0 : ℕ) : ℂ)
  have hD : D.PosSemidef := PosSemidef.diagonal fun k => Nat.cast_nonneg _
  have hV := (hD.mul_mul_conjTranspose_same V).smul (inv_natCast_nonneg c)
  have key : ∀ a b : Fin n, (V * D * Vᴴ) a b = (c : ℂ) * (f a b : ℂ) := by
    intro a b
    have h1 := hf a a.2 b b.2
    rw [dot3_eq, ← Fin.sum_univ_eq_sum_range (fun k => (e.getD k 0 : ℤ) *
      (W.getD a []).getD k 0 * (W.getD b []).getD k 0)] at h1
    have h2 := congrArg (fun z : ℤ => (z : ℂ)) h1
    push_cast at h2
    rw [h2]
    simp [V, D, Matrix.mul_apply, Matrix.diagonal_apply]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  convert hV using 1
  ext a b
  rw [Matrix.smul_apply, key, smul_eq_mul, of_apply]
  field_simp

/-- The bit encoding of a register appended on the right. -/
def encP {α : Type*} (e : α → ℕ) (p : α × Fin 2) : ℕ := 2 * e p.1 + p.2

lemma encP_lt {α : Type*} {e : α → ℕ} {n : ℕ} (he : ∀ i, e i < n) (p : α × Fin 2) :
    encP e p < 2 * n := by
  have := he p.1; have := p.2.2; unfold encP; omega

/-- The matrix with entries `L(e i, e j) / s`. -/
noncomputable def mat {α : Type*} (e : α → ℕ) (L : List (List ℤ)) (s : ℕ) : Matrix α α ℂ :=
  Matrix.of fun i j => (get L (e i) (e j) : ℂ) / s

/-- Entries of `den Z - q Ω` for `Z = L / q`, `Ω = N / den`. -/
def fA (L N : List (List ℤ)) (q den : ℕ) (a b : ℕ) : ℤ := den * get L a b - q * get N a b

/-- Entries of `q (A ⊗ 1 - Tr_last B)` for `A = LA / q`, `B = LB / q`. -/
def fB (LA LB : List (List ℤ)) (a b : ℕ) : ℤ :=
  (if a % 2 = b % 2 then get LA (a / 2) (b / 2) else 0) - get LB (2 * a) (2 * b) -
    get LB (2 * a + 1) (2 * b + 1)

lemma psd_smul_submatrix {α : Type*} {n : ℕ} {f : ℕ → ℕ → ℤ} {c r : ℕ} {e : List ℕ}
    {W : List (List ℤ)} (h : check n f c e W = true) (g : α → Fin n) :
    ((r : ℂ)⁻¹ • (Matrix.of fun a b : Fin n => (f a b : ℂ)).submatrix g g).PosSemidef :=
  ((psd_of_check h).submatrix g).smul (inv_natCast_nonneg r)

/-- `Z - Ω ≥ 0` from a certificate for `fA`. -/
theorem psd_mat_sub {α : Type*} {e : α → ℕ} {n : ℕ} (he : ∀ i, e i < n)
    {L N : List (List ℤ)} {q den c : ℕ} {es : List ℕ} {W : List (List ℤ)} (hq : q ≠ 0)
    (hd : den ≠ 0) (h : check n (fA L N q den) c es W = true) :
    (mat e L q - mat e N den).PosSemidef := by
  convert psd_smul_submatrix (r := q * den) h (fun i => ⟨e i, he i⟩) using 1
  ext i j
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  have hd' : (den : ℂ) ≠ 0 := by exact_mod_cast hd
  simp only [Matrix.sub_apply, mat, fA, of_apply, Matrix.smul_apply, submatrix_apply, smul_eq_mul]
  push_cast
  field_simp

/-- `A ⊗ 1 - Tr_last B ≥ 0` from a certificate for `fB`. -/
theorem psd_kron_sub_ptr {α : Type*} [Fintype α] [DecidableEq α] {e : α → ℕ} {n : ℕ}
    (he : ∀ i, e i < n) {LA LB : List (List ℤ)} {q c : ℕ} {es : List ℕ} {W : List (List ℤ)}
    (hq : q ≠ 0) (h : check (2 * n) (fB LA LB) c es W = true) :
    (mat e LA q ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) - ptr (mat (encP (encP e)) LB q)).PosSemidef := by
  convert psd_smul_submatrix (r := q) h (fun i => ⟨encP e i, encP_lt he i⟩) using 1
  ext ⟨i, x⟩ ⟨j, y⟩
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  have hx : (2 * e i + (x : ℕ)) / 2 = e i := by have := x.2; omega
  have hy : (2 * e j + (y : ℕ)) / 2 = e j := by have := y.2; omega
  have hm : (2 * e i + (x : ℕ)) % 2 = (2 * e j + (y : ℕ)) % 2 ↔ x = y := by
    have := x.2; have := y.2; rw [Fin.ext_iff]; omega
  simp only [Matrix.sub_apply, kronecker_apply, Matrix.one_apply, ptr, mat, fB, encP, of_apply,
    Matrix.smul_apply, submatrix_apply, smul_eq_mul, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
    add_zero, hx, hy, hm]
  split_ifs <;> push_cast <;> field_simp <;> ring

end ShadowInversion
