import PartialSearch.Coords
import PartialSearch.KTwo
import PartialSearch.Staircase

/-!
# Partial search: the per-query inequality `W(X) ≤ W(X') + θ`

Along one query path `X(θ) = |(Rot_a(θ) A, B)|` (with `|A|² + |B|² = 1`) write
`f(θ) = W(u(θ), w(θ))` and `V²(θ) = V²(u(θ), w(θ)) = κ (A₂(θ)² + B₂²)`, `κ = 4(K - 1)/K² ≤ 1`.

* `piece`: on a piece `[s, t]` where `V² ≥ v₀² > 0` and `u > 0`, with `h = t - s ≤ v₀²/24`, the two-leg
  staircase (`stair`) and the speed bound `|Δu| + |Δw| ≤ (max V) h` (`arc_speed`) give
  `f(s) ≤ f(t) + h + (24/v₀²) h²`, since `V²` moves by at most `2 h` along the path and by at most `4 |Δw|`
  to a corner.
* `closed_core`: summing `k` pieces, `f(a) ≤ f(b) + (b - a) + (24/v₀²)(b - a)²/k` for all large `k`.
* `open_core`, `cross_core`: `V > 0` only on the open interval; the ends follow from the uniform continuity
  of `W` (`Wv_cont`); at the first time with `u = 0`, `W = 0`.
* `query_ineq`: `A₂(θ) = A₂ cos θ + (n₀ A₁ - n₁ A₀) sin θ` has at most one zero in `(0, θ)` for `θ ≤ π`,
  unless `A` is parallel to the axis and nothing moves; so `f(0) ≤ f(θ) + θ` for `0 ≤ θ ≤ π`.
-/

open Real Set Filter Topology

namespace PartialSearch

/-- `W` along the query path. -/
noncomputable def arcWv (K : ℝ) (q : QArc) (θ : ℝ) : ℝ := Wv K (arcU K q θ) (arcW K q θ)

/-- `V²` along the query path. -/
noncomputable def qV (K : ℝ) (q : QArc) (θ : ℝ) : ℝ := Vsq (cK K) (arcU K q θ) (arcW K q θ)

/-- The coefficient of `sin θ` in `A₂(θ)`. -/
noncomputable def qc2 (K : ℝ) (q : QArc) : ℝ := √((K - 1) / K) * q.A1 - -(1 / √K) * q.A0

lemma arcA2_eq (K : ℝ) (q : QArc) (θ : ℝ) : arcA2 K q θ = cos θ * q.A2 + sin θ * qc2 K q := rfl

lemma kappa_pos {K : ℝ} (hK : 1 < K) : 0 < 4 * (K - 1) / K ^ 2 := by
  have : 0 < K := by linarith
  positivity

lemma kappa_le_one {K : ℝ} (hK : 1 < K) : 4 * (K - 1) / K ^ 2 ≤ 1 := by
  rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (K - 2)]

lemma arcR_sq {K : ℝ} (q : QArc) (θ : ℝ) : arcR K q θ ^ 2 = arcA2 K q θ ^ 2 + q.B2 ^ 2 :=
  sq_sqrt (by positivity)

lemma qV_eq {K : ℝ} (hK : 1 < K) {q : QArc} (hq : q.nsq = 1) (θ : ℝ) :
    qV K q θ = 4 * (K - 1) / K ^ 2 * (arcA2 K q θ ^ 2 + q.B2 ^ 2) := by
  have h := arc_norm hK q θ
  rw [hq, arcR_sq] at h
  unfold qV arcU arcW
  rw [Vsq_coords hK]
  congr 1
  linarith

lemma qV_nonneg {K : ℝ} (hK : 1 < K) {q : QArc} (hq : q.nsq = 1) (θ : ℝ) : 0 ≤ qV K q θ := by
  rw [qV_eq hK hq]; exact mul_nonneg (kappa_pos hK).le (by positivity)

lemma arcA2_sq_le {K : ℝ} (hK : 1 < K) {q : QArc} (hq : q.nsq = 1) (θ : ℝ) :
    arcA2 K q θ ^ 2 + q.B2 ^ 2 ≤ 1 := by
  have h := arc_norm hK q θ
  rw [hq, arcR_sq] at h
  nlinarith [sq_nonneg (arcP K q θ), sq_nonneg (arcQ K q θ)]

lemma qV_le_one {K : ℝ} (hK : 1 < K) {q : QArc} (hq : q.nsq = 1) (θ : ℝ) : qV K q θ ≤ 1 := by
  rw [qV_eq hK hq]
  have := arcA2_sq_le hK hq θ
  have := kappa_le_one hK
  have := kappa_pos hK
  nlinarith [sq_nonneg (arcA2 K q θ), sq_nonneg q.B2]

/-- `A₂(θ)` is `1`-Lipschitz. -/
lemma arcA2_lip {K : ℝ} (hK : 1 < K) {q : QArc} (hq : q.nsq = 1) {s t : ℝ} (hst : s ≤ t) :
    |arcA2 K q t - arcA2 K q s| ≤ t - s := by
  have hn := axis_unit hK.le
  have hA : q.A2 ^ 2 + qc2 K q ^ 2 ≤ 1 := by
    have e : qc2 K q ^ 2 + (√((K - 1) / K) * q.A0 + -(1 / √K) * q.A1) ^ 2 =
        (√((K - 1) / K) ^ 2 + (-(1 / √K)) ^ 2) * (q.A0 ^ 2 + q.A1 ^ 2) := by unfold qc2; ring
    rw [hn, one_mul] at e
    have : q.nsq = 1 := hq
    unfold QArc.nsq at this
    nlinarith [sq_nonneg (√((K - 1) / K) * q.A0 + -(1 / √K) * q.A1), sq_nonneg q.B0,
      sq_nonneg q.B1, sq_nonneg q.B2]
  have hd : ∀ θ, HasDerivAt (arcA2 K q) (1 * (-sin θ * q.A2 + cos θ * qc2 K q)) θ := fun θ => by
    have := ((hasDerivAt_cos θ).mul_const q.A2).add ((hasDerivAt_sin θ).mul_const (qc2 K q))
    refine (this.congr_deriv (by ring)).congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun x => arcA2_eq K q x
  have hb : ∀ θ ∈ Icc s t, |-sin θ * q.A2 + cos θ * qc2 K q| ≤ 1 := fun θ _ => by
    rw [← sq_le_one_iff_abs_le_one]
    have e : (-sin θ * q.A2 + cos θ * qc2 K q) ^ 2 + (cos θ * q.A2 + sin θ * qc2 K q) ^ 2 =
        (sin θ ^ 2 + cos θ ^ 2) * (q.A2 ^ 2 + qc2 K q ^ 2) := by ring
    rw [sin_sq_add_cos_sq, one_mul] at e
    nlinarith [sq_nonneg (cos θ * q.A2 + sin θ * qc2 K q)]
  have := rot_comp_step hst hd hb
  simpa using this

/-- `V²` moves by at most `2 |Δθ|` along the path. -/
lemma qV_lip {K : ℝ} (hK : 1 < K) {q : QArc} (hq : q.nsq = 1) {s t : ℝ} (hst : s ≤ t) :
    |qV K q t - qV K q s| ≤ 2 * (t - s) := by
  rw [qV_eq hK hq, qV_eq hK hq]
  have hl := arcA2_lip hK hq hst
  have h1 := arcA2_sq_le hK hq t
  have h2 := arcA2_sq_le hK hq s
  have a1 : |arcA2 K q t| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (by nlinarith [sq_nonneg q.B2])
  have a2 : |arcA2 K q s| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (by nlinarith [sq_nonneg q.B2])
  have e : 4 * (K - 1) / K ^ 2 * (arcA2 K q t ^ 2 + q.B2 ^ 2) -
      4 * (K - 1) / K ^ 2 * (arcA2 K q s ^ 2 + q.B2 ^ 2) =
      4 * (K - 1) / K ^ 2 * ((arcA2 K q t - arcA2 K q s) * (arcA2 K q t + arcA2 K q s)) := by ring
  rw [e, abs_mul, abs_mul, abs_of_pos (kappa_pos hK)]
  have hs : |arcA2 K q t + arcA2 K q s| ≤ 2 := (abs_add_le _ _).trans (by linarith)
  have hk := kappa_le_one hK
  have hk0 := kappa_pos hK
  have := mul_le_mul hl hs (abs_nonneg _) (by linarith)
  have := mul_le_mul hk this (by positivity) zero_le_one
  linarith

lemma continuous_arcU (K : ℝ) (q : QArc) : Continuous (arcU K q) := by
  unfold arcU uC arcP arcQ arcA0 arcA1 rot0 rot1; fun_prop

lemma continuous_arcW (K : ℝ) (q : QArc) : Continuous (arcW K q) := by
  unfold arcW wC arcP arcQ arcA0 arcA1 rot0 rot1; fun_prop

lemma continuous_qV (K : ℝ) (q : QArc) : Continuous (qV K q) := by
  have hu := continuous_arcU K q
  have hw := continuous_arcW K q
  unfold qV Vsq; fun_prop

/-- On `Ω` (here `u ≥ 0`) the coordinates are bounded by `1`. -/
lemma arc_bounds {K : ℝ} (hK : 1 < K) {q : QArc} (hq : q.nsq = 1) {θ : ℝ} (hu : 0 ≤ arcU K q θ) :
    |arcU K q θ| ≤ 1 ∧ |arcW K q θ| ≤ 1 := by
  obtain ⟨h1, h2, -⟩ := dom_facts hK hu (arcU_le_arcW K q θ) (qV_nonneg hK hq θ)
  have := u0K_lt_one hK
  have := arcU_le_arcW K q θ
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, h2⟩⟩

/-- The arithmetic of one piece: with `M² = V²(s) + 2h` and `v² = V²(s) - 2h - 4Mh`,
`S ≤ M h` gives `S / v ≤ h + (24 / v₀²) h²`. -/
lemma piece_arith {Vs h M v0 S : ℝ} (hv0 : 0 < v0) (h0 : 0 ≤ h) (hh : h ≤ v0 ^ 2 / 24)
    (hVs : v0 ^ 2 ≤ Vs) (hVs1 : Vs ≤ 1) (hM0 : 0 ≤ M) (hM2 : M ^ 2 = Vs + 2 * h) (hS : S ≤ M * h) :
    v0 ^ 2 / 2 ≤ Vs - 2 * h - 4 * (M * h) ∧
      S / √(Vs - 2 * h - 4 * (M * h)) ≤ h + 24 / v0 ^ 2 * h ^ 2 := by
  have hv02 : 0 < v0 ^ 2 := pow_pos hv0 2
  have hM : M ≤ 2 := by nlinarith
  have hv2pos : v0 ^ 2 / 2 ≤ Vs - 2 * h - 4 * (M * h) := by nlinarith
  refine ⟨hv2pos, ?_⟩
  set v2 := Vs - 2 * h - 4 * (M * h) with hv2def
  have hv2p : 0 < v2 := by linarith
  have hv : 0 < √v2 := sqrt_pos.2 hv2p
  have hvv : √v2 ^ 2 = v2 := sq_sqrt hv2p.le
  have hvM : √v2 ≤ M := by
    rw [← sqrt_sq hM0]; apply sqrt_le_sqrt; nlinarith
  have k1 : S / √v2 ≤ M * h / √v2 := div_le_div_of_nonneg_right hS hv.le
  have k2 : M * h / √v2 ≤ h * (M ^ 2 / √v2 ^ 2) := by
    rw [div_le_iff₀ hv, show h * (M ^ 2 / √v2 ^ 2) * √v2 = h * M * (M / √v2) by field_simp]
    have : 1 ≤ M / √v2 := (one_le_div hv).2 hvM
    have := mul_le_mul_of_nonneg_left this (mul_nonneg h0 hM0)
    linarith
  have k3 : M ^ 2 / √v2 ^ 2 ≤ 1 + 24 / v0 ^ 2 * h := by
    rw [div_le_iff₀ (by positivity), hvv]
    have e : 12 * h ≤ 24 / v0 ^ 2 * h * v2 := by
      rw [show 24 / v0 ^ 2 * h * v2 = 24 * h * (v2 / v0 ^ 2) by field_simp]
      have : 1 / 2 ≤ v2 / v0 ^ 2 := by rw [le_div_iff₀ hv02]; linarith
      nlinarith
    nlinarith
  have k4 : h * (M ^ 2 / √v2 ^ 2) ≤ h + 24 / v0 ^ 2 * h ^ 2 := by
    have := mul_le_mul_of_nonneg_left k3 h0; nlinarith
  linarith

set_option maxHeartbeats 1000000 in
/-- One piece of the path. -/
theorem piece {K v0 s t : ℝ} {q : QArc} (hK : 2 ≤ K) (hq : q.nsq = 1) (hv0 : 0 < v0) (hst : s ≤ t)
    (hh : t - s ≤ v0 ^ 2 / 24) (hgood : ∀ θ ∈ Icc s t, v0 ^ 2 ≤ qV K q θ ∧ 0 < arcU K q θ) :
    arcWv K q s ≤ arcWv K q t + (t - s) + 24 / v0 ^ 2 * (t - s) ^ 2 := by
  have hK1 : 1 < K := by linarith
  have h0 : 0 ≤ t - s := by linarith
  obtain ⟨gs, us⟩ := hgood s ⟨le_rfl, hst⟩
  obtain ⟨gt, ut⟩ := hgood t ⟨hst, le_rfl⟩
  have Vs1 := qV_le_one hK1 hq s
  have hM2 : √(qV K q s + 2 * (t - s)) ^ 2 = qV K q s + 2 * (t - s) :=
    sq_sqrt (by linarith [qV_nonneg hK1 hq s])
  have hspeed := arc_speed hK1 q hst (M := √(qV K q s + 2 * (t - s))) fun θ hθ => by
    rw [← arc_V hK1 hq]
    apply sqrt_le_sqrt
    have h1 := (abs_le.1 (qV_lip hK1 hq hθ.1)).2
    have h2 : qV K q θ ≤ qV K q s + 2 * (t - s) := by linarith [hθ.2]
    exact h2
  have hS : |arcU K q s - arcU K q t| + |arcW K q s - arcW K q t| ≤
      √(qV K q s + 2 * (t - s)) * (t - s) := by
    rw [abs_sub_comm (arcU K q s), abs_sub_comm (arcW K q s)]; exact hspeed
  obtain ⟨hv2, hfin⟩ := piece_arith hv0 h0 hh gs Vs1 (sqrt_nonneg _) hM2 hS
  have hdw : |arcW K q s - arcW K q t| ≤ √(qV K q s + 2 * (t - s)) * (t - s) := by
    linarith [abs_nonneg (arcU K q s - arcU K q t)]
  have hlipt := (abs_le.1 (qV_lip hK1 hq hst)).1
  obtain ⟨bu, bw⟩ := arc_bounds hK1 hq us.le
  obtain ⟨bu', bw'⟩ := arc_bounds hK1 hq ut.le
  have hc : |cK K| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [cK_sq_lt hK1]
  have z1 := Vsq_lip_snd hc bu bw bw'
  have z2 := Vsq_lip_snd hc bu' bw' bw
  rw [abs_sub_comm (arcW K q t) (arcW K q s)] at z2
  have eS : Vsq (cK K) (arcU K q s) (arcW K q s) = qV K q s := rfl
  have eT : Vsq (cK K) (arcU K q t) (arcW K q t) = qV K q t := rfl
  rw [eS] at z1
  rw [eT] at z2
  have hMh := mul_nonneg (sqrt_nonneg (qV K q s + 2 * (t - s))) h0
  have hv2p : 0 < qV K q s - 2 * (t - s) - 4 * (√(qV K q s + 2 * (t - s)) * (t - s)) := by
    have := pow_pos hv0 2; linarith
  have hvv := sq_sqrt hv2p.le
  have hst' := stair (v := √(qV K q s - 2 * (t - s) - 4 * (√(qV K q s + 2 * (t - s)) * (t - s))))
    hK us (arcU_le_arcW K q s) ut (arcU_le_arcW K q t) (sqrt_pos.2 hv2p)
    (by rw [hvv, eS]; linarith) (by rw [hvv, eT]; linarith) (by rw [hvv]; linarith)
    (by rw [hvv]; linarith)
  unfold arcWv
  linarith

/-- `k` pieces: the closed core. -/
theorem closed_core {K v0 a b : ℝ} {q : QArc} (hK : 2 ≤ K) (hq : q.nsq = 1) (hv0 : 0 < v0)
    (hab : a ≤ b) (hgood : ∀ θ ∈ Icc a b, v0 ^ 2 ≤ qV K q θ ∧ 0 < arcU K q θ) :
    arcWv K q a ≤ arcWv K q b + (b - a) := by
  have hv02 : 0 < v0 ^ 2 := pow_pos hv0 2
  have chain : ∀ k : ℕ, 0 < k → (b - a) / k ≤ v0 ^ 2 / 24 →
      arcWv K q a ≤ arcWv K q b + (b - a) + 24 / v0 ^ 2 * (b - a) ^ 2 / k := by
    intro k hk hh
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    set h := (b - a) / k with hdef
    have h0 : 0 ≤ h := div_nonneg (by linarith) hk'.le
    have claim : ∀ i : ℕ, i ≤ k → arcWv K q a ≤ arcWv K q (a + i * h) + i * (h + 24 / v0 ^ 2 * h ^ 2) := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have hi' : (i : ℝ) + 1 ≤ k := by exact_mod_cast hi
        have hkh : (k : ℝ) * h = b - a := by rw [hdef]; field_simp
        have hp := piece (s := a + i * h) (t := a + (i + 1 : ℕ) * h) hK hq hv0
          (by push_cast; nlinarith) (by push_cast; ring_nf; linarith)
          (fun θ hθ => hgood θ ⟨by
            have : (0 : ℝ) ≤ i * h := by positivity
            linarith [hθ.1], by
            have := hθ.2; push_cast at this
            nlinarith⟩)
        have := ih (by omega)
        push_cast at hp ⊢
        have e : a + (i + 1) * h - (a + i * h) = h := by ring
        rw [e] at hp
        nlinarith
    have := claim k le_rfl
    have hkh : (k : ℝ) * h = b - a := by rw [hdef]; field_simp
    rw [hkh, show a + (b - a) = b by ring] at this
    have e : (k : ℝ) * (h + 24 / v0 ^ 2 * h ^ 2) = (b - a) + 24 / v0 ^ 2 * (b - a) ^ 2 / k := by
      rw [hdef]; field_simp
    linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨k, hk⟩ := exists_nat_gt (max (24 * (b - a) / v0 ^ 2) (24 / v0 ^ 2 * (b - a) ^ 2 / ε))
  have hk0 : (0 : ℝ) < k := lt_of_le_of_lt (le_max_of_le_left (by positivity)) hk
  have hc := chain k (by exact_mod_cast hk0) (by
    rw [div_le_iff₀ hk0]
    have := (le_max_left _ _).trans_lt hk
    rw [div_lt_iff₀ hv02] at this
    nlinarith)
  have : 24 / v0 ^ 2 * (b - a) ^ 2 / k ≤ ε := by
    rw [div_le_iff₀ hk0]
    have := (le_max_right _ _).trans_lt hk
    rw [div_lt_iff₀ hε] at this
    linarith
  linarith

/-- The open core: `V > 0` and `u > 0` inside, `u ≥ 0` at the ends. -/
theorem open_core {K a b : ℝ} {q : QArc} (hK : 2 ≤ K) (hq : q.nsq = 1) (hab : a ≤ b)
    (hpos : ∀ θ ∈ Ioo a b, 0 < qV K q θ ∧ 0 < arcU K q θ) (ha : 0 ≤ arcU K q a)
    (hb : 0 ≤ arcU K q b) : arcWv K q a ≤ arcWv K q b + (b - a) := by
  have hK1 : 1 < K := by linarith
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, hW⟩ := Wv_cont_ge hK (half_pos hε)
  have cU := continuous_arcU K q
  have cW := continuous_arcW K q
  have near : ∀ x, ∃ η > 0, ∀ θ, |θ - x| < η → |arcU K q θ - arcU K q x| < δ ∧
      |arcW K q θ - arcW K q x| < δ := fun x => by
    obtain ⟨η1, h1, e1⟩ := Metric.continuousAt_iff.1 cU.continuousAt δ hδ
    obtain ⟨η2, h2, e2⟩ := Metric.continuousAt_iff.1 cW.continuousAt δ hδ
    exact ⟨min η1 η2, lt_min h1 h2, fun θ hθ =>
      ⟨e1 (lt_of_lt_of_le hθ (min_le_left _ _)), e2 (lt_of_lt_of_le hθ (min_le_right _ _))⟩⟩
  obtain ⟨ηa, hηa, ea⟩ := near a
  obtain ⟨ηb, hηb, eb⟩ := near b
  set η := min (min ηa ηb) ((b - a) / 2) / 2 with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η < ηa := by
    have := min_le_left (min ηa ηb) ((b - a) / 2); have := min_le_left ηa ηb; linarith
  have hη2 : η < ηb := by
    have := min_le_left (min ηa ηb) ((b - a) / 2); have := min_le_right ηa ηb; linarith
  have hη3 : η < (b - a) / 2 := by have := min_le_right (min ηa ηb) ((b - a) / 2); linarith
  set a' := a + η
  set b' := b - η
  have hab' : a' ≤ b' := by linarith
  have hin : ∀ θ ∈ Icc a' b', θ ∈ Ioo a b := fun θ hθ => ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  obtain ⟨θm, hθm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab')
    (continuous_qV K q).continuousOn
  have hvm := (hpos θm (hin θm hθm)).1
  have hcore := closed_core (v0 := √(qV K q θm)) hK hq (sqrt_pos.2 hvm) hab' fun θ hθ =>
    ⟨by rw [sq_sqrt hvm.le]; exact hmin hθ, (hpos θ (hin θ hθ)).2⟩
  have ua' := (hpos a' (hin a' ⟨le_rfl, hab'⟩)).2
  have ub' := (hpos b' (hin b' ⟨hab', le_rfl⟩)).2
  have nn := fun θ => qV_nonneg hK1 hq θ
  obtain ⟨d1, d2⟩ := ea a' (by rw [show a' - a = η by ring, abs_of_pos hη0]; exact hη1)
  obtain ⟨d3, d4⟩ := eb b' (by rw [show b' - b = -η by ring, abs_neg, abs_of_pos hη0]; exact hη2)
  have w1 := hW _ _ _ _ ha (arcU_le_arcW K q a) (nn a) ua'.le (arcU_le_arcW K q a') (nn a')
    (by rw [abs_sub_comm]; exact d1) (by rw [abs_sub_comm]; exact d2)
  have w2 := hW _ _ _ _ ub'.le (arcU_le_arcW K q b') (nn b') hb (arcU_le_arcW K q b) (nn b) d3 d4
  unfold arcWv at hcore ⊢
  linarith

/-- The crossing core: `V > 0` inside; the first time with `u = 0` ends the argument. -/
theorem cross_core {K a b : ℝ} {q : QArc} (hK : 2 ≤ K) (hq : q.nsq = 1) (hab : a ≤ b)
    (hV : ∀ θ ∈ Ioo a b, 0 < qV K q θ) : arcWv K q a ≤ arcWv K q b + (b - a) := by
  have hK1 : 1 < K := by linarith
  have hfb : 0 ≤ arcWv K q b := Wv_nonneg hK1
  by_cases ha : arcU K q a ≤ 0
  · unfold arcWv at hfb ⊢; rw [Wv_of_nonpos ha]; linarith
  push_neg at ha
  have cU := continuous_arcU K q
  set S := Icc a b ∩ {θ | arcU K q θ ≤ 0} with hS
  have hSc : IsClosed S := isClosed_Icc.inter (isClosed_le cU continuous_const)
  have hSb : BddBelow S := ⟨a, fun θ hθ => hθ.1.1⟩
  rcases S.eq_empty_or_nonempty with he | hne
  · have hpos : ∀ θ ∈ Icc a b, 0 < arcU K q θ := fun θ hθ => by
      by_contra h; push_neg at h
      have : θ ∈ S := ⟨hθ, h⟩
      rw [he] at this; exact this
    exact open_core hK hq hab (fun θ hθ => ⟨hV θ hθ, hpos θ ⟨hθ.1.le, hθ.2.le⟩⟩) ha.le
      (hpos b ⟨hab, le_rfl⟩).le
  set t1 := sInf S
  have ht1 : t1 ∈ S := hSc.csInf_mem hne hSb
  have hat1 : a < t1 := by
    rcases ht1.1.1.eq_or_lt with h | h
    · have := ht1.2; simp only [mem_setOf_eq] at this; rw [← h] at this; linarith
    · exact h
  have hbefore : ∀ θ ∈ Ico a t1, 0 < arcU K q θ := fun θ hθ => by
    by_contra h; push_neg at h
    have : t1 ≤ θ := csInf_le hSb ⟨⟨hθ.1, hθ.2.le.trans ht1.1.2⟩, h⟩
    linarith [hθ.2]
  have hu1 : 0 ≤ arcU K q t1 := by
    refine ge_of_tendsto (cU.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio t1))) ?_
    filter_upwards [Ioo_mem_nhdsLT hat1] with θ hθ
    exact (hbefore θ ⟨hθ.1.le, hθ.2⟩).le
  have hcore := open_core hK hq hat1.le
    (fun θ hθ => ⟨hV θ ⟨hθ.1, hθ.2.trans_le ht1.1.2⟩, hbefore θ ⟨hθ.1.le, hθ.2⟩⟩) ha.le hu1
  have h0 : arcWv K q t1 = 0 := Wv_of_nonpos ht1.2
  linarith [ht1.1.2]

/-- If `A` is parallel to the axis, the path stands still. -/
lemma arc_const {K : ℝ} (hK : 1 < K) {q : QArc} (h2 : q.A2 = 0) (hc : qc2 K q = 0) (θ : ℝ) :
    arcU K q θ = arcU K q 0 ∧ arcW K q θ = arcW K q 0 := by
  have hn := axis_unit hK.le
  unfold qc2 at hc
  have e0 : ∀ θ, arcA0 K q θ = q.A0 := fun θ => by
    unfold arcA0 rot0
    linear_combination (1 - cos θ) * (-(1 / √K) * hc + q.A0 * hn) + sin θ * -(1 / √K) * h2
  have e1 : ∀ θ, arcA1 K q θ = q.A1 := fun θ => by
    unfold arcA1 rot1
    linear_combination (1 - cos θ) * (-√((K - 1) / K) * hc + q.A1 * hn) - sin θ * √((K - 1) / K) * h2
  unfold arcU arcW arcP arcQ
  rw [e0, e1, e0, e1]
  exact ⟨rfl, rfl⟩

/-- Two zeros of `A₂(θ)` less than `π` apart force `A` onto the axis. -/
lemma two_zeros {a c y z : ℝ} (e1 : cos y * a + sin y * c = 0) (e2 : cos z * a + sin z * c = 0)
    (hyz : y < z) (hzy : z - y < π) : a = 0 ∧ c = 0 := by
  have hs : 0 < sin (z - y) := sin_pos_of_pos_of_lt_pi (by linarith) hzy
  have ea : a * sin (z - y) = 0 := by rw [sin_sub]; linear_combination sin z * e1 - sin y * e2
  have ec : c * sin (z - y) = 0 := by rw [sin_sub]; linear_combination cos y * e2 - cos z * e1
  exact ⟨(mul_eq_zero.1 ea).resolve_right hs.ne', (mul_eq_zero.1 ec).resolve_right hs.ne'⟩

lemma qV_zero {K : ℝ} (hK : 1 < K) {q : QArc} (hq : q.nsq = 1) {θ : ℝ} (h : qV K q θ ≤ 0) :
    arcA2 K q θ = 0 ∧ q.B2 = 0 := by
  rw [qV_eq hK hq] at h
  have hk := kappa_pos hK
  have : arcA2 K q θ ^ 2 + q.B2 ^ 2 ≤ 0 := by
    by_contra h'; push_neg at h'; nlinarith
  exact ⟨by nlinarith [sq_nonneg (arcA2 K q θ), sq_nonneg q.B2],
    by nlinarith [sq_nonneg (arcA2 K q θ), sq_nonneg q.B2]⟩

/-- The per-query inequality: `W(X(0)) ≤ W(X(θ)) + θ` for `0 ≤ θ ≤ π`. -/
theorem query_ineq {K θ : ℝ} {q : QArc} (hK : 2 ≤ K) (hq : q.nsq = 1) (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    arcWv K q 0 ≤ arcWv K q θ + θ := by
  have hK1 : 1 < K := by linarith
  by_cases hc : q.A2 = 0 ∧ qc2 K q = 0
  · obtain ⟨e1, e2⟩ := arc_const hK1 hc.1 hc.2 θ
    unfold arcWv; rw [e1, e2]; linarith
  by_cases hz : ∃ z ∈ Ioo 0 θ, qV K q z ≤ 0
  · obtain ⟨z, hz, hz0⟩ := hz
    obtain ⟨az, bz⟩ := qV_zero hK1 hq hz0
    have other : ∀ y ∈ Ioo 0 θ, y ≠ z → 0 < qV K q y := fun y hy hyz => by
      by_contra h; push_neg at h
      obtain ⟨ay, -⟩ := qV_zero hK1 hq h
      rw [arcA2_eq] at ay az
      rcases lt_or_gt_of_ne hyz with hlt | hlt
      · exact hc (two_zeros ay az hlt (by linarith [hy.1, hz.2]))
      · exact hc (two_zeros az ay hlt (by linarith [hy.2, hz.1]))
    have c1 := cross_core hK hq hz.1.le fun y hy => other y ⟨hy.1, hy.2.trans hz.2⟩ hy.2.ne
    have c2 := cross_core hK hq hz.2.le fun y hy => other y ⟨hz.1.trans hy.1, hy.2⟩ hy.1.ne'
    linarith
  · push_neg at hz
    simpa using cross_core hK hq h0 hz

/-- Non-vacuity of `query_ineq`: the start of every algorithm, `A = (1, 0, 0)`, `B = 0`, has `|A| = 1`, and its
path starts at `(u₀, u₀)`, where `W` is the wall value `Φ(t*)` (`Wv_start`). -/
theorem query_instance : (⟨1, 0, 0, 0, 0, 0⟩ : QArc).nsq = 1 ∧
    arcWv 4 ⟨1, 0, 0, 0, 0, 0⟩ 0 = wallCl 4 (tStar 4) := by
  refine ⟨by unfold QArc.nsq; norm_num, ?_⟩
  have hu : arcU 4 ⟨1, 0, 0, 0, 0, 0⟩ 0 = u0K 4 ∧ arcW 4 ⟨1, 0, 0, 0, 0, 0⟩ 0 = u0K 4 := by
    unfold arcU arcW uC wC arcP arcQ arcA0 arcA1 rot0 rot1 u0K
    simp
  unfold arcWv
  rw [hu.1, hu.2]
  exact Wv_start (by norm_num)

end PartialSearch
