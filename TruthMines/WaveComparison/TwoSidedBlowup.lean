import TruthMines.WaveComparison.Kirchhoff

/-!
# Blowup for the defocusing wave equation in three dimensions is two-sided

Let `p` be odd and let `u` be a real `C²` solution of `u_tt - Δu + u ^ p = 0` on `(0, T) × ℝ³`. The
spherical means in Kirchhoff's formula are positive in three dimensions, so a lower bound for `u` on
a backward light cone gives an upper bound at its tip, and conversely. Hence a solution that becomes
unbounded as `t → T` is unbounded above and unbounded below, already inside the backward light cone
of any point near which it is unbounded. No symmetry is assumed, and `p = 7` is the
energy-supercritical case.

## Main statements

* `le_coneMean_add`: comparison principle for the wave operator in three dimensions.
* `exists_upper_bound`: `u (t₀, x₀) ≤ C₀ + K ^ p (t₀ - t₁) ^ 2 / 2` when `-K ≤ u` on the cone, where
  `C₀` depends only on the solution at time `t₁`.
* `two_sided_blowup_in_cone`: the statement localised to backward light cones.
* `two_sided_blowup`: the statement for solutions that are compactly supported in space.
-/

open MeasureTheory Set TruthMines.Core.OrthogonalHaar
open scoped Laplacian

namespace TruthMines.WaveComparison

variable {u : ℝ → E3 → ℝ} {J : Set ℝ}

/-- **Comparison principle.** An upper bound for `u_tt - Δu` on the backward light cone of
`(t₀, x₀)` gives an upper bound for `u (t₀, x₀)`. -/
theorem le_coneMean_add (hJ : IsOpen J)
    (hu : ContDiffOn ℝ 2 (fun z : ℝ × E3 => u z.1 z.2) (J ×ˢ univ)) {t₀ ρ B : ℝ} {x₀ : E3}
    (hρ : 0 ≤ ρ) (hI : ∀ r ∈ Icc 0 ρ, t₀ - r ∈ J)
    (hB : ∀ r ∈ Icc 0 ρ, ∀ g : Orth 3, waveOp u (t₀ - r) (x₀ + r • frame g 0) ≤ B) :
    u t₀ x₀ ≤ coneMean u t₀ x₀ ρ + B * ρ ^ 2 / 2 := by
  have hder : ∀ r ∈ Icc 0 ρ, HasDerivAt (fun a => coneMean u t₀ x₀ a + B * a ^ 2 / 2)
      (-(r * ∫ g, waveOp u (t₀ - r) (x₀ + r • frame g 0) ∂(orthHaar 3)) + B * r) r := by
    intro r hr
    have h2 : HasDerivAt (fun a : ℝ => B * a ^ 2 / 2) (B * r) r := by
      refine (((hasDerivAt_pow 2 r).const_mul B).div_const 2).congr_deriv ?_
      norm_num
      ring
    exact (hasDerivAt_coneMean hJ hu t₀ x₀ (hI r hr)).add h2
  have hmono : MonotoneOn (fun a => coneMean u t₀ x₀ a + B * a ^ 2 / 2) (Icc 0 ρ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 ρ)
      (fun r hr => (hder r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hder r (interior_subset hr)).differentiableAt.differentiableWithinAt)
      (fun r hr => ?_)
    have hr' := interior_subset hr
    rw [(hder r hr').deriv]
    have hc : Continuous (fun g : Orth 3 => waveOp u (t₀ - r) (x₀ + r • frame g 0)) :=
      (continuous_waveOp hJ hu (hI r hr')).comp
        (continuous_const.add ((continuous_frame 0).const_smul r))
    have hint : ∫ g, waveOp u (t₀ - r) (x₀ + r • frame g 0) ∂(orthHaar 3) ≤ B := by
      have h := integral_mono (integrable_of_continuous hc) (integrable_const B) (hB r hr')
      simpa using h
    nlinarith [mul_le_mul_of_nonneg_left hint hr'.1]
  have h := hmono (left_mem_Icc.2 hρ) (right_mem_Icc.2 hρ) hρ
  simpa [coneMean_zero] using h

/-- The cone average is controlled by the solution at the base of the cone, uniformly over cones
whose base lies in a fixed ball. -/
theorem exists_coneMean_bound (hJ : IsOpen J)
    (hu : ContDiffOn ℝ 2 (fun z : ℝ × E3 => u z.1 z.2) (J ×ˢ univ)) {t₁ : ℝ} (ht₁ : t₁ ∈ J)
    (y : E3) (R : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ (x₀ : E3) (ρ : ℝ), 0 ≤ ρ → ‖x₀ - y‖ + ρ ≤ R →
      coneMean u (t₁ + ρ) x₀ ρ ≤ M * (1 + ρ) := by
  obtain ⟨hU, hD, -, -⟩ := jet_facts hJ hu
  have hK : IsCompact (({t₁} : Set ℝ) ×ˢ Metric.closedBall y R) :=
    isCompact_singleton.prod (isCompact_closedBall y R)
  have hsub : ({t₁} : Set ℝ) ×ˢ Metric.closedBall y R ⊆ J ×ˢ (univ : Set E3) :=
    prod_mono (singleton_subset_iff.2 ht₁) (subset_univ _)
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn (f := fun z : ℝ × E3 => u z.1 z.2)
    (fun z hz => (hU z (hsub hz)).continuousAt.continuousWithinAt)
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn
    (f := fderiv ℝ (fun z : ℝ × E3 => u z.1 z.2))
    (fun z hz => (hD z (hsub hz)).continuousAt.continuousWithinAt)
  refine ⟨max 0 (max M₀ M₁), le_max_left _ _, fun x₀ ρ hρ hR => ?_⟩
  have hb : ∀ g : Orth 3, ‖coneQ (fun z => u z.1 z.2) (fderiv ℝ (fun z : ℝ × E3 => u z.1 z.2))
      (t₁ + ρ) x₀ ρ g‖ ≤ max 0 (max M₀ M₁) * (1 + ρ) := by
    intro g
    have hz : conePt (t₁ + ρ) x₀ (frame g 0) ρ ∈ ({t₁} : Set ℝ) ×ˢ Metric.closedBall y R := by
      refine ⟨by simp [conePt], ?_⟩
      have h1 : ‖x₀ + ρ • frame g 0 - y‖ ≤ ‖x₀ - y‖ + ‖ρ • frame g 0‖ := by
        have h2 : x₀ + ρ • frame g 0 - y = (x₀ - y) + ρ • frame g 0 := by abel
        rw [h2]
        exact norm_add_le _ _
      rw [norm_smul, norm_frame, mul_one, Real.norm_of_nonneg hρ] at h1
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact h1.trans hR
    have hv : ‖((1 : ℝ), frame g 0)‖ = 1 := by simp [Prod.norm_def, norm_frame]
    have h0 := hM₀ _ hz
    have h1 := (ContinuousLinearMap.le_opNorm (fderiv ℝ (fun z : ℝ × E3 => u z.1 z.2)
      (conePt (t₁ + ρ) x₀ (frame g 0) ρ)) ((1 : ℝ), frame g 0)).trans_eq
      (by rw [hv, mul_one])
    have h2 := h1.trans (hM₁ _ hz)
    have hm0 : M₀ ≤ max 0 (max M₀ M₁) := (le_max_left _ _).trans (le_max_right _ _)
    have hm1 : M₁ ≤ max 0 (max M₀ M₁) := (le_max_right _ _).trans (le_max_right _ _)
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Real.norm_of_nonneg hρ]
    nlinarith [mul_le_mul_of_nonneg_left (h2.trans hm1) hρ, h0.trans hm0]
  have h := norm_integral_le_of_norm_le_const (μ := orthHaar 3) (Filter.Eventually.of_forall hb)
  rw [probReal_univ, mul_one] at h
  exact (le_abs_self _).trans h

/-- **A priori inequality.** Let `p` be odd and let `u` solve `u_tt - Δu + u ^ p = 0` on
`(0, T) × ℝ³`. For `(t₀, x₀)` with `x₀` in a fixed ball, a lower bound `-K ≤ u` on the backward
light cone down to time `t₁` gives `u (t₀, x₀) ≤ C₀ + K ^ p (t₀ - t₁) ^ 2 / 2`, where `C₀` does not
depend on `K`, `t₀` or `x₀`. -/
theorem exists_upper_bound {p : ℕ} (hp : Odd p) {T t₁ : ℝ} (ht₁ : t₁ ∈ Ioo 0 T)
    (hu : ContDiffOn ℝ 2 (fun z : ℝ × E3 => u z.1 z.2) (Ioo 0 T ×ˢ univ))
    (heq : ∀ t ∈ Ioo 0 T, ∀ x, waveOp u t x + u t x ^ p = 0) (y : E3) (R : ℝ) :
    ∃ C₀, ∀ K, 0 ≤ K → ∀ t₀ ∈ Ico t₁ T, ∀ x₀, ‖x₀ - y‖ ≤ R →
      (∀ t ∈ Icc t₁ t₀, ∀ x, ‖x - x₀‖ = t₀ - t → -K ≤ u t x) →
      u t₀ x₀ ≤ C₀ + K ^ p * (t₀ - t₁) ^ 2 / 2 := by
  obtain ⟨M, hM, hbound⟩ := exists_coneMean_bound isOpen_Ioo hu ht₁ y (R + T)
  refine ⟨M * (1 + T), fun K hK t₀ ht₀ x₀ hx₀ hlow => ?_⟩
  have hρ : 0 ≤ t₀ - t₁ := sub_nonneg.2 ht₀.1
  have h1 : coneMean u t₀ x₀ (t₀ - t₁) ≤ M * (1 + (t₀ - t₁)) := by
    have h := hbound x₀ (t₀ - t₁) hρ (by linarith [ht₀.2, ht₁.1])
    rwa [add_sub_cancel] at h
  have h2 : M * (1 + (t₀ - t₁)) ≤ M * (1 + T) :=
    mul_le_mul_of_nonneg_left (by linarith [ht₀.2, ht₁.1]) hM
  have hmem : ∀ r ∈ Icc 0 (t₀ - t₁), t₀ - r ∈ Ioo 0 T := fun r hr =>
    ⟨by linarith [hr.2, ht₁.1], by linarith [hr.1, ht₀.2]⟩
  have h3 := le_coneMean_add isOpen_Ioo hu (x₀ := x₀) (B := K ^ p) hρ hmem (fun r hr g => by
    have hx : ‖x₀ + r • frame g 0 - x₀‖ = t₀ - (t₀ - r) := by
      rw [add_sub_cancel_left, norm_smul, norm_frame, mul_one, Real.norm_of_nonneg hr.1]
      ring
    have hl := hlow (t₀ - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩ _ hx
    have hpow : (-K) ^ p ≤ u (t₀ - r) (x₀ + r • frame g 0) ^ p := hp.strictMono_pow.monotone hl
    rw [hp.neg_pow] at hpow
    linarith [heq (t₀ - r) (hmem r hr) (x₀ + r • frame g 0)])
  linarith

/-- The part of space-time with `t₁ ≤ t < T` in the backward light cone of `(T, y)`, enlarged by
`δ`. -/
def backwardRegion (t₁ T δ : ℝ) (y : E3) : Set (ℝ × E3) :=
  {z | z.1 ∈ Ico t₁ T ∧ ‖z.2 - y‖ ≤ T - z.1 + δ}

/-- A solution that is bounded below in a backward light cone is bounded above there. -/
theorem bounded_above_of_bounded_below {p : ℕ} (hp : Odd p) {T t₁ : ℝ} (ht₁ : t₁ ∈ Ioo 0 T)
    (hu : ContDiffOn ℝ 2 (fun z : ℝ × E3 => u z.1 z.2) (Ioo 0 T ×ˢ univ))
    (heq : ∀ t ∈ Ioo 0 T, ∀ x, waveOp u t x + u t x ^ p = 0) (y : E3) (δ : ℝ) {K : ℝ}
    (hK : ∀ z ∈ backwardRegion t₁ T δ y, -K ≤ u z.1 z.2) :
    ∃ C, ∀ z ∈ backwardRegion t₁ T δ y, u z.1 z.2 ≤ C := by
  obtain ⟨C₀, hC₀⟩ := exists_upper_bound hp ht₁ hu heq y (T - t₁ + δ)
  refine ⟨C₀ + (max K 0) ^ p * T ^ 2 / 2, ?_⟩
  rintro ⟨t₀, x₀⟩ ⟨ht₀, hx₀⟩
  simp only at ht₀ hx₀ ⊢
  have h := hC₀ (max K 0) (le_max_right _ _) t₀ ht₀ x₀ (by linarith [ht₀.1])
    (fun t ht x hx => by
      have hz : ((t, x) : ℝ × E3) ∈ backwardRegion t₁ T δ y := by
        refine ⟨⟨ht.1, lt_of_le_of_lt ht.2 ht₀.2⟩, ?_⟩
        have h1 : ‖x - y‖ ≤ ‖x - x₀‖ + ‖x₀ - y‖ := norm_sub_le_norm_sub_add_norm_sub x x₀ y
        simp only
        linarith
      have h2 := hK _ hz
      simp only at h2
      linarith [le_max_left K 0])
  have hsq : (t₀ - t₁) ^ 2 ≤ T ^ 2 := by
    have h1 : 0 ≤ t₀ - t₁ := sub_nonneg.2 ht₀.1
    have h2 : t₀ - t₁ ≤ T := by linarith [ht₀.2, ht₁.1]
    exact pow_le_pow_left₀ h1 h2 2
  have hKp : 0 ≤ (max K 0) ^ p := pow_nonneg (le_max_right _ _) p
  nlinarith [mul_le_mul_of_nonneg_left hsq hKp]

/-- The wave operator is odd. -/
theorem waveOp_neg (u : ℝ → E3 → ℝ) (t : ℝ) (x : E3) :
    waveOp (fun s y => -u s y) t x = -waveOp u t x := by
  have h1 : iteratedDeriv 2 (fun s => -u s x) t = -iteratedDeriv 2 (fun s => u s x) t :=
    iteratedDeriv_fun_neg 2 (fun s => u s x) t
  have h2 : Δ (fun y => -u t y) x = -Δ (u t) x :=
    congrFun (InnerProductSpace.laplacian_neg (f := u t)) x
  rw [waveOp, waveOp, h1, h2]
  ring

/-- A solution that is bounded above in a backward light cone is bounded below there. -/
theorem bounded_below_of_bounded_above {p : ℕ} (hp : Odd p) {T t₁ : ℝ} (ht₁ : t₁ ∈ Ioo 0 T)
    (hu : ContDiffOn ℝ 2 (fun z : ℝ × E3 => u z.1 z.2) (Ioo 0 T ×ˢ univ))
    (heq : ∀ t ∈ Ioo 0 T, ∀ x, waveOp u t x + u t x ^ p = 0) (y : E3) (δ : ℝ) {K : ℝ}
    (hK : ∀ z ∈ backwardRegion t₁ T δ y, u z.1 z.2 ≤ K) :
    ∃ C, ∀ z ∈ backwardRegion t₁ T δ y, -C ≤ u z.1 z.2 := by
  obtain ⟨C, hC⟩ := bounded_above_of_bounded_below (u := fun s x => -u s x) hp ht₁ hu.neg
    (fun t ht x => by
      rw [waveOp_neg, hp.neg_pow]
      linarith [heq t ht x]) y δ (K := K) (fun z hz => neg_le_neg (hK z hz))
  exact ⟨C, fun z hz => by linarith [hC z hz]⟩

/-- **Two-sided blowup in a backward light cone.** Let `p` be odd and let `u` be a real `C²`
solution of `u_tt - Δu + u ^ p = 0` on `(0, T) × ℝ³`. If `u` is unbounded in the backward light cone
of `(T, y)`, possibly enlarged by `δ`, then it is unbounded above and unbounded below there. -/
theorem two_sided_blowup_in_cone {p : ℕ} (hp : Odd p) {T t₁ : ℝ} (ht₁ : t₁ ∈ Ioo 0 T)
    (hu : ContDiffOn ℝ 2 (fun z : ℝ × E3 => u z.1 z.2) (Ioo 0 T ×ˢ univ))
    (heq : ∀ t ∈ Ioo 0 T, ∀ x, iteratedDeriv 2 (fun s => u s x) t - Δ (u t) x + u t x ^ p = 0)
    (y : E3) (δ : ℝ)
    (hblow : ∀ M, ∃ t ∈ Ico t₁ T, ∃ x, ‖x - y‖ ≤ T - t + δ ∧ M < |u t x|) :
    (∀ M, ∃ t ∈ Ico t₁ T, ∃ x, ‖x - y‖ ≤ T - t + δ ∧ M < u t x) ∧
      ∀ M, ∃ t ∈ Ico t₁ T, ∃ x, ‖x - y‖ ≤ T - t + δ ∧ u t x < -M := by
  constructor
  · intro M
    by_contra hcon
    push Not at hcon
    obtain ⟨C, hC⟩ := bounded_below_of_bounded_above hp ht₁ hu heq y δ (K := M)
      (fun z hz => hcon z.1 hz.1 z.2 hz.2)
    obtain ⟨t, ht, x, hx, hlt⟩ := hblow (max M C)
    have h1 := hcon t ht x hx
    have h2 := hC (t, x) ⟨ht, hx⟩
    have h3 : |u t x| ≤ max M C :=
      abs_le.2 ⟨by linarith [le_max_right M C], h1.trans (le_max_left _ _)⟩
    exact absurd hlt (not_lt.2 h3)
  · intro M
    by_contra hcon
    push Not at hcon
    obtain ⟨C, hC⟩ := bounded_above_of_bounded_below hp ht₁ hu heq y δ (K := M)
      (fun z hz => hcon z.1 hz.1 z.2 hz.2)
    obtain ⟨t, ht, x, hx, hlt⟩ := hblow (max M C)
    have h1 := hcon t ht x hx
    have h2 := hC (t, x) ⟨ht, hx⟩
    have h3 : |u t x| ≤ max M C :=
      abs_le.2 ⟨by linarith [le_max_left M C], h2.trans (le_max_right _ _)⟩
    exact absurd hlt (not_lt.2 h3)

/-- **Finite-time blowup is two-sided.** Let `p` be odd and let `u` be a real `C²` solution of
`u_tt - Δu + u ^ p = 0` on `(0, T) × ℝ³` that vanishes for `‖x‖ > R`. If `u` is unbounded as
`t → T`, then it is unbounded above and unbounded below. -/
theorem two_sided_blowup {p : ℕ} (hp : Odd p) {T t₁ : ℝ} (ht₁ : t₁ ∈ Ioo 0 T)
    (hu : ContDiffOn ℝ 2 (fun z : ℝ × E3 => u z.1 z.2) (Ioo 0 T ×ˢ univ))
    (heq : ∀ t ∈ Ioo 0 T, ∀ x, iteratedDeriv 2 (fun s => u s x) t - Δ (u t) x + u t x ^ p = 0)
    {R : ℝ} (hsupp : ∀ t ∈ Ioo 0 T, ∀ x, R < ‖x‖ → u t x = 0)
    (hblow : ∀ M, ∃ t ∈ Ico t₁ T, ∃ x, M < |u t x|) :
    (∀ M, ∃ t ∈ Ico t₁ T, ∃ x, M < u t x) ∧ ∀ M, ∃ t ∈ Ico t₁ T, ∃ x, u t x < -M := by
  have h := two_sided_blowup_in_cone hp ht₁ hu heq 0 R (fun M => by
    obtain ⟨t, ht, x, hx⟩ := hblow (max M 0)
    have hxR : ‖x‖ ≤ R := by
      by_contra hcon
      have h0 := hsupp t ⟨lt_of_lt_of_le ht₁.1 ht.1, ht.2⟩ x (not_le.1 hcon)
      rw [h0, abs_zero] at hx
      exact absurd hx (not_lt.2 (le_max_right _ _))
    exact ⟨t, ht, x, by rw [sub_zero]; linarith [ht.2], lt_of_le_of_lt (le_max_left _ _) hx⟩)
  exact ⟨fun M => (h.1 M).imp fun t ht => ⟨ht.1, ht.2.imp fun x hx => hx.2⟩,
    fun M => (h.2 M).imp fun t ht => ⟨ht.1, ht.2.imp fun x hx => hx.2⟩⟩

end TruthMines.WaveComparison
