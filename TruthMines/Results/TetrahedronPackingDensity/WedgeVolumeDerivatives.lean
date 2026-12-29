module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.MeasureTheory.Integral.Prod
public import TruthMines.Results.TetrahedronPackingDensity.CapReplacement


/-!
# Wedge Volume Scaling Derivatives, Two-Radii Curvature Bounds, and Five-Radii Moment Cancellation

This module proves the multi-radius analytic estimates on the normalized ball-volume function
`p ↦ ballFraction (openWedge n₁ n₂ (p * a₁) (p * a₂))`:
1. The cap two-radii convexity bound `(L * ballFraction S - ballFraction (S.mulOffset L)) / (L - 1) ≤ 1 / 2`
   for every cap-or-empty slot `S` excluding the origin and `1 < L`.
2. The exact 1D Fubini slab formula for shifting one wedge plane inside `B₁`, yielding the first and
   second derivatives of `p ↦ ballFraction (openWedge n₁ n₂ (p * a₁) (p * a₂))` for `|p * e| < 1`.
3. The uniform curvature bound `-f''(p) ≤ secondDerivBound L e` for `0 ≤ p ≤ L`, `L * e < 1`, and
   `a₁ ≤ 0 ∨ a₂ ≤ 0`, giving the two-radii wedge bound
   `(L * f 1 - f L) / (L - 1) ≤ dihedralAlpha + (L / 2) * secondDerivBound L e`.
4. The five-radius 4th-order moment cancellation bound
   `|(∑ j, fiveRadiiWeights j * f (fiveRadiiNodes j)) - dihedralAlpha| ≤ fiveRadiiMomentError e`
   via finite central-binomial ODE telescoping and exact Lagrange partial fractions.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.TetrahedronPackingDensity

open MeasureTheory Measure Set Real Filter intervalIntegral

/-! ## Cap Two-Radii Bound -/

/-- For every `r ≥ 0` and `L > 1`,
`(L * capVolumeLower r - capVolumeLower (L * r)) / (L - 1) ≤ 1 / 2`. -/
lemma twoRadii_capVolumeLower_le_half {r L : ℝ} (hr : 0 ≤ r) (hL : 1 < L) :
    (L * capVolumeLower r - capVolumeLower (L * r)) / (L - 1) ≤ 1 / 2 := by
  have hLm1 : 0 < L - 1 := by linarith
  rw [div_le_iff₀ hLm1]
  unfold capVolumeLower
  split_ifs with hr1 hLr1 hLr1'
  · linarith
  · exfalso
    have : 1 ≤ L * r := by nlinarith
    exact hLr1 this
  · push Not at hr1
    have hpoly :
        (L - 1) - 2 * (L * ((1 - r) ^ 2 * (2 + r) / 4)) =
          ((L * r - 1) * (3 - r ^ 2) + (1 - r ^ 2)) / 2 := by ring
    have hnn : 0 ≤ (L - 1) - 2 * (L * ((1 - r) ^ 2 * (2 + r) / 4)) := by
      rw [hpoly]
      have h3mr : 0 ≤ 3 - r ^ 2 := by nlinarith
      have h1mr : 0 ≤ 1 - r ^ 2 := by nlinarith
      have hLr : 0 ≤ L * r - 1 := by linarith
      positivity
    linarith
  · push Not at hr1 hLr1'
    have hpoly :
        (L - 1) - 2 * (L * ((1 - r) ^ 2 * (2 + r) / 4) -
          (1 - L * r) ^ 2 * (2 + L * r) / 4) =
          L * r ^ 3 * (L ^ 2 - 1) / 2 := by ring
    have hnn : 0 ≤ (L - 1) - 2 * (L * ((1 - r) ^ 2 * (2 + r) / 4) -
        (1 - L * r) ^ 2 * (2 + L * r) / 4) := by
      rw [hpoly]
      have hL2 : 0 ≤ L ^ 2 - 1 := by nlinarith
      have hr3 : 0 ≤ r ^ 3 := pow_nonneg hr 3
      have hL0 : 0 ≤ L := by linarith
      positivity
    linarith

lemma ballFraction_empty : ballFraction (∅ : Set E3) = 0 := by
  unfold ballFraction
  simp

/-- Two-radii linear combination bound `≤ 1 / 2` for any cap-or-empty slot excluding the origin. -/
theorem LocalSlot.twoRadii_capOrEmpty_le_half (S : LocalSlot)
    (hcap : S.IsCapOrEmpty) (h0 : (0 : E3) ∉ S.toSet) {L : ℝ} (hL : 1 < L) :
    (L * ballFraction S.toSet - ballFraction (S.mulOffset L).toSet) / (L - 1) ≤ 1 / 2 := by
  cases S with
  | empty =>
      dsimp [LocalSlot.toSet, LocalSlot.mulOffset]
      rw [ballFraction_empty]
      have hLm1 : 0 < L - 1 := by linarith
      have : (L * 0 - 0) / (L - 1) = 0 := by ring
      rw [this]; norm_num
  | cap m hm a =>
      have ha_le : a ≤ 0 := by
        by_contra hgt
        exact h0 (by simp [LocalSlot.toSet, openHalfSpace, lt_of_not_ge hgt])
      set r := -a
      have hr : 0 ≤ r := by dsimp [r]; linarith
      have ha_eq : a = -r := by dsimp [r]; ring
      have hLa_eq : L * (-r) = -(L * r) := by ring
      have hLr : 0 ≤ L * r := mul_nonneg (by linarith) hr
      dsimp [LocalSlot.toSet, LocalSlot.mulOffset]
      rw [ha_eq, hLa_eq, ballFraction_openHalfSpace_neg m hm hr,
        ballFraction_openHalfSpace_neg m hm hLr]
      exact twoRadii_capVolumeLower_le_half hr hL
  | wedge _ _ _ _ _ => exact hcap.elim

/-! ## Continuity and Upper Bounds of `circularSegmentUnitFn` -/

lemma continuous_circularSegmentUnitFn : Continuous circularSegmentUnitFn := by
  let mid : ℝ → ℝ := fun u => Real.pi / 2 + Real.arcsin u + u * √(1 - u ^ 2)
  have hmid : Continuous mid := by
    refine ((continuous_const.add Real.continuous_arcsin).add ?_)
    exact continuous_id.mul (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2)))
  let hi : ℝ → ℝ := fun u => if 1 ≤ u then Real.pi else mid u
  have hhi : Continuous hi := by
    refine Continuous.if_le continuous_const hmid continuous_const continuous_id ?_
    intro u hu
    have hu1 : u = 1 := hu.symm
    subst hu1
    dsimp [mid]
    rw [Real.arcsin_one]
    norm_num
  have heq : circularSegmentUnitFn = fun u => if u ≤ -1 then 0 else hi u := rfl
  rw [heq]
  refine Continuous.if_le continuous_const hhi continuous_id continuous_const ?_
  intro u hu
  subst hu
  dsimp [hi, mid]
  have hn : ¬ (1 : ℝ) ≤ -1 := by norm_num
  simp only [hn, ↓reduceIte, Real.arcsin_neg, Real.arcsin_one]
  norm_num

lemma hasDerivAt_circularSegmentUnitFn {u : ℝ} (hu1 : -1 < u) (hu2 : u < 1) :
    HasDerivAt circularSegmentUnitFn (2 * √(1 - u ^ 2)) u := by
  let mid : ℝ → ℝ := fun t => Real.pi / 2 + (t * √(1 - t ^ 2) + Real.arcsin t)
  have hmid : HasDerivAt mid (2 * √(1 - u ^ 2)) u := by
    simpa [mid] using (hasDerivAt_circularSegmentAntideriv hu1 hu2).const_add (Real.pi / 2)
  have heq : circularSegmentUnitFn =ᶠ[nhds u] mid := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hu1, hu2⟩] with t ht
    unfold circularSegmentUnitFn
    have h1 : ¬ t ≤ -1 := by linarith [ht.1]
    have h2 : ¬ 1 ≤ t := by linarith [ht.2]
    simp only [h1, h2, ↓reduceIte]
    dsimp [mid]; ring
  exact hmid.congr_of_eventuallyEq heq

lemma circularSegmentUnitFn_mono : Monotone circularSegmentUnitFn := by
  have hmono_Icc : MonotoneOn circularSegmentUnitFn (Icc (-1 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (-1) 1)
      continuous_circularSegmentUnitFn.continuousOn ?_ ?_
    · intro u hu
      rw [interior_Icc] at hu
      exact (hasDerivAt_circularSegmentUnitFn hu.1 hu.2).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      rw [(hasDerivAt_circularSegmentUnitFn hu.1 hu.2).deriv]
      positivity
  intro x y hxy
  by_cases hx1 : x ≤ -1
  · have h0 : circularSegmentUnitFn x = 0 := by
      unfold circularSegmentUnitFn; simp [hx1]
    rw [h0]; exact circularSegmentUnitFn_nonneg y
  · by_cases hy1 : 1 ≤ y
    · have hpi : circularSegmentUnitFn y = Real.pi := by
        unfold circularSegmentUnitFn
        have : ¬ y ≤ -1 := by linarith
        simp [this, hy1]
      rw [hpi]
      by_cases hx_hi : 1 ≤ x
      · have hpi_x : circularSegmentUnitFn x = Real.pi := by
          unfold circularSegmentUnitFn
          simp [hx1, hx_hi]
        rw [hpi_x]
      · have hx_lt1 : x < 1 := lt_of_not_ge hx_hi
        have hx_gt : -1 < x := lt_of_not_ge hx1
        have hm := hmono_Icc ⟨hx_gt.le, hx_lt1.le⟩ ⟨by norm_num, le_rfl⟩ hx_lt1.le
        have hc1 : circularSegmentUnitFn 1 = Real.pi := by
          unfold circularSegmentUnitFn; norm_num
        rwa [hc1] at hm
    · exact hmono_Icc ⟨(lt_of_not_ge hx1).le, le_trans hxy (lt_of_not_ge hy1).le⟩
        ⟨le_trans (lt_of_not_ge hx1).le hxy, (lt_of_not_ge hy1).le⟩ hxy

lemma circularSegmentUnitFn_le_pi_div_two_add_two_mul {y z : ℝ}
    (hyz : y ≤ z) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    circularSegmentUnitFn y ≤ Real.pi / 2 + 2 * z := by
  refine (circularSegmentUnitFn_mono hyz).trans ?_
  let g : ℝ → ℝ := fun t => Real.pi / 2 + 2 * t - circularSegmentUnitFn t
  have hg0 : g 0 = 0 := by
    dsimp [g]; unfold circularSegmentUnitFn; norm_num
  have hgd : ∀ t ∈ Ioo (0 : ℝ) z, HasDerivAt g (2 - 2 * √(1 - t ^ 2)) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ => Real.pi / 2 + 2 * s) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).const_add (Real.pi / 2)
    exact h1.sub (hasDerivAt_circularSegmentUnitFn
      (by linarith [ht.1]) (by linarith [ht.2]))
  have hmono : MonotoneOn g (Icc 0 z) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 z) ?_ ?_ ?_
    · exact ((continuous_const.add (continuous_const.mul continuous_id)).sub
        continuous_circularSegmentUnitFn).continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      exact (hgd t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hgd t ht).deriv]
      have hs1 : √(1 - t ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [ht.1, ht.2])
      linarith
  have hgz : g 0 ≤ g z := hmono ⟨le_rfl, hz0⟩ ⟨hz0, le_rfl⟩ hz0
  rw [hg0] at hgz
  dsimp [g] at hgz
  linarith

/-! ## 1D Fubini Slab Formula for Shifting One Wedge Plane -/

/-- Cross-sectional area integrand `(1 - t²) * circularSegmentUnitFn ((c₂ + t / 3) / (σ * √(1 - t²)))`
for shifting the first wedge plane in `openWedge n₁ n₂ c₁ c₂` at slice `⟪x, n₁⟫ = t ∈ (-1, 1)`. -/
noncomputable def wedgeSlabIntegrand (c₂ t : ℝ) : ℝ :=
  (1 - t ^ 2) * circularSegmentUnitFn ((c₂ + (1 / 3 : ℝ) * t) / (dihedralSigma * √(1 - t ^ 2)))

lemma continuousOn_wedgeSlabIntegrand (c₂ : ℝ) {a b : ℝ} (ha : -1 < a) (hb : b < 1) :
    ContinuousOn (wedgeSlabIntegrand c₂) (Icc a b) := by
  intro t ht
  have ht1 : -1 < t := lt_of_lt_of_le ha ht.1
  have ht2 : t < 1 := lt_of_le_of_lt ht.2 hb
  have h1mt : 0 < 1 - t ^ 2 := by nlinarith
  have hσ := dihedralSigma_pos
  have hden_ne : dihedralSigma * √(1 - t ^ 2) ≠ 0 :=
    mul_ne_zero hσ.ne' (Real.sqrt_pos.mpr h1mt).ne'
  have hc_sub : ContinuousAt (fun s : ℝ => 1 - s ^ 2) t :=
    continuousAt_const.sub (continuousAt_id.pow 2)
  have hc_arg : ContinuousAt
      (fun s : ℝ => (c₂ + (1 / 3 : ℝ) * s) / (dihedralSigma * √(1 - s ^ 2))) t :=
    (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).div
      (continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp hc_sub)) hden_ne
  exact (hc_sub.mul (continuous_circularSegmentUnitFn.continuousAt.comp hc_arg)).continuousWithinAt

private lemma ballFraction_openWedge_sub_first_le {n₁ n₂ : E3} (hpair : IsTetrahedralPair n₁ n₂)
    {c₁ c₁' : ℝ} (hc1 : -1 < c₁) (hc1' : c₁' < 1) (hle : c₁ ≤ c₁') (c₂ : ℝ) :
    ballFraction (openWedge n₁ n₂ c₁' c₂) - ballFraction (openWedge n₁ n₂ c₁ c₂) =
      (3 / (4 * Real.pi)) * ∫ t in c₁..c₁', wedgeSlabIntegrand c₂ t := by
  let B : Set E3 := Metric.ball (0 : E3) 1
  let W₁ : Set E3 := openWedge n₁ n₂ c₁ c₂ ∩ B
  let W₂ : Set E3 := openWedge n₁ n₂ c₁' c₂ ∩ B
  let S : Set E3 :=
    {x ∈ B | c₁ < @inner ℝ E3 _ x n₁ ∧ @inner ℝ E3 _ x n₁ < c₁' ∧ @inner ℝ E3 _ x n₂ < c₂}
  have hsub : W₁ ⊆ W₂ := by
    rintro x ⟨⟨hx1, hx2⟩, hxB⟩
    exact ⟨⟨lt_of_lt_of_le hx1 hle, hx2⟩, hxB⟩
  have hmW1 : MeasurableSet W₁ :=
    ((isOpen_openWedge n₁ n₂ c₁ c₂).inter Metric.isOpen_ball).measurableSet
  have hfinW1 : volume W₁ ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right)
      (by rw [volume_unitBall]; exact ENNReal.ofReal_lt_top))
  have hfinW2 : volume W₂ ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right)
      (by rw [volume_unitBall]; exact ENNReal.ofReal_lt_top))
  have hvol_diff : (volume W₂).toReal - (volume W₁).toReal = (volume (W₂ \ W₁)).toReal := by
    rw [← ENNReal.toReal_sub_of_le (measure_mono hsub) hfinW2,
      measure_sdiff hsub hmW1.nullMeasurableSet hfinW1]
  have hS_sub : S ⊆ W₂ \ W₁ := by
    rintro x ⟨hxB, hgt, hlt, hx2⟩
    exact ⟨⟨⟨hlt, hx2⟩, hxB⟩, fun h => not_lt_of_ge (le_of_lt hgt) h.1.1⟩
  have hdiff_sub : (W₂ \ W₁) \ S ⊆ {x : E3 | @inner ℝ E3 _ x n₁ = c₁} := by
    rintro x ⟨⟨⟨⟨hlt, hx2⟩, hxB⟩, hnW1⟩, hnS⟩
    by_contra hne
    have hnot_lt : ¬ @inner ℝ E3 _ x n₁ < c₁ := fun h => hnW1 ⟨⟨h, hx2⟩, hxB⟩
    have hgt : c₁ < @inner ℝ E3 _ x n₁ := lt_of_le_of_ne (not_lt.mp hnot_lt) (Ne.symm hne)
    exact hnS ⟨hxB, hgt, hlt, hx2⟩
  have hvol_eq_S : volume (W₂ \ W₁) = volume S := by
    have hnull : volume ((W₂ \ W₁) \ S) = 0 :=
      le_antisymm ((measure_mono hdiff_sub).trans (volume_hyperplane_eq_zero n₁ hpair.1 c₁).le)
        bot_le
    have huni : W₂ \ W₁ = S ∪ ((W₂ \ W₁) \ S) := (union_sdiff_cancel hS_sub).symm
    exact le_antisymm (by
      calc volume (W₂ \ W₁)
          = volume (S ∪ ((W₂ \ W₁) \ S)) := by rw [← huni]
        _ ≤ volume S + volume ((W₂ \ W₁) \ S) := measure_union_le _ _
        _ = volume S := by rw [hnull, add_zero])
      (measure_mono hS_sub)
  let u := wedgeOrthogVec n₁ n₂
  have hu : ‖u‖ = 1 := norm_wedgeOrthogVec hpair
  have hnu : @inner ℝ E3 _ n₁ u = 0 := inner_wedgeOrthogVec hpair
  let v := crossVec3 n₁ u
  have hv : ‖v‖ = 1 := norm_crossVec3_of_orthonormal hpair.1 hu hnu
  have huv : @inner ℝ E3 _ u v = 0 := by
    rw [real_inner_comm]; exact inner_crossVec3_right n₁ u
  have hcross : crossVec3 u v = n₁ := crossVec3_crossVec3_of_orthonormal hpair.1 hu hnu
  let eCoord := orthoCoordEquiv u v hu hv huv
  have hmp := measurePreserving_orthoCoordEquiv u v hu hv huv
  let T : Set (ℝ × (ℝ × ℝ)) :=
    {q | c₁ < q.1 ∧ q.1 < c₁' ∧ q.2.1 ^ 2 + q.2.2 ^ 2 < 1 - q.1 ^ 2 ∧
      q.2.1 * 1 + q.2.2 * 0 < (c₂ + (1 / 3 : ℝ) * q.1) / dihedralSigma}
  have hT_open : IsOpen T := by
    have h1 : IsOpen {q : ℝ × (ℝ × ℝ) | c₁ < q.1} := isOpen_lt continuous_const continuous_fst
    have h2 : IsOpen {q : ℝ × (ℝ × ℝ) | q.1 < c₁'} := isOpen_lt continuous_fst continuous_const
    have h3 : IsOpen {q : ℝ × (ℝ × ℝ) | q.2.1 ^ 2 + q.2.2 ^ 2 < 1 - q.1 ^ 2} :=
      isOpen_lt (((continuous_fst.comp continuous_snd).pow 2).add
        ((continuous_snd.comp continuous_snd).pow 2))
        (continuous_const.sub (continuous_fst.pow 2))
    have h4 : IsOpen {q : ℝ × (ℝ × ℝ) |
        q.2.1 * 1 + q.2.2 * 0 < (c₂ + (1 / 3 : ℝ) * q.1) / dihedralSigma} :=
      isOpen_lt (((continuous_fst.comp continuous_snd).mul continuous_const).add
        ((continuous_snd.comp continuous_snd).mul continuous_const))
        ((continuous_const.add (continuous_const.mul continuous_fst)).div_const dihedralSigma)
    exact h1.inter (h2.inter (h3.inter h4))
  have hpre : eCoord ⁻¹' T = S := by
    ext x
    simp only [mem_preimage, T, S, B, Metric.mem_ball, dist_zero_right]
    change c₁ < (eCoord x).1 ∧ (eCoord x).1 < c₁' ∧
      (eCoord x).2.1 ^ 2 + (eCoord x).2.2 ^ 2 < 1 - (eCoord x).1 ^ 2 ∧
      (eCoord x).2.1 * 1 + (eCoord x).2.2 * 0 < (c₂ + (1 / 3 : ℝ) * (eCoord x).1) / dihedralSigma ↔
      ‖x‖ < 1 ∧ c₁ < @inner ℝ E3 _ x n₁ ∧ @inner ℝ E3 _ x n₁ < c₁' ∧ @inner ℝ E3 _ x n₂ < c₂
    have hnorm : ‖x‖ ^ 2 = (eCoord x).1 ^ 2 + (eCoord x).2.1 ^ 2 + (eCoord x).2.2 ^ 2 :=
      norm_sq_eq_orthoCoordEquiv u v hu hv huv x
    have hfst : (eCoord x).1 = @inner ℝ E3 _ x n₁ := by
      dsimp [eCoord]; rw [orthoCoordEquiv_apply, hcross, real_inner_comm]
    have hsnd : (eCoord x).2.1 = @inner ℝ E3 _ x u := by
      dsimp [eCoord]; rw [orthoCoordEquiv_apply]; dsimp only; rw [real_inner_comm]
    rw [hfst, hsnd] at hnorm ⊢
    have hσ := dihedralSigma_pos
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      have hxnorm : ‖x‖ < 1 := by
        have hsq : ‖x‖ ^ 2 < 1 := by linarith
        nlinarith [norm_nonneg x]
      have hx2 : @inner ℝ E3 _ x n₂ < c₂ := by
        rw [inner_n2_eq_ortho hpair x]
        have h4' : @inner ℝ E3 _ x u * dihedralSigma < c₂ + (1 / 3 : ℝ) * @inner ℝ E3 _ x n₁ :=
          (lt_div_iff₀ hσ).mp (by linarith)
        linarith
      exact ⟨hxnorm, h1, h2, hx2⟩
    · rintro ⟨hxnorm, h1, h2, hx2⟩
      have hsq : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
      have h4' : @inner ℝ E3 _ x u < (c₂ + (1 / 3 : ℝ) * @inner ℝ E3 _ x n₁) / dihedralSigma := by
        rw [lt_div_iff₀ hσ]
        rw [inner_n2_eq_ortho hpair x] at hx2
        linarith
      exact ⟨h1, h2, by linarith, by linarith⟩
  have hvolS : volume S = volume T := by
    rw [← hpre, hmp.measure_preimage hT_open.measurableSet.nullMeasurableSet]
  have hvolT : volume T = ENNReal.ofReal (∫ t in c₁..c₁', wedgeSlabIntegrand c₂ t) := by
    change (volume.prod volume) T = _
    rw [Measure.prod_apply hT_open.measurableSet]
    have hfiber : ∀ t : ℝ,
        volume (Prod.mk t ⁻¹' T) =
          (Ioo c₁ c₁').indicator (fun s => ENNReal.ofReal (wedgeSlabIntegrand c₂ s)) t := by
      intro t
      by_cases ht : t ∈ Ioo c₁ c₁'
      · rw [Set.indicator_of_mem ht]
        have ht1 : -1 < t := lt_trans hc1 ht.1
        have ht2 : t < 1 := lt_trans ht.2 hc1'
        have h1mt : 0 < 1 - t ^ 2 := by nlinarith
        let R := √(1 - t ^ 2)
        have hR : 0 < R := Real.sqrt_pos.mpr h1mt
        have hRsq : R ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1mt.le
        have hset : Prod.mk t ⁻¹' T =
            {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2 ∧
              p.1 * 1 + p.2 * 0 < (c₂ + (1 / 3 : ℝ) * t) / dihedralSigma} := by
          ext p
          simp only [mem_preimage, T, mem_ofPred_eq, ht.1, ht.2, true_and, hRsq]
        rw [hset, volume_circularSegment2D_lt_eq hR (1, 0) (by norm_num)
          ((c₂ + (1 / 3 : ℝ) * t) / dihedralSigma)]
        congr 1
        rw [hRsq]
        unfold wedgeSlabIntegrand
        dsimp [R]
        rw [div_div]
      · rw [Set.indicator_of_notMem ht]
        have hemp : Prod.mk t ⁻¹' T = ∅ := by
          ext p
          simp only [mem_preimage, T, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          intro h
          exact ht ⟨h.1, h.2.1⟩
        rw [hemp, measure_empty]
    simp_rw [hfiber]
    rw [lintegral_indicator measurableSet_Ioo]
    exact lintegral_Ioo_ofReal_eq_intervalIntegral hle
      (continuousOn_wedgeSlabIntegrand c₂ hc1 hc1')
      (fun t ht => mul_nonneg (by nlinarith [lt_trans hc1 ht.1, lt_trans ht.2 hc1'])
        (circularSegmentUnitFn_nonneg _))
  have hint_nn : 0 ≤ ∫ t in c₁..c₁', wedgeSlabIntegrand c₂ t :=
    intervalIntegral.integral_nonneg hle fun t ht =>
      mul_nonneg (by nlinarith [lt_of_lt_of_le hc1 ht.1, lt_of_le_of_lt ht.2 hc1'])
        (circularSegmentUnitFn_nonneg _)
  unfold ballFraction
  change (volume W₂).toReal / (4 * Real.pi / 3) - (volume W₁).toReal / (4 * Real.pi / 3) = _
  rw [← sub_div, hvol_diff, hvol_eq_S, hvolS, hvolT, ENNReal.toReal_ofReal hint_nn]
  ring

/-- 1D Fubini slab formula for shifting the first wedge plane between any `c₁, c₁' ∈ (-1, 1)`. -/
lemma ballFraction_openWedge_sub_first {n₁ n₂ : E3} (hpair : IsTetrahedralPair n₁ n₂)
    {c₁ c₁' : ℝ} (hc1 : -1 < c₁) (hc1_hi : c₁ < 1) (hc1'_lo : -1 < c₁') (hc1' : c₁' < 1)
    (c₂ : ℝ) :
    ballFraction (openWedge n₁ n₂ c₁' c₂) - ballFraction (openWedge n₁ n₂ c₁ c₂) =
      (3 / (4 * Real.pi)) * ∫ t in c₁..c₁', wedgeSlabIntegrand c₂ t := by
  rcases le_total c₁ c₁' with hle | hge
  · exact ballFraction_openWedge_sub_first_le hpair hc1 hc1' hle c₂
  · have hrev := ballFraction_openWedge_sub_first_le hpair hc1'_lo hc1_hi hge c₂
    rw [intervalIntegral.integral_symm c₁' c₁]
    linarith

/-! ## First and Second Scaling Derivatives of `openWedge` Volume -/

/-- Single-face contribution `a * (1 - p² a²) * circularSegmentUnitFn (p b / √(1 - p² a²))`
to the first scaling derivative of wedge `ballFraction`. -/
noncomputable def wedgeFaceDeriv1 (a b p : ℝ) : ℝ :=
  a * (1 - p ^ 2 * a ^ 2) * circularSegmentUnitFn (p * b / √(1 - p ^ 2 * a ^ 2))

/-- First derivative of `p ↦ ballFraction (openWedge n₁ n₂ (p * a₁) (p * a₂))` for `|p * e| < 1`. -/
noncomputable def wedgeDeriv1 (a₁ a₂ p : ℝ) : ℝ :=
  (3 / (4 * Real.pi)) *
    (wedgeFaceDeriv1 a₁ (wedgeTangentialOffset a₁ a₂) p +
      wedgeFaceDeriv1 a₂ (wedgeTangentialOffset a₂ a₁) p)

/-- Single-face contribution `-p a³ C(y) + a b √(1 - p² e²) / (1 - p² a²)` to the second scaling
derivative of wedge `ballFraction`. -/
noncomputable def wedgeFaceDeriv2 (e a b p : ℝ) : ℝ :=
  -p * a ^ 3 * circularSegmentUnitFn (p * b / √(1 - p ^ 2 * a ^ 2)) +
    a * b * √(1 - p ^ 2 * e ^ 2) / (1 - p ^ 2 * a ^ 2)

/-- Second derivative of `p ↦ ballFraction (openWedge n₁ n₂ (p * a₁) (p * a₂))` for `|p * e| < 1`. -/
noncomputable def wedgeDeriv2 (a₁ a₂ p : ℝ) : ℝ :=
  let e := wedgeEdgeDist a₁ a₂
  (3 / (2 * Real.pi)) *
    (wedgeFaceDeriv2 e a₁ (wedgeTangentialOffset a₁ a₂) p +
      wedgeFaceDeriv2 e a₂ (wedgeTangentialOffset a₂ a₁) p)

private lemma abs_lt_one_iff_sq_lt_one {x : ℝ} : |x| < 1 ↔ x ^ 2 < 1 := by
  exact ⟨fun h => by have := abs_lt.mp h; nlinarith,
    fun h => abs_lt.mpr ⟨by nlinarith, by nlinarith⟩⟩

lemma abs_le_wedgeEdgeDist_left (a₁ a₂ : ℝ) : |a₁| ≤ wedgeEdgeDist a₁ a₂ := by
  have h1 : a₁ ^ 2 ≤ wedgeEdgeDist a₁ a₂ ^ 2 := by
    rw [← sq_add_wedgeTangentialOffset_sq a₁ a₂]
    nlinarith [sq_nonneg (wedgeTangentialOffset a₁ a₂)]
  have h2 := sq_le_sq.mp h1
  rwa [abs_of_nonneg (wedgeEdgeDist_nonneg a₁ a₂)] at h2

lemma abs_le_wedgeEdgeDist_right (a₁ a₂ : ℝ) : |a₂| ≤ wedgeEdgeDist a₁ a₂ := by
  rw [wedgeEdgeDist_symm]; exact abs_le_wedgeEdgeDist_left a₂ a₁

private lemma hasDerivAt_slab_integral (a : ℝ) {φ : ℝ → ℝ} {p : ℝ}
    (hpa : |p * a| < 1) (hφ : ContinuousAt φ p) :
    HasDerivAt (fun q : ℝ => ∫ t in (p * a)..(q * a), wedgeSlabIntegrand (φ q) t)
      (a * wedgeSlabIntegrand (φ p) (p * a)) p := by
  let F : ℝ → ℝ := fun q => ∫ t in (p * a)..(q * a), wedgeSlabIntegrand (φ q) t
  let C : ℝ := wedgeSlabIntegrand (φ p) (p * a)
  rw [hasDerivAt_iff_tendsto]
  rw [Metric.tendsto_nhds]
  intro η hη
  have hjoint : ContinuousAt (fun z : ℝ × ℝ => wedgeSlabIntegrand z.1 z.2) (φ p, p * a) := by
    have h1mt : 0 < 1 - (p * a) ^ 2 := by
      have hsq : (p * a) ^ 2 < 1 := abs_lt_one_iff_sq_lt_one.mp hpa
      linarith
    have hσ := dihedralSigma_pos
    have hden_ne : dihedralSigma * √(1 - (p * a) ^ 2) ≠ 0 :=
      mul_ne_zero hσ.ne' (Real.sqrt_pos.mpr h1mt).ne'
    have hc_sub : ContinuousAt (fun z : ℝ × ℝ => 1 - z.2 ^ 2) (φ p, p * a) :=
      continuousAt_const.sub (continuous_snd.continuousAt.pow 2)
    have hc_arg : ContinuousAt
        (fun z : ℝ × ℝ => (z.1 + (1 / 3 : ℝ) * z.2) / (dihedralSigma * √(1 - z.2 ^ 2)))
        (φ p, p * a) :=
      (continuous_fst.continuousAt.add (continuousAt_const.mul continuous_snd.continuousAt)).div
        (continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp hc_sub)) hden_ne
    exact hc_sub.mul (continuous_circularSegmentUnitFn.continuousAt.comp hc_arg)
  let ε : ℝ := η / (|a| + 1)
  have hε : 0 < ε := div_pos hη (by positivity)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hjoint ε hε
  let δt : ℝ := min (δ₁ / 2) ((1 - |p * a|) / 2)
  have hδt_pos : 0 < δt := lt_min (by positivity) (by linarith)
  have hca_qa : ContinuousAt (fun q : ℝ => q * a) p := continuousAt_id.mul continuousAt_const
  have hmem_qa : {q : ℝ | dist (q * a) (p * a) < δt} ∈ nhds p :=
    hca_qa (Metric.ball_mem_nhds (p * a) hδt_pos)
  have hmem_φ : {q : ℝ | dist (φ q) (φ p) < δ₁ / 2} ∈ nhds p :=
    hφ (Metric.ball_mem_nhds (φ p) (by positivity))
  filter_upwards [hmem_qa, hmem_φ] with q hqa hφq
  change dist (‖q - p‖⁻¹ * ‖F q - F p - (q - p) • (a * C)‖) 0 < η
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hFp : F p = 0 := by dsimp [F]; exact intervalIntegral.integral_same
  rw [hFp, sub_zero, smul_eq_mul]
  by_cases hqp : q = p
  · subst hqp; simp [F, hη]
  · have hqa_abs : |q * a| < 1 := by
      rw [Real.dist_eq] at hqa
      have h1 : |q * a| - |p * a| ≤ |q * a - p * a| := abs_sub_abs_le_abs_sub _ _
      have h2 : δt ≤ (1 - |p * a|) / 2 := min_le_right _ _
      linarith
    have hlo : -1 < min (p * a) (q * a) := by
      rw [lt_min_iff]; exact ⟨(abs_lt.mp hpa).1, (abs_lt.mp hqa_abs).1⟩
    have hhi : max (p * a) (q * a) < 1 := by
      rw [max_lt_iff]; exact ⟨(abs_lt.mp hpa).2, (abs_lt.mp hqa_abs).2⟩
    have hint_fq : IntervalIntegrable (wedgeSlabIntegrand (φ q)) volume (p * a) (q * a) := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc]
      exact continuousOn_wedgeSlabIntegrand (φ q) hlo hhi
    have hdiff_eq :
        F q - (q - p) * (a * C) =
          ∫ t in (p * a)..(q * a), (wedgeSlabIntegrand (φ q) t - C) := by
      dsimp [F]
      have hconst : ∫ _t in (p * a)..(q * a), C = (q - p) * (a * C) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [intervalIntegral.integral_sub hint_fq intervalIntegrable_const, hconst]
    have hbound :
        ‖∫ t in (p * a)..(q * a), (wedgeSlabIntegrand (φ q) t - C)‖ ≤
          ε * |q * a - p * a| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
      have ht_u : t ∈ uIcc (p * a) (q * a) := uIoc_subset_uIcc ht
      rw [uIcc] at ht_u
      have ht_dist : dist t (p * a) < δ₁ / 2 := by
        rw [Real.dist_eq] at hqa ⊢
        have h1 : |t - p * a| ≤ |q * a - p * a| := by
          rcases le_total (p * a) (q * a) with hle | hge
          · rw [min_eq_left hle, max_eq_right hle] at ht_u
            rw [abs_of_nonneg (by linarith [ht_u.1]), abs_of_nonneg (by linarith)]
            linarith [ht_u.2]
          · rw [min_eq_right hge, max_eq_left hge] at ht_u
            rw [abs_of_nonpos (by linarith [ht_u.2]), abs_of_nonpos (by linarith)]
            linarith [ht_u.1]
        have h2 : δt ≤ δ₁ / 2 := min_le_left _ _
        linarith
      have hprod_dist : dist (φ q, t) (φ p, p * a) < δ₁ := by
        rw [Prod.dist_eq]
        exact max_lt (lt_trans hφq (by linarith)) (lt_trans ht_dist (by linarith))
      exact (hδ₁ hprod_dist).le
    rw [hdiff_eq]
    have hqp_pos : 0 < ‖q - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hqp)
    have hqa_eq : |q * a - p * a| = ‖q - p‖ * |a| := by
      have : q * a - p * a = (q - p) * a := by ring
      rw [this, abs_mul, Real.norm_eq_abs]
    calc ‖q - p‖⁻¹ * ‖∫ t in (p * a)..(q * a), (wedgeSlabIntegrand (φ q) t - C)‖
        ≤ ‖q - p‖⁻¹ * (ε * |q * a - p * a|) :=
          mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hqp_pos.le)
      _ = ε * |a| := by
          rw [hqa_eq]
          field_simp [hqp_pos.ne']
      _ < η := by
          dsimp [ε]
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [abs_nonneg a]

/-- First scaling derivative of `p ↦ ballFraction (openWedge n₁ n₂ (p * a₁) (p * a₂))`
for `|p * wedgeEdgeDist a₁ a₂| < 1`. -/
theorem hasDerivAt_wedgeScaleFn {n₁ n₂ : E3} (hpair : IsTetrahedralPair n₁ n₂)
    (a₁ a₂ : ℝ) {p : ℝ} (hp : |p * wedgeEdgeDist a₁ a₂| < 1) :
    HasDerivAt (fun q : ℝ => ballFraction (openWedge n₁ n₂ (q * a₁) (q * a₂)))
      (wedgeDeriv1 a₁ a₂ p) p := by
  have hpa1 : |p * a₁| < 1 := by
    calc |p * a₁| = |p| * |a₁| := abs_mul p a₁
      _ ≤ |p| * wedgeEdgeDist a₁ a₂ :=
          mul_le_mul_of_nonneg_left (abs_le_wedgeEdgeDist_left a₁ a₂) (abs_nonneg p)
      _ = |p * wedgeEdgeDist a₁ a₂| := by
          rw [abs_mul, abs_of_nonneg (wedgeEdgeDist_nonneg a₁ a₂)]
      _ < 1 := hp
  have hpa2 : |p * a₂| < 1 := by
    calc |p * a₂| = |p| * |a₂| := abs_mul p a₂
      _ ≤ |p| * wedgeEdgeDist a₁ a₂ :=
          mul_le_mul_of_nonneg_left (abs_le_wedgeEdgeDist_right a₁ a₂) (abs_nonneg p)
      _ = |p * wedgeEdgeDist a₁ a₂| := by
          rw [abs_mul, abs_of_nonneg (wedgeEdgeDist_nonneg a₁ a₂)]
      _ < 1 := hp
  let f : ℝ → ℝ := fun q => ballFraction (openWedge n₁ n₂ (q * a₁) (q * a₂))
  let G : ℝ → ℝ := fun q =>
    f p + (3 / (4 * Real.pi)) *
      ((∫ t in (p * a₁)..(q * a₁), wedgeSlabIntegrand (q * a₂) t) +
        (∫ t in (p * a₂)..(q * a₂), wedgeSlabIntegrand (p * a₁) t))
  have hd1 := hasDerivAt_slab_integral a₁ (φ := fun q : ℝ => q * a₂) hpa1
    (continuousAt_id.mul continuousAt_const)
  have hd2 := hasDerivAt_slab_integral a₂ (φ := fun _ : ℝ => p * a₁) hpa2
    continuousAt_const
  have hG_deriv : HasDerivAt G (wedgeDeriv1 a₁ a₂ p) p := by
    have hsum := (hd1.add hd2).const_mul (3 / (4 * Real.pi))
    have h0 := hsum.const_add (f p)
    have hval :
        (3 / (4 * Real.pi)) *
          (a₁ * wedgeSlabIntegrand (p * a₂) (p * a₁) +
            a₂ * wedgeSlabIntegrand (p * a₁) (p * a₂)) =
          wedgeDeriv1 a₁ a₂ p := by
      unfold wedgeDeriv1 wedgeFaceDeriv1 wedgeSlabIntegrand wedgeTangentialOffset
      have harg1 :
          (p * a₂ + (1 / 3 : ℝ) * (p * a₁)) / (dihedralSigma * √(1 - (p * a₁) ^ 2)) =
            p * ((a₂ + (1 / 3 : ℝ) * a₁) / dihedralSigma) / √(1 - p ^ 2 * a₁ ^ 2) := by
        rw [mul_pow, ← div_div]; congr 1; ring
      have harg2 :
          (p * a₁ + (1 / 3 : ℝ) * (p * a₂)) / (dihedralSigma * √(1 - (p * a₂) ^ 2)) =
            p * ((a₁ + (1 / 3 : ℝ) * a₂) / dihedralSigma) / √(1 - p ^ 2 * a₂ ^ 2) := by
        rw [mul_pow, ← div_div]; congr 1; ring
      rw [harg1, harg2]
      ring
    rw [hval] at h0
    simpa [G] using h0
  have heq : f =ᶠ[nhds p] G := by
    have hc1 : ContinuousAt (fun q : ℝ => |q * a₁|) p :=
      continuous_abs.continuousAt.comp (continuousAt_id.mul continuousAt_const)
    have hc2 : ContinuousAt (fun q : ℝ => |q * a₂|) p :=
      continuous_abs.continuousAt.comp (continuousAt_id.mul continuousAt_const)
    filter_upwards [hc1 (isOpen_Iio.mem_nhds hpa1), hc2 (isOpen_Iio.mem_nhds hpa2)] with q hq1 hq2
    change |q * a₁| < 1 at hq1
    change |q * a₂| < 1 at hq2
    dsimp [f, G]
    have hq1' := abs_lt.mp hq1
    have hq2' := abs_lt.mp hq2
    have hp1' := abs_lt.mp hpa1
    have hp2' := abs_lt.mp hpa2
    have hs1 := ballFraction_openWedge_sub_first hpair hp1'.1 hp1'.2 hq1'.1 hq1'.2 (q * a₂)
    have hs2 := ballFraction_openWedge_sub_first hpair.symm hp2'.1 hp2'.2 hq2'.1 hq2'.2 (p * a₁)
    rw [← openWedge_symm n₁ n₂ (p * a₁) (q * a₂),
      ← openWedge_symm n₁ n₂ (p * a₁) (p * a₂)] at hs2
    linarith
  exact hG_deriv.congr_of_eventuallyEq heq

private lemma hasDerivAt_wedgeFaceDeriv1 {e a b p : ℝ}
    (hab : a ^ 2 + b ^ 2 = e ^ 2) (he0 : 0 ≤ e) (hp : |p * e| < 1) :
    HasDerivAt (wedgeFaceDeriv1 a b) (2 * wedgeFaceDeriv2 e a b p) p := by
  have hpe2 : p ^ 2 * e ^ 2 < 1 := by
    have : (p * e) ^ 2 < 1 := abs_lt_one_iff_sq_lt_one.mp hp
    linarith [mul_pow p e 2]
  have hpa2 : p ^ 2 * a ^ 2 ≤ p ^ 2 * e ^ 2 := by
    have ha2 : a ^ 2 ≤ e ^ 2 := by rw [← hab]; nlinarith [sq_nonneg b]
    exact mul_le_mul_of_nonneg_left ha2 (sq_nonneg p)
  have h1mpa_pos : 0 < 1 - p ^ 2 * a ^ 2 := by linarith
  have hs_pos : 0 < √(1 - p ^ 2 * a ^ 2) := Real.sqrt_pos.mpr h1mpa_pos
  have hs_sq : √(1 - p ^ 2 * a ^ 2) ^ 2 = 1 - p ^ 2 * a ^ 2 := Real.sq_sqrt h1mpa_pos.le
  let y : ℝ := p * b / √(1 - p ^ 2 * a ^ 2)
  have hy_one_sub : 1 - y ^ 2 = (1 - p ^ 2 * e ^ 2) / (1 - p ^ 2 * a ^ 2) := by
    dsimp [y]
    rw [div_pow, hs_sq, one_sub_div h1mpa_pos.ne']
    congr 1
    linear_combination -p ^ 2 * hab
  have hy_abs : -1 < y ∧ y < 1 := by
    have hy2 : y ^ 2 < 1 := by
      have : 0 < 1 - y ^ 2 := by rw [hy_one_sub]; exact div_pos (by linarith) h1mpa_pos
      linarith
    exact abs_lt.mp (abs_lt_one_iff_sq_lt_one.mpr hy2)
  have hd_u : HasDerivAt (fun q : ℝ => 1 - q ^ 2 * a ^ 2) (-2 * p * a ^ 2) p := by
    have h1 : HasDerivAt (fun q : ℝ => q ^ 2 * a ^ 2) (((2 : ℕ) * p ^ (2 - 1)) * a ^ 2) p :=
      (hasDerivAt_pow 2 p).mul_const (a ^ 2)
    refine (h1.const_sub (1 : ℝ)).congr_deriv ?_
    push_cast; ring
  have hd_sqrt : HasDerivAt (fun q : ℝ => √(1 - q ^ 2 * a ^ 2))
      ((-p * a ^ 2) / √(1 - p ^ 2 * a ^ 2)) p := by
    refine (hd_u.sqrt h1mpa_pos.ne').congr_deriv ?_
    ring
  have hd_y : HasDerivAt (fun q : ℝ => q * b / √(1 - q ^ 2 * a ^ 2))
      (b / ((1 - p ^ 2 * a ^ 2) * √(1 - p ^ 2 * a ^ 2))) p := by
    have hnum : HasDerivAt (fun q : ℝ => q * b) b p := by
      simpa using (hasDerivAt_id p).mul_const b
    refine (hnum.div hd_sqrt hs_pos.ne').congr_deriv ?_
    field_simp [hs_pos.ne', h1mpa_pos.ne']
    rw [hs_sq]; ring
  have hd_C : HasDerivAt (fun q : ℝ => circularSegmentUnitFn (q * b / √(1 - q ^ 2 * a ^ 2)))
      (2 * √(1 - y ^ 2) * (b / ((1 - p ^ 2 * a ^ 2) * √(1 - p ^ 2 * a ^ 2)))) p :=
    HasDerivAt.comp p (hasDerivAt_circularSegmentUnitFn hy_abs.1 hy_abs.2) hd_y
  have hd_poly : HasDerivAt (fun q : ℝ => a * (1 - q ^ 2 * a ^ 2)) (-2 * p * a ^ 3) p := by
    refine (hd_u.const_mul a).congr_deriv ?_
    ring
  have hd_prod : HasDerivAt (wedgeFaceDeriv1 a b)
      (-2 * p * a ^ 3 * circularSegmentUnitFn y +
        a * (1 - p ^ 2 * a ^ 2) *
          (2 * √(1 - y ^ 2) * (b / ((1 - p ^ 2 * a ^ 2) * √(1 - p ^ 2 * a ^ 2))))) p :=
    hd_poly.mul hd_C
  have hsqrt_y : √(1 - y ^ 2) = √(1 - p ^ 2 * e ^ 2) / √(1 - p ^ 2 * a ^ 2) := by
    rw [hy_one_sub, Real.sqrt_div (by linarith)]
  refine hd_prod.congr_deriv ?_
  rw [hsqrt_y]
  unfold wedgeFaceDeriv2
  dsimp [y]
  have _ := he0
  field_simp [hs_pos.ne', h1mpa_pos.ne']
  rw [hs_sq]

/-- Second scaling derivative of `p ↦ ballFraction (openWedge n₁ n₂ (p * a₁) (p * a₂))`
for `|p * wedgeEdgeDist a₁ a₂| < 1`. -/
theorem hasDerivAt_wedgeDeriv1 (a₁ a₂ : ℝ) {p : ℝ} (hp : |p * wedgeEdgeDist a₁ a₂| < 1) :
    HasDerivAt (wedgeDeriv1 a₁ a₂) (wedgeDeriv2 a₁ a₂ p) p := by
  let e := wedgeEdgeDist a₁ a₂
  have he0 : 0 ≤ e := wedgeEdgeDist_nonneg a₁ a₂
  have hd1 := hasDerivAt_wedgeFaceDeriv1 (sq_add_wedgeTangentialOffset_sq a₁ a₂) he0 hp
  have hd2 := hasDerivAt_wedgeFaceDeriv1
    ((sq_add_wedgeTangentialOffset_sq a₂ a₁).trans (by rw [wedgeEdgeDist_symm])) he0 hp
  have hsum : HasDerivAt (wedgeDeriv1 a₁ a₂)
      ((3 / (4 * Real.pi)) *
        (2 * wedgeFaceDeriv2 e a₁ (wedgeTangentialOffset a₁ a₂) p +
          2 * wedgeFaceDeriv2 e a₂ (wedgeTangentialOffset a₂ a₁) p)) p :=
    (hd1.add hd2).const_mul (3 / (4 * Real.pi))
  refine hsum.congr_deriv ?_
  unfold wedgeDeriv2
  dsimp [e]
  ring

private lemma face_cubic_bound {A B z w : ℝ} (hAB : A ^ 2 + B ^ 2 = 1)
    (hz0 : 0 ≤ z) (hzw : z ≤ w) (hw1 : w < 1) :
    (A ≤ 0 → z * A ^ 3 * circularSegmentUnitFn (z * B / √(1 - z ^ 2 * A ^ 2)) ≤ 0) ∧
      z * A ^ 3 * circularSegmentUnitFn (z * B / √(1 - z ^ 2 * A ^ 2)) ≤
        w * (Real.pi / 2 + 2 * w) := by
  have hz1 : z < 1 := lt_of_le_of_lt hzw hw1
  have hw0 : 0 ≤ w := le_trans hz0 hzw
  have hA2 : A ^ 2 ≤ 1 := by nlinarith [sq_nonneg B]
  have h1mzA : 0 < 1 - z ^ 2 * A ^ 2 := by
    have : z ^ 2 * A ^ 2 ≤ z ^ 2 * 1 := mul_le_mul_of_nonneg_left hA2 (sq_nonneg z)
    nlinarith
  constructor
  · intro hA_le
    have hA3 : A ^ 3 ≤ 0 := by nlinarith [sq_nonneg A]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hz0 hA3)
      (circularSegmentUnitFn_nonneg _)
  · by_cases hA_le : A ≤ 0
    · have hA3 : A ^ 3 ≤ 0 := by nlinarith [sq_nonneg A]
      have h1 : z * A ^ 3 * circularSegmentUnitFn (z * B / √(1 - z ^ 2 * A ^ 2)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hz0 hA3)
          (circularSegmentUnitFn_nonneg _)
      exact le_trans h1 (mul_nonneg hw0 (by positivity))
    · have hA_pos : 0 < A := lt_of_not_ge hA_le
      have hA1 : A ≤ 1 := by nlinarith [sq_nonneg (A - 1)]
      have hA3_le : A ^ 3 ≤ 1 := by nlinarith [sq_nonneg A]
      have hA3_nn : 0 ≤ A ^ 3 := pow_nonneg hA_pos.le 3
      have hy_le_z : z * B / √(1 - z ^ 2 * A ^ 2) ≤ z := by
        have hsq_le : (z * B / √(1 - z ^ 2 * A ^ 2)) ^ 2 ≤ z ^ 2 := by
          rw [div_pow, Real.sq_sqrt h1mzA.le, div_le_iff₀ h1mzA]
          have hid : z ^ 2 * (1 - z ^ 2 * A ^ 2) - (z * B) ^ 2 =
              z ^ 2 * A ^ 2 * (1 - z ^ 2) := by
            linear_combination -z ^ 2 * hAB
          have hnn : 0 ≤ z ^ 2 * A ^ 2 * (1 - z ^ 2) :=
            mul_nonneg (mul_nonneg (sq_nonneg z) (sq_nonneg A)) (by nlinarith)
          linarith
        exact (abs_le_of_sq_le_sq' hsq_le hz0).2
      have hC_le : circularSegmentUnitFn (z * B / √(1 - z ^ 2 * A ^ 2)) ≤
          Real.pi / 2 + 2 * w :=
        (circularSegmentUnitFn_le_pi_div_two_add_two_mul hy_le_z hz0 hz1).trans (by linarith)
      calc z * A ^ 3 * circularSegmentUnitFn (z * B / √(1 - z ^ 2 * A ^ 2))
          ≤ (w * 1) * (Real.pi / 2 + 2 * w) :=
            mul_le_mul (mul_le_mul hzw hA3_le hA3_nn hw0) hC_le
              (circularSegmentUnitFn_nonneg _) (mul_nonneg hw0 zero_le_one)
        _ = w * (Real.pi / 2 + 2 * w) := by ring

private lemma face_rem_bound {A B z w : ℝ} (hAB : A ^ 2 + B ^ 2 = 1)
    (hz0 : 0 ≤ z) (hzw : z ≤ w) (hw1 : w < 1) :
    -√(1 - z ^ 2) * (A * B / (1 - z ^ 2 * A ^ 2) - A * B) ≤
      1 / √(1 - w ^ 2) - 1 := by
  have hz1 : z < 1 := lt_of_le_of_lt hzw hw1
  have h1mz2_pos : 0 < 1 - z ^ 2 := by nlinarith
  have h1mw2_pos : 0 < 1 - w ^ 2 := by nlinarith
  have hA2 : A ^ 2 ≤ 1 := by nlinarith [sq_nonneg B]
  have h1mzA : 1 - z ^ 2 ≤ 1 - z ^ 2 * A ^ 2 := by
    have : z ^ 2 * A ^ 2 ≤ z ^ 2 * 1 := mul_le_mul_of_nonneg_left hA2 (sq_nonneg z)
    linarith
  have h1mzA_pos : 0 < 1 - z ^ 2 * A ^ 2 := lt_of_lt_of_le h1mz2_pos h1mzA
  have hA3B_abs : |A ^ 3 * B| ≤ 1 / 2 := by
    have hAB_abs : |A * B| ≤ 1 / 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (A + B), sq_nonneg (A - B)]
    rw [show A ^ 3 * B = A ^ 2 * (A * B) by ring, abs_mul, abs_of_nonneg (sq_nonneg A)]
    calc A ^ 2 * |A * B| ≤ 1 * (1 / 2) :=
          mul_le_mul hA2 hAB_abs (abs_nonneg _) zero_le_one
      _ = 1 / 2 := one_mul _
  have hdiff_id : A * B / (1 - z ^ 2 * A ^ 2) - A * B =
      A ^ 3 * B * z ^ 2 / (1 - z ^ 2 * A ^ 2) := by
    rw [div_sub' h1mzA_pos.ne']; congr 1; ring
  rw [hdiff_id]
  have hstep1 :
      -√(1 - z ^ 2) * (A ^ 3 * B * z ^ 2 / (1 - z ^ 2 * A ^ 2)) ≤
        z ^ 2 / (2 * √(1 - z ^ 2)) := by
    have hle_abs :
        -√(1 - z ^ 2) * (A ^ 3 * B * z ^ 2 / (1 - z ^ 2 * A ^ 2)) ≤
          √(1 - z ^ 2) * (|A ^ 3 * B| * z ^ 2 / (1 - z ^ 2 * A ^ 2)) := by
      have : -(A ^ 3 * B) ≤ |A ^ 3 * B| := neg_le_abs _
      have hnum : -(A ^ 3 * B) * z ^ 2 / (1 - z ^ 2 * A ^ 2) ≤
          |A ^ 3 * B| * z ^ 2 / (1 - z ^ 2 * A ^ 2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right this (sq_nonneg z)) h1mzA_pos.le
      have hmul := mul_le_mul_of_nonneg_left hnum (Real.sqrt_nonneg (1 - z ^ 2))
      have hrew : -√(1 - z ^ 2) * (A ^ 3 * B * z ^ 2 / (1 - z ^ 2 * A ^ 2)) =
          √(1 - z ^ 2) * (-(A ^ 3 * B) * z ^ 2 / (1 - z ^ 2 * A ^ 2)) := by ring
      rwa [hrew]
    refine hle_abs.trans ?_
    have h2 : |A ^ 3 * B| * z ^ 2 / (1 - z ^ 2 * A ^ 2) ≤
        (1 / 2) * z ^ 2 / (1 - z ^ 2) := by
      calc |A ^ 3 * B| * z ^ 2 / (1 - z ^ 2 * A ^ 2)
          ≤ (1 / 2) * z ^ 2 / (1 - z ^ 2 * A ^ 2) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hA3B_abs (sq_nonneg z)) h1mzA_pos.le
        _ ≤ (1 / 2) * z ^ 2 / (1 - z ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) h1mz2_pos h1mzA
    calc √(1 - z ^ 2) * (|A ^ 3 * B| * z ^ 2 / (1 - z ^ 2 * A ^ 2))
        ≤ √(1 - z ^ 2) * ((1 / 2) * z ^ 2 / (1 - z ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
      _ = z ^ 2 / (2 * √(1 - z ^ 2)) := by
          have hsz : √(1 - z ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1mz2_pos).ne'
          field_simp [hsz, h1mz2_pos.ne']
          rw [Real.sq_sqrt h1mz2_pos.le]
  have hstep2 : z ^ 2 / (2 * √(1 - z ^ 2)) ≤ 1 / √(1 - z ^ 2) - 1 := by
    have hsz : 0 < √(1 - z ^ 2) := Real.sqrt_pos.mpr h1mz2_pos
    have h2sz_le : 2 * √(1 - z ^ 2) ≤ 2 - z ^ 2 := by
      have hsq : (2 * √(1 - z ^ 2)) ^ 2 ≤ (2 - z ^ 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt h1mz2_pos.le]
        nlinarith [sq_nonneg (z ^ 2)]
      exact (abs_le_of_sq_le_sq' hsq (by nlinarith)).2
    have hdiff : 1 / √(1 - z ^ 2) - 1 - z ^ 2 / (2 * √(1 - z ^ 2)) =
        (2 - z ^ 2 - 2 * √(1 - z ^ 2)) / (2 * √(1 - z ^ 2)) := by
      field_simp [hsz.ne']; ring
    have hnn : 0 ≤ 1 / √(1 - z ^ 2) - 1 - z ^ 2 / (2 * √(1 - z ^ 2)) := by
      rw [hdiff]; exact div_nonneg (by linarith) (by positivity)
    linarith
  have hstep3 : 1 / √(1 - z ^ 2) - 1 ≤ 1 / √(1 - w ^ 2) - 1 := by
    have hle_sq : 1 - w ^ 2 ≤ 1 - z ^ 2 := by nlinarith
    have hsqrt_le : √(1 - w ^ 2) ≤ √(1 - z ^ 2) := Real.sqrt_le_sqrt hle_sq
    linarith [div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr h1mw2_pos) hsqrt_le]
  exact (hstep1.trans hstep2).trans hstep3

/-- Uniform curvature bound `-wedgeDeriv2 a₁ a₂ p ≤ secondDerivBound L (wedgeEdgeDist a₁ a₂)`
for `a₁ ≤ 0 ∨ a₂ ≤ 0`, `0 ≤ p ≤ L`, and `L * wedgeEdgeDist a₁ a₂ < 1`. -/
theorem neg_wedgeDeriv2_le_secondDerivBound {a₁ a₂ L p : ℝ}
    (ha_sign : a₁ ≤ 0 ∨ a₂ ≤ 0) (hp0 : 0 ≤ p) (hpL : p ≤ L)
    (hLe : L * wedgeEdgeDist a₁ a₂ < 1) :
    -wedgeDeriv2 a₁ a₂ p ≤ secondDerivBound L (wedgeEdgeDist a₁ a₂) := by
  set e := wedgeEdgeDist a₁ a₂
  have he_nn : 0 ≤ e := wedgeEdgeDist_nonneg a₁ a₂
  rcases eq_or_lt_of_le he_nn with he_zero | he_pos
  · have ha1 : a₁ = 0 := by
      have h1 : |a₁| ≤ e := abs_le_wedgeEdgeDist_left a₁ a₂
      rw [← he_zero] at h1
      exact abs_nonpos_iff.mp h1
    have ha2 : a₂ = 0 := by
      have h2 : |a₂| ≤ e := abs_le_wedgeEdgeDist_right a₁ a₂
      rw [← he_zero] at h2
      exact abs_nonpos_iff.mp h2
    unfold wedgeDeriv2 wedgeFaceDeriv2 secondDerivBound
    dsimp
    change -((3 / (2 * Real.pi)) *
      ((-p * a₁ ^ 3 * circularSegmentUnitFn (p * wedgeTangentialOffset a₁ a₂ / √(1 - p ^ 2 * a₁ ^ 2)) +
          a₁ * wedgeTangentialOffset a₁ a₂ * √(1 - p ^ 2 * e ^ 2) / (1 - p ^ 2 * a₁ ^ 2)) +
        (-p * a₂ ^ 3 * circularSegmentUnitFn (p * wedgeTangentialOffset a₂ a₁ / √(1 - p ^ 2 * a₂ ^ 2)) +
          a₂ * wedgeTangentialOffset a₂ a₁ * √(1 - p ^ 2 * e ^ 2) / (1 - p ^ 2 * a₂ ^ 2)))) ≤
      3 * e ^ 2 / (2 * Real.pi) *
        (dihedralSigma + 2 * (1 / √(1 - (L * e) ^ 2) - 1) + (L * e) * (Real.pi / 2 + 2 * (L * e)))
    rw [← he_zero, ha1, ha2]
    norm_num
  · set b₁ := wedgeTangentialOffset a₁ a₂
    set b₂ := wedgeTangentialOffset a₂ a₁
    set A₁ := a₁ / e
    set B₁ := b₁ / e
    set A₂ := a₂ / e
    set B₂ := b₂ / e
    set z := p * e
    have hz0 : 0 ≤ z := mul_nonneg hp0 he_pos.le
    have hzLe : z ≤ L * e := mul_le_mul_of_nonneg_right hpL he_pos.le
    have hz1 : z < 1 := lt_of_le_of_lt hzLe hLe
    have hAB1 : A₁ ^ 2 + B₁ ^ 2 = 1 := by
      dsimp only [A₁, B₁]; rw [div_pow, div_pow, ← add_div, sq_add_wedgeTangentialOffset_sq]
      exact div_self (pow_ne_zero 2 he_pos.ne')
    have hAB2 : A₂ ^ 2 + B₂ ^ 2 = 1 := by
      dsimp only [A₂, B₂]; rw [div_pow, div_pow, ← add_div, sq_add_wedgeTangentialOffset_sq,
        wedgeEdgeDist_symm]
      exact div_self (pow_ne_zero 2 he_pos.ne')
    have ha1_eq : a₁ = e * A₁ := by dsimp only [A₁]; rw [mul_div_cancel₀ _ he_pos.ne']
    have hb1_eq : b₁ = e * B₁ := by dsimp only [B₁]; rw [mul_div_cancel₀ _ he_pos.ne']
    have ha2_eq : a₂ = e * A₂ := by dsimp only [A₂]; rw [mul_div_cancel₀ _ he_pos.ne']
    have hb2_eq : b₂ = e * B₂ := by dsimp only [B₂]; rw [mul_div_cancel₀ _ he_pos.ne']
    have hcubic_sum :
        z * A₁ ^ 3 * circularSegmentUnitFn (z * B₁ / √(1 - z ^ 2 * A₁ ^ 2)) +
          z * A₂ ^ 3 * circularSegmentUnitFn (z * B₂ / √(1 - z ^ 2 * A₂ ^ 2)) ≤
          (L * e) * (Real.pi / 2 + 2 * (L * e)) := by
      rcases ha_sign with ha1_le | ha2_le
      · have hA1_le : A₁ ≤ 0 := div_nonpos_of_nonpos_of_nonneg ha1_le he_pos.le
        have h1 := (face_cubic_bound hAB1 hz0 hzLe hLe).1 hA1_le
        have h2 := (face_cubic_bound hAB2 hz0 hzLe hLe).2
        linarith
      · have hA2_le : A₂ ≤ 0 := div_nonpos_of_nonpos_of_nonneg ha2_le he_pos.le
        have h1 := (face_cubic_bound hAB1 hz0 hzLe hLe).2
        have h2 := (face_cubic_bound hAB2 hz0 hzLe hLe).1 hA2_le
        linarith
    have hAB_sum : -(A₁ * B₁ + A₂ * B₂) ≤ dihedralSigma := by
      have hσ := dihedralSigma_pos
      have hσ_sq := dihedralSigma_sq
      have hquad : A₁ ^ 2 + A₂ ^ 2 + (2 / 3 : ℝ) * A₁ * A₂ = 8 / 9 := by
        have he2 := wedgeEdgeDist_sq a₁ a₂
        change e ^ 2 = _ at he2
        rw [ha1_eq, ha2_eq] at he2
        have : e ^ 2 * (1 - (9 / 8 : ℝ) * (A₁ ^ 2 + A₂ ^ 2 + (2 / 3 : ℝ) * A₁ * A₂)) = 0 := by
          linear_combination he2
        rcases mul_eq_zero.mp this with he0 | hq0
        · exfalso; exact (pow_ne_zero 2 he_pos.ne') he0
        · linarith
      have hB1_mul : dihedralSigma * B₁ = A₂ + (1 / 3 : ℝ) * A₁ := by
        have hb1_def : dihedralSigma * b₁ = a₂ + (1 / 3 : ℝ) * a₁ := by
          dsimp only [b₁]; unfold wedgeTangentialOffset; exact mul_div_cancel₀ _ hσ.ne'
        rw [hb1_eq, ha1_eq, ha2_eq] at hb1_def
        have : e * (dihedralSigma * B₁ - (A₂ + (1 / 3 : ℝ) * A₁)) = 0 := by
          linear_combination hb1_def
        rcases mul_eq_zero.mp this with he0 | h0
        · exfalso; exact he_pos.ne' he0
        · linarith
      have hB2_mul : dihedralSigma * B₂ = A₁ + (1 / 3 : ℝ) * A₂ := by
        have hb2_def : dihedralSigma * b₂ = a₁ + (1 / 3 : ℝ) * a₂ := by
          dsimp only [b₂]; unfold wedgeTangentialOffset; exact mul_div_cancel₀ _ hσ.ne'
        rw [hb2_eq, ha1_eq, ha2_eq] at hb2_def
        have : e * (dihedralSigma * B₂ - (A₁ + (1 / 3 : ℝ) * A₂)) = 0 := by
          linear_combination hb2_def
        rcases mul_eq_zero.mp this with he0 | h0
        · exfalso; exact he_pos.ne' he0
        · linarith
      have hid : dihedralSigma * (dihedralSigma + (A₁ * B₁ + A₂ * B₂)) =
          (4 / 3 : ℝ) * (A₁ + A₂) ^ 2 := by
        linear_combination hσ_sq - hquad + A₁ * hB1_mul + A₂ * hB2_mul
      have hnn : 0 ≤ dihedralSigma * (dihedralSigma + (A₁ * B₁ + A₂ * B₂)) := by
        rw [hid]; positivity
      have hsum_nn : 0 ≤ dihedralSigma + (A₁ * B₁ + A₂ * B₂) :=
        nonneg_of_mul_nonneg_right hnn hσ
      linarith
    have hbase_term : -√(1 - z ^ 2) * (A₁ * B₁ + A₂ * B₂) ≤ dihedralSigma := by
      have hs1 : √(1 - z ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
      by_cases hneg : -(A₁ * B₁ + A₂ * B₂) ≤ 0
      · have hle0 : -√(1 - z ^ 2) * (A₁ * B₁ + A₂ * B₂) ≤ 0 := by
          have : -√(1 - z ^ 2) * (A₁ * B₁ + A₂ * B₂) =
              √(1 - z ^ 2) * (-(A₁ * B₁ + A₂ * B₂)) := by ring
          rw [this]
          exact mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hneg
        exact le_trans hle0 dihedralSigma_pos.le
      · have hpos : 0 < -(A₁ * B₁ + A₂ * B₂) := lt_of_not_ge hneg
        calc -√(1 - z ^ 2) * (A₁ * B₁ + A₂ * B₂)
            = √(1 - z ^ 2) * (-(A₁ * B₁ + A₂ * B₂)) := by ring
          _ ≤ 1 * dihedralSigma := mul_le_mul hs1 hAB_sum hpos.le zero_le_one
          _ = dihedralSigma := one_mul _
    have hsecond_sum :
        -√(1 - z ^ 2) *
          (A₁ * B₁ / (1 - z ^ 2 * A₁ ^ 2) + A₂ * B₂ / (1 - z ^ 2 * A₂ ^ 2)) ≤
          dihedralSigma + 2 * (1 / √(1 - (L * e) ^ 2) - 1) := by
      have hr1 := face_rem_bound hAB1 hz0 hzLe hLe
      have hr2 := face_rem_bound hAB2 hz0 hzLe hLe
      linarith
    have hw2_eq :
        -wedgeDeriv2 a₁ a₂ p =
          (3 * e ^ 2 / (2 * Real.pi)) *
            ((z * A₁ ^ 3 * circularSegmentUnitFn (z * B₁ / √(1 - z ^ 2 * A₁ ^ 2)) +
                z * A₂ ^ 3 * circularSegmentUnitFn (z * B₂ / √(1 - z ^ 2 * A₂ ^ 2))) +
              (-√(1 - z ^ 2) *
                (A₁ * B₁ / (1 - z ^ 2 * A₁ ^ 2) + A₂ * B₂ / (1 - z ^ 2 * A₂ ^ 2)))) := by
      unfold wedgeDeriv2 wedgeFaceDeriv2
      change -((3 / (2 * Real.pi)) * (
        (-p * a₁ ^ 3 * circularSegmentUnitFn (p * b₁ / √(1 - p ^ 2 * a₁ ^ 2)) +
          a₁ * b₁ * √(1 - p ^ 2 * e ^ 2) / (1 - p ^ 2 * a₁ ^ 2)) +
        (-p * a₂ ^ 3 * circularSegmentUnitFn (p * b₂ / √(1 - p ^ 2 * a₂ ^ 2)) +
          a₂ * b₂ * √(1 - p ^ 2 * e ^ 2) / (1 - p ^ 2 * a₂ ^ 2)))) = _
      have hz_def : p * e = z := rfl
      have hy1 : p * b₁ / √(1 - p ^ 2 * a₁ ^ 2) = z * B₁ / √(1 - z ^ 2 * A₁ ^ 2) := by
        rw [ha1_eq, hb1_eq]; congr 1
        · linear_combination B₁ * hz_def
        · congr 1; linear_combination -(p * e + z) * A₁ ^ 2 * hz_def
      have hy2 : p * b₂ / √(1 - p ^ 2 * a₂ ^ 2) = z * B₂ / √(1 - z ^ 2 * A₂ ^ 2) := by
        rw [ha2_eq, hb2_eq]; congr 1
        · linear_combination B₂ * hz_def
        · congr 1; linear_combination -(p * e + z) * A₂ ^ 2 * hz_def
      have hpe_z : p ^ 2 * e ^ 2 = z ^ 2 := by linear_combination (p * e + z) * hz_def
      have hpa1_z : p ^ 2 * a₁ ^ 2 = z ^ 2 * A₁ ^ 2 := by
        rw [ha1_eq]; linear_combination (p * e + z) * A₁ ^ 2 * hz_def
      have hpa2_z : p ^ 2 * a₂ ^ 2 = z ^ 2 * A₂ ^ 2 := by
        rw [ha2_eq]; linear_combination (p * e + z) * A₂ ^ 2 * hz_def
      rw [hy1, hy2, hpe_z, hpa1_z, hpa2_z, ha1_eq, hb1_eq, ha2_eq, hb2_eq]
      generalize circularSegmentUnitFn (z * B₁ / √(1 - z ^ 2 * A₁ ^ 2)) = C₁
      generalize circularSegmentUnitFn (z * B₂ / √(1 - z ^ 2 * A₂ ^ 2)) = C₂
      generalize √(1 - z ^ 2) = sz
      generalize 1 - z ^ 2 * A₁ ^ 2 = D₁
      generalize 1 - z ^ 2 * A₂ ^ 2 = D₂
      linear_combination -(3 * e ^ 2 / (2 * Real.pi)) * (A₁ ^ 3 * C₁ + A₂ ^ 3 * C₂) * hz_def
    rw [hw2_eq]
    unfold secondDerivBound
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith

/-- General two-radii secant bound from `-f''(p) ≤ M` on `[0, L]` (`1 < L`):
`(L * f 1 - f L) / (L - 1) ≤ f 0 + (L / 2) * M`. -/
lemma twoRadii_of_secondDeriv_le {f f' f'' : ℝ → ℝ} {L M : ℝ} (hL : 1 < L)
    (hf : ∀ p ∈ Icc 0 L, HasDerivAt f (f' p) p)
    (hf' : ∀ p ∈ Icc 0 L, HasDerivAt f' (f'' p) p)
    (hM : ∀ p ∈ Icc 0 L, -f'' p ≤ M) :
    (L * f 1 - f L) / (L - 1) ≤ f 0 + (L / 2) * M := by
  let q : ℝ → ℝ := fun p => f p + (M / 2) * p ^ 2
  let q' : ℝ → ℝ := fun p => f' p + M * p
  have hq : ∀ p ∈ Icc 0 L, HasDerivAt q (q' p) p := by
    intro p hp
    have hp2 : HasDerivAt (fun t : ℝ => (M / 2) * t ^ 2) (M * p) p := by
      refine ((hasDerivAt_pow 2 p).const_mul (M / 2)).congr_deriv ?_
      push_cast; ring
    exact (hf p hp).add hp2
  have hq' : ∀ p ∈ Icc 0 L, HasDerivAt q' (f'' p + M) p := by
    intro p hp
    have hp1 : HasDerivAt (fun t : ℝ => M * t) M p := by
      simpa using (hasDerivAt_id p).const_mul M
    exact (hf' p hp).add hp1
  have hmono : MonotoneOn q' (Icc 0 L) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 L) ?_ ?_ ?_
    · exact fun p hp => (hq' p hp).continuousAt.continuousWithinAt
    · exact fun p hp => (hq' p (interior_subset hp)).differentiableAt.differentiableWithinAt
    · intro p hp
      rw [(hq' p (interior_subset hp)).deriv]
      have := hM p (interior_subset hp)
      linarith
  have hI01 : Icc (0 : ℝ) 1 ⊆ Icc 0 L := Icc_subset_Icc_right hL.le
  have hI1L : Icc (1 : ℝ) L ⊆ Icc 0 L := Icc_subset_Icc_left zero_le_one
  obtain ⟨ξ₁, hξ₁_mem, hξ₁_eq⟩ := exists_hasDerivAt_eq_slope q q' zero_lt_one
    (fun p hp => (hq p (hI01 hp)).continuousAt.continuousWithinAt)
    (fun p hp => hq p (hI01 (Ioo_subset_Icc_self hp)))
  obtain ⟨ξ₂, hξ₂_mem, hξ₂_eq⟩ := exists_hasDerivAt_eq_slope q q' hL
    (fun p hp => (hq p (hI1L hp)).continuousAt.continuousWithinAt)
    (fun p hp => hq p (hI1L (Ioo_subset_Icc_self hp)))
  have hslope_le : (q 1 - q 0) / (1 - 0) ≤ (q L - q 1) / (L - 1) := by
    rw [← hξ₁_eq, ← hξ₂_eq]
    exact hmono (hI01 (Ioo_subset_Icc_self hξ₁_mem)) (hI1L (Ioo_subset_Icc_self hξ₂_mem))
      (lt_trans hξ₁_mem.2 hξ₂_mem.1).le
  have hLm1 : 0 < L - 1 := by linarith
  rw [sub_zero, div_one, le_div_iff₀ hLm1] at hslope_le
  dsimp [q] at hslope_le
  rw [div_le_iff₀ hLm1]
  nlinarith

/-- Two-radii curvature bound for any wedge slot `S` excluding the origin with `1 < L` and
`L * S.edgeDist < 1`. -/
theorem LocalSlot.twoRadii_wedge_le (S : LocalSlot) (h0 : (0 : E3) ∉ S.toSet)
    {L : ℝ} (hL : 1 < L) (he : L * S.edgeDist < 1) :
    (L * ballFraction S.toSet - ballFraction (S.mulOffset L).toSet) / (L - 1) ≤
      dihedralAlpha + (L / 2) * secondDerivBound L S.edgeDist := by
  cases S with
  | empty =>
      dsimp [LocalSlot.edgeDist] at he; linarith
  | cap _ _ _ =>
      dsimp [LocalSlot.edgeDist] at he; linarith
  | wedge n₁ n₂ hpair a₁ a₂ =>
      dsimp [LocalSlot.edgeDist, LocalSlot.toSet, LocalSlot.mulOffset] at h0 he ⊢
      have ha_sign : a₁ ≤ 0 ∨ a₂ ≤ 0 := by
        by_contra hboth
        have h1 : 0 < a₁ := lt_of_not_ge fun h => hboth (Or.inl h)
        have h2 : 0 < a₂ := lt_of_not_ge fun h => hboth (Or.inr h)
        exact h0 (by simp [openWedge, h1, h2])
      let f : ℝ → ℝ := fun p => ballFraction (openWedge n₁ n₂ (p * a₁) (p * a₂))
      have hpe_lt : ∀ p ∈ Icc (0 : ℝ) L, |p * wedgeEdgeDist a₁ a₂| < 1 := by
        intro p hp
        rw [abs_of_nonneg (mul_nonneg hp.1 (wedgeEdgeDist_nonneg a₁ a₂))]
        exact lt_of_le_of_lt
          (mul_le_mul_of_nonneg_right hp.2 (wedgeEdgeDist_nonneg a₁ a₂)) he
      have hbound := twoRadii_of_secondDeriv_le hL
        (fun p hp => hasDerivAt_wedgeScaleFn hpair a₁ a₂ (hpe_lt p hp))
        (fun p hp => hasDerivAt_wedgeDeriv1 a₁ a₂ (hpe_lt p hp))
        (fun p hp => neg_wedgeDeriv2_le_secondDerivBound ha_sign hp.1 hp.2 he)
      simpa only [f, zero_mul, one_mul, ballFraction_openWedge_zero hpair] using hbound

/-! ## Nonnegativity of All Five-Radii Power Moments -/

private noncomputable def hSeq0 : ℕ → ℝ := fun _ => 1

private noncomputable def hSeq1 : ℕ → ℝ
  | 0 => 1
  | m + 1 => (21 / 20 : ℝ) * hSeq1 m + hSeq0 (m + 1)

private noncomputable def hSeq2 : ℕ → ℝ
  | 0 => 1
  | m + 1 => (11 / 10 : ℝ) * hSeq2 m + hSeq1 (m + 1)

private noncomputable def hSeq3 : ℕ → ℝ
  | 0 => 1
  | m + 1 => (23 / 20 : ℝ) * hSeq3 m + hSeq2 (m + 1)

private noncomputable def hSeq4 : ℕ → ℝ
  | 0 => 1
  | m + 1 => (6 / 5 : ℝ) * hSeq4 m + hSeq3 (m + 1)

private lemma hSeq_nonneg (m : ℕ) :
    0 ≤ hSeq0 m ∧ 0 ≤ hSeq1 m ∧ 0 ≤ hSeq2 m ∧ 0 ≤ hSeq3 m ∧ 0 ≤ hSeq4 m := by
  induction m with
  | zero =>
      simp [hSeq0, hSeq1, hSeq2, hSeq3, hSeq4]
  | succ m ih =>
      rcases ih with ⟨_, h1, h2, h3, h4⟩
      have s0 : 0 ≤ hSeq0 (m + 1) := by simp [hSeq0]
      have s1 : 0 ≤ hSeq1 (m + 1) := by simp only [hSeq1]; positivity
      have s2 : 0 ≤ hSeq2 (m + 1) := by simp only [hSeq2]; positivity
      have s3 : 0 ≤ hSeq3 (m + 1) := by simp only [hSeq3]; positivity
      have s4 : 0 ≤ hSeq4 (m + 1) := by simp only [hSeq4]; positivity
      exact ⟨s0, s1, s2, s3, s4⟩

private lemma hSeq_closed_forms (m : ℕ) :
    hSeq1 m = 20 * (21 / 20 : ℝ) ^ (m + 1) - 20 ∧
    hSeq2 m = 200 * (11 / 10 : ℝ) ^ (m + 2) - 400 * (21 / 20 : ℝ) ^ (m + 2) + 200 ∧
    hSeq3 m = (4000 / 3 : ℝ) * (23 / 20 : ℝ) ^ (m + 3) - 4000 * (11 / 10 : ℝ) ^ (m + 3) +
      4000 * (21 / 20 : ℝ) ^ (m + 3) - (4000 / 3 : ℝ) ∧
    (∏ j : Fin 5, fiveRadiiNodes j) * hSeq4 m =
      ∑ j : Fin 5, fiveRadiiWeights j * fiveRadiiNodes j ^ (m + 5) := by
  induction m with
  | zero =>
      simp [Fin.prod_univ_five, Fin.sum_univ_five, fiveRadiiNodes, fiveRadiiWeights,
        hSeq1, hSeq2, hSeq3, hSeq4]
      norm_num
  | succ m ih =>
      rcases ih with ⟨ih1, ih2, ih3, ih4⟩
      have e1 : hSeq1 (m + 1) = 20 * (21 / 20 : ℝ) ^ (m + 2) - 20 := by
        simp only [hSeq1, hSeq0, ih1]; ring
      have e2 : hSeq2 (m + 1) =
          200 * (11 / 10 : ℝ) ^ (m + 3) - 400 * (21 / 20 : ℝ) ^ (m + 3) + 200 := by
        simp only [hSeq2, ih2, e1]; ring
      have e3 : hSeq3 (m + 1) =
          (4000 / 3 : ℝ) * (23 / 20 : ℝ) ^ (m + 4) - 4000 * (11 / 10 : ℝ) ^ (m + 4) +
            4000 * (21 / 20 : ℝ) ^ (m + 4) - (4000 / 3 : ℝ) := by
        simp only [hSeq3, ih3, e2]; ring
      have e4 : (∏ j : Fin 5, fiveRadiiNodes j) * hSeq4 (m + 1) =
          ∑ j : Fin 5, fiveRadiiWeights j * fiveRadiiNodes j ^ (m + 6) := by
        have hp_mul :
            (∏ j : Fin 5, fiveRadiiNodes j) * ((6 / 5 : ℝ) * hSeq4 m) =
              (6 / 5 : ℝ) * ((∏ j : Fin 5, fiveRadiiNodes j) * hSeq4 m) := by ring
        rw [hSeq4, mul_add, hp_mul, ih4, e3]
        simp only [Fin.prod_univ_five, Fin.sum_univ_five, fiveRadiiNodes, fiveRadiiWeights]
        ring
      exact ⟨e1, e2, e3, e4⟩

lemma fiveRadiiWeights_moment_nonneg (k : ℕ) :
    0 ≤ ∑ j : Fin 5, fiveRadiiWeights j * fiveRadiiNodes j ^ k := by
  match k with
  | 0 =>
      have : (∑ j : Fin 5, fiveRadiiWeights j * fiveRadiiNodes j ^ 0) =
          ∑ j : Fin 5, fiveRadiiWeights j := by simp
      rw [this, fiveRadiiWeights_moment_0]; norm_num
  | 1 =>
      have : (∑ j : Fin 5, fiveRadiiWeights j * fiveRadiiNodes j ^ 1) =
          ∑ j : Fin 5, fiveRadiiWeights j * fiveRadiiNodes j := by simp
      rw [this, fiveRadiiWeights_moment_1]
  | 2 => rw [fiveRadiiWeights_moment_2]
  | 3 => rw [fiveRadiiWeights_moment_3]
  | 4 => rw [fiveRadiiWeights_moment_4]
  | m + 5 =>
      rw [← (hSeq_closed_forms m).2.2.2]
      have hprod : 0 ≤ ∏ j : Fin 5, fiveRadiiNodes j := by
        simp [Fin.prod_univ_five, fiveRadiiNodes]; norm_num
      exact mul_nonneg hprod (hSeq_nonneg m).2.2.2.2

/-! ## Finite Central-Binomial ODE Telescoping and Five-Radii Moment Cancellation -/

/-- Normalized central binomial coefficients `l_0 = 1`, `l_{k+1} = ((2k + 1) / (2k + 2)) * l_k`. -/
private noncomputable def cbSeq : ℕ → ℝ
  | 0 => 1
  | k + 1 => ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) * cbSeq k

private lemma cbSeq_rec (k : ℕ) :
    (2 * (k : ℝ) + 2) * cbSeq (k + 1) = (2 * (k : ℝ) + 1) * cbSeq k := by
  dsimp [cbSeq]
  have hden : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
  field_simp [hden]

private lemma cbSeq_pos_and_le_one (k : ℕ) : 0 < cbSeq k ∧ cbSeq k ≤ 1 := by
  induction k with
  | zero => simp [cbSeq]
  | succ k ih =>
      dsimp [cbSeq]
      have hden : 0 < (2 * (k : ℝ) + 2) := by positivity
      have hfrac_pos : 0 < (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2) := by positivity
      have hfrac_le : (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2) ≤ 1 := by
        rw [div_le_one hden]; linarith
      exact ⟨mul_pos hfrac_pos ih.1,
        (mul_le_mul hfrac_le ih.2 ih.1.le zero_le_one).trans (by norm_num)⟩

private lemma cbSeq_antitone {a b : ℕ} (hab : a ≤ b) : cbSeq b ≤ cbSeq a := by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
      have hden : 0 < (2 * (m : ℝ) + 2) := by positivity
      have hfrac_le : (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2) ≤ 1 := by
        rw [div_le_one hden]; linarith
      have hstep : cbSeq (m + 1) ≤ cbSeq m := by
        dsimp [cbSeq]
        calc ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) * cbSeq m
            ≤ 1 * cbSeq m := mul_le_mul_of_nonneg_right hfrac_le (cbSeq_pos_and_le_one m).1.le
          _ = cbSeq m := one_mul _
      exact hstep.trans ih

private lemma cbSeq_two : cbSeq 2 = 3 / 8 := by
  dsimp [cbSeq]; norm_num

private lemma sum_cbSeq_range (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), cbSeq j) = (2 * (k : ℝ) + 1) * cbSeq k := by
  induction k with
  | zero => simp [cbSeq]
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have hrec := cbSeq_rec k
      push_cast
      linarith

private noncomputable def binomInvSqrtPoly : ℕ → ℝ → ℝ
  | 0, _ => 0
  | N + 1, x => binomInvSqrtPoly N x + cbSeq N * x ^ N

private lemma hasDerivAt_one_sub_sqrt_mul_binomInvSqrtPoly (M : ℕ) {x : ℝ} (hx : x < 1) :
    HasDerivAt (fun t : ℝ => 1 - √(1 - t) * binomInvSqrtPoly (M + 1) t)
      ((2 * (M : ℝ) + 1) * cbSeq M * x ^ M / (2 * √(1 - x))) x := by
  have h1mx : 0 < 1 - x := by linarith
  have hs_pos : 0 < √(1 - x) := Real.sqrt_pos.mpr h1mx
  have hs_sq : √(1 - x) ^ 2 = 1 - x := Real.sq_sqrt h1mx.le
  have hd_sqrt : HasDerivAt (fun t : ℝ => √(1 - t)) (-1 / (2 * √(1 - x))) x := by
    have h1 : HasDerivAt (fun t : ℝ => (1 : ℝ) - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    refine (h1.sqrt h1mx.ne').congr_deriv ?_
    ring
  induction M with
  | zero =>
      have heq : (fun t : ℝ => 1 - √(1 - t) * binomInvSqrtPoly 1 t) =
          fun t : ℝ => 1 - √(1 - t) := by
        ext t; simp [binomInvSqrtPoly, cbSeq]
      rw [heq]
      refine (hd_sqrt.const_sub (1 : ℝ)).congr_deriv ?_
      simp [cbSeq]; ring
  | succ M ih =>
      have hfun : (fun t : ℝ => 1 - √(1 - t) * binomInvSqrtPoly (M + 2) t) =
          fun t : ℝ => (1 - √(1 - t) * binomInvSqrtPoly (M + 1) t) -
            cbSeq (M + 1) * (√(1 - t) * t ^ (M + 1)) := by
        ext t; dsimp [binomInvSqrtPoly]; ring
      rw [hfun]
      have hd_pow : HasDerivAt (fun t : ℝ => t ^ (M + 1)) (((M + 1 : ℕ) : ℝ) * x ^ M) x := by
        simpa only [Nat.add_sub_cancel] using hasDerivAt_pow (M + 1) x
      have hd_term := (hd_sqrt.mul hd_pow).const_mul (cbSeq (M + 1))
      have hd_diff : HasDerivAt
          (fun t : ℝ => (1 - √(1 - t) * binomInvSqrtPoly (M + 1) t) -
            cbSeq (M + 1) * (√(1 - t) * t ^ (M + 1)))
          ((2 * (M : ℝ) + 1) * cbSeq M * x ^ M / (2 * √(1 - x)) -
            cbSeq (M + 1) * (-1 / (2 * √(1 - x)) * x ^ (M + 1) +
              √(1 - x) * (((M + 1 : ℕ) : ℝ) * x ^ M))) x :=
        ih.sub hd_term
      have hrec := cbSeq_rec M
      refine hd_diff.congr_deriv ?_
      push_cast at hrec ⊢
      have h2s_ne : (2 * √(1 - x)) ≠ 0 := mul_ne_zero two_ne_zero hs_pos.ne'
      have hnum :
          (2 * (M : ℝ) + 1) * cbSeq M * x ^ M -
            cbSeq (M + 1) * (-x ^ (M + 1) + 2 * (1 - x) * (((M : ℝ) + 1) * x ^ M)) =
          (2 * ((M : ℝ) + 1) + 1) * cbSeq (M + 1) * x ^ (M + 1) := by
        rw [pow_succ]
        linear_combination -x ^ M * hrec
      calc (2 * (M : ℝ) + 1) * cbSeq M * x ^ M / (2 * √(1 - x)) -
            cbSeq (M + 1) * (-1 / (2 * √(1 - x)) * x ^ (M + 1) +
              √(1 - x) * (((M : ℝ) + 1) * x ^ M))
          = ((2 * (M : ℝ) + 1) * cbSeq M * x ^ M -
              cbSeq (M + 1) * (-x ^ (M + 1) +
                2 * √(1 - x) ^ 2 * (((M : ℝ) + 1) * x ^ M))) / (2 * √(1 - x)) := by
            field_simp [hs_pos.ne']
        _ = (2 * ((M : ℝ) + 1) + 1) * cbSeq (M + 1) * x ^ (M + 1) / (2 * √(1 - x)) := by
            rw [hs_sq, hnum]

private lemma sqrt_even_poly_approx (M : ℕ) {z t : ℝ} (ht0 : 0 ≤ t) (htz : t ≤ z) (hz1 : z < 1) :
    0 ≤ (1 - ∑ k ∈ Finset.range (M + 1), (cbSeq k / (2 * (k : ℝ) + 2)) * t ^ (2 * k + 2)) -
        √(1 - t ^ 2) ∧
      (1 - ∑ k ∈ Finset.range (M + 1), (cbSeq k / (2 * (k : ℝ) + 2)) * t ^ (2 * k + 2)) -
        √(1 - t ^ 2) ≤ z ^ (2 * M + 4) / (1 - z ^ 2) := by
  have hz0 : 0 ≤ z := le_trans ht0 htz
  have h1mz2 : 0 < 1 - z ^ 2 := by nlinarith
  have hpoly_eq : ∀ s : ℝ,
      binomInvSqrtPoly (M + 1) (s ^ 2) =
        ∑ k ∈ Finset.range (M + 1), cbSeq k * s ^ (2 * k) := by
    intro s
    induction M with
    | zero => simp [binomInvSqrtPoly]
    | succ m ih =>
        rw [Finset.sum_range_succ, ← ih]
        dsimp [binomInvSqrtPoly]
        congr 2
        rw [← pow_mul, mul_comm 2 (m + 1)]
  have hinv_sqrt : ∀ x ∈ Icc (0 : ℝ) (z ^ 2),
      0 ≤ 1 / √(1 - x) - binomInvSqrtPoly (M + 1) x ∧
        1 / √(1 - x) - binomInvSqrtPoly (M + 1) x ≤ x ^ (M + 1) / (1 - z ^ 2) := by
    intro x hx
    have hx1 : x < 1 := lt_of_le_of_lt hx.2 (by nlinarith)
    have h1mx : 1 - z ^ 2 ≤ 1 - x := by linarith [hx.2]
    have h1mx_pos : 0 < 1 - x := lt_of_lt_of_le h1mz2 h1mx
    let g : ℝ → ℝ := fun u => 1 - √(1 - u) * binomInvSqrtPoly (M + 1) u
    have hg0 : g 0 = 0 := by
      dsimp [g]
      have : binomInvSqrtPoly (M + 1) 0 = 1 := by
        have h := hpoly_eq 0
        norm_num at h
        rw [h, Finset.sum_range_succ']
        simp [cbSeq]
      rw [this]; norm_num
    have hg_nn : 0 ≤ g x := by
      have hmono : MonotoneOn g (Icc 0 x) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) ?_ ?_ ?_
        · exact fun u hu => (hasDerivAt_one_sub_sqrt_mul_binomInvSqrtPoly M
            (lt_of_le_of_lt hu.2 hx1)).continuousAt.continuousWithinAt
        · exact fun u hu => (hasDerivAt_one_sub_sqrt_mul_binomInvSqrtPoly M
            (lt_of_le_of_lt (interior_subset hu).2 hx1)).differentiableAt.differentiableWithinAt
        · intro u hu
          have hu' := interior_subset hu
          rw [(hasDerivAt_one_sub_sqrt_mul_binomInvSqrtPoly M (lt_of_le_of_lt hu'.2 hx1)).deriv]
          have hcb := (cbSeq_pos_and_le_one M).1
          have h1mu : 0 < 1 - u := by linarith [hu'.2]
          have hu0 : 0 ≤ u := hu'.1
          positivity
      have := hmono ⟨le_rfl, hx.1⟩ ⟨hx.1, le_rfl⟩ hx.1
      rwa [hg0] at this
    have hg_le : g x ≤ x ^ (M + 1) / √(1 - z ^ 2) := by
      let h : ℝ → ℝ := fun u => u ^ (M + 1) / √(1 - z ^ 2) - g u
      have hh0 : h 0 = 0 := by dsimp [h]; rw [hg0]; simp
      have hhd : ∀ u ∈ Icc (0 : ℝ) x, HasDerivAt h
          ((((M + 1 : ℕ) : ℝ) * u ^ M) / √(1 - z ^ 2) -
            (2 * (M : ℝ) + 1) * cbSeq M * u ^ M / (2 * √(1 - u))) u := by
        intro u hu
        have hd1 : HasDerivAt (fun v : ℝ => v ^ (M + 1) / √(1 - z ^ 2))
            ((((M + 1 : ℕ) : ℝ) * u ^ M) / √(1 - z ^ 2)) u := by
          simpa only [Nat.add_sub_cancel] using (hasDerivAt_pow (M + 1) u).div_const √(1 - z ^ 2)
        exact hd1.sub (hasDerivAt_one_sub_sqrt_mul_binomInvSqrtPoly M (lt_of_le_of_lt hu.2 hx1))
      have hmono : MonotoneOn h (Icc 0 x) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) ?_ ?_ ?_
        · exact fun u hu => (hhd u hu).continuousAt.continuousWithinAt
        · exact fun u hu => (hhd u (interior_subset hu)).differentiableAt.differentiableWithinAt
        · intro u hu
          have hu' := interior_subset hu
          rw [(hhd u hu').deriv]
          have hcb_le := (cbSeq_pos_and_le_one M).2
          have h1mu_ge : 1 - z ^ 2 ≤ 1 - u := by linarith [hu'.2]
          have hsqrt_le : √(1 - z ^ 2) ≤ √(1 - u) := Real.sqrt_le_sqrt h1mu_ge
          have h1 : (2 * (M : ℝ) + 1) * cbSeq M * u ^ M / (2 * √(1 - u)) ≤
              (2 * (M : ℝ) + 2) * 1 * u ^ M / (2 * √(1 - z ^ 2)) := by
            have hnum : (2 * (M : ℝ) + 1) * cbSeq M * u ^ M ≤
                (2 * (M : ℝ) + 2) * 1 * u ^ M := by
              refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hu'.1 M)
              have hcb_nn := (cbSeq_pos_and_le_one M).1.le
              nlinarith
            calc (2 * (M : ℝ) + 1) * cbSeq M * u ^ M / (2 * √(1 - u))
                ≤ (2 * (M : ℝ) + 2) * 1 * u ^ M / (2 * √(1 - u)) :=
                  div_le_div_of_nonneg_right hnum (by positivity)
              _ ≤ (2 * (M : ℝ) + 2) * 1 * u ^ M / (2 * √(1 - z ^ 2)) :=
                  div_le_div_of_nonneg_left
                    (mul_nonneg (by positivity) (pow_nonneg hu'.1 M))
                    (mul_pos two_pos (Real.sqrt_pos.mpr h1mz2))
                    (by linarith)
          have heq_rhs : (2 * (M : ℝ) + 2) * 1 * u ^ M / (2 * √(1 - z ^ 2)) =
              (((M + 1 : ℕ) : ℝ) * u ^ M) / √(1 - z ^ 2) := by
            push_cast; ring
          linarith
      have := hmono ⟨le_rfl, hx.1⟩ ⟨hx.1, le_rfl⟩ hx.1
      rw [hh0] at this
      dsimp [h] at this
      linarith
    have hsx_pos : 0 < √(1 - x) := Real.sqrt_pos.mpr h1mx_pos
    have hdiff_eq : 1 / √(1 - x) - binomInvSqrtPoly (M + 1) x = g x / √(1 - x) := by
      dsimp [g]; field_simp [hsx_pos.ne']
    rw [hdiff_eq]
    refine ⟨div_nonneg hg_nn hsx_pos.le, ?_⟩
    calc g x / √(1 - x)
        ≤ (x ^ (M + 1) / √(1 - z ^ 2)) / √(1 - x) :=
          div_le_div_of_nonneg_right hg_le hsx_pos.le
      _ ≤ (x ^ (M + 1) / √(1 - z ^ 2)) / √(1 - z ^ 2) :=
          div_le_div_of_nonneg_left
            (div_nonneg (pow_nonneg hx.1 (M + 1)) (Real.sqrt_nonneg _))
            (Real.sqrt_pos.mpr h1mz2)
            (Real.sqrt_le_sqrt h1mx)
      _ = x ^ (M + 1) / (1 - z ^ 2) := by
          rw [div_div, ← sq, Real.sq_sqrt h1mz2.le]
  let E : ℝ → ℝ := fun s =>
    (1 - ∑ k ∈ Finset.range (M + 1), (cbSeq k / (2 * (k : ℝ) + 2)) * s ^ (2 * k + 2)) -
      √(1 - s ^ 2)
  have hE0 : E 0 = 0 := by
    dsimp [E]
    have hsum0 : (∑ k ∈ Finset.range (M + 1),
        (cbSeq k / (2 * (k : ℝ) + 2)) * (0 : ℝ) ^ (2 * k + 2)) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp
    rw [hsum0]; norm_num
  have hdE : ∀ s ∈ Icc (0 : ℝ) t,
      HasDerivAt E (s * (1 / √(1 - s ^ 2) - binomInvSqrtPoly (M + 1) (s ^ 2))) s := by
    intro s hs
    have hs1 : s < 1 := lt_of_le_of_lt hs.2 (lt_of_le_of_lt htz hz1)
    have h1ms2 : 0 < 1 - s ^ 2 := by nlinarith [hs.1]
    have hd_sum : HasDerivAt
        (fun v : ℝ => ∑ k ∈ Finset.range (M + 1), (cbSeq k / (2 * (k : ℝ) + 2)) * v ^ (2 * k + 2))
        (∑ k ∈ Finset.range (M + 1), cbSeq k * s ^ (2 * k + 1)) s := by
      have h0 : HasDerivAt
          (fun v : ℝ => ∑ k ∈ Finset.range (M + 1), (cbSeq k / (2 * (k : ℝ) + 2)) * v ^ (2 * k + 2))
          (∑ k ∈ Finset.range (M + 1),
            (cbSeq k / (2 * (k : ℝ) + 2)) * (((2 * k + 2 : ℕ) : ℝ) * s ^ (2 * k + 1))) s := by
        refine HasDerivAt.fun_sum fun k _ => ?_
        have hp : HasDerivAt (fun v : ℝ => v ^ (2 * k + 2))
            (((2 * k + 2 : ℕ) : ℝ) * s ^ (2 * k + 1)) s := by
          have hp0 := hasDerivAt_pow (2 * k + 2) s
          have hsub : 2 * k + 2 - 1 = 2 * k + 1 := by omega
          rwa [hsub] at hp0
        exact hp.const_mul _
      refine h0.congr_deriv ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      have hden : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
      push_cast
      field_simp [hden]
    have hd_sq : HasDerivAt (fun v : ℝ => √(1 - v ^ 2)) (-s / √(1 - s ^ 2)) s := by
      have h1 : HasDerivAt (fun v : ℝ => 1 - v ^ 2) (-2 * s) s := by
        refine ((hasDerivAt_pow 2 s).const_sub (1 : ℝ)).congr_deriv ?_
        push_cast; ring
      refine (h1.sqrt h1ms2.ne').congr_deriv ?_
      ring
    have hd_all : HasDerivAt E
        (-(∑ k ∈ Finset.range (M + 1), cbSeq k * s ^ (2 * k + 1)) - (-s / √(1 - s ^ 2))) s :=
      (hd_sum.const_sub (1 : ℝ)).sub hd_sq
    refine hd_all.congr_deriv ?_
    rw [hpoly_eq s, mul_sub, Finset.mul_sum]
    have hsum_eq :
        (∑ k ∈ Finset.range (M + 1), s * (cbSeq k * s ^ (2 * k))) =
          ∑ k ∈ Finset.range (M + 1), cbSeq k * s ^ (2 * k + 1) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ]; ring
    rw [hsum_eq]; ring
  have hE_nn : 0 ≤ E t := by
    have hmono : MonotoneOn E (Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
      · exact fun s hs => (hdE s hs).continuousAt.continuousWithinAt
      · exact fun s hs => (hdE s (interior_subset hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        have hs' := interior_subset hs
        rw [(hdE s hs').deriv]
        have hs2_mem : s ^ 2 ∈ Icc (0 : ℝ) (z ^ 2) :=
          ⟨sq_nonneg s, by nlinarith [hs'.1, hs'.2, htz]⟩
        exact mul_nonneg hs'.1 (hinv_sqrt (s ^ 2) hs2_mem).1
    have := hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
    rwa [hE0] at this
  have hE_le : E t ≤ z ^ (2 * M + 4) / (1 - z ^ 2) := by
    let W : ℝ → ℝ := fun s => s ^ (2 * M + 4) / (1 - z ^ 2) - E s
    have hW0 : W 0 = 0 := by dsimp [W]; rw [hE0]; simp
    have hdW : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt W
        ((((2 * M + 4 : ℕ) : ℝ) * s ^ (2 * M + 3)) / (1 - z ^ 2) -
          s * (1 / √(1 - s ^ 2) - binomInvSqrtPoly (M + 1) (s ^ 2))) s := by
      intro s hs
      have hd1 : HasDerivAt (fun v : ℝ => v ^ (2 * M + 4) / (1 - z ^ 2))
          ((((2 * M + 4 : ℕ) : ℝ) * s ^ (2 * M + 3)) / (1 - z ^ 2)) s := by
        have hp0 := (hasDerivAt_pow (2 * M + 4) s).div_const (1 - z ^ 2)
        have hsub : 2 * M + 4 - 1 = 2 * M + 3 := by omega
        rwa [hsub] at hp0
      exact hd1.sub (hdE s hs)
    have hmono : MonotoneOn W (Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
      · exact fun s hs => (hdW s hs).continuousAt.continuousWithinAt
      · exact fun s hs => (hdW s (interior_subset hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        have hs' := interior_subset hs
        rw [(hdW s hs').deriv]
        have hs2_mem : s ^ 2 ∈ Icc (0 : ℝ) (z ^ 2) :=
          ⟨sq_nonneg s, by nlinarith [hs'.1, hs'.2, htz]⟩
        have hup := mul_le_mul_of_nonneg_left (hinv_sqrt (s ^ 2) hs2_mem).2 hs'.1
        have hpow_eq : s * ((s ^ 2) ^ (M + 1) / (1 - z ^ 2)) =
            s ^ (2 * M + 3) / (1 - z ^ 2) := by
          rw [← pow_mul, mul_div_assoc', ← pow_succ']
          congr 2
        rw [hpow_eq] at hup
        have hcoef : s ^ (2 * M + 3) / (1 - z ^ 2) ≤
            (((2 * M + 4 : ℕ) : ℝ) * s ^ (2 * M + 3)) / (1 - z ^ 2) := by
          refine div_le_div_of_nonneg_right ?_ h1mz2.le
          have hs_pow : 0 ≤ s ^ (2 * M + 3) := pow_nonneg hs'.1 _
          have h2M4 : (1 : ℝ) ≤ ((2 * M + 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * M + 4)
          nlinarith
        linarith
    have := hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
    rw [hW0] at this
    dsimp [W] at this
    have ht_pow : t ^ (2 * M + 4) ≤ z ^ (2 * M + 4) := pow_le_pow_left₀ ht0 htz _
    have hdiv_le : t ^ (2 * M + 4) / (1 - z ^ 2) ≤ z ^ (2 * M + 4) / (1 - z ^ 2) :=
      div_le_div_of_nonneg_right ht_pow h1mz2.le
    linarith
  exact ⟨hE_nn, hE_le⟩

private noncomputable def dSeq (A : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => cbSeq (k + 1) + A ^ 2 * dSeq A k

private lemma dSeq_bounds {A : ℝ} (hA : A ^ 2 ≤ 1) (k : ℕ) :
    0 ≤ dSeq A k ∧ dSeq A k ≤ (2 * (k : ℝ) + 1) * cbSeq k := by
  have hsum : ∀ n : ℕ, 0 ≤ dSeq A n ∧ dSeq A n ≤ ∑ j ∈ Finset.range (n + 1), cbSeq j := by
    intro n
    induction n with
    | zero => simp [dSeq, cbSeq]
    | succ n ih =>
        dsimp [dSeq]
        have hcb_nn := (cbSeq_pos_and_le_one (n + 1)).1.le
        have hmul_le : A ^ 2 * dSeq A n ≤ 1 * ∑ j ∈ Finset.range (n + 1), cbSeq j :=
          mul_le_mul hA ih.2 ih.1 zero_le_one
        rw [Finset.sum_range_succ]
        exact ⟨add_nonneg hcb_nn (mul_nonneg (sq_nonneg A) ih.1), by linarith⟩
  have h := hsum k
  rw [sum_cbSeq_range] at h
  exact h

private lemma dSeq_coeff_le_one_div_24 {A : ℝ} (hA : A ^ 2 ≤ 1) (r : ℕ) :
    dSeq A (r + 2) / (((r : ℝ) + 3) * (2 * (r : ℝ) + 3) * (2 * (r : ℝ) + 5)) ≤ 1 / 24 := by
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hd := dSeq_bounds hA (r + 2)
  have hcast : (2 * ((r + 2 : ℕ) : ℝ) + 1) = 2 * (r : ℝ) + 5 := by push_cast; ring
  rw [hcast] at hd
  have hden1 : 0 < ((r : ℝ) + 3) * (2 * (r : ℝ) + 3) := by positivity
  have hden2 : 0 < 2 * (r : ℝ) + 5 := by positivity
  calc dSeq A (r + 2) / (((r : ℝ) + 3) * (2 * (r : ℝ) + 3) * (2 * (r : ℝ) + 5))
      ≤ ((2 * (r : ℝ) + 5) * cbSeq (r + 2)) /
          (((r : ℝ) + 3) * (2 * (r : ℝ) + 3) * (2 * (r : ℝ) + 5)) :=
        div_le_div_of_nonneg_right hd.2 (mul_pos hden1 hden2).le
    _ = cbSeq (r + 2) / (((r : ℝ) + 3) * (2 * (r : ℝ) + 3)) := by
        field_simp [hden1.ne', hden2.ne']
    _ ≤ (3 / 8 : ℝ) / ((0 + 3) * (2 * 0 + 3)) := by
        have hcb_le : cbSeq (r + 2) ≤ 3 / 8 := by
          rw [← cbSeq_two]; exact cbSeq_antitone (by omega)
        have hden_ge : ((0 : ℝ) + 3) * (2 * 0 + 3) ≤ ((r : ℝ) + 3) * (2 * (r : ℝ) + 3) := by
          nlinarith
        calc cbSeq (r + 2) / (((r : ℝ) + 3) * (2 * (r : ℝ) + 3))
            ≤ (3 / 8 : ℝ) / (((r : ℝ) + 3) * (2 * (r : ℝ) + 3)) :=
              div_le_div_of_nonneg_right hcb_le hden1.le
          _ ≤ (3 / 8 : ℝ) / ((0 + 3) * (2 * 0 + 3)) :=
              div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden_ge
    _ = 1 / 24 := by norm_num

private noncomputable def HActual (A B t : ℝ) : ℝ :=
  (1 - A ^ 2 * t ^ 2) * Real.arcsin (t * B / √(1 - A ^ 2 * t ^ 2)) + t * B * √(1 - t ^ 2)

private lemma wedgeFaceDeriv1_eq_cubic_add_HActual {A B t : ℝ}
    (hAB : A ^ 2 + B ^ 2 = 1) (ht : |t| < 1) :
    wedgeFaceDeriv1 A B t = (Real.pi / 2) * (A - A ^ 3 * t ^ 2) + A * HActual A B t := by
  have ht2 : t ^ 2 < 1 := abs_lt_one_iff_sq_lt_one.mp ht
  have hA2 : A ^ 2 ≤ 1 := by nlinarith [sq_nonneg B]
  have h1mAt : 0 < 1 - t ^ 2 * A ^ 2 := by
    have : t ^ 2 * A ^ 2 ≤ t ^ 2 * 1 := mul_le_mul_of_nonneg_left hA2 (sq_nonneg t)
    linarith
  let y := t * B / √(1 - t ^ 2 * A ^ 2)
  have hy_sub : 1 - y ^ 2 = (1 - t ^ 2) / (1 - t ^ 2 * A ^ 2) := by
    dsimp [y]
    rw [div_pow, Real.sq_sqrt h1mAt.le, one_sub_div h1mAt.ne']
    congr 1
    linear_combination -t ^ 2 * hAB
  have hy_abs : -1 < y ∧ y < 1 := by
    have hy2 : y ^ 2 < 1 := by
      have : 0 < 1 - y ^ 2 := by rw [hy_sub]; exact div_pos (by linarith) h1mAt
      linarith
    exact abs_lt.mp (abs_lt_one_iff_sq_lt_one.mpr hy2)
  have hC : circularSegmentUnitFn y = Real.pi / 2 + Real.arcsin y + y * √(1 - y ^ 2) := by
    unfold circularSegmentUnitFn
    have h1 : ¬ y ≤ -1 := by linarith [hy_abs.1]
    have h2 : ¬ 1 ≤ y := by linarith [hy_abs.2]
    simp [h1, h2]
  have hsqrt_y : √(1 - y ^ 2) = √(1 - t ^ 2) / √(1 - t ^ 2 * A ^ 2) := by
    rw [hy_sub, Real.sqrt_div (by linarith)]
  unfold wedgeFaceDeriv1 HActual
  change A * (1 - t ^ 2 * A ^ 2) * circularSegmentUnitFn y = _
  rw [hC, hsqrt_y]
  dsimp [y]
  have hmul_comm_At : A ^ 2 * t ^ 2 = t ^ 2 * A ^ 2 := mul_comm _ _
  rw [hmul_comm_At]
  have h1mAt' : 0 < 1 - A ^ 2 * t ^ 2 := by rwa [hmul_comm_At]
  have hs_ne : √(1 - A ^ 2 * t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1mAt').ne'
  have hs_sq : √(1 - A ^ 2 * t ^ 2) ^ 2 = 1 - A ^ 2 * t ^ 2 := Real.sq_sqrt h1mAt'.le
  generalize Real.arcsin (t * B / √(1 - A ^ 2 * t ^ 2)) = as
  field_simp [hs_ne]
  simp only [hs_sq]
  ring

private lemma hasDerivAt_HActual {A B t : ℝ} (hAB : A ^ 2 + B ^ 2 = 1) (ht : |t| < 1) :
    HasDerivAt (HActual A B)
      (-2 * A ^ 2 * t * Real.arcsin (t * B / √(1 - A ^ 2 * t ^ 2)) + 2 * B * √(1 - t ^ 2)) t := by
  have ht2 : t ^ 2 < 1 := abs_lt_one_iff_sq_lt_one.mp ht
  have h1mt2 : 0 < 1 - t ^ 2 := by linarith
  have hA2 : A ^ 2 ≤ 1 := by nlinarith [sq_nonneg B]
  have h1mAt : 0 < 1 - A ^ 2 * t ^ 2 := by
    have : A ^ 2 * t ^ 2 ≤ 1 * t ^ 2 := mul_le_mul_of_nonneg_right hA2 (sq_nonneg t)
    linarith
  have hs_pos : 0 < √(1 - A ^ 2 * t ^ 2) := Real.sqrt_pos.mpr h1mAt
  have hs_sq : √(1 - A ^ 2 * t ^ 2) ^ 2 = 1 - A ^ 2 * t ^ 2 := Real.sq_sqrt h1mAt.le
  let y := t * B / √(1 - A ^ 2 * t ^ 2)
  have hy_sub : 1 - y ^ 2 = (1 - t ^ 2) / (1 - A ^ 2 * t ^ 2) := by
    dsimp [y]
    rw [div_pow, hs_sq, one_sub_div h1mAt.ne']
    congr 1
    linear_combination -t ^ 2 * hAB
  have hy_ne1 : y ≠ -1 ∧ y ≠ 1 := by
    have hy2 : y ^ 2 < 1 := by
      have : 0 < 1 - y ^ 2 := by rw [hy_sub]; exact div_pos h1mt2 h1mAt
      linarith
    have habs := abs_lt.mp (abs_lt_one_iff_sq_lt_one.mpr hy2)
    exact ⟨by linarith, by linarith⟩
  have hd_u : HasDerivAt (fun s : ℝ => 1 - A ^ 2 * s ^ 2) (-2 * A ^ 2 * t) t := by
    refine (((hasDerivAt_pow 2 t).const_mul (A ^ 2)).const_sub (1 : ℝ)).congr_deriv ?_
    push_cast; ring
  have hd_sqrt_u : HasDerivAt (fun s : ℝ => √(1 - A ^ 2 * s ^ 2))
      ((-A ^ 2 * t) / √(1 - A ^ 2 * t ^ 2)) t := by
    refine (hd_u.sqrt h1mAt.ne').congr_deriv ?_
    ring
  have hd_y : HasDerivAt (fun s : ℝ => s * B / √(1 - A ^ 2 * s ^ 2))
      (B / ((1 - A ^ 2 * t ^ 2) * √(1 - A ^ 2 * t ^ 2))) t := by
    have hnum : HasDerivAt (fun s : ℝ => s * B) B t := by
      simpa using (hasDerivAt_id t).mul_const B
    refine (hnum.div hd_sqrt_u hs_pos.ne').congr_deriv ?_
    field_simp [hs_pos.ne', h1mAt.ne']
    rw [hs_sq]; ring
  have hd_asin : HasDerivAt (fun s : ℝ => Real.arcsin (s * B / √(1 - A ^ 2 * s ^ 2)))
      (B / ((1 - A ^ 2 * t ^ 2) * √(1 - t ^ 2))) t := by
    have h0 : HasDerivAt (fun s : ℝ => Real.arcsin (s * B / √(1 - A ^ 2 * s ^ 2)))
        ((1 / √(1 - y ^ 2)) * (B / ((1 - A ^ 2 * t ^ 2) * √(1 - A ^ 2 * t ^ 2)))) t :=
      HasDerivAt.comp t (Real.hasDerivAt_arcsin hy_ne1.1 hy_ne1.2) hd_y
    have hsqrt_y : √(1 - y ^ 2) = √(1 - t ^ 2) / √(1 - A ^ 2 * t ^ 2) := by
      rw [hy_sub, Real.sqrt_div h1mt2.le]
    refine h0.congr_deriv ?_
    rw [hsqrt_y]
    have hst_ne : √(1 - t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1mt2).ne'
    generalize √(1 - A ^ 2 * t ^ 2) = sA at hs_pos ⊢
    generalize 1 - A ^ 2 * t ^ 2 = uA at h1mAt ⊢
    field_simp [hs_pos.ne', h1mAt.ne', hst_ne]
  have hd_part1 := hd_u.mul hd_asin
  have hd_1mt2 : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-2 * t) t := by
    refine ((hasDerivAt_pow 2 t).const_sub (1 : ℝ)).congr_deriv ?_
    push_cast; ring
  have hd_part2 : HasDerivAt (fun s : ℝ => s * B * √(1 - s ^ 2))
      (B * √(1 - t ^ 2) - B * t ^ 2 / √(1 - t ^ 2)) t := by
    have hnum : HasDerivAt (fun s : ℝ => s * B) B t := by
      simpa using (hasDerivAt_id t).mul_const B
    have hsq := hd_1mt2.sqrt h1mt2.ne'
    refine (hnum.mul hsq).congr_deriv ?_
    ring
  have hd_all : HasDerivAt (HActual A B)
      ((-2 * A ^ 2 * t * Real.arcsin (t * B / √(1 - A ^ 2 * t ^ 2)) +
          (1 - A ^ 2 * t ^ 2) * (B / ((1 - A ^ 2 * t ^ 2) * √(1 - t ^ 2)))) +
        (B * √(1 - t ^ 2) - B * t ^ 2 / √(1 - t ^ 2))) t :=
    hd_part1.add hd_part2
  refine hd_all.congr_deriv ?_
  have hst_ne : √(1 - t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1mt2).ne'
  have hc1 : (1 - A ^ 2 * t ^ 2) * (B / ((1 - A ^ 2 * t ^ 2) * √(1 - t ^ 2))) =
      B / √(1 - t ^ 2) := by
    field_simp [h1mAt.ne']
  have hc2 : B / √(1 - t ^ 2) + (B * √(1 - t ^ 2) - B * t ^ 2 / √(1 - t ^ 2)) =
      2 * B * √(1 - t ^ 2) := by
    apply mul_right_cancel₀ hst_ne
    rw [add_mul, sub_mul, div_mul_cancel₀ _ hst_ne, div_mul_cancel₀ _ hst_ne,
      mul_assoc B, Real.mul_self_sqrt h1mt2.le, mul_assoc (2 * B), Real.mul_self_sqrt h1mt2.le]
    ring
  rw [hc1, add_assoc, hc2]

private noncomputable def HPoly (A B : ℝ) : ℕ → ℝ → ℝ
  | 0, z => 2 * B * z
  | N + 1, z =>
      HPoly A B N z -
        2 * B * (dSeq A (N + 1) / ((2 * (N : ℝ) + 1) * (2 * (N : ℝ) + 3))) * z ^ (2 * N + 3)

private noncomputable def HPolyDeriv (A B : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 2 * B
  | N + 1, z =>
      HPolyDeriv A B N z -
        2 * B * (dSeq A (N + 1) / (2 * (N : ℝ) + 1)) * z ^ (2 * N + 2)

private lemma hasDerivAt_HPoly (A B : ℝ) (N : ℕ) (t : ℝ) :
    HasDerivAt (HPoly A B N) (HPolyDeriv A B N t) t := by
  induction N with
  | zero =>
      dsimp [HPoly, HPolyDeriv]
      simpa using (hasDerivAt_id t).const_mul (2 * B)
  | succ N ih =>
      have hfun : HPoly A B (N + 1) = fun s : ℝ =>
          HPoly A B N s -
            (2 * B * (dSeq A (N + 1) / ((2 * (N : ℝ) + 1) * (2 * (N : ℝ) + 3)))) *
              s ^ (2 * N + 3) := by
        ext s; dsimp [HPoly]
      rw [hfun]
      have hd_pow : HasDerivAt (fun s : ℝ => s ^ (2 * N + 3))
          (((2 * N + 3 : ℕ) : ℝ) * t ^ (2 * N + 2)) t := by
        have hp0 := hasDerivAt_pow (2 * N + 3) t
        have hsub : 2 * N + 3 - 1 = 2 * N + 2 := by omega
        rwa [hsub] at hp0
      have hd_term := hd_pow.const_mul
        (2 * B * (dSeq A (N + 1) / ((2 * (N : ℝ) + 1) * (2 * (N : ℝ) + 3))))
      refine (ih.sub hd_term).congr_deriv ?_
      dsimp [HPolyDeriv]
      have hden1 : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
      have hden2 : (2 * (N : ℝ) + 3) ≠ 0 := by positivity
      push_cast
      field_simp [hden1, hden2]

private lemma HPoly_ode_telescope (A B : ℝ) (N : ℕ) (t : ℝ) :
    (1 - A ^ 2 * t ^ 2) * HPolyDeriv A B N t + 2 * A ^ 2 * t * HPoly A B N t =
      2 * B * (1 - (∑ k ∈ Finset.range N, (cbSeq k / (2 * (k : ℝ) + 2)) * t ^ (2 * k + 2)) +
        (A ^ 2 * dSeq A N / (2 * (N : ℝ) + 1)) * t ^ (2 * N + 2)) := by
  induction N with
  | zero =>
      simp [HPoly, HPolyDeriv, dSeq]
      ring
  | succ N ih =>
      dsimp [HPoly, HPolyDeriv]
      have hlhs :
          (1 - A ^ 2 * t ^ 2) *
              (HPolyDeriv A B N t -
                2 * B * (dSeq A (N + 1) / (2 * (N : ℝ) + 1)) * t ^ (2 * N + 2)) +
            2 * A ^ 2 * t *
              (HPoly A B N t -
                2 * B * (dSeq A (N + 1) / ((2 * (N : ℝ) + 1) * (2 * (N : ℝ) + 3))) *
                  t ^ (2 * N + 3)) =
          ((1 - A ^ 2 * t ^ 2) * HPolyDeriv A B N t + 2 * A ^ 2 * t * HPoly A B N t) +
            2 * B * (-(dSeq A (N + 1) / (2 * (N : ℝ) + 1)) * t ^ (2 * N + 2) +
              (A ^ 2 * dSeq A (N + 1) / (2 * (N : ℝ) + 3)) * t ^ (2 * N + 4)) := by
        have hden1 : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
        have hden2 : (2 * (N : ℝ) + 3) ≠ 0 := by positivity
        have hp3 : t * t ^ (2 * N + 3) = t ^ (2 * N + 4) := by rw [← pow_succ']
        have hp2 : t ^ 2 * t ^ (2 * N + 2) = t ^ (2 * N + 4) := by
          rw [← pow_add]; congr 1; omega
        field_simp [hden1, hden2]
        linear_combination
          2 * B * A ^ 2 * dSeq A (N + 1) * (2 * (N : ℝ) + 1) *
            ((2 * (N : ℝ) + 3) * hp2 - 2 * hp3)
      rw [hlhs, ih, Finset.sum_range_succ]
      have hd_sub : A ^ 2 * dSeq A N - dSeq A (N + 1) = -cbSeq (N + 1) := by
        dsimp [dSeq]; ring
      have hcb_div : cbSeq (N + 1) / (2 * (N : ℝ) + 1) = cbSeq N / (2 * (N : ℝ) + 2) := by
        have hden1 : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
        have hden2 : (2 * (N : ℝ) + 2) ≠ 0 := by positivity
        rw [div_eq_div_iff hden1 hden2]
        have hrec := cbSeq_rec N
        linarith
      have hmid :
          (A ^ 2 * dSeq A N / (2 * (N : ℝ) + 1)) * t ^ (2 * N + 2) -
            (dSeq A (N + 1) / (2 * (N : ℝ) + 1)) * t ^ (2 * N + 2) =
            -(cbSeq N / (2 * (N : ℝ) + 2)) * t ^ (2 * N + 2) := by
        rw [← sub_mul, ← sub_div, hd_sub, neg_div, hcb_div]
      have hp4 : 2 * (N + 1) + 2 = 2 * N + 4 := by omega
      rw [hp4]
      push_cast
      have h2N3 : 2 * ((N : ℝ) + 1) + 1 = 2 * (N : ℝ) + 3 := by ring
      rw [h2N3]
      linear_combination 2 * B * hmid

private noncomputable def FPoly (A B : ℝ) (N : ℕ) (z : ℝ) : ℝ :=
  A * B * z ^ 2 -
    A * B * ∑ k ∈ Finset.range N,
      (dSeq A (k + 1) / (((k : ℝ) + 2) * (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3))) *
        z ^ (2 * k + 4)

private lemma hasDerivAt_FPoly (A B : ℝ) (N : ℕ) (t : ℝ) :
    HasDerivAt (FPoly A B N) (A * HPoly A B N t) t := by
  induction N with
  | zero =>
      have hfun : FPoly A B 0 = fun s : ℝ => A * B * s ^ 2 := by
        ext s; simp [FPoly]
      rw [hfun]
      refine ((hasDerivAt_pow 2 t).const_mul (A * B)).congr_deriv ?_
      dsimp [HPoly]; ring
  | succ N ih =>
      have hfun : FPoly A B (N + 1) = fun s : ℝ =>
          FPoly A B N s -
            (A * B * (dSeq A (N + 1) /
              (((N : ℝ) + 2) * (2 * (N : ℝ) + 1) * (2 * (N : ℝ) + 3)))) *
              s ^ (2 * N + 4) := by
        ext s; unfold FPoly; rw [Finset.sum_range_succ]; ring
      rw [hfun]
      have hd_pow : HasDerivAt (fun s : ℝ => s ^ (2 * N + 4))
          (((2 * N + 4 : ℕ) : ℝ) * t ^ (2 * N + 3)) t := by
        have hp0 := hasDerivAt_pow (2 * N + 4) t
        have hsub : 2 * N + 4 - 1 = 2 * N + 3 := by omega
        rwa [hsub] at hp0
      have hd_term := hd_pow.const_mul
        (A * B * (dSeq A (N + 1) /
          (((N : ℝ) + 2) * (2 * (N : ℝ) + 1) * (2 * (N : ℝ) + 3))))
      refine (ih.sub hd_term).congr_deriv ?_
      dsimp [HPoly]
      have hden0 : ((N : ℝ) + 2) ≠ 0 := by positivity
      have hden1 : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
      have hden2 : (2 * (N : ℝ) + 3) ≠ 0 := by positivity
      push_cast
      field_simp [hden0, hden1, hden2]
      ring

private lemma abs_FPoly_sub_integral_HActual_le {A B z q : ℝ}
    (hAB : A ^ 2 + B ^ 2 = 1) (hz0 : 0 ≤ z) (hzq : z ≤ q) (hq1 : q < 1) (M : ℕ) :
    |FPoly A B (M + 1) z - ∫ t in (0 : ℝ)..z, A * HActual A B t| ≤
      (4 / (1 - q ^ 2) ^ 3) * q ^ (2 * M + 4) := by
  have hq0 : 0 ≤ q := le_trans hz0 hzq
  have hz1 : z < 1 := lt_of_le_of_lt hzq hq1
  have h1mq2 : 0 < 1 - q ^ 2 := by nlinarith
  have h1mz2_ge : 1 - q ^ 2 ≤ 1 - z ^ 2 := by nlinarith
  have h1mz2 : 0 < 1 - z ^ 2 := lt_of_lt_of_le h1mq2 h1mz2_ge
  have hA2 : A ^ 2 ≤ 1 := by nlinarith [sq_nonneg B]
  have hB2 : B ^ 2 ≤ 1 := by nlinarith [sq_nonneg A]
  have hA_abs : |A| ≤ 1 := abs_le_one_iff_mul_self_le_one.mpr (by simpa [sq] using hA2)
  have hB_abs : |B| ≤ 1 := abs_le_one_iff_mul_self_le_one.mpr (by simpa [sq] using hB2)
  let K : ℝ := (4 / (1 - q ^ 2) ^ 3) * q ^ (2 * M + 4)
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  have hH_diff : ∀ t ∈ Icc (0 : ℝ) z,
      |HPoly A B (M + 1) t - HActual A B t| ≤ K := by
    intro t ht
    let g : ℝ → ℝ := fun s => (HPoly A B (M + 1) s - HActual A B s) / (1 - A ^ 2 * s ^ 2)
    have hg0 : g 0 = 0 := by
      dsimp [g, HActual]
      have hP0 : HPoly A B (M + 1) 0 = 0 := by
        clear * -
        induction (M + 1) with
        | zero => simp [HPoly]
        | succ n ih => simp [HPoly, ih]
      rw [hP0]; simp
    let g' : ℝ → ℝ := fun s =>
      2 * B *
        (((1 - ∑ k ∈ Finset.range (M + 1), (cbSeq k / (2 * (k : ℝ) + 2)) * s ^ (2 * k + 2)) -
            √(1 - s ^ 2)) +
          (A ^ 2 * dSeq A (M + 1) / (2 * (M : ℝ) + 3)) * s ^ (2 * M + 4)) /
        (1 - A ^ 2 * s ^ 2) ^ 2
    have hdg : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt g (g' s) s := by
      intro s hs
      have hs_abs : |s| < 1 := by
        rw [abs_of_nonneg hs.1]; exact lt_of_le_of_lt (le_trans hs.2 ht.2) hz1
      have hs2 : s ^ 2 < 1 := abs_lt_one_iff_sq_lt_one.mp hs_abs
      have h1mAs : 0 < 1 - A ^ 2 * s ^ 2 := by
        have : A ^ 2 * s ^ 2 ≤ 1 * s ^ 2 := mul_le_mul_of_nonneg_right hA2 (sq_nonneg s)
        linarith
      have hd_num := (hasDerivAt_HPoly A B (M + 1) s).sub (hasDerivAt_HActual hAB hs_abs)
      have hd_den : HasDerivAt (fun v : ℝ => 1 - A ^ 2 * v ^ 2) (-2 * A ^ 2 * s) s := by
        refine (((hasDerivAt_pow 2 s).const_mul (A ^ 2)).const_sub (1 : ℝ)).congr_deriv ?_
        push_cast; ring
      have hd_quo : HasDerivAt g
          (((HPolyDeriv A B (M + 1) s -
                (-2 * A ^ 2 * s * Real.arcsin (s * B / √(1 - A ^ 2 * s ^ 2)) +
                  2 * B * √(1 - s ^ 2))) *
              (1 - A ^ 2 * s ^ 2) -
            (HPoly A B (M + 1) s - HActual A B s) * (-2 * A ^ 2 * s)) /
            (1 - A ^ 2 * s ^ 2) ^ 2) s :=
        hd_num.div hd_den h1mAs.ne'
      have htele := HPoly_ode_telescope A B (M + 1) s
      have hact_ode :
          (1 - A ^ 2 * s ^ 2) *
              (-2 * A ^ 2 * s * Real.arcsin (s * B / √(1 - A ^ 2 * s ^ 2)) +
                2 * B * √(1 - s ^ 2)) +
            2 * A ^ 2 * s * HActual A B s =
          2 * B * √(1 - s ^ 2) := by
        dsimp [HActual]; ring
      refine hd_quo.congr_deriv ?_
      dsimp [g']
      push_cast at htele
      have h2M3 : 2 * ((M : ℝ) + 1) + 1 = 2 * (M : ℝ) + 3 := by ring
      have h2M4 : 2 * (M + 1) + 2 = 2 * M + 4 := by omega
      rw [h2M3, h2M4] at htele
      congr 1
      linear_combination htele - hact_ode
    have hg'_bound : ∀ s ∈ Icc (0 : ℝ) t, |g' s| ≤ K := by
      intro s hs
      have hsq_approx := sqrt_even_poly_approx M hs.1 (le_trans hs.2 ht.2) hz1
      have hd_le := (dSeq_bounds hA2 (M + 1)).2
      have hd_nn := (dSeq_bounds hA2 (M + 1)).1
      have hcastM : 2 * ((M + 1 : ℕ) : ℝ) + 1 = 2 * (M : ℝ) + 3 := by push_cast; ring
      rw [hcastM] at hd_le
      have hterm2_nn : 0 ≤ (A ^ 2 * dSeq A (M + 1) / (2 * (M : ℝ) + 3)) * s ^ (2 * M + 4) := by
        have : 0 ≤ s ^ (2 * M + 4) := pow_nonneg hs.1 _
        positivity
      have hterm2_le :
          (A ^ 2 * dSeq A (M + 1) / (2 * (M : ℝ) + 3)) * s ^ (2 * M + 4) ≤ q ^ (2 * M + 4) := by
        have h1 : A ^ 2 * dSeq A (M + 1) / (2 * (M : ℝ) + 3) ≤ 1 := by
          rw [div_le_one (by positivity)]
          calc A ^ 2 * dSeq A (M + 1)
              ≤ 1 * ((2 * (M : ℝ) + 3) * cbSeq (M + 1)) :=
                mul_le_mul hA2 hd_le hd_nn zero_le_one
            _ ≤ 1 * ((2 * (M : ℝ) + 3) * 1) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (cbSeq_pos_and_le_one (M + 1)).2 (by positivity))
                  zero_le_one
            _ = 2 * (M : ℝ) + 3 := by ring
        have hs_pow : s ^ (2 * M + 4) ≤ q ^ (2 * M + 4) :=
          pow_le_pow_left₀ hs.1 (le_trans (le_trans hs.2 ht.2) hzq) _
        calc (A ^ 2 * dSeq A (M + 1) / (2 * (M : ℝ) + 3)) * s ^ (2 * M + 4)
            ≤ 1 * q ^ (2 * M + 4) :=
              mul_le_mul h1 hs_pow (pow_nonneg hs.1 _) zero_le_one
          _ = q ^ (2 * M + 4) := one_mul _
      have hterm1_le :
          (1 - ∑ k ∈ Finset.range (M + 1), (cbSeq k / (2 * (k : ℝ) + 2)) * s ^ (2 * k + 2)) -
            √(1 - s ^ 2) ≤ q ^ (2 * M + 4) / (1 - q ^ 2) := by
        have hz_pow : z ^ (2 * M + 4) ≤ q ^ (2 * M + 4) := pow_le_pow_left₀ hz0 hzq _
        calc _ ≤ z ^ (2 * M + 4) / (1 - z ^ 2) := hsq_approx.2
          _ ≤ q ^ (2 * M + 4) / (1 - z ^ 2) :=
              div_le_div_of_nonneg_right hz_pow h1mz2.le
          _ ≤ q ^ (2 * M + 4) / (1 - q ^ 2) :=
              div_le_div_of_nonneg_left (pow_nonneg hq0 _) h1mq2 h1mz2_ge
      have hden_ge : 1 - q ^ 2 ≤ 1 - A ^ 2 * s ^ 2 := by
        have hs_le_q : s ≤ q := le_trans (le_trans hs.2 ht.2) hzq
        have hs2_le_q2 : s ^ 2 ≤ q ^ 2 := by nlinarith [hs.1]
        have hAs2 : A ^ 2 * s ^ 2 ≤ 1 * q ^ 2 :=
          mul_le_mul hA2 hs2_le_q2 (sq_nonneg s) zero_le_one
        linarith
      have hden_sq_ge : (1 - q ^ 2) ^ 2 ≤ (1 - A ^ 2 * s ^ 2) ^ 2 :=
        pow_le_pow_left₀ h1mq2.le hden_ge 2
      have h1mAs_pos : 0 < 1 - A ^ 2 * s ^ 2 := lt_of_lt_of_le h1mq2 hden_ge
      have hbrack_nn :
          0 ≤ ((1 - ∑ k ∈ Finset.range (M + 1),
              (cbSeq k / (2 * (k : ℝ) + 2)) * s ^ (2 * k + 2)) - √(1 - s ^ 2)) +
            (A ^ 2 * dSeq A (M + 1) / (2 * (M : ℝ) + 3)) * s ^ (2 * M + 4) :=
        add_nonneg hsq_approx.1 hterm2_nn
      have hbrack_le :
          ((1 - ∑ k ∈ Finset.range (M + 1),
              (cbSeq k / (2 * (k : ℝ) + 2)) * s ^ (2 * k + 2)) - √(1 - s ^ 2)) +
            (A ^ 2 * dSeq A (M + 1) / (2 * (M : ℝ) + 3)) * s ^ (2 * M + 4) ≤
            2 * q ^ (2 * M + 4) / (1 - q ^ 2) := by
        have h1 : q ^ (2 * M + 4) ≤ q ^ (2 * M + 4) / (1 - q ^ 2) := by
          rw [le_div_iff₀ h1mq2]
          have h1mq_le1 : 1 - q ^ 2 ≤ 1 := by nlinarith [sq_nonneg q]
          nlinarith [pow_nonneg hq0 (2 * M + 4)]
        have h2div : q ^ (2 * M + 4) / (1 - q ^ 2) + q ^ (2 * M + 4) / (1 - q ^ 2) =
            2 * q ^ (2 * M + 4) / (1 - q ^ 2) := by ring
        linarith
      dsimp [g']
      rw [abs_div, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg hbrack_nn,
        abs_of_pos (pow_pos h1mAs_pos 2)]
      calc 2 * |B| *
            (((1 - ∑ k ∈ Finset.range (M + 1),
                (cbSeq k / (2 * (k : ℝ) + 2)) * s ^ (2 * k + 2)) - √(1 - s ^ 2)) +
              (A ^ 2 * dSeq A (M + 1) / (2 * (M : ℝ) + 3)) * s ^ (2 * M + 4)) /
            (1 - A ^ 2 * s ^ 2) ^ 2
          ≤ (2 * 1 * (2 * q ^ (2 * M + 4) / (1 - q ^ 2))) / (1 - A ^ 2 * s ^ 2) ^ 2 := by
            refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hB_abs zero_le_two)
              hbrack_le hbrack_nn (by norm_num)
        _ ≤ (2 * 1 * (2 * q ^ (2 * M + 4) / (1 - q ^ 2))) / (1 - q ^ 2) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (pow_pos h1mq2 2) hden_sq_ge
        _ = K := by
            dsimp [K]
            field_simp [h1mq2.ne']
            ring
    rcases eq_or_lt_of_le ht.1 with ht0_eq | ht_pos
    · subst ht0_eq
      have : HPoly A B (M + 1) 0 - HActual A B 0 = g 0 * (1 - A ^ 2 * 0 ^ 2) := by
        dsimp [g]; ring
      rw [this, hg0, zero_mul, abs_zero]
      exact hK_nn
    · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope g g' ht_pos
        (fun s hs => (hdg s hs).continuousAt.continuousWithinAt)
        (fun s hs => hdg s (Ioo_subset_Icc_self hs))
      rw [hg0, sub_zero, sub_zero] at hξ_eq
      have hgt_eq : g t = t * g' ξ := by
        have := (eq_div_iff ht_pos.ne').mp hξ_eq
        linarith
      have hgt_abs : |g t| ≤ K := by
        rw [hgt_eq, abs_mul, abs_of_pos ht_pos]
        have ht_le1 : t ≤ 1 := (le_trans ht.2 hzq).trans hq1.le
        calc t * |g' ξ| ≤ 1 * K :=
              mul_le_mul ht_le1 (hg'_bound ξ (Ioo_subset_Icc_self hξ_mem)) (abs_nonneg _) zero_le_one
          _ = K := one_mul _
      have h1mAt_pos : 0 < 1 - A ^ 2 * t ^ 2 := by
        have ht2 : t ^ 2 < 1 := by nlinarith [ht.1, ht.2, hz1]
        have : A ^ 2 * t ^ 2 ≤ 1 * t ^ 2 := mul_le_mul_of_nonneg_right hA2 (sq_nonneg t)
        linarith
      have h1mAt_le1 : 1 - A ^ 2 * t ^ 2 ≤ 1 := by nlinarith [sq_nonneg A, sq_nonneg t]
      have hH_eq : HPoly A B (M + 1) t - HActual A B t = (1 - A ^ 2 * t ^ 2) * g t := by
        dsimp [g]; field_simp [h1mAt_pos.ne']
      rw [hH_eq, abs_mul, abs_of_pos h1mAt_pos]
      calc (1 - A ^ 2 * t ^ 2) * |g t| ≤ 1 * K :=
            mul_le_mul h1mAt_le1 hgt_abs (abs_nonneg _) zero_le_one
        _ = K := one_mul _
  have hF0 : FPoly A B (M + 1) 0 = 0 := by
    unfold FPoly
    have hsum0 : (∑ k ∈ Finset.range (M + 1),
        (dSeq A (k + 1) / (((k : ℝ) + 2) * (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3))) *
          (0 : ℝ) ^ (2 * k + 4)) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp
    rw [hsum0]; simp
  have hint_poly : IntervalIntegrable (fun t => A * HPoly A B (M + 1) t) volume 0 z :=
    ContinuousOn.intervalIntegrable fun t _ =>
      ((hasDerivAt_HPoly A B (M + 1) t).continuousAt.const_mul A).continuousWithinAt
  have hF_int : FPoly A B (M + 1) z = ∫ t in (0 : ℝ)..z, A * HPoly A B (M + 1) t := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hasDerivAt_FPoly A B (M + 1) t) hint_poly
    rw [hF0, sub_zero] at hftc
    exact hftc.symm
  have hint_act : IntervalIntegrable (fun t => A * HActual A B t) volume 0 z := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hz0]
    intro t ht
    have ht_abs : |t| < 1 := by rw [abs_of_nonneg ht.1]; exact lt_of_le_of_lt ht.2 hz1
    exact ((hasDerivAt_HActual hAB ht_abs).continuousAt.const_mul A).continuousWithinAt
  rw [hF_int, ← intervalIntegral.integral_sub hint_poly hint_act]
  have hnorm_le :
      ‖∫ t in (0 : ℝ)..z, (A * HPoly A B (M + 1) t - A * HActual A B t)‖ ≤ K * |z - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    have ht_mem : t ∈ Icc (0 : ℝ) z := by
      have := uIoc_subset_uIcc ht
      rwa [uIcc_of_le hz0] at this
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
    calc |A| * |HPoly A B (M + 1) t - HActual A B t|
        ≤ 1 * K := mul_le_mul hA_abs (hH_diff t ht_mem) (abs_nonneg _) zero_le_one
      _ = K := one_mul _
  rw [← Real.norm_eq_abs]
  rw [sub_zero, abs_of_nonneg hz0] at hnorm_le
  have hz_le1 : z ≤ 1 := hz1.le
  calc ‖∫ t in (0 : ℝ)..z, (A * HPoly A B (M + 1) t - A * HActual A B t)‖
      ≤ K * z := hnorm_le
    _ ≤ K * 1 := mul_le_mul_of_nonneg_left hz_le1 hK_nn
    _ = K := mul_one K

private lemma geom_even_tail_eq (M : ℕ) {z : ℝ} (hz : 1 - z ^ 2 ≠ 0) :
    (1 / (1 - z) + 1 / (1 + z)) / 2 =
      1 + z ^ 2 + z ^ 4 + (∑ r ∈ Finset.range M, z ^ (2 * r + 6)) +
        z ^ (2 * M + 6) / (1 - z ^ 2) := by
  have hz1 : 1 - z ≠ 0 := fun h => hz (by nlinarith)
  have hz2 : 1 + z ≠ 0 := fun h => hz (by nlinarith)
  have hlhs : (1 / (1 - z) + 1 / (1 + z)) / 2 = 1 / (1 - z ^ 2) := by
    field_simp [hz1, hz2, hz]; ring
  rw [hlhs]
  induction M with
  | zero =>
      simp
      field_simp [hz]; ring
  | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      field_simp [hz]
      have hp : z ^ (2 * M + 6) * z ^ 2 = z ^ (2 * (M + 1) + 6) := by
        rw [← pow_add]; congr 1
      linear_combination -hp

private noncomputable def fiveRadiiCoeff (A₁ B₁ A₂ B₂ : ℝ) (r : ℕ) : ℝ :=
  -(3 / (4 * Real.pi)) *
    (A₁ * B₁ * dSeq A₁ (r + 2) + A₂ * B₂ * dSeq A₂ (r + 2)) /
    (((r : ℝ) + 3) * (2 * (r : ℝ) + 3) * (2 * (r : ℝ) + 5))

private lemma abs_fiveRadiiCoeff_le {A₁ B₁ A₂ B₂ : ℝ}
    (hAB1 : A₁ ^ 2 + B₁ ^ 2 = 1) (hAB2 : A₂ ^ 2 + B₂ ^ 2 = 1) (r : ℕ) :
    |fiveRadiiCoeff A₁ B₁ A₂ B₂ r| ≤ 1 / (32 * Real.pi) := by
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hA1_2 : A₁ ^ 2 ≤ 1 := by nlinarith [sq_nonneg B₁]
  have hA2_2 : A₂ ^ 2 ≤ 1 := by nlinarith [sq_nonneg B₂]
  have hd1 := dSeq_coeff_le_one_div_24 hA1_2 r
  have hd2 := dSeq_coeff_le_one_div_24 hA2_2 r
  set D₁ := dSeq A₁ (r + 2) / (((r : ℝ) + 3) * (2 * (r : ℝ) + 3) * (2 * (r : ℝ) + 5))
  set D₂ := dSeq A₂ (r + 2) / (((r : ℝ) + 3) * (2 * (r : ℝ) + 3) * (2 * (r : ℝ) + 5))
  have hd1_nn : 0 ≤ D₁ := div_nonneg (dSeq_bounds hA1_2 (r + 2)).1 (by positivity)
  have hd2_nn : 0 ≤ D₂ := div_nonneg (dSeq_bounds hA2_2 (r + 2)).1 (by positivity)
  have hAB1_abs : |A₁ * B₁| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (A₁ + B₁), sq_nonneg (A₁ - B₁)]
  have hAB2_abs : |A₂ * B₂| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (A₂ + B₂), sq_nonneg (A₂ - B₂)]
  have heq_c : fiveRadiiCoeff A₁ B₁ A₂ B₂ r = -(3 / (4 * Real.pi)) * (A₁ * B₁ * D₁ + A₂ * B₂ * D₂) := by
    unfold fiveRadiiCoeff; dsimp only [D₁, D₂]; ring
  rw [heq_c, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 3 / (4 * Real.pi))]
  have hsum_abs : |A₁ * B₁ * D₁ + A₂ * B₂ * D₂| ≤ 1 / 24 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (A₁ * B₁), abs_mul (A₂ * B₂), abs_of_nonneg hd1_nn, abs_of_nonneg hd2_nn]
    have m1 : |A₁ * B₁| * D₁ ≤ (1 / 2) * (1 / 24) := mul_le_mul hAB1_abs hd1 hd1_nn (by norm_num)
    have m2 : |A₂ * B₂| * D₂ ≤ (1 / 2) * (1 / 24) := mul_le_mul hAB2_abs hd2 hd2_nn (by norm_num)
    linarith
  calc (3 / (4 * Real.pi)) * |A₁ * B₁ * D₁ + A₂ * B₂ * D₂|
      ≤ (3 / (4 * Real.pi)) * (1 / 24) := mul_le_mul_of_nonneg_left hsum_abs (by positivity)
    _ = 1 / (32 * Real.pi) := by ring

private lemma fiveRadii_poly_moment_eq (A₁ B₁ A₂ B₂ e : ℝ) (M : ℕ) :
    (∑ j : Fin 5, fiveRadiiWeights j *
      (dihedralAlpha +
        (3 / 8 : ℝ) * ((A₁ + A₂) * (e * fiveRadiiNodes j) -
          (A₁ ^ 3 + A₂ ^ 3) / 3 * (e * fiveRadiiNodes j) ^ 3) +
        (3 / (4 * Real.pi)) *
          (FPoly A₁ B₁ (M + 2) (e * fiveRadiiNodes j) +
            FPoly A₂ B₂ (M + 2) (e * fiveRadiiNodes j)))) - dihedralAlpha =
      ∑ r ∈ Finset.range (M + 1),
        fiveRadiiCoeff A₁ B₁ A₂ B₂ r * e ^ (2 * r + 6) *
          (∑ j : Fin 5, fiveRadiiWeights j * fiveRadiiNodes j ^ (2 * r + 6)) := by
  have hF_split : ∀ (A B z : ℝ),
      FPoly A B (M + 2) z =
        A * B * z ^ 2 - (A * B * dSeq A 1 / 6) * z ^ 4 -
          A * B * ∑ r ∈ Finset.range (M + 1),
            (dSeq A (r + 2) /
              (((r : ℝ) + 3) * (2 * (r : ℝ) + 3) * (2 * (r : ℝ) + 5))) *
              z ^ (2 * r + 6) := by
    intro A B z
    unfold FPoly
    rw [Finset.sum_range_succ' _ (M + 1)]
    have h0 : (((0 : ℕ) : ℝ) + 2) * (2 * ((0 : ℕ) : ℝ) + 1) *
        (2 * ((0 : ℕ) : ℝ) + 3) = 6 := by norm_num
    have hsum_shift :
        (∑ k ∈ Finset.range (M + 1),
          (dSeq A (k + 1 + 1) /
            ((((k + 1 : ℕ) : ℝ) + 2) * (2 * ((k + 1 : ℕ) : ℝ) + 1) *
              (2 * ((k + 1 : ℕ) : ℝ) + 3))) *
            z ^ (2 * (k + 1) + 4)) =
        ∑ r ∈ Finset.range (M + 1),
          (dSeq A (r + 2) /
            (((r : ℝ) + 3) * (2 * (r : ℝ) + 3) * (2 * (r : ℝ) + 5))) *
            z ^ (2 * r + 6) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      have hp : 2 * (r + 1) + 4 = 2 * r + 6 := by omega
      rw [hp]
      push_cast
      congr 2; ring
    rw [hsum_shift]
    simp only [Nat.zero_add, h0]
    ring
  simp_rw [hF_split]
  have hdeg4 : ∀ j : Fin 5,
      fiveRadiiWeights j *
        (dihedralAlpha +
          (3 / 8 : ℝ) * ((A₁ + A₂) * (e * fiveRadiiNodes j) -
            (A₁ ^ 3 + A₂ ^ 3) / 3 * (e * fiveRadiiNodes j) ^ 3) +
          (3 / (4 * Real.pi)) *
            ((A₁ * B₁ * (e * fiveRadiiNodes j) ^ 2 -
                (A₁ * B₁ * dSeq A₁ 1 / 6) * (e * fiveRadiiNodes j) ^ 4 -
                A₁ * B₁ * ∑ r ∈ Finset.range (M + 1),
                  (dSeq A₁ (r + 2) /
                    (((r : ℝ) + 3) * (2 * (r : ℝ) + 3) * (2 * (r : ℝ) + 5))) *
                    (e * fiveRadiiNodes j) ^ (2 * r + 6)) +
              (A₂ * B₂ * (e * fiveRadiiNodes j) ^ 2 -
                (A₂ * B₂ * dSeq A₂ 1 / 6) * (e * fiveRadiiNodes j) ^ 4 -
                A₂ * B₂ * ∑ r ∈ Finset.range (M + 1),
                  (dSeq A₂ (r + 2) /
                    (((r : ℝ) + 3) * (2 * (r : ℝ) + 3) * (2 * (r : ℝ) + 5))) *
                    (e * fiveRadiiNodes j) ^ (2 * r + 6)))) =
        dihedralAlpha * fiveRadiiWeights j +
          ((3 / 8 : ℝ) * (A₁ + A₂) * e) * (fiveRadiiWeights j * fiveRadiiNodes j) +
          ((3 / (4 * Real.pi)) * (A₁ * B₁ + A₂ * B₂) * e ^ 2) *
            (fiveRadiiWeights j * fiveRadiiNodes j ^ 2) -
          ((1 / 8 : ℝ) * (A₁ ^ 3 + A₂ ^ 3) * e ^ 3) *
            (fiveRadiiWeights j * fiveRadiiNodes j ^ 3) -
          ((3 / (4 * Real.pi)) * (A₁ * B₁ * dSeq A₁ 1 + A₂ * B₂ * dSeq A₂ 1) / 6 *
              e ^ 4) *
            (fiveRadiiWeights j * fiveRadiiNodes j ^ 4) +
          (∑ r ∈ Finset.range (M + 1),
            fiveRadiiCoeff A₁ B₁ A₂ B₂ r * e ^ (2 * r + 6) *
              (fiveRadiiWeights j * fiveRadiiNodes j ^ (2 * r + 6))) := by
    intro j
    have htail :
        fiveRadiiWeights j * (3 / (4 * Real.pi)) *
          (-(A₁ * B₁ * ∑ r ∈ Finset.range (M + 1),
              (dSeq A₁ (r + 2) /
                (((r : ℝ) + 3) * (2 * (r : ℝ) + 3) * (2 * (r : ℝ) + 5))) *
                (e * fiveRadiiNodes j) ^ (2 * r + 6)) -
            A₂ * B₂ * ∑ r ∈ Finset.range (M + 1),
              (dSeq A₂ (r + 2) /
                (((r : ℝ) + 3) * (2 * (r : ℝ) + 3) * (2 * (r : ℝ) + 5))) *
                (e * fiveRadiiNodes j) ^ (2 * r + 6)) =
        ∑ r ∈ Finset.range (M + 1),
          fiveRadiiCoeff A₁ B₁ A₂ B₂ r * e ^ (2 * r + 6) *
            (fiveRadiiWeights j * fiveRadiiNodes j ^ (2 * r + 6)) := by
      have hpull : ∀ (c : ℝ) (f : ℕ → ℝ),
          c * ∑ r ∈ Finset.range (M + 1), f r = ∑ r ∈ Finset.range (M + 1), c * f r :=
        fun _ _ => Finset.mul_sum _ _ _

      have hlin : ∀ (S₁ S₂ : ℝ),
          fiveRadiiWeights j * (3 / (4 * Real.pi)) * (-(A₁ * B₁ * S₁) - A₂ * B₂ * S₂) =
            (-(fiveRadiiWeights j * (3 / (4 * Real.pi)) * A₁ * B₁)) * S₁ +
              (-(fiveRadiiWeights j * (3 / (4 * Real.pi)) * A₂ * B₂)) * S₂ :=
        fun _ _ => by ring
      rw [hlin, hpull, hpull, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_pow]
      unfold fiveRadiiCoeff
      ring
    linear_combination htail
  simp_rw [hdeg4]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum]
  rw [fiveRadiiWeights_moment_0, fiveRadiiWeights_moment_1,
    fiveRadiiWeights_moment_2, fiveRadiiWeights_moment_3,
    fiveRadiiWeights_moment_4, Finset.sum_comm]
  have hpull_tail :
      (∑ x ∈ Finset.range (M + 1),
        ∑ y : Fin 5,
          fiveRadiiCoeff A₁ B₁ A₂ B₂ x * e ^ (2 * x + 6) *
            (fiveRadiiWeights y * fiveRadiiNodes y ^ (2 * x + 6))) =
      ∑ x ∈ Finset.range (M + 1),
        fiveRadiiCoeff A₁ B₁ A₂ B₂ x * e ^ (2 * x + 6) *
          (∑ y : Fin 5, fiveRadiiWeights y * fiveRadiiNodes y ^ (2 * x + 6)) :=
    Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
  rw [hpull_tail]
  ring

private lemma fiveRadii_geom_tail_le {A₁ B₁ A₂ B₂ e : ℝ}
    (hAB1 : A₁ ^ 2 + B₁ ^ 2 = 1) (hAB2 : A₂ ^ 2 + B₂ ^ 2 = 1)
    (he_pos : 0 < e) (he : ∀ j : Fin 5, e * fiveRadiiNodes j < 1) (M : ℕ) :
    let q := e * (6 / 5 : ℝ)
    let Wabs := ∑ j : Fin 5, |fiveRadiiWeights j|
    |∑ r ∈ Finset.range (M + 1),
      fiveRadiiCoeff A₁ B₁ A₂ B₂ r * e ^ (2 * r + 6) *
        (∑ j : Fin 5, fiveRadiiWeights j * fiveRadiiNodes j ^ (2 * r + 6))| ≤
      fiveRadiiMomentError e +
        ((1 / (32 * Real.pi)) * Wabs / (1 - q ^ 2)) * q ^ (2 * M + 6) := by
  intro q Wabs
  have hq_lt1 : q < 1 := by simpa [fiveRadiiNodes, q] using he 4
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have h1mq2 : 0 < 1 - q ^ 2 := by nlinarith
  have hp_pos : ∀ j : Fin 5, 0 < fiveRadiiNodes j := by
    intro j; fin_cases j <;> norm_num [fiveRadiiNodes]
  have hp_le : ∀ j : Fin 5, fiveRadiiNodes j ≤ 6 / 5 := by
    intro j; fin_cases j <;> norm_num [fiveRadiiNodes]
  have hzj_bounds : ∀ j : Fin 5, 0 ≤ e * fiveRadiiNodes j ∧ e * fiveRadiiNodes j ≤ q :=
    fun j => ⟨mul_nonneg he_pos.le (hp_pos j).le,
      mul_le_mul_of_nonneg_left (hp_le j) he_pos.le⟩
  have hstep1 :
      |∑ r ∈ Finset.range (M + 1),
        fiveRadiiCoeff A₁ B₁ A₂ B₂ r * e ^ (2 * r + 6) *
          (∑ j : Fin 5, fiveRadiiWeights j * fiveRadiiNodes j ^ (2 * r + 6))| ≤
        (1 / (32 * Real.pi)) *
          ∑ r ∈ Finset.range (M + 1),
            e ^ (2 * r + 6) *
              (∑ j : Fin 5, fiveRadiiWeights j * fiveRadiiNodes j ^ (2 * r + 6)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    have hμ_nn := fiveRadiiWeights_moment_nonneg (2 * r + 6)
    have he_pow_nn : 0 ≤ e ^ (2 * r + 6) := pow_nonneg he_pos.le _
    rw [abs_mul, abs_mul, abs_of_nonneg he_pow_nn, abs_of_nonneg hμ_nn]
    calc |fiveRadiiCoeff A₁ B₁ A₂ B₂ r| * e ^ (2 * r + 6) *
          (∑ j : Fin 5, fiveRadiiWeights j * fiveRadiiNodes j ^ (2 * r + 6))
        ≤ (1 / (32 * Real.pi)) * e ^ (2 * r + 6) *
          (∑ j : Fin 5, fiveRadiiWeights j * fiveRadiiNodes j ^ (2 * r + 6)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (abs_fiveRadiiCoeff_le hAB1 hAB2 r) he_pow_nn) hμ_nn
      _ = (1 / (32 * Real.pi)) *
          (e ^ (2 * r + 6) *
            (∑ j : Fin 5, fiveRadiiWeights j * fiveRadiiNodes j ^ (2 * r + 6))) := by ring
  have hz_ne1 : ∀ j : Fin 5, 1 - fiveRadiiNodes j * e ≠ 0 := by
    intro j; have := he j; linarith
  have hz_ne2 : ∀ j : Fin 5, 1 - fiveRadiiNodes j * (-e) ≠ 0 := by
    intro j; have := mul_pos (hp_pos j) he_pos; linarith
  have hpf_pos := fiveRadii_partial_fraction e hz_ne1
  have hpf_neg := fiveRadii_partial_fraction (-e) hz_ne2
  have hgeom_sum :
      (∑ r ∈ Finset.range (M + 1),
        e ^ (2 * r + 6) *
          (∑ j : Fin 5, fiveRadiiWeights j * fiveRadiiNodes j ^ (2 * r + 6))) =
        (32 * Real.pi) * fiveRadiiMomentError e -
          ∑ j : Fin 5,
            fiveRadiiWeights j *
              ((e * fiveRadiiNodes j) ^ (2 * (M + 1) + 6) /
                (1 - (e * fiveRadiiNodes j) ^ 2)) := by
    have hper_j : ∀ j : Fin 5,
        fiveRadiiWeights j *
          ((1 / (1 - e * fiveRadiiNodes j) + 1 / (1 + e * fiveRadiiNodes j)) / 2) =
        fiveRadiiWeights j +
          e ^ 2 * (fiveRadiiWeights j * fiveRadiiNodes j ^ 2) +
          e ^ 4 * (fiveRadiiWeights j * fiveRadiiNodes j ^ 4) +
          (∑ r ∈ Finset.range (M + 1),
            e ^ (2 * r + 6) * (fiveRadiiWeights j * fiveRadiiNodes j ^ (2 * r + 6))) +
          fiveRadiiWeights j *
            ((e * fiveRadiiNodes j) ^ (2 * (M + 1) + 6) /
              (1 - (e * fiveRadiiNodes j) ^ 2)) := by
      intro j
      have hzb := hzj_bounds j
      have h1mzj2 : 1 - (e * fiveRadiiNodes j) ^ 2 ≠ 0 := by
        have : (e * fiveRadiiNodes j) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ hzb.1 hzb.2 2
        linarith
      rw [geom_even_tail_eq (M + 1) h1mzj2]
      simp only [mul_add, Finset.mul_sum, mul_pow]
      have hsum_c :
          (∑ x ∈ Finset.range (M + 1),
            fiveRadiiWeights j * (e ^ (2 * x + 6) * fiveRadiiNodes j ^ (2 * x + 6))) =
          ∑ x ∈ Finset.range (M + 1),
            e ^ (2 * x + 6) * (fiveRadiiWeights j * fiveRadiiNodes j ^ (2 * x + 6)) :=
        Finset.sum_congr rfl fun x _ => by ring
      rw [hsum_c]
      ring
    have hsum_j :
        (∑ j : Fin 5,
          fiveRadiiWeights j *
            ((1 / (1 - e * fiveRadiiNodes j) + 1 / (1 + e * fiveRadiiNodes j)) / 2)) =
        ∑ j : Fin 5,
          (fiveRadiiWeights j +
            e ^ 2 * (fiveRadiiWeights j * fiveRadiiNodes j ^ 2) +
            e ^ 4 * (fiveRadiiWeights j * fiveRadiiNodes j ^ 4) +
            (∑ r ∈ Finset.range (M + 1),
              e ^ (2 * r + 6) * (fiveRadiiWeights j * fiveRadiiNodes j ^ (2 * r + 6))) +
            fiveRadiiWeights j *
              ((e * fiveRadiiNodes j) ^ (2 * (M + 1) + 6) /
                (1 - (e * fiveRadiiNodes j) ^ 2))) :=
      Finset.sum_congr rfl fun j _ => hper_j j
    have hlhs_pf :
        (∑ j : Fin 5,
          fiveRadiiWeights j *
            ((1 / (1 - e * fiveRadiiNodes j) + 1 / (1 + e * fiveRadiiNodes j)) / 2)) =
        1 + (32 * Real.pi) * fiveRadiiMomentError e := by
      have hsplit :
          (∑ j : Fin 5,
            fiveRadiiWeights j *
              ((1 / (1 - e * fiveRadiiNodes j) + 1 / (1 + e * fiveRadiiNodes j)) / 2)) =
          ((∑ j : Fin 5, fiveRadiiWeights j / (1 - fiveRadiiNodes j * e)) +
            (∑ j : Fin 5, fiveRadiiWeights j / (1 - fiveRadiiNodes j * (-e)))) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        have e1 : 1 - e * fiveRadiiNodes j = 1 - fiveRadiiNodes j * e := by ring
        have e2 : 1 + e * fiveRadiiNodes j = 1 - fiveRadiiNodes j * (-e) := by ring
        rw [e1, e2]; ring
      rw [hsplit, hpf_pos, hpf_neg]
      unfold fiveRadiiMomentError
      have hp1 : (∏ j : Fin 5, (1 - fiveRadiiNodes j * e)) =
          ∏ j : Fin 5, (1 - e * fiveRadiiNodes j) :=
        Finset.prod_congr rfl fun j _ => by ring
      have hp2 : (∏ j : Fin 5, (1 - fiveRadiiNodes j * (-e))) =
          ∏ j : Fin 5, (1 + e * fiveRadiiNodes j) :=
        Finset.prod_congr rfl fun j _ => by ring
      have he5 : (-e) ^ 5 = -(e ^ 5) := by ring
      rw [hp1, hp2, he5]
      have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi_ne]; ring
    rw [hlhs_pf] at hsum_j
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib] at hsum_j
    rw [← Finset.mul_sum, ← Finset.mul_sum,
      fiveRadiiWeights_moment_0, fiveRadiiWeights_moment_2,
      fiveRadiiWeights_moment_4, Finset.sum_comm] at hsum_j
    have hpull_e :
        (∑ x ∈ Finset.range (M + 1),
          ∑ y : Fin 5, e ^ (2 * x + 6) * (fiveRadiiWeights y * fiveRadiiNodes y ^ (2 * x + 6))) =
        ∑ x ∈ Finset.range (M + 1),
          e ^ (2 * x + 6) * (∑ y : Fin 5, fiveRadiiWeights y * fiveRadiiNodes y ^ (2 * x + 6)) :=
      Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    rw [hpull_e] at hsum_j
    linarith
  have hrem_geom :
      |-(∑ j : Fin 5,
        fiveRadiiWeights j *
          ((e * fiveRadiiNodes j) ^ (2 * (M + 1) + 6) /
            (1 - (e * fiveRadiiNodes j) ^ 2)))| ≤
        (Wabs / (1 - q ^ 2)) * q ^ (2 * M + 6) := by
    rw [abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hper : ∀ j : Fin 5,
        |fiveRadiiWeights j *
          ((e * fiveRadiiNodes j) ^ (2 * (M + 1) + 6) /
            (1 - (e * fiveRadiiNodes j) ^ 2))| ≤
          |fiveRadiiWeights j| * (q ^ (2 * M + 6) / (1 - q ^ 2)) := by
      intro j
      have hzb := hzj_bounds j
      have h1mzj2_ge : 1 - q ^ 2 ≤ 1 - (e * fiveRadiiNodes j) ^ 2 := by
        have : (e * fiveRadiiNodes j) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ hzb.1 hzb.2 2
        linarith
      have h1mzj2_pos : 0 < 1 - (e * fiveRadiiNodes j) ^ 2 := lt_of_lt_of_le h1mq2 h1mzj2_ge
      rw [abs_mul, abs_div, abs_of_nonneg (pow_nonneg hzb.1 _), abs_of_pos h1mzj2_pos]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hpow_le : (e * fiveRadiiNodes j) ^ (2 * (M + 1) + 6) ≤ q ^ (2 * M + 6) := by
        calc (e * fiveRadiiNodes j) ^ (2 * (M + 1) + 6)
            ≤ q ^ (2 * (M + 1) + 6) := pow_le_pow_left₀ hzb.1 hzb.2 _
          _ = q ^ (2 * M + 6) * q ^ 2 := by rw [← pow_add]; congr 1
          _ ≤ q ^ (2 * M + 6) * 1 :=
              mul_le_mul_of_nonneg_left (by nlinarith [hq0, hq_lt1]) (pow_nonneg hq0 _)
          _ = q ^ (2 * M + 6) := mul_one _
      calc (e * fiveRadiiNodes j) ^ (2 * (M + 1) + 6) / (1 - (e * fiveRadiiNodes j) ^ 2)
          ≤ q ^ (2 * M + 6) / (1 - (e * fiveRadiiNodes j) ^ 2) :=
            div_le_div_of_nonneg_right hpow_le h1mzj2_pos.le
        _ ≤ q ^ (2 * M + 6) / (1 - q ^ 2) :=
            div_le_div_of_nonneg_left (pow_nonneg hq0 _) h1mq2 h1mzj2_ge
    calc ∑ j : Fin 5, _
        ≤ ∑ j : Fin 5, |fiveRadiiWeights j| * (q ^ (2 * M + 6) / (1 - q ^ 2)) :=
          Finset.sum_le_sum fun j _ => hper j
      _ = Wabs * (q ^ (2 * M + 6) / (1 - q ^ 2)) := by rw [← Finset.sum_mul]
      _ = (Wabs / (1 - q ^ 2)) * q ^ (2 * M + 6) := by ring
  refine hstep1.trans ?_
  rw [hgeom_sum]
  have hsub_le :
      (32 * Real.pi) * fiveRadiiMomentError e -
        (∑ j : Fin 5,
          fiveRadiiWeights j *
            ((e * fiveRadiiNodes j) ^ (2 * (M + 1) + 6) /
              (1 - (e * fiveRadiiNodes j) ^ 2))) ≤
      (32 * Real.pi) * fiveRadiiMomentError e +
        (Wabs / (1 - q ^ 2)) * q ^ (2 * M + 6) := by
    have := (le_abs_self (-(∑ j : Fin 5,
        fiveRadiiWeights j *
          ((e * fiveRadiiNodes j) ^ (2 * (M + 1) + 6) /
            (1 - (e * fiveRadiiNodes j) ^ 2))))).trans hrem_geom
    linarith
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  calc (1 / (32 * Real.pi)) * _
      ≤ (1 / (32 * Real.pi)) *
          ((32 * Real.pi) * fiveRadiiMomentError e +
            (Wabs / (1 - q ^ 2)) * q ^ (2 * M + 6)) :=
        mul_le_mul_of_nonneg_left hsub_le (by positivity)
    _ = fiveRadiiMomentError e +
          ((1 / (32 * Real.pi)) * Wabs / (1 - q ^ 2)) * q ^ (2 * M + 6) := by
        field_simp [hpi_ne]

/-- Five-radius 4th-order moment cancellation bound for any `LocalSlot` `S` satisfying
`∀ j : Fin 5, S.edgeDist * fiveRadiiNodes j < 1`. -/
theorem LocalSlot.fiveRadii_wedge_abs_le (S : LocalSlot)
    (he : ∀ j : Fin 5, S.edgeDist * fiveRadiiNodes j < 1) :
    |(∑ j : Fin 5, fiveRadiiWeights j *
        ballFraction (S.mulOffset (fiveRadiiNodes j)).toSet) - dihedralAlpha| ≤
      fiveRadiiMomentError S.edgeDist := by
  have he0_lt1 : S.edgeDist < 1 := by
    have h0 := he 0
    simp only [fiveRadiiNodes, mul_one] at h0
    exact h0
  cases S with
  | empty =>
      dsimp [LocalSlot.edgeDist] at he0_lt1; norm_num at he0_lt1
  | cap _ _ _ =>
      dsimp [LocalSlot.edgeDist] at he0_lt1; norm_num at he0_lt1
  | wedge n₁ n₂ hpair a₁ a₂ =>
      dsimp [LocalSlot.edgeDist, LocalSlot.mulOffset, LocalSlot.toSet] at he ⊢
      set e := wedgeEdgeDist a₁ a₂
      have he_nn : 0 ≤ e := wedgeEdgeDist_nonneg a₁ a₂
      rcases eq_or_lt_of_le he_nn with he_zero | he_pos
      · have ha1 : a₁ = 0 := by
          have h1 : |a₁| ≤ e := abs_le_wedgeEdgeDist_left a₁ a₂
          rw [← he_zero] at h1; exact abs_nonpos_iff.mp h1
        have ha2 : a₂ = 0 := by
          have h2 : |a₂| ≤ e := abs_le_wedgeEdgeDist_right a₁ a₂
          rw [← he_zero] at h2; exact abs_nonpos_iff.mp h2
        rw [ha1, ha2]
        simp only [mul_zero, ballFraction_openWedge_zero hpair, ← Finset.sum_mul,
          fiveRadiiWeights_moment_0, one_mul, sub_self, abs_zero]
        unfold fiveRadiiMomentError
        rw [← he_zero]
        norm_num
      · set A₁ := a₁ / e
        set B₁ := wedgeTangentialOffset a₁ a₂ / e
        set A₂ := a₂ / e
        set B₂ := wedgeTangentialOffset a₂ a₁ / e
        have hAB1 : A₁ ^ 2 + B₁ ^ 2 = 1 := by
          dsimp only [A₁, B₁]; rw [div_pow, div_pow, ← add_div, sq_add_wedgeTangentialOffset_sq]
          exact div_self (pow_ne_zero 2 he_pos.ne')
        have hAB2 : A₂ ^ 2 + B₂ ^ 2 = 1 := by
          dsimp only [A₂, B₂]; rw [div_pow, div_pow, ← add_div, sq_add_wedgeTangentialOffset_sq,
            wedgeEdgeDist_symm]
          exact div_self (pow_ne_zero 2 he_pos.ne')
        have ha1_eq : a₁ = e * A₁ := by dsimp only [A₁]; rw [mul_div_cancel₀ _ he_pos.ne']
        have ha2_eq : a₂ = e * A₂ := by dsimp only [A₂]; rw [mul_div_cancel₀ _ he_pos.ne']
        have hA_unit_e : wedgeEdgeDist A₁ A₂ = 1 := by
          dsimp only [A₁, A₂]; rw [wedgeEdgeDist_div a₁ a₂ he_pos, div_self he_pos.ne']
        have hB1_off : wedgeTangentialOffset A₁ A₂ = B₁ := by
          dsimp only [A₁, A₂, B₁]; unfold wedgeTangentialOffset
          have hσ := dihedralSigma_pos
          field_simp [he_pos.ne', hσ.ne']
        have hB2_off : wedgeTangentialOffset A₂ A₁ = B₂ := by
          dsimp only [A₁, A₂, B₂]; unfold wedgeTangentialOffset
          have hσ := dihedralSigma_pos
          field_simp [he_pos.ne', hσ.ne']
        let q : ℝ := e * (6 / 5 : ℝ)
        have hq_lt1 : q < 1 := by simpa [fiveRadiiNodes, q] using he 4
        have hq0 : 0 ≤ q := by dsimp [q]; positivity
        have hp_pos : ∀ j : Fin 5, 0 < fiveRadiiNodes j := by
          intro j; fin_cases j <;> norm_num [fiveRadiiNodes]
        have hp_le : ∀ j : Fin 5, fiveRadiiNodes j ≤ 6 / 5 := by
          intro j; fin_cases j <;> norm_num [fiveRadiiNodes]
        have hzj_bounds : ∀ j : Fin 5, 0 ≤ e * fiveRadiiNodes j ∧ e * fiveRadiiNodes j ≤ q :=
          fun j => ⟨mul_nonneg he_pos.le (hp_pos j).le,
            mul_le_mul_of_nonneg_left (hp_le j) he_pos.le⟩
        let g : ℝ → ℝ := fun z => ballFraction (openWedge n₁ n₂ (z * A₁) (z * A₂))
        have hg_eval : ∀ j : Fin 5,
            ballFraction (openWedge n₁ n₂ (fiveRadiiNodes j * a₁) (fiveRadiiNodes j * a₂)) =
              g (e * fiveRadiiNodes j) := by
          intro j
          dsimp [g]
          rw [ha1_eq, ha2_eq]
          congr 2 <;> ring
        have hg_decomp : ∀ z : ℝ, 0 ≤ z → z ≤ q →
            g z = dihedralAlpha +
              (3 / 8 : ℝ) * ((A₁ + A₂) * z - (A₁ ^ 3 + A₂ ^ 3) / 3 * z ^ 3) +
              (3 / (4 * Real.pi)) *
                ((∫ t in (0 : ℝ)..z, A₁ * HActual A₁ B₁ t) +
                  (∫ t in (0 : ℝ)..z, A₂ * HActual A₂ B₂ t)) := by
          intro z hz0 hzq
          have hz1 : z < 1 := lt_of_le_of_lt hzq hq_lt1
          have hg0 : g 0 = dihedralAlpha := by
            dsimp [g]; simp only [zero_mul]; exact ballFraction_openWedge_zero hpair
          have hderiv_g : ∀ t ∈ uIcc (0 : ℝ) z, HasDerivAt g (wedgeDeriv1 A₁ A₂ t) t := by
            intro t ht
            rw [uIcc_of_le hz0] at ht
            have ht_e : |t * wedgeEdgeDist A₁ A₂| < 1 := by
              rw [hA_unit_e, mul_one, abs_of_nonneg ht.1]
              exact lt_of_le_of_lt ht.2 hz1
            exact hasDerivAt_wedgeScaleFn hpair A₁ A₂ ht_e
          have hint_g : IntervalIntegrable (wedgeDeriv1 A₁ A₂) volume 0 z := by
            apply ContinuousOn.intervalIntegrable
            rw [uIcc_of_le hz0]
            intro t ht
            have ht_e : |t * wedgeEdgeDist A₁ A₂| < 1 := by
              rw [hA_unit_e, mul_one, abs_of_nonneg ht.1]
              exact lt_of_le_of_lt ht.2 hz1
            exact (hasDerivAt_wedgeDeriv1 A₁ A₂ ht_e).continuousAt.continuousWithinAt
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_g hint_g
          rw [hg0] at hftc
          have hint_H1 : IntervalIntegrable (fun t => A₁ * HActual A₁ B₁ t) volume 0 z := by
            apply ContinuousOn.intervalIntegrable
            rw [uIcc_of_le hz0]
            intro t ht
            have ht_abs : |t| < 1 := by rw [abs_of_nonneg ht.1]; exact lt_of_le_of_lt ht.2 hz1
            exact ((hasDerivAt_HActual hAB1 ht_abs).continuousAt.const_mul A₁).continuousWithinAt
          have hint_H2 : IntervalIntegrable (fun t => A₂ * HActual A₂ B₂ t) volume 0 z := by
            apply ContinuousOn.intervalIntegrable
            rw [uIcc_of_le hz0]
            intro t ht
            have ht_abs : |t| < 1 := by rw [abs_of_nonneg ht.1]; exact lt_of_le_of_lt ht.2 hz1
            exact ((hasDerivAt_HActual hAB2 ht_abs).continuousAt.const_mul A₂).continuousWithinAt
          let poly3 : ℝ → ℝ := fun s =>
            (Real.pi / 2) * ((A₁ + A₂) * s - (A₁ ^ 3 + A₂ ^ 3) / 3 * s ^ 3)
          let poly3' : ℝ → ℝ := fun t =>
            (Real.pi / 2) * (A₁ - A₁ ^ 3 * t ^ 2) + (Real.pi / 2) * (A₂ - A₂ ^ 3 * t ^ 2)
          have hd_poly3 : ∀ t : ℝ, HasDerivAt poly3 (poly3' t) t := by
            intro t
            have h1 : HasDerivAt (fun s : ℝ => (A₁ + A₂) * s) (A₁ + A₂) t := by
              simpa using (hasDerivAt_id t).const_mul (A₁ + A₂)
            have h2 : HasDerivAt (fun s : ℝ => ((A₁ ^ 3 + A₂ ^ 3) / 3) * s ^ 3)
                ((A₁ ^ 3 + A₂ ^ 3) * t ^ 2) t := by
              refine ((hasDerivAt_pow 3 t).const_mul ((A₁ ^ 3 + A₂ ^ 3) / 3)).congr_deriv ?_
              push_cast; ring
            have h3 : HasDerivAt poly3 ((Real.pi / 2) * ((A₁ + A₂) - (A₁ ^ 3 + A₂ ^ 3) * t ^ 2)) t :=
              (h1.sub h2).const_mul (Real.pi / 2)
            refine h3.congr_deriv ?_
            dsimp [poly3']; ring
          have hint_poly3 : IntervalIntegrable poly3' volume 0 z :=
            ContinuousOn.intervalIntegrable (by dsimp [poly3']; fun_prop)
          have hpoly_int : ∫ t in (0 : ℝ)..z, poly3' t = poly3 z := by
            have hp := intervalIntegral.integral_eq_sub_of_hasDerivAt
              (fun t _ => hd_poly3 t) hint_poly3
            have hp0 : poly3 0 = 0 := by dsimp [poly3]; ring
            rw [hp0, sub_zero] at hp
            exact hp
          have hcongr :
              ∫ t in (0 : ℝ)..z, wedgeDeriv1 A₁ A₂ t =
                (3 / (4 * Real.pi)) *
                  ((∫ t in (0 : ℝ)..z, poly3' t) +
                    ((∫ t in (0 : ℝ)..z, A₁ * HActual A₁ B₁ t) +
                      (∫ t in (0 : ℝ)..z, A₂ * HActual A₂ B₂ t))) := by
            rw [← intervalIntegral.integral_add hint_H1 hint_H2,
              ← intervalIntegral.integral_add hint_poly3 (hint_H1.add hint_H2),
              ← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun t ht => ?_
            rw [uIcc_of_le hz0] at ht
            have ht_abs : |t| < 1 := by rw [abs_of_nonneg ht.1]; exact lt_of_le_of_lt ht.2 hz1
            unfold wedgeDeriv1
            rw [hB1_off, hB2_off, wedgeFaceDeriv1_eq_cubic_add_HActual hAB1 ht_abs,
              wedgeFaceDeriv1_eq_cubic_add_HActual hAB2 ht_abs]
            dsimp [poly3']
            ring
          rw [hpoly_int] at hcongr
          have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
          have hsimp_poly :
              (3 / (4 * Real.pi)) * poly3 z =
                (3 / 8 : ℝ) * ((A₁ + A₂) * z - (A₁ ^ 3 + A₂ ^ 3) / 3 * z ^ 3) := by
            dsimp [poly3]; field_simp [hpi_ne]; ring
          linarith
        let Wabs : ℝ := ∑ j : Fin 5, |fiveRadiiWeights j|
        let C_const : ℝ :=
          (3 / (4 * Real.pi)) * Wabs * (8 / (1 - q ^ 2) ^ 3) +
            (1 / (32 * Real.pi)) * Wabs / (1 - q ^ 2)
        have hfor_M : ∀ M : ℕ,
            |(∑ j : Fin 5, fiveRadiiWeights j * g (e * fiveRadiiNodes j)) - dihedralAlpha| ≤
              fiveRadiiMomentError e + C_const * q ^ (2 * M + 6) := by
          intro M
          let Pfun : Fin 5 → ℝ := fun j =>
            dihedralAlpha +
              (3 / 8 : ℝ) * ((A₁ + A₂) * (e * fiveRadiiNodes j) -
                (A₁ ^ 3 + A₂ ^ 3) / 3 * (e * fiveRadiiNodes j) ^ 3) +
              (3 / (4 * Real.pi)) *
                (FPoly A₁ B₁ (M + 2) (e * fiveRadiiNodes j) +
                  FPoly A₂ B₂ (M + 2) (e * fiveRadiiNodes j))
          have hdiff_g_poly :
              |(∑ j : Fin 5, fiveRadiiWeights j * g (e * fiveRadiiNodes j)) -
                (∑ j : Fin 5, fiveRadiiWeights j * Pfun j)| ≤
                (3 / (4 * Real.pi)) * Wabs * (8 / (1 - q ^ 2) ^ 3) * q ^ (2 * M + 6) := by
            rw [← Finset.sum_sub_distrib]
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            have hterm : ∀ j : Fin 5,
                |fiveRadiiWeights j * g (e * fiveRadiiNodes j) - fiveRadiiWeights j * Pfun j| ≤
                  |fiveRadiiWeights j| *
                    ((3 / (4 * Real.pi)) * (8 / (1 - q ^ 2) ^ 3) * q ^ (2 * M + 6)) := by
              intro j
              have hzb := hzj_bounds j
              dsimp only [Pfun]
              rw [hg_decomp (e * fiveRadiiNodes j) hzb.1 hzb.2, ← mul_sub, abs_mul]
              have hinner :
                  (dihedralAlpha +
                      (3 / 8 : ℝ) * ((A₁ + A₂) * (e * fiveRadiiNodes j) -
                        (A₁ ^ 3 + A₂ ^ 3) / 3 * (e * fiveRadiiNodes j) ^ 3) +
                      (3 / (4 * Real.pi)) *
                        ((∫ t in (0 : ℝ)..(e * fiveRadiiNodes j), A₁ * HActual A₁ B₁ t) +
                          (∫ t in (0 : ℝ)..(e * fiveRadiiNodes j), A₂ * HActual A₂ B₂ t))) -
                    (dihedralAlpha +
                      (3 / 8 : ℝ) * ((A₁ + A₂) * (e * fiveRadiiNodes j) -
                        (A₁ ^ 3 + A₂ ^ 3) / 3 * (e * fiveRadiiNodes j) ^ 3) +
                      (3 / (4 * Real.pi)) *
                        (FPoly A₁ B₁ (M + 2) (e * fiveRadiiNodes j) +
                          FPoly A₂ B₂ (M + 2) (e * fiveRadiiNodes j))) =
                  -(3 / (4 * Real.pi)) *
                    ((FPoly A₁ B₁ (M + 1 + 1) (e * fiveRadiiNodes j) -
                        ∫ t in (0 : ℝ)..(e * fiveRadiiNodes j), A₁ * HActual A₁ B₁ t) +
                      (FPoly A₂ B₂ (M + 1 + 1) (e * fiveRadiiNodes j) -
                        ∫ t in (0 : ℝ)..(e * fiveRadiiNodes j), A₂ * HActual A₂ B₂ t)) := by
                ring
              rw [hinner, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 3 / (4 * Real.pi))]
              have hb1 := abs_FPoly_sub_integral_HActual_le hAB1 hzb.1 hzb.2 hq_lt1 (M + 1)
              have hb2 := abs_FPoly_sub_integral_HActual_le hAB2 hzb.1 hzb.2 hq_lt1 (M + 1)
              have hp6 : 2 * (M + 1) + 4 = 2 * M + 6 := by omega
              rw [hp6] at hb1 hb2
              have hsum_b :
                  |(FPoly A₁ B₁ (M + 1 + 1) (e * fiveRadiiNodes j) -
                      ∫ t in (0 : ℝ)..(e * fiveRadiiNodes j), A₁ * HActual A₁ B₁ t) +
                    (FPoly A₂ B₂ (M + 1 + 1) (e * fiveRadiiNodes j) -
                      ∫ t in (0 : ℝ)..(e * fiveRadiiNodes j), A₂ * HActual A₂ B₂ t)| ≤
                  (8 / (1 - q ^ 2) ^ 3) * q ^ (2 * M + 6) := by
                refine (abs_add_le _ _).trans ?_
                have : (4 / (1 - q ^ 2) ^ 3) * q ^ (2 * M + 6) +
                    (4 / (1 - q ^ 2) ^ 3) * q ^ (2 * M + 6) =
                    (8 / (1 - q ^ 2) ^ 3) * q ^ (2 * M + 6) := by ring
                linarith
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              calc (3 / (4 * Real.pi)) * _
                  ≤ (3 / (4 * Real.pi)) * ((8 / (1 - q ^ 2) ^ 3) * q ^ (2 * M + 6)) :=
                    mul_le_mul_of_nonneg_left hsum_b (by positivity)
                _ = (3 / (4 * Real.pi)) * (8 / (1 - q ^ 2) ^ 3) * q ^ (2 * M + 6) := by ring
            calc ∑ j : Fin 5, _
                ≤ ∑ j : Fin 5, |fiveRadiiWeights j| *
                    ((3 / (4 * Real.pi)) * (8 / (1 - q ^ 2) ^ 3) * q ^ (2 * M + 6)) :=
                  Finset.sum_le_sum fun j _ => hterm j
              _ = Wabs * ((3 / (4 * Real.pi)) * (8 / (1 - q ^ 2) ^ 3) * q ^ (2 * M + 6)) := by
                  rw [← Finset.sum_mul]
              _ = (3 / (4 * Real.pi)) * Wabs * (8 / (1 - q ^ 2) ^ 3) * q ^ (2 * M + 6) := by ring
          have hpoly_moment :
              (∑ j : Fin 5, fiveRadiiWeights j * Pfun j) - dihedralAlpha =
                ∑ r ∈ Finset.range (M + 1),
                  fiveRadiiCoeff A₁ B₁ A₂ B₂ r * e ^ (2 * r + 6) *
                    (∑ j : Fin 5, fiveRadiiWeights j * fiveRadiiNodes j ^ (2 * r + 6)) :=
            fiveRadii_poly_moment_eq A₁ B₁ A₂ B₂ e M
          have hpoly_tail := fiveRadii_geom_tail_le hAB1 hAB2 he_pos he M
          have hsplit_main :
              (∑ j : Fin 5, fiveRadiiWeights j * g (e * fiveRadiiNodes j)) - dihedralAlpha =
                ((∑ j : Fin 5, fiveRadiiWeights j * g (e * fiveRadiiNodes j)) -
                  (∑ j : Fin 5, fiveRadiiWeights j * Pfun j)) +
                ((∑ j : Fin 5, fiveRadiiWeights j * Pfun j) - dihedralAlpha) := by
            ring
          rw [hsplit_main]
          refine (abs_add_le _ _).trans ?_
          rw [hpoly_moment]
          have hC_eq :
              (3 / (4 * Real.pi)) * Wabs * (8 / (1 - q ^ 2) ^ 3) * q ^ (2 * M + 6) +
                (fiveRadiiMomentError e +
                  ((1 / (32 * Real.pi)) * Wabs / (1 - q ^ 2)) * q ^ (2 * M + 6)) =
                fiveRadiiMomentError e + C_const * q ^ (2 * M + 6) := by
            dsimp [C_const]; ring
          linarith
        have hsum_eval :
            (∑ j : Fin 5, fiveRadiiWeights j *
              ballFraction (openWedge n₁ n₂ (fiveRadiiNodes j * a₁) (fiveRadiiNodes j * a₂))) =
            ∑ j : Fin 5, fiveRadiiWeights j * g (e * fiveRadiiNodes j) :=
          Finset.sum_congr rfl fun j _ => by rw [hg_eval j]
        rw [hsum_eval]
        have hq2_lt1 : q ^ 2 < 1 := by nlinarith
        have hq2_nn : 0 ≤ q ^ 2 := sq_nonneg q
        have htend_pow : Tendsto (fun M : ℕ => q ^ (2 * M + 6)) atTop (nhds 0) := by
          have heq_pow : (fun M : ℕ => q ^ (2 * M + 6)) =
              fun M : ℕ => q ^ 6 * (q ^ 2) ^ M := by
            ext M; rw [← pow_mul, ← pow_add]; congr 1; omega
          rw [heq_pow]
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq2_nn hq2_lt1).const_mul (q ^ 6)
        have htend_rhs :
            Tendsto (fun M : ℕ => fiveRadiiMomentError e + C_const * q ^ (2 * M + 6))
              atTop (nhds (fiveRadiiMomentError e)) := by
          simpa using (htend_pow.const_mul C_const).const_add (fiveRadiiMomentError e)
        exact ge_of_tendsto htend_rhs (Filter.Eventually.of_forall hfor_M)

end TruthMines.Results.TetrahedronPackingDensity
