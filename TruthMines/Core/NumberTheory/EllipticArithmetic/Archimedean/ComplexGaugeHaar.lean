/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean.ComplexGaugeCharts
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.RingTheory.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Complex elliptic Haar measure and the complex local period

The native translation Jacobian preserves the affine-sheet differential
density, and the finite exceptional fibres are null. A compact chart with
strictly positive finite mass gives the Haar property. The total mass is
the complex period in the `|ω ∧ ω̄|` convention, without the further factor of
two used by Dokchitser--Dokchitser.
-/

@[expose] public section

set_option autoImplicit false

open Polynomial WeierstrassCurve MeasureTheory Set
open TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction
open scoped Classical Topology ENNReal

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean

noncomputable section

private abbrev den (W : WeierstrassCurve ℂ) (x y : ℂ) : ℂ := affineGradientY W x y

/-- Determinant of left complex multiplication on the real plane. -/
theorem realDet_complexMulLeft (a : ℂ) :
    (ContinuousLinearMap.mulLeftRight ℝ ℂ a 1).det = ‖a‖ ^ 2 := by
  change LinearMap.det (ContinuousLinearMap.mulLeftRight ℝ ℂ a 1 : ℂ →ₗ[ℝ] ℂ) = ‖a‖ ^ 2
  have he : (ContinuousLinearMap.mulLeftRight ℝ ℂ a 1 : ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ a := by
    ext z
    simp
  rw [he, ← Algebra.norm_apply, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]

/-- The real two-dimensional Jacobian of a complex derivative is its squared norm. -/
private theorem complexJacobian {f : ℂ → ℂ} {d z : ℂ} (h : HasDerivAt f d z) :
    HasFDerivAt f (((1 : ℂ →L[ℂ] ℂ).smulRight d).restrictScalars ℝ) z ∧
      (↑(((1 : ℂ →L[ℂ] ℂ).smulRight d).restrictScalars ℝ) : ℂ →ₗ[ℝ] ℂ).det = ‖d‖ ^ 2 := by
  refine ⟨h.hasFDerivAt.restrictScalars ℝ, ?_⟩
  have he : (↑(((1 : ℂ →L[ℂ] ℂ).smulRight d).restrictScalars ℝ) : ℂ →ₗ[ℝ] ℂ) =
      (ContinuousLinearMap.mulLeftRight ℝ ℂ d 1 : ℂ →ₗ[ℝ] ℂ) := by
    ext u
    simp [mul_comm]
  rw [he]
  exact realDet_complexMulLeft d

private theorem complexGaugeDensity_measurable (W : WeierstrassCurve ℂ) :
    Measurable (complexGaugeDensity W) :=
  measurable_const.mul W.Ψ₂Sq.continuous.measurable.norm.inv.ennreal_ofReal

private theorem complexGaugeMeasure_compactified_preimage (W : WeierstrassCurve ℂ) [W.IsElliptic]
    (s : Set ℂ) :
    letI : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
    ∀ (_ : MeasurableSet ((nativePointCompactifiedX W) ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' s))),
      complexGaugeMeasure W ((nativePointCompactifiedX W) ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' s)) =
        2 * complexGaugeXMeasure W s := by
  let : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
  intro hs
  have H (e : ℂ) (he : e^2=1) :
      complexGaugeBranch W e he ⁻¹' ((nativePointCompactifiedX W) ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' s)) = s := by
    ext x
    change (x : OnePoint ℂ) ∈ ((↑) : ℂ → OnePoint ℂ) '' s ↔ x ∈ s
    constructor
    · rintro ⟨y, hy, hxy⟩
      exact (OnePoint.coe_injective hxy) ▸ hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  rw [complexGaugeMeasure_apply W hs, H, H, two_mul]

private theorem complexGaugeXMeasure_finite_ball_away_roots (W : WeierstrassCurve ℂ)
    {z : ℂ} {r c : ℝ} (hc : 0 < c)
    (hB : ∀ x ∈ Metric.closedBall z r, c < ‖W.Ψ₂Sq.eval x‖) :
    complexGaugeXMeasure W (Metric.closedBall z r) < ∞ := by
  let B := Metric.closedBall z r
  let w : ℝ≥0∞ := 2 * ENNReal.ofReal c⁻¹
  have hw : w < ∞ := ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top
  have hBfin := (isCompact_closedBall z r).measure_lt_top (μ := (volume : Measure ℂ))
  rw [complexGaugeXMeasure, withDensity_apply _ measurableSet_closedBall]
  calc
    _ ≤ ∫⁻ x in B, w := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℂ)) measurableSet_closedBall] with x hx
      have hb : ‖W.Ψ₂Sq.eval x‖⁻¹ ≤ c⁻¹ := by
        simpa only [one_div] using one_div_le_one_div_of_le hc (hB x hx).le
      change 2 * ENNReal.ofReal ‖W.Ψ₂Sq.eval x‖⁻¹ ≤ 2 * ENNReal.ofReal c⁻¹
      gcongr
    _ = w * (volume : Measure ℂ) B := by rw [lintegral_const, Measure.restrict_apply_univ]
    _ < ∞ := ENNReal.mul_lt_top hw hBfin

private theorem complexGaugeXMeasure_pos_ball_away_roots (W : WeierstrassCurve ℂ)
    {z : ℂ} {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hB : ∀ x ∈ Metric.closedBall z r, c < ‖W.Ψ₂Sq.eval x‖) :
    0 < complexGaugeXMeasure W (Metric.closedBall z r) := by
  let B := Metric.closedBall z r
  have hU : (interior B).Nonempty := by
    refine ⟨z, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball ?_⟩
    exact Metric.mem_ball_self hr
  have hS : B ⊆ Function.support (complexGaugeDensity W) := by
    intro x hx
    change complexGaugeDensity W x ≠ 0
    unfold complexGaugeDensity
    exact mul_ne_zero (by norm_num) (ENNReal.ofReal_pos.2 (inv_pos.2 (hc.trans (hB x hx)))).ne'
  rw [complexGaugeXMeasure, withDensity_apply _ measurableSet_closedBall,
    setLIntegral_pos_iff (complexGaugeDensity_measurable W)]
  change 0 < (volume : Measure ℂ) (Function.support (complexGaugeDensity W) ∩ B)
  rw [inter_eq_right.mpr hS]
  exact Measure.measure_pos_of_nonempty_interior (volume : Measure ℂ) hU

private theorem complexGaugeMeasure_has_compact_witness (W : WeierstrassCurve ℂ) [W.IsElliptic] :
    letI : TopologicalSpace W.toAffine.Point := nativePointAffineCompactificationTopology W
    ∃ K : Set W.toAffine.Point, IsCompact K ∧ (interior K).Nonempty ∧
      0 < complexGaugeMeasure W K ∧ complexGaugeMeasure W K < ∞ := by
  let G := W.toAffine.Point
  let : TopologicalSpace G := nativePointAffineCompactificationTopology W
  let : MeasurableSpace G := nativePointAmbientBorel W
  let : T2Space G := nativePointAffineCompactification_t2Space W
  let : CompactSpace G := nativePointAffineCompactification_compactSpace W
  let : BorelSpace G := ⟨nativePointAmbientBorel_eq_borel_compactification W⟩
  obtain ⟨z, hz⟩ : ∃ z : ℂ, W.Ψ₂Sq.eval z ≠ 0 := by
    by_contra! h
    apply W.Ψ₂Sq_ne_zero (by norm_num)
    apply Polynomial.funext
    intro z
    simp [h z]
  let c : ℝ := ‖W.Ψ₂Sq.eval z‖ / 2
  have hzpos : 0 < ‖W.Ψ₂Sq.eval z‖ := norm_pos_iff.mpr hz
  have hc : 0 < c := half_pos hzpos
  have hs : IsOpen {x : ℂ | c < ‖W.Ψ₂Sq.eval x‖} :=
    isOpen_lt continuous_const W.Ψ₂Sq.continuous.norm
  obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.1 hs z (half_lt_self hzpos)
  let B := Metric.closedBall z (r/2)
  let f := nativePointCompactifiedX W
  let coe : ℂ → OnePoint ℂ := fun x ↦ x
  let K : Set G := f ⁻¹' (coe '' B)
  have hf : Continuous f := nativePointCompactifiedX_continuous W
  have hk0 : IsCompact (coe '' B) := (isCompact_closedBall z (r/2)).image OnePoint.continuous_coe
  have hK : IsCompact K := (hk0.isClosed.preimage hf).isCompact
  have hR : ∀ x ∈ B, c < ‖W.Ψ₂Sq.eval x‖ := by
    intro x h
    exact hB (Metric.closedBall_subset_ball (half_lt_self hr) h)
  have hu : (interior K).Nonempty := by
    let U : Set G := f ⁻¹' (coe '' Metric.ball z (r/2))
    have huopen : IsOpen U :=
      (OnePoint.isOpenMap_coe _ Metric.isOpen_ball).preimage hf
    have hsub : U ⊆ K := preimage_mono (image_mono Metric.ball_subset_closedBall)
    let Q := complexGaugeBranch W 1 (by norm_num) z
    have hQ : Q ∈ U := by
      change (z : OnePoint ℂ) ∈ coe '' Metric.ball z (r/2)
      exact ⟨z, Metric.mem_ball_self (half_pos hr), rfl⟩
    exact ⟨Q, interior_maximal hsub huopen hQ⟩
  have hmass : complexGaugeMeasure W K = 2 * complexGaugeXMeasure W B :=
    complexGaugeMeasure_compactified_preimage W B hK.measurableSet
  refine ⟨K, hK, hu, ?_, ?_⟩
  · rw [hmass]
    exact ENNReal.mul_pos (by norm_num) (complexGaugeXMeasure_pos_ball_away_roots W (half_pos hr) hc hR).ne'
  · rw [hmass]
    exact ENNReal.mul_lt_top (by norm_num) (complexGaugeXMeasure_finite_ball_away_roots W hc hR)

private def complexBranchShiftX (W : WeierstrassCurve ℂ) (i : Bool) (e r s x : ℂ) : ℂ :=
  W.toAffine.addX x r ((complexGaugeBranchY W i e x-s)/(x-r))

private def complexBranchShiftY (W : WeierstrassCurve ℂ) (i : Bool) (e r s x : ℂ) : ℂ :=
  W.toAffine.addY x r (complexGaugeBranchY W i e x) ((complexGaugeBranchY W i e x-s)/(x-r))

private theorem complexBranch_coord_shift (W : WeierstrassCurve ℂ) [W.IsElliptic]
    (i : Bool) (e : ℂ) (he : e^2=1) {r s x : ℂ} (hR : W.toAffine.Nonsingular r s)
    (hi : complexPatchIndex W x = i) (hx : x ≠ r) :
    nativePointAffineBorelCoordinates W (complexGaugeBranch W e he x + .some r s hR) =
      Sum.inr (complexBranchShiftX W i e r s x, complexBranchShiftY W i e r s x) := by
  simp only [complexGaugeBranch, hi]
  rw [Affine.Point.add_some (fun h ↦ hx h.1)]
  simp [nativePointAffineBorelCoordinates, complexBranchShiftX, complexBranchShiftY, Affine.slope_of_X_ne hx]

private theorem complexGaugeDensity_of_equation (W : WeierstrassCurve ℂ) {x y : ℂ}
    (h : W.toAffine.Equation x y) :
    complexGaugeDensity W x = 2 * ENNReal.ofReal ((‖den W x y‖^2)⁻¹) := by
  rw [complexGaugeDensity, ← nativeAffineDen_sq_eq_twoDivision W h, norm_pow]

private theorem complexJacobian_weight_cancel {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ENNReal.ofReal (‖b/a‖^2) * (2 * ENNReal.ofReal ((‖b‖^2)⁻¹)) =
      2 * ENNReal.ofReal ((‖a‖^2)⁻¹) := by
  rw [mul_left_comm, ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 2
  rw [norm_div, div_pow]
  field_simp [norm_ne_zero_iff.mpr ha, norm_ne_zero_iff.mpr hb]

/-- Change of variables on a measurable piece with fixed source branch and chosen
analytic cut, and with a fixed target branch. -/
private theorem complexBranchTranslationArea (W : WeierstrassCurve ℂ) [W.IsElliptic]
    (i : Bool) (e t : ℂ) (he : e^2=1) (ht : t^2=1) {r s : ℂ} (hR : W.toAffine.Nonsingular r s)
    {A : Set ℂ} (hA : MeasurableSet A)
    (hreg : ∀ x ∈ A, complexPatchIndex W x = i ∧ W.Ψ₂Sq.eval x ≠ 0 ∧ x ≠ r ∧
      W.Ψ₂Sq.eval (complexBranchShiftX W i e r s x) ≠ 0)
    (hmatch : ∀ x ∈ A, complexGaugeBranch W e he x + .some r s hR =
      complexGaugeBranch W t ht (complexBranchShiftX W i e r s x)) :
    MeasurableSet (complexBranchShiftX W i e r s '' A) ∧
      ((∫⁻ y in complexBranchShiftX W i e r s '' A, complexGaugeDensity W y) =
        ∫⁻ x in A, complexGaugeDensity W x) := by
  let u := complexBranchShiftX W i e r s
  let v := complexBranchShiftY W i e r s
  let d (x : ℂ) := den W (u x) (v x) / den W x (complexGaugeBranchY W i e x)
  let D (x : ℂ) := ((1 : ℂ →L[ℂ] ℂ).smulRight (d x)).restrictScalars ℝ
  have hD (x : ℂ) (hx : x ∈ A) : HasDerivAt u (d x) x := by
    have hcut := complexPatchIndex_mem W (hreg x hx).2.1
    rw [(hreg x hx).1] at hcut
    exact complexGaugeTranslateX_hasDerivAt W he hcut hR.1 (hreg x hx).2.2.1
  have hder (x : ℂ) (hx : x ∈ A) : HasFDerivWithinAt u (D x) A x :=
    (complexJacobian (hD x hx)).1.hasFDerivWithinAt
  have hu : InjOn u A := by
    intro x hx y hy h
    have e' : complexGaugeBranch W e he x + .some r s hR = complexGaugeBranch W e he y + .some r s hR :=
      (hmatch x hx).trans ((congrArg (complexGaugeBranch W t ht) h).trans (hmatch y hy).symm)
    exact congrArg Prod.fst (Sum.inr.inj
      (congrArg (nativePointAffineBorelCoordinates W) (add_right_cancel e')))
  refine ⟨hA.image_of_continuousOn_injOn (fun x hx ↦ (hder x hx).continuousWithinAt) hu, ?_⟩
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hA hder hu]
  refine setLIntegral_congr_fun hA ?_
  intro x hx
  have hcoord := (complexBranch_coord_shift W i e he hR (hreg x hx).1 (hreg x hx).2.2.1).symm.trans
    (congrArg (nativePointAffineBorelCoordinates W) (hmatch x hx))
  have hv : v x = complexGaugeBranchY W (complexPatchIndex W (u x)) t (u x) :=
    congrArg Prod.snd (Sum.inr.inj hcoord)
  have h1 : W.toAffine.Equation x (complexGaugeBranchY W i e x) := complexGaugeBranch_equation W i he
  have h2 : W.toAffine.Equation (u x) (v x) := by rw [hv]; exact complexGaugeBranch_equation W _ ht
  have hne {z y : ℂ} (hy : W.toAffine.Equation z y) (hz : W.Ψ₂Sq.eval z ≠ 0) : den W z y ≠ 0 := by
    intro hh
    change affineGradientY W z y = 0 at hh
    apply hz
    rw [← nativeAffineDen_sq_eq_twoDivision W hy, hh]
    norm_num
  have hd : (↑(D x) : ℂ →ₗ[ℝ] ℂ).det = ‖d x‖^2 := (complexJacobian (hD x hx)).2
  change ENNReal.ofReal |(↑(D x) : ℂ →ₗ[ℝ] ℂ).det| * complexGaugeDensity W (u x) =
    complexGaugeDensity W x
  rw [hd, abs_of_nonneg (sq_nonneg _), complexGaugeDensity_of_equation W h1,
    complexGaugeDensity_of_equation W h2]
  exact complexJacobian_weight_cancel (hne h1 (hreg x hx).2.1) (hne h2 (hreg x hx).2.2.2)

private def complexSign (b : Bool) : ℂ := if b then -1 else 1

private theorem complexSign_sq (b : Bool) : complexSign b ^ 2 = 1 := by
  cases b <;> norm_num [complexSign]

private def complexSignedBranch (W : WeierstrassCurve ℂ) [W.IsElliptic] (b : Bool) :=
  complexGaugeBranch W (complexSign b) (complexSign_sq b)

private def complexPointX (W : WeierstrassCurve ℂ) (P : W.toAffine.Point) : ℂ :=
  (nativeAffineCoordinates W P).1

private def complexPointY (W : WeierstrassCurve ℂ) (P : W.toAffine.Point) : ℂ :=
  (nativeAffineCoordinates W P).2

private theorem complexAffineCoord_measurable (W : WeierstrassCurve ℂ) :
    letI : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
    Measurable (nativeAffineCoordinates W) := by
  let : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
  let f : PUnit.{1} ⊕ (ℂ × ℂ) → ℂ × ℂ := Sum.elim (fun _ ↦ (0, 0)) id
  have h : Measurable f :=
    (measurable_const (a := ((0,0) : ℂ × ℂ))).sumElim measurable_id
  have he : nativeAffineCoordinates W = f ∘ nativePointAffineBorelCoordinates W := by
    funext P
    cases P <;> rfl
  rw [he]
  exact h.comp (comap_measurable _)

private theorem complexBranch_Y_den (W : WeierstrassCurve ℂ) (i : Bool) (e x : ℂ) :
    den W x (complexGaugeBranchY W i e x) = e * complexStripRoot i (W.Ψ₂Sq.eval x) := by
  unfold den affineGradientY complexGaugeBranchY
  ring

private theorem complexSignedBranch_recover (W : WeierstrassCurve ℂ) [W.IsElliptic]
    (P : W.toAffine.Point) (hP : P ≠ 0) :
    ∃ b : Bool, complexSignedBranch W b (complexPointX W P) = P := by
  cases P with
  | zero => exact (hP rfl).elim
  | some x y h =>
    let i := complexPatchIndex W x
    let q := complexStripRoot i (W.Ψ₂Sq.eval x)
    have hd2 : (den W x y)^2 = q^2 :=
      (nativeAffineDen_sq_eq_twoDivision W h.1).trans (complexStripRoot_square i _).symm
    have hd : (den W x y - q) * (den W x y + q) = 0 := by linear_combination hd2
    have hs : ∃ b : Bool, den W x y = complexSign b * q := by
      rcases mul_eq_zero.mp hd with h | h
      · exact ⟨false, by simpa [complexSign] using sub_eq_zero.mp h⟩
      · exact ⟨true, by simpa [complexSign] using eq_neg_of_add_eq_zero_left h⟩
    obtain ⟨b, hb⟩ := hs
    have hy : complexGaugeBranchY W i (complexSign b) x = y := by
      have hs := (complexBranch_Y_den W i (complexSign b) x).trans hb.symm
      unfold den affineGradientY at hs
      linear_combination (1 / 2 : ℂ) * hs
    refine ⟨b, nativePointAffineBorelCoordinates_injective W ?_⟩
    change Sum.inr (x, complexGaugeBranchY W i (complexSign b) x) = Sum.inr (x, y)
    rw [hy]

private theorem complexSignedBranch_separated (W : WeierstrassCurve ℂ) [W.IsElliptic]
    {b c : Bool} {x y : ℂ} (hx : W.Ψ₂Sq.eval x ≠ 0)
    (he : complexSignedBranch W b x = complexSignedBranch W c y) : b = c ∧ x = y := by
  have hxy : x = y := congrArg (complexPointX W) he
  subst y
  have hY : complexGaugeBranchY W (complexPatchIndex W x) (complexSign b) x =
      complexGaugeBranchY W (complexPatchIndex W x) (complexSign c) x :=
    congrArg (complexPointY W) he
  let q := complexStripRoot (complexPatchIndex W x) (W.Ψ₂Sq.eval x)
  have hq : q ≠ 0 := by
    intro hzero
    apply hx
    rw [←complexStripRoot_square (complexPatchIndex W x) (W.Ψ₂Sq.eval x), show
      complexStripRoot (complexPatchIndex W x) (W.Ψ₂Sq.eval x) = 0 from hzero]
    norm_num
  have hsgn : complexSign b = complexSign c := by
    have h := congrArg (den W x) hY
    rw [complexBranch_Y_den, complexBranch_Y_den] at h
    exact mul_right_cancel₀ hq h
  refine ⟨?_, rfl⟩
  cases b <;> cases c <;> first | rfl | norm_num [complexSign] at hsgn

private theorem complexGaugeMeasure_as_sum (W : WeierstrassCurve ℂ) [W.IsElliptic] :
    letI : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
    ∀ {S : Set W.toAffine.Point}, MeasurableSet S →
      complexGaugeMeasure W S =
        ∑ b : Bool, complexGaugeXMeasure W (complexSignedBranch W b ⁻¹' S) := by
  let : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
  intro S hS
  rw [complexGaugeMeasure_apply W hS]
  simp [complexSignedBranch, complexSign, add_comm]

/-- The invariant-differential measure vanishes on every singleton. -/
instance complexGaugeMeasure_atomless (W : WeierstrassCurve ℂ) [W.IsElliptic] :
    NullSingletonClass (complexGaugeMeasure W) := by
  let G := W.toAffine.Point
  let : TopologicalSpace G := nativePointAffineCompactificationTopology W
  let : MeasurableSpace G := nativePointAmbientBorel W
  let : T2Space G := nativePointAffineCompactification_t2Space W
  let : BorelSpace G := ⟨nativePointAmbientBorel_eq_borel_compactification W⟩
  constructor
  intro P
  rw [complexGaugeMeasure_as_sum W (measurableSet_singleton P)]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  have hm : complexSignedBranch W b ⁻¹' ({P} : Set G) ⊆ {complexPointX W P} := by
    intro x h
    have hx : complexSignedBranch W b x = P := h
    exact congrArg (complexPointX W) hx
  exact measure_mono_null hm (withDensity_absolutelyContinuous _ _ (measure_singleton _))

private def complexIrregular (W : WeierstrassCurve ℂ) : Set W.toAffine.Point :=
  {P | P = 0 ∨ W.Ψ₂Sq.eval (complexPointX W P) = 0}

private theorem complexIrregular_finite (W : WeierstrassCurve ℂ) [W.IsElliptic] :
    (complexIrregular W).Finite := by
  let S : Set ℂ := {x | W.Ψ₂Sq.eval x = 0}
  have hS : S.Finite := Polynomial.finite_setOfPred_isRoot (W.Ψ₂Sq_ne_zero (by norm_num))
  have hT := (Set.finite_singleton (0 : W.toAffine.Point)).union
    ((hS.image (complexSignedBranch W false)).union (hS.image (complexSignedBranch W true)))
  refine hT.subset fun P hP ↦ ?_
  rcases hP with hP | hP
  · exact Or.inl hP
  · by_cases h0 : P = 0
    · exact Or.inl h0
    · obtain ⟨b, hb⟩ := complexSignedBranch_recover W P h0
      cases b
      · exact Or.inr (Or.inl ⟨_, hP, hb⟩)
      · exact Or.inr (Or.inr ⟨_, hP, hb⟩)

private def complexRegion (W : WeierstrassCurve ℂ) (b : Bool) : Set W.toAffine.Point :=
  (complexIrregular W)ᶜ ∩ {P |
    complexPointY W P = complexGaugeBranchY W (complexPatchIndex W (complexPointX W P))
      (complexSign b) (complexPointX W P)}

private theorem complexRegion_iff (W : WeierstrassCurve ℂ) [W.IsElliptic]
    (b : Bool) (P : W.toAffine.Point) :
    P ∈ complexRegion W b ↔
      P ∉ complexIrregular W ∧ complexSignedBranch W b (complexPointX W P) = P := by
  constructor
  · rintro ⟨hn, he⟩
    refine ⟨hn, ?_⟩
    cases P with
    | zero => exact (hn (Or.inl rfl)).elim
    | some x y h =>
      apply nativePointAffineBorelCoordinates_injective W
      change Sum.inr (x, complexGaugeBranchY W (complexPatchIndex W x) (complexSign b) x) = Sum.inr (x, y)
      exact congrArg (fun v ↦ Sum.inr (x, v)) he.symm
  · rintro ⟨hn, he⟩
    exact ⟨hn, (congrArg (complexPointY W) he).symm⟩

private theorem complexRegion_measurable (W : WeierstrassCurve ℂ) [W.IsElliptic]
    (b : Bool) :
    letI : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
    MeasurableSet (complexRegion W b) := by
  let G := W.toAffine.Point
  let : TopologicalSpace G := nativePointAffineCompactificationTopology W
  let : MeasurableSpace G := nativePointAmbientBorel W
  let : T2Space G := nativePointAffineCompactification_t2Space W
  let : BorelSpace G := ⟨nativePointAmbientBorel_eq_borel_compactification W⟩
  exact (complexIrregular_finite W).measurableSet.compl.inter
    (measurableSet_eq_fun (complexAffineCoord_measurable W).snd
      ((complexGaugeBranchY_measurable W (complexSign b)).comp (complexAffineCoord_measurable W).fst))

private theorem complexPointX_shift (W : WeierstrassCurve ℂ) [W.IsElliptic]
    (b i : Bool) {x r s : ℂ} (hR : W.toAffine.Nonsingular r s)
    (hi : complexPatchIndex W x = i) (hx : x ≠ r) :
    complexPointX W (complexSignedBranch W b x + .some r s hR) =
      complexBranchShiftX W i (complexSign b) r s x := by
  have h := complexBranch_coord_shift W i (complexSign b) (complexSign_sq b) hR hi hx
  let f : PUnit.{1} ⊕ (ℂ × ℂ) → ℂ := Sum.elim (fun _ ↦ 0) Prod.fst
  have hf (P : W.toAffine.Point) : f (nativePointAffineBorelCoordinates W P) = complexPointX W P := by
    cases P <;> rfl
  calc
    _ = f (nativePointAffineBorelCoordinates W (complexSignedBranch W b x + .some r s hR)) := (hf _).symm
    _ = f (Sum.inr (complexBranchShiftX W i (complexSign b) r s x,
        complexBranchShiftY W i (complexSign b) r s x)) := congrArg f h
    _ = _ := rfl

private theorem complexPatchIndex_fiber_measurable (W : WeierstrassCurve ℂ) (i : Bool) :
    MeasurableSet {x : ℂ | complexPatchIndex W x = i} := by
  let S : Set ℂ := {x | W.Ψ₂Sq.eval x ∈ Complex.slitPlane}
  have hS : MeasurableSet S := Complex.isOpen_slitPlane.measurableSet.preimage W.Ψ₂Sq.continuous.measurable
  cases i
  · simpa [S, complexPatchIndex] using hS
  · convert hS.compl using 1
    ext x
    change (if x ∈ S then false else true) = true ↔ x ∉ S
    by_cases hx : x ∈ S <;> simp [hx]

private theorem complexGaugeMeasure_translate_le (W : WeierstrassCurve ℂ) [W.IsElliptic]
    (P : W.toAffine.Point) :
    letI : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
    Measure.map (fun Q : W.toAffine.Point ↦ Q + P) (complexGaugeMeasure W) ≤ complexGaugeMeasure W := by
  let G := W.toAffine.Point
  let : TopologicalSpace G := nativePointAffineCompactificationTopology W
  let : MeasurableSpace G := nativePointAmbientBorel W
  let : T2Space G := nativePointAffineCompactification_t2Space W
  let : BorelSpace G := ⟨nativePointAmbientBorel_eq_borel_compactification W⟩
  cases P with
  | zero =>
    rw [show (fun Q : G ↦ Q + (Affine.Point.zero : G)) = id from
      funext (fun Q ↦ add_zero Q), Measure.map_id]
  | some r s hR =>
    let R : G := .some r s hR
    let T (Q : G) := Q + R
    have hT : Measurable T := by
      rw [show T = (fun Q : G ↦ R + Q) from funext (fun Q ↦ add_comm Q R)]
      exact measurable_nativePointAmbientTranslate W R
    have hTi : Function.Injective T := fun _ _ h ↦ add_right_cancel h
    change Measure.map T (complexGaugeMeasure W) ≤ complexGaugeMeasure W
    refine Measure.le_iff.2 ?_
    intro B hB
    let V : Set G := {complexSignedBranch W false r, complexSignedBranch W true r}
    let E := complexIrregular W ∪ T '' (complexIrregular W ∪ V)
    have hV : V.Finite := (Set.finite_singleton _).insert _
    have hE : E.Finite := (complexIrregular_finite W).union (((complexIrregular_finite W).union hV).image T)
    let B₀ := B \ E
    have hB₀ : MeasurableSet B₀ := hB.diff hE.measurableSet
    let S (b : Bool) := complexSignedBranch W b ⁻¹' (T ⁻¹' B₀)
    let U (b i : Bool) := complexBranchShiftX W i (complexSign b) r s
    let A (b i c : Bool) := (S b ∩ {x | complexPatchIndex W x = i}) ∩
      (T ∘ complexSignedBranch W b) ⁻¹' complexRegion W c
    have hA (b i c : Bool) : MeasurableSet (A b i c) := by
      have hb : Measurable (complexSignedBranch W b) :=
        complexGaugeBranch_measurable W (complexSign b) (complexSign_sq b)
      exact (((hB₀.preimage hT).preimage hb).inter (complexPatchIndex_fiber_measurable W i)).inter
        ((complexRegion_measurable W c).preimage (hT.comp hb))
    have hclean (b : Bool) (x : ℂ) (hx : x ∈ S b) :
        W.Ψ₂Sq.eval x ≠ 0 ∧ x ≠ r ∧ T (complexSignedBranch W b x) ∉ complexIrregular W := by
      have h : T (complexSignedBranch W b x) ∈ B₀ := hx
      refine ⟨?_, ?_, fun k ↦ h.2 (Or.inl k)⟩
      · intro hn
        have hr : complexSignedBranch W b x ∈ complexIrregular W := Or.inr (by
          change W.Ψ₂Sq.eval x = 0
          exact hn)
        exact h.2 (Or.inr ⟨_, Or.inl hr, rfl⟩)
      · intro hxr
        subst x
        have hmem : complexSignedBranch W b r ∈ V := by cases b <;> simp [V]
        exact h.2 (Or.inr ⟨_, Or.inr hmem, rfl⟩)
    have hCase (b i c : Bool) (x : ℂ) (hx : x ∈ A b i c) :
        complexPatchIndex W x = i ∧ W.Ψ₂Sq.eval x ≠ 0 ∧ x ≠ r ∧
        W.Ψ₂Sq.eval (U b i x) ≠ 0 ∧
        T (complexSignedBranch W b x) = complexSignedBranch W c (U b i x) := by
      obtain ⟨hxD, hxr, _⟩ := hclean b x hx.1.1
      have hi : complexPatchIndex W x = i := hx.1.2
      have hX : complexPointX W (T (complexSignedBranch W b x)) = U b i x :=
        complexPointX_shift W b i hR hi hxr
      have ht := (complexRegion_iff W c (T (complexSignedBranch W b x))).1 hx.2
      refine ⟨hi, hxD, hxr, ?_, ?_⟩
      · rw [← hX]
        exact fun hz ↦ ht.1 (Or.inr hz)
      · rw [← hX]
        exact ht.2.symm
    have hArea (b i c : Bool) :
        MeasurableSet (U b i '' A b i c) ∧
          complexGaugeXMeasure W (U b i '' A b i c) = complexGaugeXMeasure W (A b i c) := by
      obtain ⟨hm, hI⟩ := complexBranchTranslationArea W i (complexSign b) (complexSign c)
        (complexSign_sq b) (complexSign_sq c) hR (hA b i c)
        (fun x hx ↦ ⟨(hCase b i c x hx).1, (hCase b i c x hx).2.1,
          (hCase b i c x hx).2.2.1, (hCase b i c x hx).2.2.2.1⟩)
        (fun x hx ↦ (hCase b i c x hx).2.2.2.2)
      refine ⟨hm, ?_⟩
      rw [complexGaugeXMeasure, withDensity_apply _ hm, withDensity_apply _ (hA b i c)]
      exact hI
    have hSplit (b : Bool) : S b = ⋃ j : Bool × Bool, A b j.1 j.2 := by
      ext x
      constructor
      · intro hx
        let Q := T (complexSignedBranch W b x)
        have hq : Q ∉ complexIrregular W := (hclean b x hx).2.2
        obtain ⟨c, hc⟩ := complexSignedBranch_recover W Q (fun hz ↦ hq (Or.inl hz))
        exact mem_iUnion.mpr ⟨(complexPatchIndex W x, c), ⟨⟨hx, rfl⟩,
          (complexRegion_iff W c Q).2 ⟨hq, hc⟩⟩⟩
      · intro hx
        obtain ⟨j, hj⟩ := mem_iUnion.mp hx
        exact hj.1.1
    have hRow (b : Bool) :
        complexGaugeXMeasure W (S b) ≤ ∑ i : Bool, ∑ c : Bool, complexGaugeXMeasure W (A b i c) := by
      rw [hSplit b]
      simpa only [tsum_fintype, Fintype.sum_prod_type] using
        (measure_iUnion_le (μ := complexGaugeXMeasure W) (fun j : Bool × Bool ↦ A b j.1 j.2))
    have hImgSub (a : Bool × Bool) (c : Bool) :
        U a.1 a.2 '' A a.1 a.2 c ⊆ complexSignedBranch W c ⁻¹' B₀ := by
      rintro _ ⟨x, hx, rfl⟩
      change complexSignedBranch W c (U a.1 a.2 x) ∈ B₀
      rw [← (hCase a.1 a.2 c x hx).2.2.2.2]
      exact hx.1.1
    have hDis (c : Bool) :
        Pairwise (fun a b : Bool × Bool ↦
          Disjoint (U a.1 a.2 '' A a.1 a.2 c) (U b.1 b.2 '' A b.1 b.2 c)) := by
      intro a b hab
      rw [Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
      have hx' := hCase a.1 a.2 c x hx
      have hy' := hCase b.1 b.2 c y hy
      have hl : T (complexSignedBranch W a.1 x) = T (complexSignedBranch W b.1 y) :=
        hx'.2.2.2.2.trans ((congrArg (complexSignedBranch W c) he.symm).trans hy'.2.2.2.2.symm)
      obtain ⟨hb, hxy⟩ := complexSignedBranch_separated W hx'.2.1 (hTi hl)
      have hi : a.2 = b.2 := hx'.1.symm.trans ((congrArg (complexPatchIndex W) hxy).trans hy'.1)
      exact hab (Prod.ext hb hi)
    have hCol (c : Bool) :
        (∑ b : Bool, ∑ i : Bool, complexGaugeXMeasure W (A b i c)) ≤
          complexGaugeXMeasure W (complexSignedBranch W c ⁻¹' B₀) := by
      have hsum : (∑ a : Bool × Bool, complexGaugeXMeasure W (A a.1 a.2 c)) =
          ∑ b : Bool, ∑ i : Bool, complexGaugeXMeasure W (A b i c) :=
        Fintype.sum_prod_type (fun a : Bool × Bool ↦ complexGaugeXMeasure W (A a.1 a.2 c))
      rw [← hsum]
      calc
        _ = ∑ a : Bool × Bool, complexGaugeXMeasure W (U a.1 a.2 '' A a.1 a.2 c) := by
          exact Finset.sum_congr rfl (fun a _ ↦ (hArea a.1 a.2 c).2.symm)
        _ = complexGaugeXMeasure W (⋃ a : Bool × Bool, U a.1 a.2 '' A a.1 a.2 c) := by
          rw [measure_iUnion (hDis c) (fun a ↦ (hArea a.1 a.2 c).1), tsum_fintype]
        _ ≤ _ := measure_mono (iUnion_subset fun a ↦ hImgSub a c)
    have h0 : complexGaugeMeasure W (T ⁻¹' B₀) ≤ complexGaugeMeasure W B₀ := by
      rw [complexGaugeMeasure_as_sum W (hB₀.preimage hT), complexGaugeMeasure_as_sum W hB₀]
      have hswap :
          (∑ b : Bool, ∑ i : Bool, ∑ c : Bool, complexGaugeXMeasure W (A b i c)) =
          ∑ c : Bool, ∑ b : Bool, ∑ i : Bool, complexGaugeXMeasure W (A b i c) := by
        calc
          _ = ∑ b : Bool, ∑ c : Bool, ∑ i : Bool, complexGaugeXMeasure W (A b i c) := by
            exact Finset.sum_congr rfl (fun b _ ↦ Finset.sum_comm)
          _ = _ := Finset.sum_comm
      exact (Finset.sum_le_sum (fun b _ ↦ hRow b)).trans
        (hswap.le.trans (Finset.sum_le_sum (fun c _ ↦ hCol c)))
    have hPreE : (T ⁻¹' E).Finite := Set.Finite.preimage hTi.injOn hE
    have heq : complexGaugeMeasure W (T ⁻¹' B₀) = complexGaugeMeasure W (T ⁻¹' B) := by
      change complexGaugeMeasure W (T ⁻¹' (B \ E)) = _
      rw [Set.preimage_sdiff, measure_sdiff_null (hPreE.countable.measure_zero _)]
    rw [Measure.map_apply hT hB, ← heq]
    exact h0.trans (measure_mono sdiff_subset)

/-- Translation permutes the native local charts and preserves the measure. -/
theorem complexGaugeMeasure_map_add_right (W : WeierstrassCurve ℂ) [W.IsElliptic]
    (P : W.toAffine.Point) :
    letI : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
    Measure.map (fun Q : W.toAffine.Point ↦ Q + P) (complexGaugeMeasure W) = complexGaugeMeasure W := by
  let : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
  let T : W.toAffine.Point → W.toAffine.Point := fun Q ↦ Q + P
  let U : W.toAffine.Point → W.toAffine.Point := fun Q ↦ Q + (-P)
  have hT (R : W.toAffine.Point) : Measurable (fun Q : W.toAffine.Point ↦ Q + R) := by
    simp only [add_comm _ R]
    exact measurable_nativePointAmbientTranslate W R
  have hh := Measure.map_mono (complexGaugeMeasure_translate_le W (-P)) (hT P)
  rw [Measure.map_map (hT P) (hT (-P)), show T ∘ U = id from funext (fun Q ↦ by simp [T, U, add_assoc]),
    Measure.map_id] at hh
  exact le_antisymm (complexGaugeMeasure_translate_le W P) hh

/-- The complex invariant-differential measure is Haar for the ordinary
point topology and its existing Borel measurable space. -/
theorem complexGaugeMeasure_isAddHaarMeasure (W : WeierstrassCurve ℂ) [W.IsElliptic] :
    letI : TopologicalSpace W.toAffine.Point := nativePointAffineCompactificationTopology W
    letI : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
    (complexGaugeMeasure W).IsAddHaarMeasure := by
  let : TopologicalSpace W.toAffine.Point := nativePointAffineCompactificationTopology W
  let : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
  let : BorelSpace W.toAffine.Point := ⟨nativePointAmbientBorel_eq_borel_compactification W⟩
  let : IsTopologicalAddGroup W.toAffine.Point := complexPointTopologicalAddGroup W
  let : (complexGaugeMeasure W).IsAddLeftInvariant :=
    ⟨fun P ↦ by simpa only [add_comm P] using complexGaugeMeasure_map_add_right W P⟩
  obtain ⟨K, hK, hI, hp, hf⟩ := complexGaugeMeasure_has_compact_witness W
  exact Measure.isAddHaarMeasure_of_isCompact_nonempty_interior _ K hK hI hp.ne' hf.ne

/-- The total gauge volume is strictly positive and finite. -/
theorem complexGaugeMeasure_pos_finite (W : WeierstrassCurve ℂ) [W.IsElliptic] :
    0 < complexGaugeMeasure W univ ∧ complexGaugeMeasure W univ < ∞ := by
  let G := W.toAffine.Point
  let : TopologicalSpace G := nativePointAffineCompactificationTopology W
  let : MeasurableSpace G := nativePointAmbientBorel W
  let : CompactSpace G := nativePointAffineCompactification_compactSpace W
  let : (complexGaugeMeasure W).IsAddHaarMeasure := complexGaugeMeasure_isAddHaarMeasure W
  exact ⟨isOpen_univ.measure_pos _ univ_nonempty, isCompact_univ.measure_lt_top⟩

instance (W : WeierstrassCurve ℂ) [W.IsElliptic] : IsFiniteMeasure (complexGaugeMeasure W) :=
  ⟨(complexGaugeMeasure_pos_finite W).2⟩

/-- Exact scalar complex-place period in ordinary planar Lebesgue measure. -/
theorem complexGaugeMeasure_univ_toReal (W : WeierstrassCurve ℂ) [W.IsElliptic] :
    (complexGaugeMeasure W univ).toReal = 4 * ∫ x : ℂ, ‖W.Ψ₂Sq.eval x‖⁻¹ := by
  rw [complexGaugeMeasure_univ, ENNReal.toReal_mul]
  norm_num only [ENNReal.toReal_ofNat]
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ (fun x : ℂ ↦ inv_nonneg.mpr (norm_nonneg (W.Ψ₂Sq.eval x))))
    W.Ψ₂Sq.continuous.measurable.norm.inv.aestronglyMeasurable]

end

end TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean
