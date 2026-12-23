/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean.RealGauge
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finiteness of the native real Weierstrass gauge

The real invariant differential has positive finite mass. Its x-density
has locally integrable inverse square-root singularities at simple real
zeros of the native two-division polynomial and integrable decay at
positive infinity. This is the total mass attached to the chosen
Weierstrass differential.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean

open WeierstrassCurve Polynomial MeasureTheory Set Filter Topology
open TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction
open intervalIntegral
open scoped ENNReal

private theorem cubic_error_bound (a b c x : ℝ) (hx : 1 ≤ |x|) :
    |(4*x^3+a*x^2+b*x+c)-4*x^3| ≤ (|a| + |b| + |c|)*|x|^2 := by
  have hp : |x| ≤ |x|^2 := by nlinarith only [mul_nonneg (abs_nonneg x) (sub_nonneg.mpr hx)]
  have hp1 := hx.trans hp
  calc
    _ = |a*x^2+b*x+c| := by congr 1; ring
    _ ≤ |a*x^2| + |b*x| + |c| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ = |a| * |x|^2+|b| * |x| + |c| := by simp [abs_mul, abs_pow]
    _ ≤ |a| * |x|^2+|b| * |x|^2+|c| * |x|^2 :=
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hp (abs_nonneg b)))
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hp1 (abs_nonneg c))
    _ = _ := by ring

private theorem cubic_right_tail (a b c x : ℝ) (hx : 1+|a| + |b| + |c| ≤ x) :
    3*x^3 ≤ 4*x^3+a*x^2+b*x+c := by
  have h1 : 1 ≤ x := by linarith only [hx,abs_nonneg a,abs_nonneg b,abs_nonneg c]
  have h0 : 0 ≤ x := by linarith only [h1]
  have he := cubic_error_bound a b c x (by rwa [abs_of_nonneg h0])
  rw [abs_of_nonneg h0] at he
  have hK : |a| + |b| + |c| ≤ x := by linarith only [hx]
  have hK₂ := mul_le_mul_of_nonneg_right hK (sq_nonneg x)
  have hl := (neg_le_abs ((4*x^3+a*x^2+b*x+c)-4*x^3)).trans he
  nlinarith only [hl,hK₂]

private theorem cubic_left_tail (a b c x : ℝ) (hx : x ≤ -(1+|a| + |b| + |c|)) :
    4*x^3+a*x^2+b*x+c ≤ 3*x^3 := by
  have h1 : 1 ≤ -x := by linarith only [hx,abs_nonneg a,abs_nonneg b,abs_nonneg c]
  have h0 : x ≤ 0 := by linarith only [h1]
  have he := cubic_error_bound a b c x (by rwa [abs_of_nonpos h0])
  rw [abs_of_nonpos h0,neg_sq] at he
  have hK : |a| + |b| + |c| ≤ -x := by linarith only [hx]
  have hK₂ := mul_le_mul_of_nonneg_right hK (sq_nonneg x)
  have hl := (le_abs_self ((4*x^3+a*x^2+b*x+c)-4*x^3)).trans he
  nlinarith only [hl,hK₂]

private def cutoff (W : WeierstrassCurve ℝ) : ℝ := 1 + |W.b₂| + |2*W.b₄| + |W.b₆|

private theorem native_disc_right_tail (W : WeierstrassCurve ℝ) (x : ℝ) (hx : cutoff W ≤ x) :
    3*x^3 ≤ W.Ψ₂Sq.eval x := by
  simpa [WeierstrassCurve.Ψ₂Sq,mul_assoc] using cubic_right_tail W.b₂ (2*W.b₄) W.b₆ x hx

private theorem native_disc_left_tail (W : WeierstrassCurve ℝ) (x : ℝ) (hx : x ≤ -cutoff W) :
    W.Ψ₂Sq.eval x ≤ 3*x^3 := by
  simpa [WeierstrassCurve.Ψ₂Sq,mul_assoc] using cubic_left_tail W.b₂ (2*W.b₄) W.b₆ x hx

theorem realGaugeMeasure_pos (W : WeierstrassCurve ℝ) [W.IsElliptic] :
    0 < realGaugeMeasure W univ := by
  rw [realGaugeMeasure_univ,two_mul]
  let f : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.sqrt (W.Ψ₂Sq.eval x))⁻¹
  let S : Set ℝ := {x : ℝ | 0 < W.Ψ₂Sq.eval x}
  change 0 < (∫⁻ x in S, f x) + ∫⁻ x in S, f x
  refine lt_of_lt_of_le ?_ (le_add_of_nonneg_right (show 0 ≤ (∫⁻ x in S, f x) by exact bot_le))
  have hf : Measurable f := (W.Ψ₂Sq.continuous.measurable.sqrt.inv).ennreal_ofReal
  rw [setLIntegral_pos_iff hf]
  have hsupp : Function.support f = S := by
    ext x
    simp [f,S,ENNReal.ofReal_eq_zero,Real.sqrt_pos]
  rw [hsupp,inter_self]
  have hcut : 0 < cutoff W := by unfold cutoff; positivity
  have hsub : Ioo (cutoff W) (cutoff W+1) ⊆ S := by
    intro x hx
    have hx0 : 0 < x := hcut.trans hx.1
    exact (show (0:ℝ)<3*x^3 by positivity).trans_le (native_disc_right_tail W x hx.1.le)
  have hm : 0 < volume (Ioo (cutoff W) (cutoff W+1)) := by
    rw [Real.volume_Ioo,show cutoff W+1-cutoff W=1 by ring]
    norm_num
  exact hm.trans_le (measure_mono hsub)

private def rawDensity (W : WeierstrassCurve ℝ) (x : ℝ) : ℝ :=
  (Real.sqrt (W.Ψ₂Sq.eval x))⁻¹

private theorem rawDensity_nonneg (W : WeierstrassCurve ℝ) (x : ℝ) :
    0 ≤ rawDensity W x := inv_nonneg.mpr (Real.sqrt_nonneg _)

private theorem rawDensity_measurable (W : WeierstrassCurve ℝ) : Measurable (rawDensity W) :=
  W.Ψ₂Sq.continuous.measurable.sqrt.inv

private theorem rawDensity_zero_of_nonpos (W : WeierstrassCurve ℝ) {x : ℝ}
    (hx : W.Ψ₂Sq.eval x ≤ 0) : rawDensity W x = 0 := by
  simp [rawDensity,Real.sqrt_eq_zero_of_nonpos hx]

private theorem divisionPolynomial_derivative_ne_zero (W : WeierstrassCurve ℝ) [W.IsElliptic]
    {r : ℝ} (hr : W.Ψ₂Sq.IsRoot r) : W.Ψ₂Sq.derivative.eval r ≠ 0 := by
  let y := realGaugeBranchY W 1 r
  have hroot : W.Ψ₂Sq.eval r = 0 := hr
  have hEq : W.toAffine.Equation r y := realGaugeBranchY_equation W 1 r (by norm_num) hroot.symm.le
  have hY : affineGradientY W r y = 0 := by
    unfold y realGaugeBranchY affineGradientY
    rw [hroot,Real.sqrt_zero]
    ring
  have hN := Affine.equation_iff_nonsingular.mp hEq
  rw [Affine.nonsingular_iff'] at hN
  have hX : affineGradientX W r y ≠ 0 := hN.2.resolve_right (fun h ↦ h hY)
  have hCalc : W.Ψ₂Sq.derivative.eval r =
      -4 * affineGradientX W r y + 2*W.a₁*affineGradientY W r y := by
    simp [WeierstrassCurve.Ψ₂Sq,Polynomial.derivative_mul,Polynomial.derivative_pow,
      WeierstrassCurve.b₂,WeierstrassCurve.b₄,affineGradientX,affineGradientY]
    ring
  rw [hCalc,hY,mul_zero,add_zero]
  exact mul_ne_zero (by norm_num) hX

private theorem invSqrt_eq_rpow {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt x)⁻¹ = x^(-(1/2:ℝ)) := by
  rw [Real.rpow_neg hx,Real.sqrt_eq_rpow]

private theorem invSqrtAbs_intervalIntegrable (r : ℝ) :
    IntegrableOn (fun x : ℝ ↦ (Real.sqrt |x-r|)⁻¹) (Ioo (r-1) (r+1)) := by
  let k := fun x : ℝ ↦ (Real.sqrt |x|)⁻¹
  have hpRel : IntervalIntegrable (fun x : ℝ ↦ x^(-(1/2:ℝ))) volume 0 1 :=
    intervalIntegrable_rpow' (by norm_num)
  have hp : IntervalIntegrable k volume 0 1 := by
    refine hpRel.congr ?_
    intro x hx
    rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
    change x^(-(1/2:ℝ)) = (Real.sqrt |x|)⁻¹
    rw [abs_of_nonneg hx.1.le,invSqrt_eq_rpow hx.1.le]
  have hn : IntervalIntegrable k volume (-1) 0 := by
    rw [IntervalIntegrable.iff_comp_neg]
    simpa [k,abs_neg] using hp.symm
  have h := (hn.trans hp).comp_sub_right r
  have h' : IntervalIntegrable (fun x ↦ (Real.sqrt |x-r|)⁻¹) volume (r-1) (r+1) := by
    simpa [k,sub_eq_add_neg,add_comm] using h
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).1 h'

private theorem density_locallyIntegrable (W : WeierstrassCurve ℝ) [W.IsElliptic] :
    LocallyIntegrableOn (rawDensity W) univ := by
  intro r _
  by_cases hr : W.Ψ₂Sq.IsRoot r
  · have hder := divisionPolynomial_derivative_ne_zero W hr
    obtain ⟨q,hq⟩ := (Polynomial.dvd_iff_isRoot.mpr hr)
    have hdEq : W.Ψ₂Sq.derivative.eval r = q.eval r := by
      rw [hq]
      simp [Polynomial.derivative_mul]
    have hq0 : q.eval r ≠ 0 := hdEq ▸ hder
    let c : ℝ := |q.eval r|/2
    have hc : 0 < c := half_pos (abs_pos.mpr hq0)
    let V : Set ℝ := {x | c < |q.eval x|}
    have hV : IsOpen V := isOpen_lt continuous_const q.continuous.abs
    have hrV : r ∈ V := by
      change |q.eval r|/2 < |q.eval r|
      linarith only [abs_pos.mpr hq0]
    let U : Set ℝ := V ∩ Ioo (r-1) (r+1)
    have hU : IsOpen U := hV.inter isOpen_Ioo
    have hrU : r ∈ U := ⟨hrV,by constructor <;> linarith⟩
    refine ⟨U,by simpa only [nhdsWithin_univ] using hU.mem_nhds hrU,?_⟩
    have hK₀ := (invSqrtAbs_intervalIntegrable r).mono_set (show U ⊆ _ from inter_subset_right)
    have hK := hK₀.const_mul (Real.sqrt c)⁻¹
    refine hK.mono' (rawDensity_measurable W).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    rw [Real.norm_of_nonneg (rawDensity_nonneg W x)]
    by_cases hxP : 0 < W.Ψ₂Sq.eval x
    · have hne : x ≠ r := by
        intro h
        subst x
        simp [show W.Ψ₂Sq.eval r = 0 from hr] at hxP
      have hxBase : 0 < c * |x-r| := mul_pos hc (abs_pos.mpr (sub_ne_zero.mpr hne))
      have hFabs : |W.Ψ₂Sq.eval x| = |x-r| * |q.eval x| := by
        rw [hq,Polynomial.eval_mul,abs_mul]
        simp
      have hxC : c ≤ |q.eval x| := hx.1.le
      have hb := mul_le_mul_of_nonneg_left hxC (abs_nonneg (x-r))
      have hF : c*|x-r| ≤ W.Ψ₂Sq.eval x := by
        rwa [← hFabs,abs_of_pos hxP,mul_comm] at hb
      have hInv := one_div_le_one_div_of_le (Real.sqrt_pos.2 hxBase) (Real.sqrt_le_sqrt hF)
      have hInvProduct : (Real.sqrt (c * |x-r|))⁻¹ =
          (Real.sqrt c)⁻¹ * (Real.sqrt |x-r|)⁻¹ := by
        rw [Real.sqrt_mul hc.le]
        field_simp [(Real.sqrt_pos.2 hc).ne', (Real.sqrt_pos.2 (abs_pos.mpr (sub_ne_zero.mpr hne))).ne']
      simpa only [rawDensity,one_div,hInvProduct] using hInv
    · rw [rawDensity_zero_of_nonpos W (le_of_not_gt hxP)]
      positivity
  · have h0 : W.Ψ₂Sq.eval r ≠ 0 := hr
    rcases lt_or_gt_of_ne h0 with hn | hp
    · let V := {x : ℝ | W.Ψ₂Sq.eval x < 0}
      have hV : IsOpen V := isOpen_lt W.Ψ₂Sq.continuous continuous_const
      have hrV : r ∈ V := hn
      have hC : ContinuousOn (rawDensity W) V :=
        continuous_const.continuousOn.congr fun x hx ↦ rawDensity_zero_of_nonpos W hx.le
      obtain ⟨U,hU,hI⟩ := hC.locallyIntegrableOn (μ := volume) hV.measurableSet r hrV
      exact ⟨U,by simpa only [nhdsWithin_univ,nhdsWithin_eq_nhds.mpr (hV.mem_nhds hrV)] using hU,hI⟩
    · let V := {x : ℝ | 0 < W.Ψ₂Sq.eval x}
      have hV : IsOpen V := isOpen_lt continuous_const W.Ψ₂Sq.continuous
      have hrV : r ∈ V := hp
      have hC : ContinuousOn (rawDensity W) V :=
        W.Ψ₂Sq.continuous.sqrt.continuousOn.inv₀ (fun _ hx ↦ (Real.sqrt_pos.2 hx).ne')
      obtain ⟨U,hU,hI⟩ := hC.locallyIntegrableOn (μ := volume) hV.measurableSet r hrV
      exact ⟨U,by simpa only [nhdsWithin_univ,nhdsWithin_eq_nhds.mpr (hV.mem_nhds hrV)] using hU,hI⟩

private theorem density_integrable (W : WeierstrassCurve ℝ) [W.IsElliptic] :
    Integrable (rawDensity W) := by
  let R := cutoff W
  have hR : 0 < R := by unfold R cutoff; positivity
  have hL : IntegrableOn (rawDensity W) (Iio (-R)) := by
    refine (integrableOn_zero : IntegrableOn (fun _ : ℝ ↦ (0:ℝ)) (Iio (-R))).congr_fun
      (fun x hx ↦ ?_) measurableSet_Iio
    have hx0 : x ≤ 0 := hx.le.trans (by linarith only [hR])
    have h3 : 3*x^3 ≤ 0 := by
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) hx0]
    exact (rawDensity_zero_of_nonpos W ((native_disc_left_tail W x hx.le).trans h3)).symm
  have hM : IntegrableOn (rawDensity W) (Icc (-R) R) :=
    (density_locallyIntegrable W).integrableOn_compact_subset (subset_univ _) isCompact_Icc
  have hU : IntegrableOn (rawDensity W) (Ioi R) := by
    refine (integrableOn_Ioi_rpow_of_lt (a := -(3/2:ℝ)) (by norm_num) hR).mono'
      (rawDensity_measurable W).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := hR.trans hx
    have hF : x^3 ≤ W.Ψ₂Sq.eval x :=
      (by nlinarith only [show 0 ≤ x^3 by positivity] : x^3 ≤ 3*x^3).trans
        (native_disc_right_tail W x hx.le)
    have hI := one_div_le_one_div_of_le (Real.sqrt_pos.2 (pow_pos hx0 _)) (Real.sqrt_le_sqrt hF)
    have hPow : (Real.sqrt (x^3))⁻¹ = x^(-(3/2:ℝ)) := by
      rw [invSqrt_eq_rpow (pow_nonneg hx0.le _),← Real.rpow_natCast x 3,← Real.rpow_mul hx0.le]
      norm_num
    rw [Real.norm_of_nonneg (rawDensity_nonneg W x),← hPow]
    simpa [rawDensity,one_div] using hI
  have hcover : Iio (-R) ∪ Icc (-R) R ∪ Ioi R = univ := by
    ext x
    simp only [mem_union,mem_Iio,mem_Icc,mem_Ioi,mem_univ,iff_true]
    rcases lt_or_ge x (-R) with h | h
    · exact Or.inl (Or.inl h)
    · rcases le_or_gt x R with hr | hr
      · exact Or.inl (Or.inr ⟨h,hr⟩)
      · exact Or.inr hr
  rw [← integrableOn_univ,← hcover]
  exact integrableOn_union.mpr ⟨integrableOn_union.mpr ⟨hL,hM⟩,hU⟩

/-- The absolute invariant-differential measure of a native real elliptic curve
has finite total mass. -/
theorem realGaugeMeasure_finite (W : WeierstrassCurve ℝ) [W.IsElliptic] :
    realGaugeMeasure W univ < ∞ := by
  have hF := (density_integrable W).hasFiniteIntegral
  change (∫⁻ x, ‖rawDensity W x‖ₑ) < ∞ at hF
  have hfin : (∫⁻ x, ENNReal.ofReal (rawDensity W x)) < ∞ := by
    simpa only [← ofReal_norm,Real.norm_of_nonneg (rawDensity_nonneg W _)] using hF
  have hfin' : (∫⁻ x in (univ : Set ℝ), ENNReal.ofReal (Real.sqrt (W.Ψ₂Sq.eval x))⁻¹) < ∞ := by
    simpa only [Measure.restrict_univ,rawDensity] using hfin
  rw [realGaugeMeasure_univ]
  exact ENNReal.mul_lt_top (by norm_num)
    ((lintegral_mono_set (subset_univ {x : ℝ | 0 < W.Ψ₂Sq.eval x})).trans_lt hfin')

instance (W : WeierstrassCurve ℝ) [W.IsElliptic] : IsFiniteMeasure (realGaugeMeasure W) :=
  ⟨realGaugeMeasure_finite W⟩

end TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean

end
