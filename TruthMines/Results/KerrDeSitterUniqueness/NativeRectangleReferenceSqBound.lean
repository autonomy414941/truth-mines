/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeRectangleThreeHalvesBound
import all TruthMines.Results.KerrDeSitterUniqueness.NativeRectangleThreeHalvesBound
import all TruthMines.Results.KerrDeSitterUniqueness.NativeStripPoincare
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic

/-! # Quadratic rectangle moments with a positive-area reference anchor

The actual coordinate derivative moments control fluctuations relative
to the rectangle mean. A controlled mean on an arbitrary measurable
reference subset of uniformly positive area fixes the additive level.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped ContDiff ENNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.NativeStrip

private theorem line_sq_le {f : ℝ → ℝ} (hf : Continuous f)
    (h0 : ∀ x, 0≤f x) {a b : ℝ} (hab : a≤b) :
    (∫ x in Icc a b, f x)^2 ≤ (b-a)*(∫ x in Icc a b, (f x)^2) := by
  let mu := (volume : Measure ℝ).restrict (Icc a b)
  let _ : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_ne_top
  have hi : Integrable f mu := intI hf a b
  have hi2 : Integrable (fun x => (f x)^2) mu := intI (hf.pow 2) a b
  have hg : MemLp f (2:ℝ≥0∞) mu := (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).2 hi2
  have h1 : MemLp (fun _ : ℝ => (1:ℝ)) (2:ℝ≥0∞) mu := memLp_const _
  have H := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (by simpa only [ENNReal.ofReal_ofNat] using hg)
    (by simpa only [ENNReal.ofReal_ofNat] using h1)
  simp only [Real.norm_eq_abs, abs_of_nonneg (h0 _), abs_one, mul_one, Real.rpow_two,
    ← Real.sqrt_eq_rpow, one_pow, integral_const, smul_eq_mul,
    mul_one] at H
  have hvol : mu.real univ=b-a := by
    rw [show mu=volume.restrict (Icc a b) by rfl,measureReal_restrict_apply_univ,
      Real.volume_real_Icc_of_le hab]
  rw [hvol] at H
  have hI : 0≤(∫ x in Icc a b, f x) := integral_nonneg h0
  have hJ : 0≤(∫ x in Icc a b, (f x)^2) := integral_nonneg fun _ => sq_nonneg _
  have L := pow_le_pow_left₀ hI H 2
  rw [mul_pow,Real.sq_sqrt hJ,Real.sq_sqrt (sub_nonneg.mpr hab),mul_comm] at L
  exact L

/-- On a fixed true rectangle, uniformly bounded coordinate-gradient
quadratic moments and one controlled positive-area reference mean
bound the full quadratic value moment relative to the reference level. -/
theorem fixed_rectangle_sq_bound_of_reference_mean {a b ell N C v0 : ℝ}
    (hab : a<b) (hell : 0<ell) (hN : 0≤N) (hC : 0≤C) (hv0 : 0<v0) :
    ∃ K≥0, ∀ u : OrbitPlane → ℝ, ContDiff ℝ ∞ u →
      (∫ p in rect a b ell, (orbD 0 u p)^2) +
      (∫ p in rect a b ell, (orbD 1 u p)^2) ≤ N →
      ∀ (E : Set OrbitPlane) (m : ℝ), MeasurableSet E → E⊆rect a b ell →
      v0≤volume.real E → |referenceMean E u-m|≤C →
      IntegrableOn (fun p => (u p-m)^2) (rect a b ell) ∧
      (∫ p in rect a b ell, (u p-m)^2)≤K := by
  let V := (b-a)*ell
  let D := Real.sqrt N * Real.sqrt V
  let B := C+(b-a+ell)*D/v0
  let Q := D/(b-a)+B
  have hV : 0<V := mul_pos (sub_pos.mpr hab) hell
  have hD : 0≤D := by positivity
  have hB : 0≤B := by dsimp [B]; positivity
  have hQ : 0≤Q := by dsimp [Q]; positivity
  let K := 2*((b-a)^2*N+V*Q^2)
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro u hu hgrad E m _hE hsub hsize hanch
  let G (i:Fin 2) := ∫ p in rect a b ell, (orbD i u p)^2
  have hG0 (i:Fin 2) : 0≤G i := integral_nonneg fun _ => sq_nonneg _
  have hG (i:Fin 2) : G i≤N := by
    fin_cases i
    · exact (le_add_of_nonneg_right (hG0 1)).trans hgrad
    · exact (le_add_of_nonneg_left (hG0 0)).trans hgrad
  have hL (i:Fin 2) : (∫ p in rect a b ell, |orbD i u p|)≤D := by
    have H := abs_integral_le_sqrt_moment (orbD_smooth hu i).continuous a b ell
    rw [volume_rect hab.le hell.le] at H
    exact H.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hG i)) (Real.sqrt_nonneg _))
  have hP : (∫ p in rect a b ell, |u p-mean a b ell u|)≤(b-a+ell)*D := by
    refine (poincare hu hab hell).trans ?_
    calc
      _≤(b-a)*D+ell*D :=
        add_le_add (mul_le_mul_of_nonneg_left (hL 0) (sub_nonneg.mpr hab.le))
          (mul_le_mul_of_nonneg_left (hL 1) hell.le)
      _=_ := by ring
  have hVE : 0<volume.real E := hv0.trans_le hsize
  have href : |referenceMean E u-mean a b ell u|≤(b-a+ell)*D/v0 := by
    refine (referenceMean_sub_mean_le hu.continuous hsub hVE).trans ?_
    exact (div_le_div_of_nonneg_right hP hVE.le).trans
      (div_le_div_of_nonneg_left (by positivity) hv0 hsize)
  have hM : |mean a b ell u-m|≤B := by
    have H := abs_add_le (m-referenceMean E u) (referenceMean E u-mean a b ell u)
    rw [show m-referenceMean E u+(referenceMean E u-mean a b ell u)=m-mean a b ell u by ring,
      abs_sub_comm m (mean a b ell u),abs_sub_comm m (referenceMean E u)] at H
    exact H.trans (add_le_add hanch href)
  let H (y:ℝ) := ∫ t in Icc a b, |orbD 0 u (t,y)|
  let J (y:ℝ) := ∫ t in Icc a b, (orbD 0 u (t,y))^2
  have hH : Continuous H := continuous_parametric_integral_of_continuous
    (f:=fun y t => |orbD 0 u (t,y)|)
    ((orbD_smooth hu 0).continuous.abs.comp continuous_swap) isCompact_Icc
  have hc0 : Continuous (fun p:OrbitPlane => (orbD 0 u p)^2) :=
    (orbD_smooth hu 0).continuous.pow 2
  have hJ : Continuous J := continuous_parametric_integral_of_continuous
    (f:=fun y t => (orbD 0 u (t,y))^2) (hc0.comp continuous_swap) isCompact_Icc
  have hHJ (y:ℝ) : (H y)^2≤(b-a)*J y := by
    have h := line_sq_le (f:=fun t:ℝ => |orbD 0 u (t,y)|)
      ((orbD_smooth hu 0).continuous.abs.comp
      (continuous_id.prodMk continuous_const)) (fun _ => abs_nonneg _) hab.le
    simpa only [Function.comp_apply,sq_abs,H,J] using h
  have hI : (∫ y in Icc 0 ell, (H y)^2)≤(b-a)*N := by
    have h := setIntegral_mono_on (intI (hH.pow 2) 0 ell)
      (intI (continuous_const.mul hJ) 0 ell) measurableSet_Icc (fun y _ => hHJ y)
    change (∫ y in Icc 0 ell, (H y)^2)≤∫ y in Icc 0 ell, (b-a)*J y at h
    rw [integral_const_mul] at h
    have hF := fubiniR_swap hc0 a b ell
    change G 0=∫ y in Icc 0 ell, J y at hF
    rw [←hF] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hG 0) (sub_nonneg.mpr hab.le))
  have hpoint (p:OrbitPlane) (hp:p∈rect a b ell) :
      (u p-m)^2≤2*((H p.2)^2+Q^2) := by
    have h := mean_pointwise_le hu hab hell p hp
    have h' := abs_add_le (u p-mean a b ell u) (mean a b ell u-m)
    rw [show u p-mean a b ell u+(mean a b ell u-m)=u p-m by ring] at h'
    have hbnd : |u p-m|≤H p.2+Q := by
      have hL' := div_le_div_of_nonneg_right (hL 1) (sub_nonneg.mpr hab.le)
      unfold Q
      linarith
    calc
      _=|u p-m|^2 := (sq_abs _).symm
      _≤(H p.2+Q)^2 := pow_le_pow_left₀ (abs_nonneg _) hbnd 2
      _≤_ := by nlinarith only [sq_nonneg (H p.2-Q)]
  have hInt : IntegrableOn (fun p => (u p-m)^2) (rect a b ell) :=
    intR ((hu.continuous.sub continuous_const).pow 2) a b ell
  refine ⟨hInt,?_⟩
  have hF : Continuous (fun p:OrbitPlane => (H p.2)^2) := (hH.pow 2).comp continuous_snd
  have h := setIntegral_mono_on hInt
    (intR (continuous_const.mul (hF.add continuous_const)) a b ell)
    (measurableSet_Icc.prod measurableSet_Icc) hpoint
  change (∫ p in rect a b ell, (u p-m)^2)≤
    ∫ p in rect a b ell, 2*((H p.2)^2+Q^2) at h
  rw [integral_const_mul,integral_add (intR hF a b ell) (intR continuous_const a b ell),
    integral_snd (f:=fun y => (H y)^2) (hH.pow 2) hab.le,constR hab.le hell.le] at h
  have hBnd := mul_le_mul_of_nonneg_left hI (sub_nonneg.mpr hab.le)
  refine h.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by norm_num))
  simpa only [pow_two,mul_assoc] using hBnd

end TruthMines.Results.KerrDeSitterUniqueness.NativeStrip
