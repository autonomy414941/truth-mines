/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeRectangleThreeHalvesBound
import all TruthMines.Results.KerrDeSitterUniqueness.NativeRectangleThreeHalvesBound
import all TruthMines.Results.KerrDeSitterUniqueness.NativeStripPoincare

/-! # Three-halves rectangle moments with a positive-area reference mean

The actual coordinate derivative moments and the genuine positive-area
reference mean fix the level of the scalar function on the rectangle.
This is the three-halves counterpart of the quadratic reference estimate.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped ContDiff ENNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.NativeStrip

/-- A fixed true rectangle with bounded three-halves coordinate
gradient moments and one controlled positive-area reference mean
has a bounded three-halves value moment relative to that level. -/
theorem fixed_rectangle_threeHalves_bound_of_reference_mean {a b ell E C v0 : ℝ}
    (hab : a<b) (hell : 0<ell) (hE : 0≤E) (hC : 0≤C) (hv0 : 0<v0) :
    ∃ K≥0, ∀ u : OrbitPlane → ℝ, ContDiff ℝ ∞ u →
      (∫ p in rect a b ell, |orbD 0 u p|^(3/2:ℝ)) +
      (∫ p in rect a b ell, |orbD 1 u p|^(3/2:ℝ)) ≤ E →
      ∀ (F : Set OrbitPlane) (m : ℝ), MeasurableSet F → F⊆rect a b ell →
      v0≤volume.real F → |referenceMean F u-m|≤C →
      IntegrableOn (fun p => |u p-m|^(3/2:ℝ)) (rect a b ell) ∧
      (∫ p in rect a b ell, |u p-m|^(3/2:ℝ))≤K := by
  let A := (b-a)*ell
  let D := E^(2/3:ℝ)*A^(1/3:ℝ)
  let B := C+(b-a+ell)*D/v0
  let Q := D/(b-a)+B
  have hA : 0 < A := mul_pos (sub_pos.mpr hab) hell
  have hD : 0 ≤ D := by positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  let K := (2:ℝ)^(3/2:ℝ)*((b-a)*((b-a)^(1/2:ℝ)*E) + A*Q^(3/2:ℝ))
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro u hu hgrad F m _hF hsub hsize hanch
  let G (i : Fin 2) := ∫ p in rect a b ell, |orbD i u p|^(3/2:ℝ)
  have hG0 (i:Fin 2) : 0 ≤ G i := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have hG (i:Fin 2) : G i ≤ E := by
    fin_cases i
    · exact (le_add_of_nonneg_right (hG0 1)).trans hgrad
    · exact (le_add_of_nonneg_left (hG0 0)).trans hgrad
  have hL (i:Fin 2) : (∫ p in rect a b ell, |orbD i u p|) ≤ D := by
    refine (bulk_holder (orbD_smooth hu i).continuous.abs (fun _ => abs_nonneg _) hab.le hell.le).trans ?_
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (hG0 i) (hG i) (by norm_num)) (Real.rpow_nonneg hA.le _)
  have hbulk : (∫ p in rect a b ell, |u p-mean a b ell u|) ≤ (b-a+ell)*D := by
    refine (poincare hu hab hell).trans ?_
    calc
      _ ≤ (b-a)*D+ell*D :=
        add_le_add (mul_le_mul_of_nonneg_left (hL 0) (sub_nonneg.mpr hab.le))
          (mul_le_mul_of_nonneg_left (hL 1) hell.le)
      _ = _ := by ring
  have hVF : 0<volume.real F := hv0.trans_le hsize
  have href : |referenceMean F u-mean a b ell u|≤(b-a+ell)*D/v0 := by
    refine (referenceMean_sub_mean_le hu.continuous hsub hVF).trans ?_
    exact (div_le_div_of_nonneg_right hbulk hVF.le).trans
      (div_le_div_of_nonneg_left (by positivity) hv0 hsize)
  have hM : |mean a b ell u-m|≤B := by
    have H := abs_add_le (m-referenceMean F u) (referenceMean F u-mean a b ell u)
    rw [show m-referenceMean F u+(referenceMean F u-mean a b ell u)=m-mean a b ell u by ring,
      abs_sub_comm m (mean a b ell u),abs_sub_comm m (referenceMean F u)] at H
    exact H.trans (add_le_add hanch href)
  let H (y:ℝ) := ∫ t in Icc a b, |orbD 0 u (t,y)|
  let J (y:ℝ) := ∫ t in Icc a b, |orbD 0 u (t,y)|^(3/2:ℝ)
  have hH : Continuous H := continuous_parametric_integral_of_continuous
    (f := fun y t => |orbD 0 u (t,y)|)
    ((orbD_smooth hu 0).continuous.abs.comp continuous_swap) isCompact_Icc
  have hJ : Continuous J := continuous_parametric_integral_of_continuous
    (f := fun y t => |orbD 0 u (t,y)|^(3/2:ℝ))
    ((continuous_threeHalves (orbD_smooth hu 0).continuous.abs).comp continuous_swap) isCompact_Icc
  have hHp : ∀ y, 0 ≤ H y := fun _ => integral_nonneg fun _ => abs_nonneg _
  have hHJ (y:ℝ) : (H y)^(3/2:ℝ) ≤ J y * (b-a)^(1/2:ℝ) :=
    line_threeHalves ((orbD_smooth hu 0).continuous.abs.comp
      (continuous_id.prodMk continuous_const)) (fun _ => abs_nonneg _) hab.le
  have hI : (∫ y in Icc 0 ell, (H y)^(3/2:ℝ)) ≤ E*(b-a)^(1/2:ℝ) := by
    have h := setIntegral_mono_on (intI (continuous_threeHalves hH) 0 ell)
      (intI (hJ.mul continuous_const) 0 ell) measurableSet_Icc (fun y _ => hHJ y)
    change (∫ y in Icc 0 ell, (H y)^(3/2:ℝ)) ≤
      ∫ y in Icc 0 ell, J y * (b-a)^(1/2:ℝ) at h
    rw [integral_mul_const] at h
    have hF := fubiniR_swap (continuous_threeHalves (orbD_smooth hu 0).continuous.abs) a b ell
    change G 0 = ∫ y in Icc 0 ell, J y at hF
    rw [← hF] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hG 0) (by positivity))
  have hpoint (p:OrbitPlane) (hp:p∈rect a b ell) :
      |u p-m|^(3/2:ℝ) ≤ (2:ℝ)^(3/2:ℝ)*((H p.2)^(3/2:ℝ)+Q^(3/2:ℝ)) := by
    have h := mean_pointwise_le hu hab hell p hp
    have h' := abs_add_le (u p-mean a b ell u) (mean a b ell u-m)
    rw [show u p-mean a b ell u+(mean a b ell u-m)=u p-m by ring] at h'
    have hbnd : |u p-m| ≤ H p.2 + Q := by
      have hL' := div_le_div_of_nonneg_right (hL 1) (sub_nonneg.mpr hab.le)
      unfold Q
      linarith
    exact (Real.rpow_le_rpow (abs_nonneg _) hbnd (by norm_num)).trans
      (pow_add_bound (hHp _) hQ)
  have hInt : IntegrableOn (fun p => |u p-m|^(3/2:ℝ)) (rect a b ell) :=
    intR (continuous_threeHalves (hu.continuous.sub continuous_const).abs) a b ell
  refine ⟨hInt, ?_⟩
  have hF : Continuous (fun p:OrbitPlane => (H p.2)^(3/2:ℝ)) :=
    (continuous_threeHalves hH).comp continuous_snd
  have h := setIntegral_mono_on hInt
    (intR (continuous_const.mul (hF.add continuous_const)) a b ell)
    (measurableSet_Icc.prod measurableSet_Icc) hpoint
  change (∫ p in rect a b ell, |u p-m|^(3/2:ℝ)) ≤
    ∫ p in rect a b ell, (2:ℝ)^(3/2:ℝ)*((H p.2)^(3/2:ℝ)+Q^(3/2:ℝ)) at h
  rw [integral_const_mul, integral_add (intR hF a b ell) (intR continuous_const a b ell),
    integral_snd (continuous_threeHalves hH) hab.le, constR hab.le hell.le] at h
  refine h.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity))
  rw [mul_comm ((b-a)^(1/2:ℝ)) E]
  exact mul_le_mul_of_nonneg_left hI (sub_nonneg.mpr hab.le)

end TruthMines.Results.KerrDeSitterUniqueness.NativeStrip
