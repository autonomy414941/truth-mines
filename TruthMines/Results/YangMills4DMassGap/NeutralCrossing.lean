/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.NeutralRenyiAngle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import all TruthMines.Results.YangMills4DMassGap.RenyiAngleWindows
import Mathlib.Tactic

/-! # Necessary neutral crossing response

The sector interval, derivative and weight bound are explicit;
no exclusion of the Wilson neutral stall is inferred without
the additional uniform response hypothesis.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology
open TruthMines.Results.YangMills4DMassGap.RenyiAngle
namespace TruthMines.Results.YangMills4DMassGap.NeutralAngle

theorem neutral_angle_separation :
    (63/1000:ℝ)<Real.sqrt (99/100)*(angle (39/1000)-angle (29/1250)):=by
  let x:ℝ:=108017/1000000
  let y:ℝ:=140325/1000000
  have hx:Real.sqrt (Real.exp ((29/1250:ℝ)/2)-1)≤x:=by
    have H:=Real.exp_bound' (x:=(29/2500:ℝ)) (by norm_num) (by norm_num) (n:=9) (by decide)
    norm_num [Finset.sum_range_succ,Nat.factorial] at H
    exact Real.sqrt_le_iff.mpr ⟨by norm_num [x],by norm_num [x];linarith⟩
  have hy:y≤Real.sqrt (Real.exp ((39/1000:ℝ)/2)-1):=by
    have H:=Real.sum_le_exp_of_nonneg (x:=(39/2000:ℝ)) (by norm_num) 9
    norm_num [Finset.sum_range_succ,Nat.factorial] at H
    exact Real.le_sqrt_of_sq_le (by norm_num [y];linarith)
  have hl:=Real.arctan_mono hy
  have hu:=Real.arctan_mono hx
  have hm:=atan_remainder_monotone (show x≤y by norm_num [x,y])
  have hp:atanLowerPrimitive y-atanLowerPrimitive x≤Real.arctan y-Real.arctan x:=by linarith
  have hnum:(63/1000:ℝ)<(994/1000)*(2*(atanLowerPrimitive y-atanLowerPrimitive x)):=by
    norm_num [atanLowerPrimitive,x,y]
  have H:2*(atanLowerPrimitive y-atanLowerPrimitive x)≤angle (39/1000)-angle (29/1250):=by
    unfold angle
    simpa only [mul_sub] using mul_le_mul_of_nonneg_left (hp.trans (sub_le_sub hl hu)) (by norm_num : (0:ℝ)≤2)
  have hs:(994/1000:ℝ)≤Real.sqrt (99/100):=Real.le_sqrt_of_sq_le (by norm_num)
  have hpos:0≤angle (39/1000)-angle (29/1250):=by nlinarith [H,hnum]
  exact hnum.trans_le ((mul_le_mul_of_nonneg_left H (by norm_num)).trans
    (mul_le_mul_of_nonneg_right hs hpos))

theorem neutral_crossing_integral {a c:ℝ}(hac:a<c)(α d K w:ℝ→ℝ)
    (hα:ContinuousOn α (Icc a c))(ha:α a=29/1250)(hc:α c=39/1000)
    (_hpos:∀x∈Ioo a c,0<α x)
    (hd:∀x∈Ioo a c,HasDerivAt (angle∘α) (d x) x)
    (hi:IntervalIntegrable d volume a c)(hK:IntervalIntegrable K volume a c)
    (hw:∀x∈Icc a c,(99/100:ℝ)≤w x)
    (hbound:∀x∈Icc a c,Real.sqrt (w x)*|d x|≤K x):
    (63/1000:ℝ)<∫x in a..c,K x:=by
  have hcont:Continuous angle:=by unfold angle;fun_prop
  have hF:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hac.le (hcont.comp_continuousOn hα) hd hi
  rw [Function.comp_apply,Function.comp_apply,ha,hc] at hF
  have hi':IntervalIntegrable (fun x=>Real.sqrt (99/100)*d x) volume a c:=hi.const_mul _
  have H:=intervalIntegral.integral_mono_on hac.le hi' hK (fun x hx=>by
    have hs:=Real.sqrt_le_sqrt (hw x hx)
    calc
      _≤Real.sqrt (99/100)*|d x|:=mul_le_mul_of_nonneg_left (le_abs_self _) (Real.sqrt_nonneg _)
      _≤Real.sqrt (w x)*|d x|:=mul_le_mul_of_nonneg_right hs (abs_nonneg _)
      _≤_:=hbound x hx)
  rw [intervalIntegral.integral_const_mul,hF] at H
  exact neutral_angle_separation.trans_le H

/-- A crossing of width at most Delta requires a genuine point
with K>0.063/Delta. This uses only the actual local comparison. -/
theorem neutral_crossing_exists_large {a c Delta:ℝ}(hac:a<c)(hDelta:c-a≤Delta)
    (α d K w:ℝ→ℝ)(hα:ContinuousOn α (Icc a c))(ha:α a=29/1250)(hc:α c=39/1000)
    (hpos:∀x∈Ioo a c,0<α x)
    (hd:∀x∈Ioo a c,HasDerivAt (angle∘α) (d x) x)
    (hi:IntervalIntegrable d volume a c)(hK:IntervalIntegrable K volume a c)
    (hw:∀x∈Icc a c,(99/100:ℝ)≤w x)
    (hbound:∀x∈Icc a c,Real.sqrt (w x)*|d x|≤K x):
    ∃x∈Icc a c,(63/1000:ℝ)/Delta<K x:=by
  have hD:0<Delta:=sub_pos.mpr hac |>.trans_le hDelta
  by_contra! hnot
  have H:=neutral_crossing_integral hac α d K w hα ha hc hpos hd hi hK hw hbound
  have H1:=intervalIntegral.integral_mono_on hac.le hK
    (intervalIntegrable_const (c:=(63/1000:ℝ)/Delta)) (fun x hx=>hnot x hx)
  rw [intervalIntegral.integral_const,smul_eq_mul] at H1
  have h2:(c-a)*((63/1000:ℝ)/Delta)≤63/1000:=by
    calc
      _≤Delta*((63/1000:ℝ)/Delta):=mul_le_mul_of_nonneg_right hDelta (by positivity)
      _=_:=by field_simp [hD.ne']
  linarith [H.trans_le (H1.trans h2)]

end TruthMines.Results.YangMills4DMassGap.NeutralAngle
end
