/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder.AngularCutoff
public import TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces.PeriodicDerivatives
public import TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces.Product
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Bounded polar division on even periodic Hölder functions

The actual function `∂ₓu / sin x` has a removable singularity at every pole.
The local value at the pole is the cosine times the second derivative.
The proof uses the finite-order Hadamard identity in the normal coordinate
and retains every tangential derivative and the top Hölder estimate.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Set Metric MeasureTheory
open scoped NNReal Topology ContDiff

namespace TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder

open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

local notation "Plane" => ℝ × ℝ

variable {m : ℕ} {α : ℝ≥0}

/-- The literal removable quotient of the first partial derivative. -/
def sinDivisionX (u : Plane → ℝ) (z : Plane) : ℝ :=
  if Real.sin z.1 = 0 then Real.cos z.1 * partialX (partialX u) z
  else partialX u z / Real.sin z.1

private def unitIntervalMeasure : Measure ℝ := volume.restrict (Icc 0 1)

private instance : IsProbabilityMeasure unitIntervalMeasure where
  measure_univ := by rw [unitIntervalMeasure, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num

private def clamp01 (t : ℝ) : ℝ := min 1 (max 0 t)

private theorem clamp01_nonneg (t : ℝ) : 0 ≤ clamp01 t := le_min zero_le_one (le_max_left _ _)
private theorem clamp01_le_one (t : ℝ) : clamp01 t ≤ 1 := min_le_left _ _
private theorem clamp01_eq (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : clamp01 t = t := by
  rw [clamp01, max_eq_right ht.1, min_eq_right ht.2]

private def polarScale (t : ℝ) : Plane →L[ℝ] Plane :=
  clamp01 t • (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem polarScale_apply (t : ℝ) (z : Plane) :
    polarScale t z = (clamp01 t*z.1,z.2) := by
  simp [polarScale]

private theorem polarScale_continuous : Continuous polarScale := by
  have hc : Continuous clamp01 := continuous_const.min (continuous_const.max continuous_id)
  exact (hc.smul continuous_const).add continuous_const

private theorem polarScale_norm_le (t : ℝ) : ‖polarScale t‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  rw [polarScale_apply, Prod.norm_def, Prod.norm_def, one_mul, max_le_iff]
  refine ⟨?_, le_max_right _ _⟩
  rw [norm_mul, Real.norm_of_nonneg (clamp01_nonneg t)]
  exact ((mul_le_mul_of_nonneg_right (clamp01_le_one t) (norm_nonneg _)).trans_eq (one_mul _)).trans
    (le_max_left _ _)

private def polarOffset (a t : ℝ) : Plane := (a*(1-clamp01 t),0)

private theorem polarOffset_continuous (a : ℝ) : Continuous (polarOffset a) :=
  (continuous_const.mul (continuous_const.sub (continuous_const.min (continuous_const.max continuous_id)))).prodMk
    continuous_const

private def polarAverage (a : ℝ) (hα : 0 < α) (hα₁ : α ≤ 1) (u : EvenPeriodic2 (m+2) α) :
    BoundedHolder Plane ℝ m α :=
  affineAverageHolder unitIntervalMeasure polarScale_continuous (polarOffset_continuous a)
    polarScale_norm_le hα hα₁ (partialXXCLM u.val)

private theorem polarAverage_norm_le (a : ℝ) (hα : 0 < α) (hα₁ : α ≤ 1)
    (u : EvenPeriodic2 (m+2) α) : ‖polarAverage a hα hα₁ u‖ ≤ 2*‖u‖ := by
  refine (norm_affineAverageHolder_le unitIntervalMeasure polarScale_continuous
    (polarOffset_continuous a) polarScale_norm_le hα hα₁ _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact ((partialXXCLM : BoundedHolder Plane ℝ (m+2) α →L[ℝ] BoundedHolder Plane ℝ m α).le_opNorm
    u.val).trans ((mul_le_mul_of_nonneg_right norm_partialXXCLM_le (norm_nonneg _)).trans_eq (one_mul _))

private theorem polarAverage_eq_integral (a : ℝ) (hα : 0 < α) (hα₁ : α ≤ 1)
    (u : EvenPeriodic2 (m+2) α) (x y : ℝ) :
    polarAverage a hα hα₁ u (x,y) = ∫ t in (0:ℝ)..1, partialX (partialX u) (a+t*(x-a),y) := by
  rw [polarAverage, affineAverageHolder_apply, unitIntervalMeasure, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  change partialXXCLM u.val (polarScale t (x,y) + polarOffset a t) = _
  rw [polarScale_apply, polarOffset, Prod.mk_add_mk, clamp01_eq t ht, partialXXCLM_apply]
  congr 2 <;> ring

private theorem partialX_differentiable (u : EvenPeriodic2 (m+2) α) :
    Differentiable ℝ (partialX u) := by
  have h := (BoundedHolder.directionalCLM (1,0) u.val).contDiff.differentiable
    (by simp)
  rw [partialX_directionalCLM] at h
  exact h

private theorem polarAverage_spec (k : ℤ) (hα : 0 < α) (hα₁ : α ≤ 1)
    (u : EvenPeriodic2 (m+2) α) (x y : ℝ) :
    partialX u (x,y) = (x-(k:ℝ)*Real.pi) * polarAverage ((k:ℝ)*Real.pi) hα hα₁ u (x,y) := by
  let a := (k:ℝ)*Real.pi
  have hdiff : ∀ t ∈ uIcc (0:ℝ) 1,
      HasDerivAt (fun s : ℝ => partialX u (a+s*(x-a),y))
        ((x-a)*partialX (partialX u) (a+t*(x-a),y)) t := by
    intro t _
    have ht : HasDerivAt (fun s : ℝ => a+s*(x-a)) (x-a) t :=
      by simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (x-a)).const_add a
    have ht' : HasDerivAt (fun s : ℝ => (a+s*(x-a),y)) (x-a,0) t :=
      ht.prodMk (hasDerivAt_const t y)
    have h := (partialX_differentiable u (a+t*(x-a),y)).hasFDerivAt.comp_hasDerivAt t ht'
    have hvec : ((x-a), (0:ℝ)) = (x-a) • ((1:ℝ),(0:ℝ)) := by
      ext <;> simp
    rw [hvec, map_smul, smul_eq_mul] at h
    exact h
  have hc : Continuous (fun t : ℝ => (x-a)*partialX (partialX u) (a+t*(x-a),y)) := by
    rw [← show (partialXXCLM u.val : Plane → ℝ) = partialX (partialX u) from
      funext (partialXXCLM_apply u.val)]
    exact continuous_const.mul ((partialXXCLM u.val).contDiff.continuous.comp
      ((continuous_const.add (continuous_id.mul continuous_const)).prodMk continuous_const))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff (hc.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at h
  simp only [one_mul, zero_mul, add_zero] at h
  rw [show a+(x-a)=x by ring, show partialX u (a,y)=0 from partialX_pole_zero u k y, sub_zero] at h
  rw [polarAverage_eq_integral]
  exact h.symm

private def poleCoefficient (a : ℝ) (hα₁ : α ≤ 1) : BoundedHolder Plane ℝ m α :=
  BoundedHolder.affineHolder (ContinuousLinearMap.fst ℝ ℝ ℝ) (-a)
    (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ) hα₁ (poleSincInvHolder m α hα₁)

private theorem poleCoefficient_apply (a : ℝ) (hα₁ : α ≤ 1) (z : Plane) :
    poleCoefficient (m := m) a hα₁ z = poleSincInv (z.1-a) := by
  simp [poleCoefficient, sub_eq_add_neg]

private theorem poleCoefficient_norm_le (a : ℝ) (hα₁ : α ≤ 1) :
    ‖poleCoefficient (m := m) a hα₁‖ ≤ 2*‖poleSincInvHolder m α hα₁‖ :=
  BoundedHolder.norm_affineHolder_le _ _ _ _ _

private def poleFormula (a : ℝ) (hα : 0 < α) (hα₁ : α ≤ 1)
    (u : EvenPeriodic2 (m+2) α) : BoundedHolder Plane ℝ m α :=
  Real.cos a • BoundedHolder.mulHolder hα₁ (poleCoefficient a hα₁) (polarAverage a hα hα₁ u)

private theorem poleFormula_norm_le (a : ℝ) (hα : 0 < α) (hα₁ : α ≤ 1)
    (u : EvenPeriodic2 (m+2) α) :
    ‖poleFormula a hα hα₁ u‖ ≤ 16*2^m*‖poleSincInvHolder m α hα₁‖*‖u‖ := by
  rw [poleFormula, norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ 1 * ‖BoundedHolder.mulHolder hα₁ (poleCoefficient a hα₁) (polarAverage a hα hα₁ u)‖ := by
      gcongr
      exact Real.abs_cos_le_one a
    _ ≤ 1*(4*2^m*‖poleCoefficient (m := m) a hα₁‖*‖polarAverage a hα hα₁ u‖) := by
      gcongr
      exact BoundedHolder.norm_mulHolder_le _ _ _
    _ ≤ 1*(4*2^m*(2*‖poleSincInvHolder m α hα₁‖)*(2*‖u‖)) := by
      gcongr
      · exact poleCoefficient_norm_le a hα₁
      · exact polarAverage_norm_le a hα hα₁ u
    _ = _ := by ring

private theorem poleFormula_eq (k : ℤ) (hα : 0 < α) (hα₁ : α ≤ 1) (u : EvenPeriodic2 (m+2) α)
    (x y : ℝ) (hx : |x-(k:ℝ)*Real.pi| < 3*Real.pi/4) :
    sinDivisionX u (x,y) = poleFormula ((k:ℝ)*Real.pi) hα hα₁ u (x,y) := by
  let a := (k:ℝ)*Real.pi
  have ha : Real.sin a = 0 := Real.sin_int_mul_pi k
  have hac : Real.cos a ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq a]
  have hsin : Real.sin x = Real.sin (x-a)*Real.cos a := by
    conv_lhs => rw [show x = (x-a)+a by ring, Real.sin_add, ha, mul_zero, add_zero]
  rw [poleFormula, BoundedHolder.smul_apply, BoundedHolder.mulHolder_apply,
    poleCoefficient_apply, poleSincInv_eq hx.le]
  change sinDivisionX u (x,y) =
    Real.cos a * ((Real.sinc (x-a))⁻¹ * polarAverage a hα hα₁ u (x,y))
  by_cases hxa : x = a
  · subst x
    rw [sinDivisionX, ite_eq_left ha, sub_self, Real.sinc_zero, inv_one, one_mul, polarAverage_eq_integral]
    simp
  · have hna : x-a ≠ 0 := sub_ne_zero.mpr hxa
    have hs : Real.sin (x-a) ≠ 0 := by
      rcases lt_or_gt_of_ne hna with hn | hp
      · exact (Real.sin_neg_of_neg_of_neg_pi_lt hn (by
          linarith [(abs_lt.mp hx).1, Real.pi_pos])).ne
      · exact (Real.sin_pos_of_pos_of_lt_pi hp (by
          linarith [(abs_lt.mp hx).2, Real.pi_pos])).ne'
    have hc : Real.cos a ≠ 0 := by intro hz; rw [hz] at hac; norm_num at hac
    have hsx : Real.sin x ≠ 0 := hsin ▸ mul_ne_zero hs hc
    rw [sinDivisionX, ite_eq_right hsx, polarAverage_spec k hα hα₁ u x y, hsin,
      Real.sinc_of_ne_zero hna]
    field_simp
    linear_combination -((x-a)*polarAverage a hα hα₁ u (x,y)) * hac

private theorem exists_near_pole (x : ℝ) : ∃ k : ℤ, |x-(k:ℝ)*Real.pi| ≤ Real.pi/2 := by
  let k := ⌊(x+Real.pi/2)/Real.pi⌋
  have h₁ := Int.sub_floor_div_mul_nonneg (x+Real.pi/2) Real.pi_pos
  have h₂ := Int.sub_floor_div_mul_lt (x+Real.pi/2) Real.pi_pos
  refine ⟨k, abs_le.2 ⟨?_, ?_⟩⟩ <;> dsimp [k] <;> linarith

/-- A constant uniform across all the poles and both angular variables. -/
def sinDivisionBound (m : ℕ) (α : ℝ≥0) (hα₁ : α ≤ 1) : ℝ :=
  32*2^m*‖poleSincInvHolder m α hα₁‖ * max 1 (2 / (Real.pi/4)^(α:ℝ))

theorem sinDivisionX_bounds (hα : 0 < α) (hα₁ : α ≤ 1)
    (u : EvenPeriodic2 (m+2) α) :
    HolderJetBoundsOn m α (sinDivisionBound m α hα₁ * ‖u‖) (sinDivisionX u) univ := by
  let C := 32*2^m*‖poleSincInvHolder m α hα₁‖*‖u‖
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have h := HolderJetBoundsOn.of_local (m := m) (α := α) (f := sinDivisionX u) (s := univ) (r := Real.pi/4)
    (C := C) (by positivity) hC
  have hh : ∀ z : Plane, z ∈ (univ : Set Plane) → ∃ g : Plane → ℝ,
      EqOn (sinDivisionX u) g (ball z (Real.pi/4)) ∧
      HolderJetBoundsOn m α C g (ball z (Real.pi/4)) := by
    intro z _
    obtain ⟨k,hk⟩ := exists_near_pole z.1
    let g := poleFormula ((k:ℝ)*Real.pi) hα hα₁ u
    refine ⟨g, ?_, ?_⟩
    · intro w hw
      have hd : |w.1-z.1| < Real.pi/4 := by
        have hd' := mem_ball.mp hw
        rw [dist_eq_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs] at hd'
        exact (lt_of_le_of_lt (le_max_left _ _) hd')
      apply poleFormula_eq k hα hα₁ u w.1 w.2
      calc
        _ = |(w.1-z.1)+(z.1-(k:ℝ)*Real.pi)| := by congr 1; ring
        _ ≤ |w.1-z.1|+|z.1-(k:ℝ)*Real.pi| := abs_add_le _ _
        _ < _ := by linarith
    · have hg := (HolderJetBoundsOn.ofBoundedHolder g hα₁).mono
        (subset_univ (ball z (Real.pi/4)))
      have hnorm := poleFormula_norm_le ((k:ℝ)*Real.pi) hα hα₁ u
      have hc : 2*‖g‖ ≤ C := by
        change 2*‖poleFormula ((k:ℝ)*Real.pi) hα hα₁ u‖ ≤ _
        calc
          _ ≤ 2*(16*2^m*‖poleSincInvHolder m α hα₁‖*‖u‖) :=
            mul_le_mul_of_nonneg_left hnorm (by norm_num)
          _ = C := by unfold C; ring
      exact ⟨hg.smooth, fun n hn w hw => (hg.norm_le n hn w hw).trans hc,
        fun n hn w hw v hv => (hg.norm_sub_le n hn w hw v hv).trans
          (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg dist_nonneg _))⟩
  have he : max C (2*C/(Real.pi/4)^(α:ℝ)) = sinDivisionBound m α hα₁*‖u‖ := by
    rw [sinDivisionBound]
    let B : ℝ := 32*2^m*‖poleSincInvHolder m α hα₁‖
    have hB : 0 ≤ B := by dsimp [B]; positivity
    change max (B*‖u‖) (2*(B*‖u‖)/(Real.pi/4)^(α:ℝ)) =
      B * max 1 (2/(Real.pi/4)^(α:ℝ)) * ‖u‖
    rw [show 2*(B*‖u‖)/(Real.pi/4)^(α:ℝ) =
      B*(2/(Real.pi/4)^(α:ℝ))*‖u‖ by ring,
      show B*‖u‖ = B*1*‖u‖ by ring, ← max_mul_of_nonneg _ _ (norm_nonneg u),
      ← mul_max_of_nonneg _ _ hB]
  rw [← he]
  exact h hh

end TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder
end
