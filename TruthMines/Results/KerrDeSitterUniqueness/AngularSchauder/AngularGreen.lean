/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder.AngularOperator
public import TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder.AngularMean
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # Green's identity for the actual zonal angular operator

The polar boundary terms vanish by genuine even periodicity, not by
an additional boundary condition.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped NNReal ContDiff

namespace TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder

open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

local notation "Plane" => ℝ × ℝ
variable {m : ℕ} {α : ℝ≥0}

private theorem partialX_contDiff (u : EvenPeriodic2 (m+2) α) :
    ContDiff ℝ (m+1 : ℕ) (partialX u) := by
  change ContDiff ℝ (m+1 : ℕ) (partialX (u.val : Plane → ℝ))
  rw [← partialX_directionalCLM]
  exact (BoundedHolder.directionalCLM (1,0) u.val).contDiff

private theorem sliceX_hasDerivAt {f : Plane → ℝ} (hf : Differentiable ℝ f) (x y : ℝ) :
    HasDerivAt (fun t => f (t,y)) (partialX f (x,y)) x :=
  (hf (x,y)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))

private theorem flux_derivative (i : ℕ) (u : EvenPeriodic2 (m+2) α) (y x : ℝ) :
    HasDerivAt (fun t => Real.sin t^i * partialX u (t,y))
      ((i:ℝ)*Real.sin x^(i-1)*Real.cos x*partialX u (x,y) +
        Real.sin x^i * partialX (partialX u) (x,y)) x := by
  have hp := sliceX_hasDerivAt ((partialX_contDiff u).differentiable (by simp)) x y
  exact ((Real.hasDerivAt_sin x).pow i).mul hp

private theorem flux_zero_at_poles (i : ℕ) (u : EvenPeriodic2 (m+2) α) (y : ℝ) :
    Real.sin 0^i * partialX u (0,y) = 0 ∧
      Real.sin Real.pi^i * partialX u (Real.pi,y) = 0 := by
  have h0 := partialX_pole_zero (m := m+1) u 0 y
  have h1 := partialX_pole_zero (m := m+1) u 1 y
  simp only [Int.cast_zero,zero_mul,Int.cast_one,one_mul] at h0 h1
  rw [h0,h1,mul_zero,mul_zero]
  exact ⟨rfl,rfl⟩

private def axisX (hα : 0 < α) (hα₁ : α ≤ 1) (i : ℕ) (u : EvenPeriodic2 (m+2) α) :
    EvenPeriodic2 m α :=
  secondXCLM u + (i:ℝ) • cotDerivativeXCLM hα hα₁ u

private theorem axisX_eval (hα : 0 < α) (hα₁ : α ≤ 1) (i : ℕ)
    (u : EvenPeriodic2 (m+2) α) (x y : ℝ) (hx : Real.sin x ≠ 0) :
    axisX hα hα₁ i u (x,y) =
      partialX (partialX u) (x,y) + i*(Real.cos x/Real.sin x)*partialX u (x,y) := by
  simp only [axisX,EvenPeriodic2.add_apply,EvenPeriodic2.smul_apply,secondXCLM_apply,
    cotDerivativeXCLM_apply,sinDivisionX,ite_eq_right hx]
  ring

private theorem flux_matches (hα : 0 < α) (hα₁ : α ≤ 1) (i : ℕ)
    (u : EvenPeriodic2 (m+2) α) (x y : ℝ) (hx : Real.sin x ≠ 0) :
    Real.sin x^i * axisX hα hα₁ i u (x,y) =
      (i:ℝ)*Real.sin x^(i-1)*Real.cos x*partialX u (x,y) +
        Real.sin x^i*partialX (partialX u) (x,y) := by
  rw [axisX_eval hα hα₁ i u x y hx]
  cases i with
  | zero => simp
  | succ i =>
    rw [Nat.succ_sub_one,pow_succ]
    field_simp
    ring

/-- One-variable integration by parts with the genuine smooth polar flux. -/
private theorem axisX_green_slice (hα : 0 < α) (hα₁ : α ≤ 1) (i : ℕ)
    (u : EvenPeriodic2 (m+2) α) {v : Plane → ℝ} (hv : ContDiff ℝ 1 v) (y : ℝ) :
    (∫ x in (0:ℝ)..Real.pi, Real.sin x^i * v (x,y) * axisX hα hα₁ i u (x,y)) =
      -(∫ x in (0:ℝ)..Real.pi, Real.sin x^i*partialX v (x,y)*partialX u (x,y)) := by
  let F : ℝ → ℝ := fun x => Real.sin x^i*partialX u (x,y)
  let F' : ℝ → ℝ := fun x => (i:ℝ)*Real.sin x^(i-1)*Real.cos x*partialX u (x,y) +
        Real.sin x^i*partialX (partialX u) (x,y)
  have hcX := (partialX_contDiff u).continuous
  have hcXX : Continuous (partialX (partialX u)) := by
    have h := (partialX_contDiff u).continuous_fderiv (by simp)
    exact h.clm_apply continuous_const
  have hcvX : Continuous (partialX v) := (hv.continuous_fderiv (by simp)).clm_apply continuous_const
  have hslice : Continuous (fun x : ℝ => (x,y)) := continuous_id.prodMk continuous_const
  have hcF' : Continuous F' := by
    dsimp [F']
    exact (((continuous_const.mul (Real.continuous_sin.pow _)).mul Real.continuous_cos).mul
      (hcX.comp hslice)).add ((Real.continuous_sin.pow _).mul (hcXX.comp hslice))
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (0:ℝ)) (b := Real.pi)
    (u := fun x => v (x,y)) (u' := fun x => partialX v (x,y))
    (v := F) (v' := F')
    (fun x _ => sliceX_hasDerivAt (hv.differentiable (by norm_num)) x y)
    (fun x _ => flux_derivative i u y x)
    ((hcvX.comp hslice).intervalIntegrable _ _) (hcF'.intervalIntegrable _ _)
  obtain ⟨h0,h1⟩ := flux_zero_at_poles i u y
  change F 0 = 0 at h0
  change F Real.pi = 0 at h1
  rw [h0,h1,mul_zero,mul_zero,sub_self,zero_sub] at hparts
  calc
    _ = ∫ x in (0:ℝ)..Real.pi, v (x,y)*F' x := by
      apply intervalIntegral.integral_congr_Ioo_of_le Real.pi_pos.le
      intro x hx
      change Real.sin x^i * v (x,y) * axisX hα hα₁ i u (x,y) = v (x,y)*F' x
      rw [show Real.sin x^i * v (x,y) * axisX hα hα₁ i u (x,y) =
        v (x,y)*(Real.sin x^i * axisX hα hα₁ i u (x,y)) by ring,
        flux_matches hα hα₁ i u x y (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne']
    _ = _ := by
      rw [hparts]
      congr 1
      apply intervalIntegral.integral_congr
      intro x _
      dsimp [F]
      ring

private theorem axisX_green (hα : 0 < α) (hα₁ : α ≤ 1) (i j : ℕ)
    (u : EvenPeriodic2 (m+2) α) {v : Plane → ℝ} (hv : ContDiff ℝ 1 v) :
    angularIntegral i j (fun z => v z*axisX hα hα₁ i u z) =
      -angularIntegral i j (fun z => partialX v z*partialX u z) := by
  have hcvX : Continuous (partialX v) := (hv.continuous_fderiv (by simp)).clm_apply continuous_const
  rw [← angularIntegral_swap i j, ← angularIntegral_swap i j (f := fun z => partialX v z*partialX u z),
    angularIntegral_eq_iterated j i, angularIntegral_eq_iterated j i]
  · rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro y _
    calc
      _ = Real.sin y^j * (∫ x in (0:ℝ)..Real.pi, Real.sin x^i*v (x,y)*axisX hα hα₁ i u (x,y)) := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro x _
        ring
      _ = _ := by
        rw [axisX_green_slice hα hα₁ i u hv, mul_neg, ← intervalIntegral.integral_const_mul]
        congr 1
        apply intervalIntegral.integral_congr
        intro x _
        ring
  · exact ((hcvX.mul (partialX_contDiff u).continuous).comp (continuous_snd.prodMk continuous_fst))
  · exact ((hv.continuous.mul (axisX hα hα₁ i u).contDiff.continuous).comp
      (continuous_snd.prodMk continuous_fst))


private theorem partialY_eq_partialX_swapped {f : Plane → ℝ} (hf : Differentiable ℝ f) (x y : ℝ) :
    partialX (fun z : Plane => f (z.2,z.1)) (y,x) = partialY f (x,y) := by
  have hs : Differentiable ℝ (fun z : Plane => f (z.2,z.1)) :=
    hf.comp (differentiable_snd.prodMk differentiable_fst)
  rw [partialX_eq_deriv _ _ (hs _),partialY_eq_deriv _ _ (hf _)]

private def axisY (hα : 0 < α) (hα₁ : α ≤ 1) (j : ℕ) (u : EvenPeriodic2 (m+2) α) :
    EvenPeriodic2 m α :=
  swapCLM hα₁ (axisX hα hα₁ j (swapCLM hα₁ u))

private theorem axisY_green (hα : 0 < α) (hα₁ : α ≤ 1) (i j : ℕ)
    (u : EvenPeriodic2 (m+2) α) {v : Plane → ℝ} (hv : ContDiff ℝ 1 v) :
    angularIntegral i j (fun z => v z*axisY hα hα₁ j u z) =
      -angularIntegral i j (fun z => partialY v z*partialY u z) := by
  have hvs : ContDiff ℝ 1 (fun z : Plane => v (z.2,z.1)) :=
    hv.comp (contDiff_snd.prodMk contDiff_fst)
  have h := axisX_green hα hα₁ j i (swapCLM hα₁ u) hvs
  rw [← angularIntegral_swap i j, ← angularIntegral_swap i j (f := fun z => partialY v z*partialY u z)]
  have hs : partialX (swapCLM hα₁ u) = fun z => partialY u (z.2,z.1) := by
    rw [show (swapCLM hα₁ u : Plane → ℝ) = fun z => u (z.2,z.1) from
      funext (fun z => swapCLM_apply hα₁ u z.1 z.2)]
    exact funext fun z => partialY_eq_partialX_swapped (u.contDiff.differentiable (by simp)) z.2 z.1
  have hvs' : partialX (fun z : Plane => v (z.2,z.1)) = fun z => partialY v (z.2,z.1) :=
    funext fun z => partialY_eq_partialX_swapped (hv.differentiable (by norm_num)) z.2 z.1
  rw [hs,hvs'] at h
  simpa only [axisY,swapCLM_apply] using h

private theorem operator_decomposition (hα : 0 < α) (hα₁ : α ≤ 1) (i j : ℕ)
    (k ν : ℝ) (u : EvenPeriodic2 (m+2) α) (z : Plane) :
    weightedAngularOperator hα hα₁ i j k ν u z =
      k^2*axisX hα hα₁ i u z + axisY hα hα₁ j u z - ν*u z := by
  obtain ⟨x,y⟩ := z
  simp only [weightedAngularOperator,weightedAngularLaplacian,axisX,axisY,
    secondYCLM,cotDerivativeYCLM,ContinuousLinearMap.comp_apply,sub_apply,add_apply,smul_apply,
    EvenPeriodic2.sub_apply,EvenPeriodic2.add_apply,EvenPeriodic2.smul_apply,swapCLM_apply,
    angularInclusionCLM_apply]
  ring

/-- Actual weighted Green identity for every genuine test having one
continuous derivative. In particular no artificial conditions are imposed
on the open polar cells or their corners. -/
theorem weightedAngularOperator_green (hα : 0 < α) (hα₁ : α ≤ 1) (i j : ℕ)
    (k ν : ℝ) (u : EvenPeriodic2 (m+2) α) {v : Plane → ℝ} (hv : ContDiff ℝ 1 v) :
    angularIntegral i j (fun z => v z*weightedAngularOperator hα hα₁ i j k ν u z) =
      -(k^2*angularIntegral i j (fun z => partialX v z*partialX u z)) -
      angularIntegral i j (fun z => partialY v z*partialY u z) -
      ν*angularIntegral i j (fun z => v z*u z) := by
  have hX := axisX_green hα hα₁ i j u hv
  have hY := axisY_green hα hα₁ i j u hv
  have hcx : Continuous (fun z => v z*axisX hα hα₁ i u z) := hv.continuous.mul (axisX hα hα₁ i u).contDiff.continuous
  have hcy : Continuous (fun z => v z*axisY hα hα₁ j u z) := hv.continuous.mul (axisY hα hα₁ j u).contDiff.continuous
  have hc0 : Continuous (fun z => v z*u z) := hv.continuous.mul u.contDiff.continuous
  rw [show (fun z => v z*weightedAngularOperator hα hα₁ i j k ν u z) =
      fun z => (k^2*(v z*axisX hα hα₁ i u z) + v z*axisY hα hα₁ j u z) - ν*(v z*u z) by
        funext z
        rw [operator_decomposition]
        ring,
    angularIntegral_sub i j (f := fun z => k^2*(v z*axisX hα hα₁ i u z)+v z*axisY hα hα₁ j u z)
      (g := fun z => ν*(v z*u z)) ((continuous_const.mul hcx).add hcy) (continuous_const.mul hc0),
    angularIntegral_add i j (f := fun z => k^2*(v z*axisX hα hα₁ i u z))
      (continuous_const.mul hcx) hcy, angularIntegral_smul, angularIntegral_smul,hX,hY]
  ring

set_option synthInstance.maxHeartbeats 350000 in
/-- Actual range of the unshifted angular operator lies in its weighted
mean-zero subspace. -/
theorem weightedAngularLaplacian_mean_zero (hα : 0 < α) (hα₁ : α ≤ 1) (i j : ℕ)
    (k : ℝ) (u : EvenPeriodic2 (m+2) α) :
    angularMeanCLM i j (weightedAngularLaplacian hα hα₁ i j k u) = 0 := by
  rw [angularMean_eq_zero_iff]
  have h := weightedAngularOperator_green hα hα₁ i j k 0 u
    (v := fun _ => 1) contDiff_const
  have hz : angularIntegral i j (fun _ => 0) = 0 := by simp [angularIntegral]
  simpa [partialX,partialY,weightedAngularOperator,hz] using h

/-- The true energy identity for the zonal operator. -/
theorem weightedAngularOperator_energy (hα : 0 < α) (hα₁ : α ≤ 1) (i j : ℕ)
    (k ν : ℝ) (u : EvenPeriodic2 (m+2) α) :
    angularIntegral i j (fun z => u z*weightedAngularOperator hα hα₁ i j k ν u z) =
      -(k^2*angularIntegral i j (fun z => partialX u z^2)) -
      angularIntegral i j (fun z => partialY u z^2) -
      ν*angularIntegral i j (fun z => u z^2) := by
  simpa only [pow_two] using weightedAngularOperator_green hα hα₁ i j k ν u
    (u.contDiff.of_le (by exact_mod_cast (show 1 ≤ m+2 by omega)))

end TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder
end
