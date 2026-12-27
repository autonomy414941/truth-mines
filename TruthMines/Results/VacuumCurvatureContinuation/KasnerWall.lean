module

public import TruthMines.Results.VacuumCurvatureContinuation.KasnerMetric
public import TruthMines.Results.VacuumCurvatureContinuation.Probe
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform margins at the Kasner wall -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.Results.VacuumCumulativeContinuation
namespace Kasner

theorem fastest (p : V) (hp : p ∈ cone 1) :
    scale 0 (p 0) ≤ (1 - (32:ℝ)⁻¹) * scale 1 (p 0) := by
  let s := 1/2+1/30*p 0
  have h4 : Real.exp (4*s) ≤ 9 := by
    calc
      _ ≤ Real.exp (1+1) := Real.exp_le_exp.mpr (by unfold s; linarith [hp.2.1])
      _ ≤ 9 := by rw [Real.exp_add]; nlinarith [Real.exp_one_lt_three,Real.exp_pos 1]
  change 1/10 * Real.exp (3*s) ≤ (1 - (32:ℝ)⁻¹) * Real.exp (-s)
  rw [show 3*s = 4*s + -s by ring,Real.exp_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

theorem spatial (p : V) (hp : p ∈ cone 1) (i : Fin 3) :
    scale 1 (p 0) ≤ scale i.succ (p 0) := by
  have hi : i.succ ≠ 0 := Fin.succ_ne_zero _
  by_cases he : i.succ = 1
  · rw [he]
  simp [scale,kasnerWindowScale4,hi,he]
  linarith [hp.1]

theorem speed (p : V) (hp : p ∈ cone 1) (v : V) (hv : 0 < v 0)
    (hc : dotProduct (fun i => v i) ((gK p).mulVec (fun i => v i)) ≤ 0) :
    ‖space v‖ ≤ (1 - (32:ℝ)⁻¹) * v 0 := by
  rw [dotProduct,Fin.sum_univ_succ] at hc
  simp only [gK,diagonalTimeMetric4,Matrix.mulVec_diagonal,
    Fin.succ_ne_zero,↓reduceIte] at hc
  have hk : (scale 1 (p 0) * ‖space v‖)^2 ≤ (scale 0 (p 0) * v 0)^2 := by
    rw [mul_pow,EuclideanSpace.norm_sq_eq,Finset.mul_sum]
    refine le_trans (b := ∑ i : Fin 3, v i.succ * (scale i.succ (p 0)^2 * v i.succ))
      (Finset.sum_le_sum fun i _ => ?_) (by nlinarith)
    change scale 1 (p 0)^2 * ‖v i.succ‖^2 ≤ _
    rw [Real.norm_eq_abs,sq_abs]
    nlinarith only [mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (positive 1 _).le (spatial p hp i) 2) (sq_nonneg (v i.succ))]
  apply le_of_mul_le_mul_left _ (positive 1 (p 0))
  calc
    _ ≤ scale 0 (p 0) * v 0 := le_of_sq_le_sq hk (mul_nonneg (positive _ _).le hv.le)
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right (fastest p hp) hv.le]

theorem clear : clearance gK 1 32 := by
  refine ⟨fun p _ _ => ?_,fun p hp _ v hv hc => ?_⟩
  · simp only [gK,diagonalTimeMetric4,Matrix.diagonal_apply_eq,↓reduceIte]
    exact neg_nonpos.mpr (sq_nonneg _)
  have he := Radial.probe_test (space p) (-space v)
  rw [inner_neg_right,norm_neg] at he
  unfold Radial.probe at he
  linarith [speed p hp v hv hc]

end Kasner

end TruthMines.Results.VacuumCurvatureContinuation
