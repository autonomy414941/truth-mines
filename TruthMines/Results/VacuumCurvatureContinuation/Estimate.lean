module

public import TruthMines.Results.VacuumCurvatureContinuation.LineBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pointwise bounds for the homotopy and its differential -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

namespace Average

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {A : V → V →L[ℝ] Z} {t : ℝ} {x : Space} {f g : Space → ℝ}

theorem correct_le (ht : t < 0) (hx : x ∈ ball) (hf : ContinuousOn f ball)
    (ha : ∀ y ∈ ball, ‖A (location t y)‖ ≤ f y) :
    ‖correct A (location t x)‖ ≤ 4 * lineCost * (-t) * scales f := by
  have ht' := neg_pos.mpr ht
  unfold correct
  refine (mean_norm (f := f) (g := f) hf hf hx le_rfl
    (show (0:ℝ) ≤ 4 * (-t) by positivity) ?_).trans_eq (by ring)
  intro u hu
  rw [zero_mul,zero_add]
  unfold primitive
  refine line_norm hf hx hu fun s hs => ?_
  unfold part
  rw [path_at,mul_comm]
  exact ((A _).le_opNorm _).trans
    (mul_le_mul (ha _ (mix_ball hx hu hs)) (distance_bound hx hu ht)
      (norm_nonneg _) ((norm_nonneg _).trans (ha _ (mix_ball hx hu hs))))

theorem defect_piece [FiniteDimensional ℝ Z] (h : ContDiff ℝ 1 A)
    (ht : t < 0) (hx : x ∈ ball) (hg : ContinuousOn g ball)
    (ha : ∀ y ∈ ball, ‖A (location t y)‖ ≤ f y)
    (hd : ∀ y ∈ ball, ∀ v w : V, ‖curl A (location t y) v w‖ ≤ g y * ‖v‖ * ‖w‖)
    (hn : ∀ y ∈ ball, 0 ≤ g y) (v : V) (u : Space) (hu : u ∈ ball) :
    ‖fderiv ℝ (primitive (base u) A) (location t x) v - A (location t x) v‖ ≤
      2*‖v‖ * f u + (16*(-t)*‖v‖) * ∫ s in (0:ℝ)..1, g (mix s x u) := by
  have hs (a b c : Z) : a - b + c - a = -b + c := by abel
  rw [diff_primitive h,hs]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_neg,base_at u (location t x),location_time,mul_comm (2*‖v‖)]
    exact ((A _).le_opNorm _).trans (mul_le_mul (ha _ hu) (base_norm hu v)
      (norm_nonneg _) ((norm_nonneg _).trans (ha _ hu)))
  · refine line_norm hg hx hu fun s hs => ?_
    rw [path_at]
    have hy := mix_ball hx hu hs
    refine (hd _ hy _ _).trans ?_
    have hi := hn _ hy
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (path_norm hu hs v) hi)
      (distance_bound hx hu ht) (norm_nonneg _) (by positivity)).trans_eq ?_
    ring

theorem defect_le [FiniteDimensional ℝ Z] (h : ContDiff ℝ 1 A)
    (ht : t < 0) (hx : x ∈ ball) (hf : ContinuousOn f ball) (hg : ContinuousOn g ball)
    (ha : ∀ y ∈ ball, ‖A (location t y)‖ ≤ f y)
    (hd : ∀ y ∈ ball, ∀ v w : V, ‖curl A (location t y) v w‖ ≤ g y * ‖v‖ * ‖w‖)
    (hn : ∀ y ∈ ball, 0 ≤ g y) :
    ‖fderiv ℝ (correct A) (location t x) - A (location t x)‖ ≤
      lineCost * (2 * two f + 16 * (-t) * scales g) := by
  have ht' := neg_pos.mpr ht
  apply ContinuousLinearMap.opNorm_le_bound
  · have := cost_positive
    have hf' := two_nn f
    have hg' := scales_nn hg
    positivity
  intro v
  rw [sub_apply,residual h]
  refine (mean_norm hf hg hx (by positivity : (0:ℝ) ≤ 2*‖v‖)
    (by positivity : (0:ℝ) ≤ 16*(-t)*‖v‖)
    (defect_piece h ht hx hg ha hd hn v)).trans_eq ?_
  ring

end Average

end TruthMines.Results.VacuumCurvatureContinuation
