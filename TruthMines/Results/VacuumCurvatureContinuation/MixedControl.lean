module

public import TruthMines.Results.VacuumCurvatureContinuation.JetError
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Uniform mixed covariant variations and a bound for spatial columns -/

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
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open Average
open TruthMines.Results.VacuumCurvatureContinuation.Frame
namespace Radial

open Holds

variable {g : Tensor} {E : Tetrad} {R Λ M N s : ℝ} {f : Family g E} {u i k : V}

theorem Safe.second (h : Safe f R u) (c : Control g E R Λ M) (hu : short M u)
    (hs : s ∈ Icc (0:ℝ) 1) (hi : ‖i‖ ≤ 1) (hi0 : i 0 = 0) (hk : ‖k‖ ≤ 1)
    (hn : 0 ≤ N) (he : rateBound g E R M N) :
    ‖f.positionJet (label i) (label k) (s,u)‖ ≤ 4*source M N := by
  let x := f.positionJet (label i) (label k)
  let y := f.speedJet (label i) (label k)
  have hx (t) (ht : t ∈ Icc (0:ℝ) 1) : DifferentiableAt ℝ x (t,u) :=
    (Family.cov_reg (h.ok t ht) _ (Family.X_reg c.data (h.inCone t ht) _)).differentiableAt
      (by simp)
  have hy (t) (ht : t ∈ Icc (0:ℝ) 1) : DifferentiableAt ℝ y (t,u) :=
    (Family.cov_reg (h.ok t ht) _ (Family.J_reg (h.ok t ht) _)).differentiableAt (by simp)
  have hi' := Family.mixed_start c.data h hi0 k
  have h0 : ‖x (0,u)‖ + ‖y (0,u)‖ ≤ 0 := by
    rw [show x (0,u) = 0 from hi'.1,show y (0,u) = 0 from hi'.2,norm_zero,zero_add]
  have hh := drift (x := fun t => x (t,u)) (y := fun t => y (t,u))
    (dx := fun t => diff axis x (t,u)) (dy := fun t => diff axis y (t,u))
    (source_nn c.positive hn) (mul_nonneg c.bend_pos.le (norm_nonneg _)) hu.2 h0
    (fun t ht => axis_rate (hx t ht)) (fun t ht => axis_rate (hy t ht))
    (fun t ht => h.position_error c hu ht hi hk hn (le_max_left _ _))
    (fun t ht => h.speed_error c hu ht hi hk he (le_max_left _ _) (le_max_right _ _)) s hs
  rw [mul_zero,zero_add] at hh
  exact (le_max_left _ _).trans hh.1

def columnBound (g : Tensor) (E : Tetrad) (R M B : ℝ) : Prop :=
  ∀ (f : Family g E) (u : V), Safe f R u → short M u →
    ∀ i : V, ‖i‖ ≤ 1 → i 0 = 0 →
      ‖fderiv ℝ (fun v => f.X (label i) (1,v)) u‖ ≤ B

theorem mixed (c : Control g E R Λ M) : ∃ B, 0 < B ∧ columnBound g E R M B := by
  obtain ⟨N,hn,he⟩ := derivative_bound c
  have hm := c.positive
  have hf := source_nn c.positive hn
  let B := 4*source M N + 4*M^3*(4*M)
  have hb : 0 < B := by unfold B; positivity
  refine ⟨B,hb,?_⟩
  intro f u h hu i hi hi0
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hb.le
  intro k hk
  have ht : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hx := (Family.X_reg c.data (h.inCone 1 ht) (label i)).differentiableAt (by simp)
  have hd : fderiv ℝ (fun v => f.X (label i) (1,v)) u k =
      diff (label k) (f.X (label i)) (1,u) := label_rate hx k
  rw [hd]
  have hu' := h.second c hu ht hi hi0 hk.le hn he
  have he' := op_le (h.link_k c hu ht hk.le) (h.primary c hu ht hi).1
  exact (norm_from_sum _ _).trans (add_le_add hu' he')

end Radial

end TruthMines.Results.VacuumCurvatureContinuation
