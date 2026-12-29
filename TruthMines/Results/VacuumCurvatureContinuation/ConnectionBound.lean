module

public import TruthMines.Results.VacuumCurvatureContinuation.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Uniform bound on the transported connection -/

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
open TruthMines.Results.VacuumCurvatureContinuation.Energy
namespace Estimates

variable {g : Tensor} {E : Tetrad} {R Λ : ℝ}

theorem connection_estimate (h : Context g E R Λ) (hf : finiteCurvature g E R) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ cone R, ‖gauge g E p‖ ≤ C := by
  obtain ⟨B,hB,hb⟩ := curvature_estimates h hf 0
  rw [start] at hb
  have hR := h.pos
  have ha : ∀ p ∈ cone R, ContDiffAt ℝ 1 (gauge g E) p :=
    fun _ hp => (h.toData.gauge_smooth hp).of_le (by simp)
  obtain ⟨A,hA,he⟩ := first_slice (f := gauge g E) hR
    (fun p hp => (ha p hp).continuousAt.continuousWithinAt)
  have hm := multiplier_nn Λ
  refine ⟨A+R*(multiplier Λ*B),by positivity,?_⟩
  intro p hp
  obtain ⟨x,hx,eq⟩ := represent hp
  have ht : p 0 ∈ Time.span R := ⟨hp.1,hp.2.1⟩
  have hi := line_integral ht hx ha (F := fun _ => multiplier Λ * B) continuousOn_const
    (fun q hq => (h.toData.derivative_le hq).trans (mul_le_mul_of_nonneg_left (hb q hq) hm))
  rw [eq,intervalIntegral.integral_const,smul_eq_mul] at hi
  exact hi.trans (add_le_add (he _ (scaled_early ht hx ⟨le_rfl,ht.1⟩) (event_time _ _))
    (mul_le_mul_of_nonneg_right (by linarith [ht.2]) (mul_nonneg hm hB.le)))

end Estimates

end TruthMines.Results.VacuumCurvatureContinuation
