module

public import TruthMines.Results.VacuumCurvatureContinuation.JetBounds
import Mathlib.Tactic.Positivity

/-! # Uniform label derivatives of the tidal matrix -/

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

namespace Holds

variable {g : Tensor} {E : Tetrad} {R Λ M s : ℝ} {f : Family g E} {u : V}

variable {k : V}

def inputCost (Λ M : ℝ) := max (tableCost Λ M*(M*(4*M))) (4*M+4*M^3*2)

theorem cost_nonneg (c : Control g E R Λ M) : 0 ≤ inputCost Λ M := by
  have hm := c.positive
  exact le_max_of_le_right (by positivity)

theorem input_k (h : Holds f R u) (c : Control g E R Λ M) (hu : short M u)
    (hs : s ∈ Icc (0:ℝ) 1) (hk : ‖k‖ ≤ 1) :
    ‖diff (label k) f.input (s,u)‖ ≤ inputCost Λ M := by
  have hp := h.inCone s hs
  have hl := (table_diff c.data hp).hasFDerivAt.comp _ (f.pos_diff (s,u)).hasFDerivAt
  have he : diff (label k) f.input (s,u) =
      (fderiv ℝ (table g E) (f.pos (s,u)) (diff (label k) f.pos (s,u)),
        diff (label k) f.vel (s,u)) :=
    DFunLike.congr_fun (hl.prodMk (f.vel_diff _).hasFDerivAt).fderiv _
  rw [he,Prod.norm_def]
  exact max_le_max (op_le (table_bound c hp) (h.pos_k c hu hs hk)) (h.vel_k c hu hs hk)

def rateBound (g : Tensor) (E : Tetrad) (R M N : ℝ) : Prop :=
  ∀ (f : Family g E) (u : V), Holds f R u → short M u →
    ∀ s ∈ Icc (0:ℝ) 1, ∀ k : V, ‖k‖ ≤ 1 → ‖diff (label k) f.potential (s,u)‖ ≤ N

theorem derivative_bound (c : Control g E R Λ M) :
    ∃ N : ℝ, 0 ≤ N ∧ rateBound g E R M N := by
  obtain ⟨K,hK,hb⟩ := operator_bound M
  refine ⟨K*inputCost Λ M,mul_nonneg hK.le (cost_nonneg c),?_⟩
  intro f u h hu s hs k hk
  have hp := h.inCone s hs
  have he := hb (f.input (s,u)) (table_norm c hp) (h.vel_two hu hs)
  unfold Family.potential
  rw [diff_chain (operator_smooth.differentiable (by simp) _) (Family.input_diff c.data hp)]
  exact op_le he (h.input_k c hu hs hk)

end Holds

end Radial

end TruthMines.Results.VacuumCurvatureContinuation
