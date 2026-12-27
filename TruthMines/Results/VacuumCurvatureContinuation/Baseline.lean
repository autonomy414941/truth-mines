module

public import TruthMines.Results.VacuumCurvatureContinuation.Absorb
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The curvature L² bound without control of the normal deformation -/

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
namespace Energy

variable {g : Tensor} {E : Tetrad} {R Λ : ℝ}

theorem no_mixing (g : Tensor) (E : Tetrad) (t : ℝ) : mixing g E 0 t = 0 := by
  unfold mixing spatial CompactIntegral.ltwo
  simp [slice,source,quadratic,CompactIntegral.total]

theorem baseline (hR : 0 < R) (h : Evolution R (normTwo g E 0) (mixing g E 0)) :
    ∃ B : ℝ, 0 < B ∧ ∀ t ∈ Time.span R, normTwo g E 0 t ≤ B := by
  have he (t : ℝ) (_ : t ∈ Time.span R) :
      mixing g E 0 t ≤ 0 * normTwo g E 0 t + 0 := by simp [no_mixing]
  obtain ⟨B,hB,hb⟩ := h.absorb le_rfl (normTwo_nn _ _ _ _)
    (Time.constant hR (le_refl 0)) (continuousOn_const (c := (0:ℝ))) (fun _ _ => le_rfl) he
  exact ⟨B,hB,fun t ht => by simpa [Time.total] using hb t ht⟩

/-- Uniform spatial L² control arbitrarily close to the open end. -/
theorem Context.bounded (h : Context g E R Λ) (hf : finiteCurvature g E R) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ ∃ B : ℝ, 0 < B ∧
      ∀ t ∈ Time.span r, spatial (size g E) t ≤ B := by
  obtain ⟨r,hr,hr',he⟩ := h.evolutions hf
  rw [← start]
  exact ⟨r,hr,hr',baseline hr (he 0)⟩

end Energy

end TruthMines.Results.VacuumCurvatureContinuation
