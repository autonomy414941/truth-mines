module

public import TruthMines.Results.VacuumCurvatureContinuation.Coframe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The Euclidean metric of the transported observer in frame coordinates -/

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
namespace Frame

def lengthSq (g : Tensor) (E : Tetrad) (p : V) (x : Col) :=
  dotProduct x ((metric g E p).mulVec x)

def scale (Λ : ℝ) := 1 + 12 * Λ^5

variable {g : Tensor} {E : Tetrad} {R Λ : ℝ} {p : V}

theorem Data.positive (h : Data g E R Λ) : 0 < Λ := by linarith [h.larg]

theorem scale_pos (hl : 0 < Λ) : 0 < scale Λ := by unfold scale; positivity

theorem Data.length (h : Data g E R Λ) (hp : p ∈ cone R) (x : Col) :
    lengthSq g E p x = ∑ a, (project g E p x a)^2 := by
  have he := (lorentzOrthonormalFrame_props h.reg.vacuum.lorentzian (h.sub hp)
    (ortho h.frame hp)).2.2.2.2.2.1 x
  rw [Fin.sum_univ_succ]
  have he' (k : Fin 3) : spatialIdx4 k = k.succ := rfl
  simpa [project_apply,sgn,he',lengthSq,metric] using he

theorem Data.length_legs (h : Data g E R Λ) (hp : p ∈ cone R) (w : Col) :
    lengthSq g E p (legs E p w) = ∑ a, (w a)^2 := by
  rw [h.length hp,h.inverse hp]

theorem sum_e (i : Idx) : ∑ a, (e i a)^2 = 1 := by simp [ite_pow]

theorem Data.length_leg (h : Data g E R Λ) (hp : p ∈ cone R) (a : Idx) :
    lengthSq g E p (E p a) = 1 := by rw [← legs_e E p a,h.length_legs hp,sum_e]

theorem Data.length_coord (h : Data g E R Λ) (hp : p ∈ cone R) (i : Idx) :
    lengthSq g E p (e i) ≤ (scale Λ)^2 := by
  apply (h.upper p hp _).trans
  rw [sum_e,mul_one]
  unfold scale
  nlinarith [sq_nonneg (12*Λ^5 + 1/2)]

theorem Data.leg_le (h : Data g E R Λ) (hp : p ∈ cone R) (a : Idx) :
    lengthSq g E p (E p a) ≤ (scale Λ)^2 := by
  have hl := h.positive
  rw [h.length_leg hp]
  have he : 1 ≤ scale Λ := le_add_of_nonneg_right (by positivity : 0 ≤ 12 * Λ^5)
  nlinarith

end Frame

end TruthMines.Results.VacuumCurvatureContinuation
