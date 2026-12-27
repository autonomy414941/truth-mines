module

public import TruthMines.Results.VacuumCurvatureContinuation.Commutation
public import TruthMines.Results.VacuumCurvatureContinuation.Jacobi

/-! # Initial data for label variations -/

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

namespace Family

variable {g : Tensor} {E : Tetrad} {R Λ : ℝ} {f : Family g E} {r : Parcel}

variable (f) (u i : V)

theorem pos_zero : f.pos (0,u) = orig u := congrArg Prod.fst (f.start u)
theorem mat_zero : f.mat (0,u) = 1 := congrArg Prod.snd (f.start u)
theorem vel_zero : f.vel (0,u) = shot u := by rw [vel,mat_zero]; rfl

theorem pos_initial : diff (label i) f.pos (0,u) = orig i := by
  rw [← label_rate (f.pos_diff (0,u))]
  change fderiv ℝ (fun v => f.pos (0,v)) u i = _
  simp only [pos_zero,orig.fderiv]

theorem vel_initial : diff (label i) f.vel (0,u) = shot i := by
  rw [← label_rate (f.vel_diff (0,u))]
  change fderiv ℝ (fun v => f.vel (0,v)) u i = _
  simp only [vel_zero,shot.fderiv]

theorem initial_X : f.X (label i) (0,u) = co g E (orig u) (orig i) := by
  rw [X,pos_zero,pos_initial]

theorem initial_link (h : Data g E R Λ) (hu : orig u ∈ cone R) :
    f.link (label i) (0,u) = 0 := by
  rw [link,pos_zero,pos_initial,orig_eq i,map_smul,h.time_zero hu,smul_zero]

theorem initial_J (h : Data g E R Λ) (hu : orig u ∈ cone R) :
    f.J (label i) (0,u) = shot i := by
  rw [J,cov,vel_initial,initial_link f u i h hu,zero_apply,add_zero]

end Family

end Radial

end TruthMines.Results.VacuumCurvatureContinuation
