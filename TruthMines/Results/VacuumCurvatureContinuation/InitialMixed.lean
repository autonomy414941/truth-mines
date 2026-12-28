module

public import TruthMines.Results.VacuumCurvatureContinuation.SecondJacobi

/-! # Zero mixed initial data when one label is spatial -/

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

variable {u : V}

theorem cov_start {W : Parcel → Col} {x : Col} (h : Data g E R Λ)
    (hp : orig u ∈ cone R) (hw : DifferentiableAt ℝ W (0,u))
    (he : (fun v => W (0,v)) =ᶠ[𝓝 u] fun _ => x) (k : V) :
    f.cov (label k) W (0,u) = 0 := by
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_const_apply] at hd
  have hi : diff (label k) W (0,u) = 0 :=
    (label_rate hw k).symm.trans (DFunLike.congr_fun hd k)
  rw [cov,hi,initial_link f u k h hp,zero_apply,zero_add]

theorem mixed_start (h : Data g E R Λ) (hu : Safe f R u) {i : V} (hi : i 0 = 0) (k : V) :
    f.positionJet (label i) (label k) (0,u) = 0 ∧
    f.speedJet (label i) (label k) (0,u) = 0 := by
  have ht : (0:ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have ho : orig u ∈ interior (cone R) := by
    rw [← f.pos_zero]
    exact hu.interior_pos 0 ht
  have hh := interior_subset ho
  constructor
  · apply cov_start (x := 0) h hh
      ((X_reg h (hu.inCone _ ht) _).differentiableAt (by simp))
    exact Eventually.of_forall fun v => by
      change f.X (label i) (0,v) = 0
      rw [initial_X,orig_eq i,hi,zero_smul,map_zero]
  apply cov_start (x := shot i) h hh
    ((J_reg (hu.ok _ ht) _).differentiableAt (by simp))
  filter_upwards [orig.continuous.continuousAt.preimage_mem_nhds
    (mem_interior_iff_mem_nhds.mp ho)] with v hv
  exact f.initial_J v i h hv

end Family

end Radial

end TruthMines.Results.VacuumCurvatureContinuation
