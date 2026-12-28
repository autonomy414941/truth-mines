module

public import TruthMines.Results.VacuumCurvatureContinuation.Acceleration
import Mathlib.Tactic.Ring

/-! # The old-coordinate expression for the mixed accelerations -/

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
open TruthMines.Results.VacuumCurvatureContinuation.Radial
namespace Fermi

variable {F : V → V} {q : V}

theorem symbol_full (g : Tensor) (p v x : V) (i : Idx) :
    symbol g p v (flat x) i = ∑ j, ∑ k, christoffel4 g p i j k * v j * x k := by
  have he := congrArg (fun z => symbol g p z (flat x) i) (decompose v)
  dsimp only at he
  rw [← he,map_sum,sum_apply,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,smul_apply,Pi.smul_apply,smul_eq_mul,symbol_apply,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  change v j * (christoffel4 g p i j k * x k) = _
  ring

theorem second_entry (hf : ContDiffAt ℝ ∞ F q) (i a b : Idx) :
    pderivE4 a (fun y => jacMatrix4 F y i b) q =
      fderiv ℝ (column F (d b)) q (d a) i := by
  have he : (fun y => jacMatrix4 F y i b) =ᶠ[𝓝 q]
      (fun y => column F (d b) y i) := by
    filter_upwards [(hf.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)] with y hy
    exact derivative_entry (hy.differentiableAt one_ne_zero) _ _
  have hb := (column_smooth hf (d b)).differentiableAt (by simp)
  unfold pderivE4
  rw [he.fderiv_eq]
  exact DFunLike.congr_fun
    (((EuclideanSpace.proj i : V →L[ℝ] ℝ).hasFDerivAt.comp q hb.hasFDerivAt).fderiv) (d a)

theorem acceleration_component (g : Tensor) (hf : ContDiffAt ℝ ∞ F q) (i a b : Idx) :
    acceleration g F q (d a) (d b) i =
      pderivE4 a (fun y => jacMatrix4 F y i b) q +
      ∑ j, ∑ k, christoffel4 g (F q) i j k * jacMatrix4 F q j a * jacMatrix4 F q k b := by
  have hh := hf.differentiableAt (by simp)
  simp only [acceleration,PiLp.add_apply,second_entry hf,derivative_entry hh]
  exact congrArg (_ + ·) (symbol_full _ _ _ _ _)

end Fermi

end TruthMines.Results.VacuumCurvatureContinuation
