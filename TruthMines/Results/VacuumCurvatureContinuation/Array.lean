module

public import TruthMines.Results.VacuumCurvatureContinuation.Connection
import Mathlib.Tactic.Ring

/-! # Recovering the coordinate Riemann tensor with its signed slot order -/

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

def curvature (g : Tensor) := Coordinate.riemann dx (Coordinate.christoffel dx g)

variable {g : Tensor} {E : Tetrad} {R Λ : ℝ} {p : V}

theorem Data.dsymbol (h : Data g E R Λ) (hp : p ∈ cone R) (μ ν i j : Idx) :
    fderiv ℝ (symbol g) p (d μ) (d ν) (e j) i =
      dx μ (fun q => Coordinate.christoffel dx g q i ν j) p := by
  have hd := (h.symbol_smooth hp).differentiableAt (by simp)
  rw [← eval_deriv hd (d ν),← direction_deriv (hd.clm_apply (differentiableAt_const (d ν)))]
  simp_rw [symbol_coord]
  rfl

theorem Data.riemann (h : Data g E R Λ) (hp : p ∈ cone R) (μ ν i j : Idx) :
    field (symbol g) p (d μ) (d ν) (e j) i = curvature g p i j μ ν := by
  simp only [Average.field,Average.curl,add_apply, sub_apply, Pi.sub_apply,Pi.add_apply,
    ContinuousLinearMap.comp_apply,h.dsymbol hp]
  rw [symbol_apply,symbol_apply g p ν i]
  simp_rw [symbol_coord]
  rw [curvature,Coordinate.riemann,Finset.sum_sub_distrib]
  ring

theorem Data.riemann_apply (h : Data g E R Λ) (hp : p ∈ cone R) (μ ν i : Idx) (x : Col) :
    field (symbol g) p (d μ) (d ν) x i = ∑ j, x j * curvature g p i j μ ν := by
  conv_lhs => rw [← expand x]
  rw [map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by
    rw [map_smul,Pi.smul_apply,smul_eq_mul,h.riemann hp]

theorem Data.lower_field (h : Data g E R Λ) (hp : p ∈ cone R)
    (μ ν : Idx) (x y : Col) :
    dotProduct (field (symbol g) p (d μ) (d ν) y) ((g p).mulVec x) =
      ∑ j, y j * ∑ i, x i * ∑ k, g p i k * curvature g p k j μ ν := by
  rw [dotProduct]
  simp_rw [h.riemann_apply hp,Matrix.mulVec,dotProduct,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [h.symmetry hp k i]
  ring

end Frame

end TruthMines.Results.VacuumCurvatureContinuation
