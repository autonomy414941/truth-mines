module

public import TruthMines.Results.VacuumCurvatureContinuation.Coframe
public import TruthMines.Results.VacuumCurvatureContinuation.LinearDeriv

/-! # Levi-Civita connection in the transported basis -/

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

def symbol (g : Tensor) : Gauge := fun p =>
  directions fun μ => columns fun j i => Coordinate.christoffel dx g p i μ j

def gauge (g : Tensor) (E : Tetrad) : Gauge := fun p =>
  directions fun μ => (project g E p).comp
    (fderiv ℝ (legs E) p (d μ) + (symbol g p (d μ)).comp (legs E p))

variable {g : Tensor} {E : Tetrad} {R Λ : ℝ} {p : V}

@[simp] theorem symbol_coord (g : Tensor) (p : V) (μ i j : Idx) :
    symbol g p (d μ) (e j) i = Coordinate.christoffel dx g p i μ j := by
  rw [symbol,directions_d,columns_e]

theorem symbol_apply (g : Tensor) (p : V) (μ i : Idx) (x : Col) :
    symbol g p (d μ) x i = ∑ j, Coordinate.christoffel dx g p i μ j * x j := by
  rw [symbol,directions_d,columns_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem Data.symbol_smooth (h : Data g E R Λ) (hp : p ∈ cone R) :
    ContDiffAt ℝ ∞ (symbol g) p := by
  unfold symbol
  apply smooth_directions
  intro μ
  apply smooth_columns
  exact fun j i => h.christoffel hp i μ j

theorem Data.gauge_smooth (h : Data g E R Λ) (hp : p ∈ cone R) :
    ContDiffAt ℝ ∞ (gauge g E) p := by
  unfold gauge
  apply smooth_directions
  intro μ
  have hl := h.legs_smooth hp
  have hd := hl.fderiv_right (m := ∞) (by simp)
  exact (h.project_smooth hp).clm_comp
    ((hd.clm_apply contDiffAt_const).add (((h.symbol_smooth hp).clm_apply
      contDiffAt_const).clm_comp hl))

theorem Data.transform (h : Data g E R Λ) (hp : p ∈ cone R) (μ : Idx) :
    (legs E p).comp (gauge g E p (d μ)) =
      fderiv ℝ (legs E) p (d μ) + (symbol g p (d μ)).comp (legs E p) := by
  rw [gauge,directions_d]
  apply ContinuousLinearMap.ext
  intro x
  exact h.restore hp _

theorem Data.deriv_leg (h : Data g E R Λ) (hp : p ∈ cone R) (μ a i : Idx) :
    fderiv ℝ (legs E) p (d μ) (e a) i = dx μ (fun q => E q a i) p := by
  rw [← direction_deriv ((h.legs_smooth hp).differentiableAt (by simp))]
  simp_rw [legs_e]
  rfl

theorem Data.time_zero (h : Data g E R Λ) (hp : p ∈ cone R) :
    gauge g E p timeUnit = 0 := by
  change gauge g E p (d 0) = 0
  rw [gauge,directions_d]
  apply column_ext
  intro a
  rw [ContinuousLinearMap.comp_apply]
  have hz : (fderiv ℝ (legs E) p (d 0) + (symbol g p (d 0)).comp (legs E p)) (e a) = 0 := by
    ext i
    rw [add_apply,Pi.add_apply,ContinuousLinearMap.comp_apply,
      legs_e,symbol_apply,h.deriv_leg hp]
    exact h.frame.along p hp a i
  rw [hz,map_zero]
  rfl

end Frame

end TruthMines.Results.VacuumCurvatureContinuation
