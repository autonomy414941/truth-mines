module

public import TruthMines.Results.VacuumCurvatureContinuation.Bridge
public import TruthMines.Results.VacuumCurvatureContinuation.Cone
public import TruthMines.Results.VacuumCurvatureContinuation.Columns
public import TruthMines.Results.VacuumCumulativeContinuation.FrameBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Lorentzian chart and transported tetrad -/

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

def metric (g : Tensor) (E : Tetrad) (p : V) := unitObserverMetric4 g p (E p 0)

structure Data (g : Tensor) (E : Tetrad) (R Λ : ℝ) where
  pos : 0 < R
  larg : 2 ≤ Λ
  frame : Transport g E R Λ
  domain : Set V
  sub : cone R ⊆ domain
  reg : Region g domain
  upper : ∀ p ∈ cone R, ∀ x : Col,
    dotProduct x ((metric g E p).mulVec x) ≤ 12*Λ^5 * ∑ i, (x i)^2
  lower : ∀ p ∈ cone R, ∀ x : Col,
    (∑ i, (x i)^2) ≤ 16*Λ^6 * dotProduct x ((metric g E p).mulVec x)
  coord : ∀ p ∈ cone R, ∀ a i, |E p a i| ≤ 4*Λ^3

variable {g : Tensor} {E : Tetrad} {R Λ : ℝ} {p : V}

theorem ortho (h : Transport g E R Λ) (hp : p ∈ cone R) (a b : Idx) :
    dotProduct (E p a) ((g p).mulVec (E p b)) = minkowskiMetric4 p a b := by
  rw [h.ortho _ hp]
  by_cases he : a = b <;> simp [minkowskiMetric4, he]

theorem Data.unit (h : Data g E R Λ) (hp : p ∈ cone R) :
    dotProduct (E p 0) ((g p).mulVec (E p 0)) = -1 := by
  simpa using h.frame.ortho p hp 0 0

theorem Data.symmetry (h : Data g E R Λ) (hp : p ∈ cone R) (i j : Idx) :
    g p i j = g p j i :=
  congrFun (congrFun (h.reg.vacuum.lorentzian.symm p (h.sub hp)).eq j) i

theorem Data.smooth (h : Data g E R Λ) (hp : p ∈ cone R) (i j : Idx) :
    ContDiffAt ℝ ∞ (fun q => g q i j) p :=
  (h.reg.smooth i j).contDiffAt (h.reg.domain.mem_nhds (h.sub hp))

theorem Data.axes (h : Data g E R Λ) (hp : p ∈ cone R) (a i : Idx) :
    ContDiffAt ℝ ∞ (fun q => E q a i) p :=
  (h.frame.smooth a i).contDiffAt (h.frame.opens.mem_nhds (h.frame.covers hp))

theorem Data.christoffel (h : Data g E R Λ) (hp : p ∈ cone R) (a i j : Idx) :
    ContDiffAt ℝ ∞ (fun q => Coordinate.christoffel dx g q a i j) p :=
  (Coordinate.smooth_christoffel d h.reg.domain h.reg.smooth
    (fun _ hq => (isUnit_det_of_lorentzian h.reg.vacuum.lorentzian hq).ne_zero) a i j).contDiffAt
    (h.reg.domain.mem_nhds (h.sub hp))

end Frame

end TruthMines.Results.VacuumCurvatureContinuation
