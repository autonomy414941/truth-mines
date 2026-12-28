module

public import TruthMines.Results.VacuumCurvatureContinuation.Region
public import TruthMines.Results.VacuumCumulativeContinuation.Relabel

/-! # Pointwise norms in the time-parallel observer -/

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

def amplitude (g : Tensor) (E : Tetrad) (j : ℕ) (p : V) :=
  genObserverNorm4 g p (E p 0) (iteratedCovRiemannGen4 g j p)

def square (g : Tensor) (E : Tetrad) (j : ℕ) (p : V) :=
  genObserverNormSq4 g p (E p 0) (iteratedCovRiemannGen4 g j p)

variable {g : Tensor} {E : Tetrad} {R Λ : ℝ} {p : V}

theorem start (g : Tensor) (E : Tetrad) : amplitude g E 0 = size g E :=
  funext fun p => (size_eq g E p).symm

theorem amp_nn (g : Tensor) (E : Tetrad) (j : ℕ) (p : V) : 0 ≤ amplitude g E j p :=
  Real.sqrt_nonneg _

theorem Data.squared (h : Data g E R Λ) (hp : p ∈ cone R) (j : ℕ) :
    amplitude g E j p ^ 2 = square g E j p :=
  genObserverNorm4_sq h.reg.vacuum.lorentzian (h.sub hp) (h.unit hp) _

theorem Data.square_deriv (h : Data g E R Λ) (hp : p ∈ cone R) (j : ℕ) :
    DifferentiableAt ℝ (square g E j) p :=
  differentiableAt_genObserverInner4 h.reg.domain
    (fun i k => (h.reg.smooth i k).of_le (by simp)) h.reg.vacuum.lorentzian
    (u := fun q => E q 0) (h.sub hp)
    (fun i => (h.axes hp 0 i).differentiableAt (by simp))
    (A := iteratedCovRiemannGen4 g j) (B := iteratedCovRiemannGen4 g j)
    (h.reg.diff_jet (h.sub hp) j) (h.reg.diff_jet (h.sub hp) j)

theorem Data.amp_cont (h : Data g E R Λ) (j : ℕ) :
    ContinuousOn (amplitude g E j) (cone R) :=
  fun _ hp => (h.square_deriv hp j).continuousAt.sqrt.continuousWithinAt

theorem Data.size_cont (h : Data g E R Λ) : ContinuousOn (size g E) (cone R) := by
  rw [← start]
  exact h.amp_cont 0

end Frame

end TruthMines.Results.VacuumCurvatureContinuation
