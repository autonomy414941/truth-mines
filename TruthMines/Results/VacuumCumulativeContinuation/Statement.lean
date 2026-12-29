module

public import TruthMines.Results.VacuumCumulativeContinuation.Statement.Window
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # First moment criterion at a shrinking vacuum end -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCumulativeContinuation

def rate (m : Tensor) (q : V) (i j : Idx) :=
  dx i (fun p => normal (m p) j) q +
    ∑ k, Coordinate.christoffel dx m q j i k * normal (m q) k

def rest (m : Mat) : Mat :=
  Matrix.of fun i j => m i j + 2 * m.mulVec (normal m) i * m.mulVec (normal m) j

def dual (m : Mat) : Mat :=
  Matrix.of fun i j => m⁻¹ i j + 2 * normal m i * normal m j

/-- Peak norm of the spacetime derivative of the future unit normal to the
slices. The norm uses the positive definite observer metric on both slots. -/
def peak (m : Tensor) (t : ℝ) : ℝ :=
  sSup ((fun x : Space =>
    let q := event t x
    Real.sqrt (∑ i, ∑ j, ∑ a, ∑ b,
      dual (m q) i j * rest (m q) a b * rate m q i a * rate m q j b)) ''
    Metric.closedBall 0 (-t))

/-- Only the first power of the slice maximum enters the time integral. -/
def smallGrowth (m : Tensor) (R ε : ℝ) : Prop :=
  ∃ C : ℝ, ∀ a ∈ Ioc (0:ℝ) R,
    (∫ t in (-R)..(-a), peak m t) ≤ C + ε * Real.log (R/a)

namespace Claim

/-- A uniform lower bound for cumulative deformation at a missing
bounded-geometry vacuum cone tip. -/
def cumulativeContinuation.{u} : Prop :=
  ∀ Λ : ℝ, 2 ≤ Λ → ∃ ε : ℝ, 0 < ε ∧
    ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
      [ConnectedSpace X] (P : Presentation X) (S₀ : Set X), maximal P S₀ →
    ∀ R : ℝ, 0 < R → ∀ Φ : V → X, Window P S₀ R Λ Φ →
      smallGrowth (form P Φ) R ε →
      ∃ x : X, ∀ O ∈ 𝓝 x, ∃ a : ℝ, 0 < a ∧
        ∀ q ∈ cone R, -a < q 0 → Φ q ∈ O

end Claim

end TruthMines.Results.VacuumCumulativeContinuation
