module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTimeKernel
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Complete operator statement for complex-time continuation of a discrete transfer

The closed half-plane is strongly continuous, not required to be norm continuous
on the boundary. Holomorphy strictly inside is in operator norm. The real-time
unitaries live on the actual fixed subspace of the zero-time support projection.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime

open MeasureTheory CyclicSpectrum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Fixed space of the candidate zero-time projection. -/
def fixedSpace (P : H →L[ℂ] H) : Submodule ℂ H := LinearMap.ker (P-1).toLinearMap

/-- The two topologies at the imaginary axis and in the open half-plane are intentionally
different. The imaginary boundary is realized as a group of actual unitary equivalences. -/
def IsSupportedHolomorphicSemigroup [CompleteSpace H] (B : ℂ → H →L[ℂ] H) : Prop :=
  (∀ z ∈ closedHalf, ‖B z‖ ≤ 1) ∧
  (∀ z ∈ closedHalf, ∀ w ∈ closedHalf, B (z+w) = B z * B w) ∧
  (∀ z ∈ closedHalf, star (B z) = B (star z)) ∧
  DifferentiableOn ℂ B openHalf ∧
  (∀ x : H, ContinuousOn (fun z => B z x) closedHalf) ∧
  ∃ U : AddChar ℝ (fixedSpace (B 0) ≃ₗᵢ[ℂ] fixedSpace (B 0)),
    (∀ x, Continuous (fun r : ℝ => U r x)) ∧
    ∀ (r : ℝ) (x : fixedSpace (B 0)), (U r x : H) = B ((r : ℂ)*Complex.I) x

/-- The analytic semigroup is on the actual closed physical cyclic space, not on an
unrelated spectral model. Its boundary projection has precisely the transfer nullspace. -/
def HasCyclicContinuation [CompleteSpace H] (T : H →L[ℂ] H) (x : H)
    (ν : Measure unitInterval) [IsFiniteMeasure ν] : Prop :=
  let S := timeCyclicSubspace T x
  letI : CompleteSpace S := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  ∃ J : Lp ℂ 2 ν ≃ₗᵢ[ℂ] S, ∃ B : ℂ → S →L[ℂ] S,
    (∀ n : ℕ, (J (ContinuousMap.toLp 2 ν ℂ (complexTime^n)) : H) = (T^n) x) ∧
    (∀ z ∈ closedHalf, ∀ f : Lp ℂ 2 ν, B z (J f) = J (power ν z f)) ∧
    IsSupportedHolomorphicSemigroup B ∧
    (∀ (n : ℕ) (y : S), (B ((n+1 : ℕ) : ℂ) y : H) = (T^(n+1)) (y : H)) ∧
    (∀ y : S, B 0 y = 0 ↔ T (y : H) = 0) ∧
    (B 0 = 1 ↔ ν {(0 : unitInterval)} = 0)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
