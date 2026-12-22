module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Semigroup

/-!
# Euclidean realization of a Hermitian contraction semigroup

Neeb and Ólafsson, *Reflection Positive One-Parameter Groups and Dilations*,
Proposition 4.1. The time-zero copy is cyclic in the Euclidean space and
maps unitarily onto the OS space. The isometry at the original time zero
is part of the data when comparing two realizations.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.EuclideanDilation

open scoped NNReal Topology

universe u v w

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {E' : Type w} [NormedAddCommGroup E'] [InnerProductSpace ℂ E']

/-- A strongly continuous one-parameter semigroup of Hermitian contractions.
The elementary assumptions do not refer to a Euclidean space or a dilation. -/
structure HermitianFlow [CompleteSpace H] (C : ℝ≥0 → H →L[ℂ] H) : Prop where
  zero : ∀ x, C 0 x = x
  add : ∀ s t x, C (s + t) x = C s (C t x)
  selfAdjoint : ∀ t, IsSelfAdjoint (C t)
  contractive : ∀ t x, ‖C t x‖ ≤ ‖x‖
  continuous : ∀ x, Continuous (fun t => C t x)

/-- All positive-time vectors fixed by the reflection, in the ambient space. -/
def zeroTime (S : ReflectionPositiveSpace E) : Set E :=
  {v | v ∈ S.positive ∧ S.reflection v = v}

/-- A Euclidean realization with a marked, cyclic and complete time-zero slice.
The map to the physical space is the actual quotient-completion map. -/
structure Realization (C : ℝ≥0 → H →L[ℂ] H) (E : Type v) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] where
  space : ReflectionPositiveSpace E
  flow : space.ReflectionPositiveFlow
  futureClosed : IsClosed (space.positive : Set E)
  slice : H →ₗᵢ[ℂ] E
  atZero : Set.range slice = zeroTime space
  cyclic : (Submodule.span ℂ {v : E | ∃ (t : ℝ) (x : H),
    flow.action t (slice x) = v}).topologicalClosure = ⊤
  physical : H ≃ₗᵢ[ℂ] space.PhysicalHilbert
  quotient : ∀ x : H, ∀ hx : slice x ∈ space.positive, space.q ⟨slice x, hx⟩ = physical x
  intertwines : ∀ (t : ℝ≥0) (x : H), flow.timeTransfer t (physical x) = physical (C t x)

variable [CompleteSpace E] [CompleteSpace E'] {C : ℝ≥0 → H →L[ℂ] H}

/-- Isomorphism of marked Euclidean realizations, preserving both
the future subspace and the reflection. -/
def Equivalent (D : Realization C E) (D' : Realization C E') (W : E ≃ₗᵢ[ℂ] E') : Prop :=
  (∀ x, W (D.slice x) = D'.slice x) ∧
  (∀ t x, W (D.flow.action t x) = D'.flow.action t (W x)) ∧
  (∀ x, W (D.space.reflection x) = D'.space.reflection (W x)) ∧
  (∀ x, W x ∈ D'.space.positive ↔ x ∈ D.space.positive)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.EuclideanDilation
