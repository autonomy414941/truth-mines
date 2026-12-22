module

public import TruthMines.Core.NumberTheory.Automorphic.LocalGL
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Spherical fixed vectors and unramified parameter data

The parameter type is the multiset of nonzero eigenvalues of a semisimple
conjugacy class in the complex dual group of GL(n). These declarations do not
assert the Satake isomorphism or that a representation has a parameter.

For Euler factors we use the arithmetic-Frobenius convention, in which the
eigenvalue of an unramified rank-one inducing character is its value on a
uniformizer, not the inverse of that value. At higher rank the eigenvalues
are those of the normalized Satake parameter. An eventual comparison to an
Artin factor must identify these with the arithmetic Frobenius eigenvalues
on inertia invariants at the relevant place; it is not a consequence of
the definition of `SatakeParameter`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic

open NumberField
open TruthMines.Core.NumberTheory.Arith

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

/-- Smoothness in the totally disconnected setting: every vector has open stabilizer.
This is used for finite places, not as a definition at archimedean places. -/
def IsSmooth {G V : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) : Prop :=
  ∀ x : V, IsOpen {g : G | ρ g x = x}

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Fixed vectors for the standard integer subgroup at a finite place. -/
def sphericalInvariants (v : FinPlace K) (ρ : Representation ℂ (FinitePlaceGL n v) V) :
    Submodule ℂ V :=
  Representation.invariants (ρ.comp (finitePlaceIntegralSubgroup n v).subtype)

/-- Unordered nonzero Satake eigenvalues, counted with multiplicity. -/
def SatakeParameter (n : ℕ) := {α : Multiset ℂˣ // α.card = n}

namespace SatakeParameter

/-- The eigenvalue multiset, with repetition retained. -/
def eigenvalues (a : SatakeParameter n) : Multiset ℂˣ := a.1

@[simp] theorem card_eigenvalues (a : SatakeParameter n) : a.eigenvalues.card = n := a.2

/-- Standard inverse local Euler polynomial `∏ (1 - α X)`. -/
def eulerPolynomial (a : SatakeParameter n) : Polynomial ℂ :=
  (a.eigenvalues.map fun α : ℂˣ => 1 - Polynomial.C (α : ℂ) * Polynomial.X).prod

/-- Evaluate at the norm of the existing arithmetic finite place to the power `-s`. -/
def eulerDen (a : SatakeParameter n) (v : FinPlace K) (s : ℂ) : ℂ :=
  a.eulerPolynomial.eval ((v.asIdeal.absNorm : ℂ) ^ (-s))

end SatakeParameter
end TruthMines.Core.NumberTheory.Automorphic
