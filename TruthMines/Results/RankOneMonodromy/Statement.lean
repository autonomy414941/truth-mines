module

public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Monodromy pairs differing in rank at most one.

This is linear algebra over a field. The two endomorphisms model small
and large loop actions. We assume splitting only where indicated.
The results do not construct nearby cycles or an algebraic correspondence. -/

@[expose] public section

namespace TruthMines.Results.RankOneMonodromy

open Module LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {f g : V →ₗ[K] V} {S T : Submodule K V}


/-- A simultaneous invariant subspace. -/
structure Stable (f g : V →ₗ[K] V) (S : Submodule K V) : Prop where
  left : ∀ x ∈ S, f x ∈ S
  right : ∀ x ∈ S, g x ∈ S

/-- Complete reducibility for this pair. -/
def Split (f g : V →ₗ[K] V) : Prop :=
  ∀ S, Stable f g S → ∃ T, Stable f g T ∧ IsCompl S T

/-- No common eigenvalue on the ambient space. -/
def Separate (f g : V →ₗ[K] V) : Prop :=
  ∀ a : K, ¬ (Module.End.HasEigenvalue f a ∧ Module.End.HasEigenvalue g a)

/-- The smallest simultaneous invariant subspace containing the variation. -/
def moving (f g : V →ₗ[K] V) : Submodule K V :=
  sInf {S | Stable f g S ∧ range (g - f) ≤ S}

/-- Simplicity of a possibly zero simultaneous invariant subspace. -/
def SimpleOn (f g : V →ₗ[K] V) (S : Submodule K V) : Prop :=
  Stable f g S ∧ ∀ T ≤ S, Stable f g T → T = ⊥ ∨ T = S

/-- With disjoint spectra no splitting assumption is necessary. -/
def Claim.disjoint : Prop :=
  ∀ {K V : Type*} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f g : V →ₗ[K] V),
    finrank K (range (g - f)) ≤ 1 → Separate f g →
      SimpleOn f g ⊤ ∧ moving f g = ⊤

/-- The rank-one part of a split pair is simple, with a stationary complement. -/
def Claim.decomposition : Prop :=
  ∀ {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f g : V →ₗ[K] V),
    finrank K (range (g - f)) ≤ 1 → Split f g →
      SimpleOn f g (moving f g) ∧
        ∃ T, IsCompl (moving f g) T ∧ Stable f g T ∧ ∀ x ∈ T, g x = f x

/-- After cancellation of common eigenvalues with multiplicities the two
remaining lists are exactly the spectra of the moving summand. -/
def Claim.cancellation : Prop :=
  ∀ {K V : Type*} [Field K] [DecidableEq K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f g : V →ₗ[K] V),
    finrank K (range (g - f)) ≤ 1 → Split f g →
      ∃ h : Stable f g (moving f g),
        (f.restrict h.left).charpoly.roots = f.charpoly.roots - g.charpoly.roots ∧
        (g.restrict h.right).charpoly.roots = g.charpoly.roots - f.charpoly.roots

/-- The moving rank over an algebraically closed field. -/
def Claim.size : Prop :=
  ∀ {K V : Type*} [Field K] [DecidableEq K] [IsAlgClosed K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (f g : V →ₗ[K] V),
    finrank K (range (g - f)) ≤ 1 → Split f g →
      finrank K (moving f g) = (f.charpoly.roots - g.charpoly.roots).card

/-- An invariant subspace meeting the moving summand nontrivially
contains it. -/
def Claim.detection : Prop :=
  ∀ {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f g : V →ₗ[K] V),
    finrank K (range (g - f)) ≤ 1 → Split f g →
      ∀ S, Stable f g S → ¬ Disjoint S (moving f g) → moving f g ≤ S

/-- A map intertwining the two actions, hitting the variation line
nontrivially, supplies the full moving summand in any prescribed target
containing its image. This needs no complete reducibility. -/
def Claim.comparison : Prop :=
  ∀ {K V U : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup U] [Module K U]
    (f g : V →ₗ[K] V) (p q : U →ₗ[K] U) (C : U →ₗ[K] V)
    (N : Submodule K V),
    finrank K (range (g - f)) ≤ 1 →
    f.comp C = C.comp p → g.comp C = C.comp q →
    (∃ u x, C u = g x - f x ∧ C u ≠ 0) →
    range C ≤ N → moving f g ≤ N

end TruthMines.Results.RankOneMonodromy
