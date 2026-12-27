module

public import TruthMines.Results.SymplecticTorus.Statement
public import Mathlib.LinearAlgebra.Alternating.Basic

/-!
# Odd cohomology of affine symplectic torus quotients

Use the metric actions and rational second orbifold cohomology of
`SymplecticTorus.Statement`. The degree shifts in the global quotient
description of Fantechi and Göttsche, arXiv:math/0104207, §1, are even.
Thus an odd orbifold class gives a nonzero invariant odd alternating
form on the tangent space of a fixed component. The stabilizer is taken
in the centralizer of the element, and the identity sector is included.

We allow the fixed set of any subgroup. The usual sectors
only require cyclic subgroups. Allowing arbitrary subgroups gives
a stronger vanishing conclusion when the bound fails. The theorem only uses the spaces given below.
-/

@[expose] public section
noncomputable section

open Module

namespace TruthMines.Results.SymplecticOdd

open SymplecticTorus

variable {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Group G] {Λ : Submodule ℤ V} (A : Action G V Λ)

/-- The tangent space of a simultaneous fixed locus. -/
def tangent (H : Subgroup G) : Submodule ℝ V where
  carrier := {v | ∀ a ∈ H, A.ρ a v = v}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := by
    intro x y hx hy a ha
    rw [map_add,hx a ha,hy a ha]
  smul_mem' := by
    intro c x hx a ha
    rw [map_smul,hx a ha]

/-- Centralize H and preserve the component through the lift x.
The component is the translate of the tangent subtorus by x. -/
def preserves (H : Subgroup G) (x : V) (k : G) : Prop :=
  (∀ a ∈ H, Commute k a) ∧ ∃ l ∈ Λ, A.act k x - x - l ∈ tangent A H

/-- A fixed component has a nonzero odd form invariant under its
stabilizer in the centralizer. The alternating form is evaluated
only on tangent vectors. Any such form extends to the ambient
space by composing with orthogonal projection. -/
def oddComponent : Prop :=
  ∃ (H : Subgroup G) (x : V) (n : ℕ) (w : V [⋀^Fin n]→ₗ[ℝ] ℝ),
    (∀ a ∈ H, A.act a x - x ∈ Λ) ∧ Odd n ∧
    (∃ v, (∀ i, v i ∈ tangent A H) ∧ w v ≠ 0) ∧
    ∀ k, preserves A H x k → ∀ v, (∀ i, v i ∈ tangent A H) →
      w (fun i => A.ρ k (v i)) = w v

/-- Within the given six-dimensional space of classes there is a
plane of untwisted forms with a common nonzero integral vector in
their radical on the entire lattice. -/
def radicalPlane (U : Submodule ℚ A.orbSecond) : Prop :=
  ∃ (l : Λ) (P : Submodule ℚ A.orbSecond), l ≠ 0 ∧ P ≤ U ∧ finrank ℚ P = 2 ∧
    ∀ w ∈ P, (∀ g x, w.val.2 g x = 0) ∧ ∀ v : Λ, w.val.1 ![l,v] = 0

/-- Any odd sector, in any degree, forces a rank bound. In the
extremal case every six-space contains a plane of degenerate forms. -/
def Bound : Prop :=
  ∀ {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [Group G] [Finite G] {Λ : Submodule ℤ V} [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (A : Action G V Λ), oddComponent A → 7 ≤ Module.rank ℚ A.orbSecond →
    finrank ℚ A.orbSecond = 7 ∧
    ∀ U : Submodule ℚ A.orbSecond, finrank ℚ U = 6 → radicalPlane A U

/-- Sharpness beyond degree three. -/
def Attained : Prop :=
  ∃ (V G : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V)
    (_ : FiniteDimensional ℝ V) (_ : Group G) (_ : Finite G)
    (Λ : Submodule ℤ V) (_ : DiscreteTopology Λ) (_ : IsZLattice ℝ Λ)
    (A : Action G V Λ), finrank ℝ V = 20 ∧ oddComponent A ∧
      Subsingleton A.orbThird ∧ finrank ℚ A.orbSecond = 7

/-- A sharp odd-degree obstruction inside rational degree two. -/
def Claim.oddBound : Prop := Bound ∧ Attained

end TruthMines.Results.SymplecticOdd
