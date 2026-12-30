module

public import Mathlib.Order.OrderIsoNat
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel

/-!
# Finite multidegree laws

For fixed remaining degrees, a degeneration splitting one equation gives
a containment K(a+b) ≤ K(a) ⊔ K(b) of cohomology kernels. Here we prove
the order-theoretic consequence for arbitrary finite sets of coordinates.
A common modulus suffices even with unrestricted values in other coordinates.
The geometric degeneration and the identification with support filtrations
are separate questions.

Zero values of coordinates are allowed for convenience. A family on positive
integers can be extended by a fixed value wherever a coordinate vanishes.
-/

@[expose] public section

namespace TruthMines.Results.MultidegreeKernels

open Function

variable {ι β : Type*} [DecidableEq ι] [PartialOrder β]

/-- Any common upper bound on the summands also bounds the value at their sum. -/
def AddBound (f : ℕ → β) : Prop :=
  ∀ a b z, f a ≤ z → f b ≤ z → f (a+b) ≤ z

/-- The addition property holding separately in each degree. -/
def Grid (f : (ι → ℕ) → β) : Prop :=
  ∀ x i, AddBound (fun a => f (update x i a))

/-- The families with this property, with the pointwise order. -/
abbrev Families (ι β : Type*) [DecidableEq ι] [PartialOrder β] :=
  {f : (ι → ℕ) → β // Grid f}

/-- Keep a coordinate, or move to a high multiple of its gcd with the modulus. -/
def Step (M B a b : ℕ) : Prop :=
  a = b ∨ (0 < a ∧ B ≤ b ∧ Nat.gcd a M ∣ b)

/-- Above the threshold the only data needed are the gcds. -/
def Match (M B a b : ℕ) : Prop :=
  a = b ∨ (B ≤ a ∧ B ≤ b ∧ Nat.gcd a M = Nat.gcd b M)

/-- The pointwise order has no infinite strict descent, with no degree cutoff. -/
def Claim.artinian : Prop :=
  ∀ {ι β : Type*} [DecidableEq ι] [Fintype ι] [PartialOrder β] [WellFoundedLT β],
    WellFoundedLT (Families ι β)

/-- One modulus and threshold controlling all one-sided comparisons. -/
def Claim.comparison : Prop :=
  ∀ {ι β : Type*} [DecidableEq ι] [Fintype ι] [PartialOrder β] [WellFoundedLT β]
    (f : (ι → ℕ) → β), Grid f →
    ∃ M B : ℕ, 0 < M ∧ 0 < B ∧ ∀ x y : ι → ℕ, (∀ i, Step M B (x i) (y i)) → f y ≤ f x

/-- Equality on mixed boxes, and a minimum and eventual maximum in all coordinates. -/
def Uniform (f : (ι → ℕ) → β) : Prop :=
  ∃ M B : ℕ, 0 < M ∧ 0 < B ∧
    (∀ x y : ι → ℕ, (∀ i, Match M B (x i) (y i)) → f x = f y) ∧
    (∀ x y : ι → ℕ, (∀ i, 0 < x i) → (∀ i, B ≤ y i ∧ M ∣ y i) → f y ≤ f x) ∧
    (∀ x y : ι → ℕ, (∀ i, 0 < x i ∧ Nat.Coprime (x i) M) → (∀ i, B ≤ y i) → f y ≤ f x)

/-- Gcd stability and extremal values for Artinian targets. -/
def Claim.stability : Prop :=
  ∀ {ι β : Type*} [DecidableEq ι] [Fintype ι] [PartialOrder β] [WellFoundedLT β]
    (f : (ι → ℕ) → β), Grid f → Uniform f

/-- The finite-dimensional coefficient spaces in the geometric application. -/
def Claim.subspaces : Prop :=
  ∀ {ι K V : Type*} [DecidableEq ι] [Fintype ι] [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (f : (ι → ℕ) → Submodule K V),
    (∀ x i a b, f (update x i (a+b)) ≤ f (update x i a) ⊔ f (update x i b)) →
    Uniform f

/-- The two relations with the same correction vector in the divisor subspace.
Use the full space if a coordinate vanishes, to adjoin those indices. -/
def Split {V : Type*} [AddCommGroup V] [Module ℚ V]
    (G : Submodule ℚ V) (f : (ι → ℕ) → Submodule ℚ V) : Prop :=
  ∀ x i a b u, u ∈ f (update x i (a+b)) →
    ∃ v ∈ G, u - (b : ℚ) • v ∈ f (update x i a) ∧
      u + (a : ℚ) • v ∈ f (update x i b)

/-- The correction law gives stabilization on the quotient, and gcd control
on the original spaces. The sum with G is the inverse image from V/G. -/
def Claim.split : Prop :=
  ∀ {ι V : Type*} [DecidableEq ι] [Fintype ι] [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (G : Submodule ℚ V) (f : (ι → ℕ) → Submodule ℚ V),
    Split G f → Uniform f ∧ Antitone (fun x => f x ⊔ G) ∧
      ∃ m : ℕ, ∀ x y : ι → ℕ, (∀ i, m ≤ x i) → f x ⊔ G ≤ f y ⊔ G

end TruthMines.Results.MultidegreeKernels
