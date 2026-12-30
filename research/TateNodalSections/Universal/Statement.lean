module

public import TruthMines.Core.Geometry.EtaleMotives.AdicGeometricGalois
public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveSpaceScheme
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.GroupTheory.Index
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.KrullDimension
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Simultaneous Frobenius representatives on arbitrary projective powers

The quantifier over representatives precedes the one over varieties.
Use actual arithmetic Frobenii on the integral closure in the algebraic
closure. Every test omits places over its coefficient prime.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open TruthMines.Core.Geometry.EtaleMotives

namespace TruthMines.Results.TateUniversalFrobenius

attribute [local instance] MvPolynomial.gradedAlgebra

abbrev Gal (K : Type) [Field K] := AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K
abbrev Vars (n : ℕ) := Fin (n+1)
abbrev Integers (K : Type) [Field K] [CharZero K] := integralClosure ℤ K
abbrev Place (K : Type) [Field K] [CharZero K] :=
  {v : Ideal (Integers K) // v.IsMaximal}
abbrev Equations (n : ℕ) (K : Type) [Field K] := Set (MvPolynomial (Vars n) K)

variable {K : Type} [Field K] [CharZero K] {n : ℕ}

def Frobenius (v : Place K) (σ : Gal K) : Prop :=
  ∃ P : Ideal (Integers (AlgebraicClosure K)), P.IsMaximal ∧
    (∀ x : Integers K, x ∈ v.val ↔ ∃ z : Integers (AlgebraicClosure K),
      (z : AlgebraicClosure K) = algebraMap K (AlgebraicClosure K) (x : K) ∧ z ∈ P) ∧
    ∀ x : Integers (AlgebraicClosure K), ∃ y : Integers (AlgebraicClosure K),
      (y : AlgebraicClosure K) = σ (x : AlgebraicClosure K) ∧
        y - x ^ Nat.card ((Integers K) ⧸ v.val) ∈ P

def Lifts (f : Place K → Gal K) : Prop := ∀ v, Frobenius v (f v)

def Near (s : Place K → Finset (AlgebraicClosure K)) (f g : Place K → Gal K) : Prop :=
  ∀ v, ∀ x ∈ s v, f v x = g v x

variable (I : Equations n K)

def BaseIdeal : (ProjectiveSpace.scheme (Vars n) K).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    (⨆ g : I, Proj.basicOpen (ProjectiveSpace.homogeneous K (Vars n)) g.val).compl

abbrev base := (BaseIdeal I).subschemeι ≫ ProjectiveSpace.projection (Vars n) K

def GoodBase : Prop :=
  (∀ g ∈ I, ∃ d : ℕ, g.IsHomogeneous d) ∧ Smooth (base I) ∧
    IsIntegral (geometricScheme K (AlgebraicClosure K) (base I))

/-- Projective models, with their actual morphisms to the base. -/
abbrev Model (K : Type) [Field K] :=
  Σ X : Scheme.{0}, X ⟶ Spec (CommRingCat.of K)

def fiberProduct {K : Type} [Field K] : List (Model K) → Model K
  | [] => ⟨_, 𝟙 (Spec (CommRingCat.of K))⟩
  | f :: a =>
    let g := fiberProduct a
    ⟨_, Limits.pullback.fst f.2 g.2 ≫ f.2⟩

abbrev power (k : ℕ) :=
  fiberProduct (K := K) (List.replicate k ⟨_, base I⟩)

variable [PerfectField K]

def size : ℕ :=
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  1 + ∑ j ∈ Finset.range (2*n+1), Module.finrank ℚ_[2]
    (RationalEllAdicCohomology (geometricScheme K (AlgebraicClosure K) (base I)) 2 j)

def SemisimpleAt (l : ℕ) [Fact l.Prime] : Prop :=
  ∀ j, j ≤ 2*n →
    let ρ := twistedGeometricCohomology K (AlgebraicClosure K) (base I) l j 0
    let stable := fun W : Submodule ℚ_[l]
        (RationalEllAdicCohomology (geometricScheme K (AlgebraicClosure K) (base I)) l j) =>
      ∀ g : Gal K, ∀ x ∈ W, ρ g x ∈ W
    ∀ W, stable W → ∃ M, stable M ∧ IsCompl W M

/-- Ordinary and generalized fixed spaces for all degrees and all twists
on all self-powers. No semisimplicity assumption is in this predicate. -/
def Cuts (l : ℕ) [Fact l.Prime] (H : Subgroup (Gal K))
    (S : Finset (Place K)) (f : Place K → Gal K) : Prop :=
  ∀ (k j : ℕ) (t : ℤ),
    let ρ := twistedGeometricCohomology K (AlgebraicClosure K) (power I k).2 l j t
    ∀ x : RationalEllAdicCohomology
        (geometricScheme K (AlgebraicClosure K) (power I k).2) l j,
      ((∀ σ ∈ H, ρ σ x = x) →
        ∀ v ∈ S, (l : Integers K) ∉ v.val → ρ (f v) x = x) ∧
      ((∀ v ∈ S, (l : Integers K) ∉ v.val →
        ∃ b : ℕ, 0 < b ∧ ((ρ (f v) - 1) ^ b) x = 0) →
        ∀ σ ∈ H, ρ σ x = x)

def Actual (f : Place K → Gal K) : Prop :=
  ∀ excluded : Finset (Place K), ∃ S : Finset (Place K), Disjoint S excluded ∧
    ∀ (l : ℕ) [Fact l.Prime], Cuts I l ⊤ S f

def Potential (f : Place K → Gal K) : Prop :=
  ∃ (U : Subgroup (Gal K)) (A : Set (Place K)), U.FiniteIndex ∧ A.Infinite ∧
    (∀ v ∈ A, f v ∈ U) ∧
    ∀ (S : Finset (Place K)), (S : Set (Place K)) ⊆ A →
    ∀ (l : ℕ) [Fact l.Prime],
      ((size I)^2+1 ≤ S.card ∨
        (2 ≤ S.card ∧ SemisimpleAt I l ∧ ∀ v ∈ S, (l : Integers K) ∉ v.val)) →
      ∀ H : Subgroup (Gal K), H.FiniteIndex → H ≤ U →
      ∀ a : Place K → ℕ, (∀ v ∈ S, 0 < a v) →
        Cuts I l H S (fun v => f v ^ a v)

/-- A single choice on the field, with any prescribed finite precision
at each place, works simultaneously for all smooth projective models. -/
def Claim.universal : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [PerfectField K] [FiniteDimensional ℚ K],
    (∃ f : Place K → Gal K, Lifts f) ∧
    ∀ f₀ : Place K → Gal K, Lifts f₀ →
    ∀ s : Place K → Finset (AlgebraicClosure K),
      ∃ f : Place K → Gal K, Lifts f ∧ Near s f₀ f ∧
        ∀ n : ℕ, ∀ I : Equations n K, GoodBase I → Actual I f ∧ Potential I f

end TruthMines.Results.TateUniversalFrobenius
