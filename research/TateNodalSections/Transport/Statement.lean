module

public import TruthMines.Core.Geometry.EtaleMotives.AdicGeometricGalois
public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveSpaceScheme
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Dependence of uniform Tate detection on Frobenius representatives

The variety is the smooth Dwork sextic at 13. The transported elements
are genuine arithmetic Frobenii, specified on algebraic integers at
extensions of the marked places. Inverting them gives the geometric
convention with the same fixed spaces. Each choice is made simultaneously
for every coefficient prime.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry
open TruthMines.Core.Geometry.EtaleMotives

namespace TruthMines.Results.TateFrobeniusTransport

attribute [local instance] MvPolynomial.gradedAlgebra

abbrev Qbar := AlgebraicClosure ℚ
abbrev Gal := Qbar ≃ₐ[ℚ] Qbar
abbrev FieldInClosure := IntermediateField ℚ Qbar
abbrev Zbar := integralClosure ℤ Qbar
abbrev Integers (K : FieldInClosure) := integralClosure ℤ K

def equation : MvPolynomial (Fin 6) ℚ :=
  (∑ i : Fin 6, MvPolynomial.X i ^ 6) -
    MvPolynomial.C (78 : ℚ) * ∏ i : Fin 6, MvPolynomial.X i

def ideal : (ProjectiveSpace.scheme (Fin 6) ℚ).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    (Proj.basicOpen (ProjectiveSpace.homogeneous ℚ (Fin 6)) equation).compl

abbrev sextic := ideal.subschemeι ≫ ProjectiveSpace.projection (Fin 6) ℚ

/-- Fixed spaces on the entire geometric fourth cohomology with its second twist. -/
abbrev fixedSpace (l : ℕ) [Fact l.Prime] (G : Subgroup Gal) :=
  Representation.invariants
    ((twistedGeometricCohomology ℚ Qbar sextic l 4 (2 : ℤ)).comp G.subtype)

def fixedRank (l : ℕ) [Fact l.Prime] (G : Subgroup Gal) : ℕ :=
  Module.finrank ℚ_[l] (fixedSpace l G)

def bad : ℕ := 6 * (13 ^ 6 - 1)

/-- All primes of the good integral model over K. -/
abbrev Place (K : FieldInClosure) :=
  {v : Ideal (Integers K) // v.IsMaximal ∧ (bad : Integers K) ∉ v}

variable {K : FieldInClosure}

def Frobenius (v : Place K) (σ : Gal) : Prop :=
  σ ∈ K.fixingSubgroup ∧
    ∃ P : Ideal Zbar, P.IsMaximal ∧
      (∀ x : Integers K, x ∈ v.val ↔ ∃ z : Zbar, (z : Qbar) = ((x : K) : Qbar) ∧ z ∈ P) ∧
      (∀ x : Zbar, ∃ y : Zbar, (y : Qbar) = σ (x : Qbar) ∧
        y - x ^ Nat.card ((Integers K) ⧸ v.val) ∈ P)

def ChoiceOfLifts (f : Place K → Gal) : Prop :=
  ∀ v, Frobenius v (f v)

def Near (s : Place K → Finset Qbar) (f g : Place K → Gal) : Prop :=
  ∀ v, ∀ x ∈ s v, f v x = g v x

def CommonGroup (f : Place K → Gal) (S : Finset (Place K)) : Subgroup Gal :=
  Subgroup.closure (f '' (S : Set (Place K)))

def NoFiniteTest (f : Place K → Gal) : Prop :=
  ∀ S : Finset (Place K), ∀ B : ℕ, ∃ l : ℕ, B < l ∧
    ∃ _hl : Fact l.Prime, (∀ v ∈ S, (l : Integers K) ∉ v.val) ∧
      1201 ≤ fixedRank l (CommonGroup f S)

def TwoPlacesSuffice (g : Place K → Gal) : Prop :=
  ∃ v w : Place K, (31 : Integers K) ∈ v.val ∧ (97 : Integers K) ∈ w.val ∧
    ∀ l : ℕ, ∀ [Fact l.Prime], l ≠ 31 → l ≠ 97 →
      fixedRank l (Subgroup.closure ({g v, g w} : Set Gal)) = 1171

/-- The bad and good transports can each approximate any specified initial
choices on a finite set of algebraic numbers, separately at every place. -/
def Claim.uniformCut : Prop :=
  ∃ K : FieldInClosure, FiniteDimensional ℚ K ∧
    (∀ l : ℕ, ∀ [Fact l.Prime], fixedRank l K.fixingSubgroup = 1171) ∧
    (∃ f : Place K → Gal, ChoiceOfLifts f) ∧
    ∀ f₀ : Place K → Gal, ChoiceOfLifts f₀ →
      ∀ s : Place K → Finset Qbar,
        ∃ f g : Place K → Gal,
          ChoiceOfLifts f ∧ ChoiceOfLifts g ∧ Near s f₀ f ∧ Near s f₀ g ∧
            NoFiniteTest f ∧ TwoPlacesSuffice g

end TruthMines.Results.TateFrobeniusTransport
