module

public import TruthMines.Core.Geometry.EtaleMotives.AdicGeometricGalois
public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveSpaceScheme
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Topology.KrullDimension
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Rational Tate detection on mixed powers of full Dwork sextic fourfolds

The quantifier over finite words specifies every ordered product with
arbitrary repetitions. Coefficient primes, finite extensions and all
codimensions occur inside each density condition.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open TruthMines.Core.Geometry.EtaleMotives

namespace TruthMines.Results.TateDworkProducts

attribute [local instance] MvPolynomial.gradedAlgebra

abbrev Gal (K : Type) [Field K] := AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K

def equation {K : Type} [Field K] (t : K) : MvPolynomial (Fin 6) K :=
  (∑ i : Fin 6, MvPolynomial.X i ^ 6) -
    MvPolynomial.C (6 * t) * ∏ i : Fin 6, MvPolynomial.X i

def ideal {K : Type} [Field K] (t : K) : (ProjectiveSpace.scheme (Fin 6) K).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    (Proj.basicOpen (ProjectiveSpace.homogeneous K (Fin 6)) (equation t)).compl

abbrev sextic {K : Type} [Field K] (t : K) := (ideal t).subschemeι ≫ ProjectiveSpace.projection (Fin 6) K

/-- Projective models, with their actual morphisms to the base. -/
abbrev Model (K : Type) [Field K] :=
  Σ X : Scheme.{0}, X ⟶ Spec (CommRingCat.of K)

def fiberProduct {K : Type} [Field K] : List (Model K) → Model K
  | [] => ⟨_, 𝟙 (Spec (CommRingCat.of K))⟩
  | f :: a =>
    let g := fiberProduct a
    ⟨_, Limits.pullback.fst f.2 g.2 ≫ f.2⟩

/-- Pairing against irreducible geometric subvarieties detects the entire
fixed space. A finite trace gives the same test with cycles over the base. -/
def DetectsAll {K : Type} [Field K] [PerfectField K] (X : Model K) : Prop :=
  ∀ l : ℕ, ∀ [Fact l.Prime], ∀ [NeZero (l : AlgebraicClosure K)],
    ∀ (H : Subgroup (Gal K)), H.FiniteIndex → ∀ c : ℕ,
    ∀ x ∈ Representation.invariants
      ((twistedGeometricCohomology K (AlgebraicClosure K) X.2 l (2*c) (c : ℤ)).comp
        H.subtype), x ≠ 0 →
      ∃ (S : Scheme.{0}) (i : S ⟶ geometricScheme K (AlgebraicClosure K) X.2),
        IsClosedImmersion i ∧ IrreducibleSpace S ∧ topologicalKrullDim S = c ∧
        cohomPullback ℚ_[l] i (2*c) x ≠ 0

def StrongTuple {K : Type} [Field K] [PerfectField K] {m : ℕ} (t : Fin m → K) : Prop :=
  (∀ i, t i ≠ 0 ∧ t i ^ 6 ≠ 1) ∧
  ∀ w : List (Fin m),
    DetectsAll (fiberProduct (K := K) (w.map fun j => ⟨_, sextic (t j)⟩))

def proportion (α : Type) [Fintype α] (P : α → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter P).card : ℝ) / (Fintype.card α : ℝ)

abbrev Box (m B : ℕ) := Fin m → Fin (2 * B + 1)

def center {m B : ℕ} (a : Box m B) (i : Fin m) : ℚ :=
  ((a i).val : ℚ) - (B : ℚ)

def integerDensity (m B : ℕ) : ℝ :=
  proportion (Box m B) (fun a => StrongTuple (center a))

def ratioDensity (m B : ℕ) : ℝ :=
  proportion (Box m B × Box m B) (fun x =>
    (∀ i, center x.2 i ≠ 0) ∧ StrongTuple (fun i => center x.1 i / center x.2 i))

/-- All products of a density-one set of tuples for each arity.
Ratios are counted as pairs, with the denominator condition included. -/
def Claim.numberFieldProducts : Prop :=
  ∀ m : ℕ, Tendsto (integerDensity m) atTop (nhds 1) ∧
    Tendsto (ratioDensity m) atTop (nhds 1)

/-- Uniform as the field size tends to infinity in characteristics above
three. The fixed-space test includes all coefficient primes away from the
characteristic and all finite extensions of each base field. -/
def Claim.finiteFieldProducts : Prop :=
  ∀ m : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
    ∀ (K : Type) [Field K] [Fintype K] [PerfectField K],
      3 < ringChar K → N ≤ Fintype.card K →
        1 - ε < proportion (Fin m → K) StrongTuple

def pair (a b : ℚ) (i : Fin 2) : ℚ := if i = 0 then a else b

def modulus : ℤ := 5 * 31 * 37 * 97 * 7^2 * 61^2 * 307^2

/-- The entire congruence family includes the specific mixed pair. -/
def Claim.certifiedNumberFields : Prop :=
  StrongTuple (pair 13 17) ∧
    ∀ a b : ℤ, modulus ∣ a - 13 → modulus ∣ b - 17 →
      StrongTuple (pair (a : ℚ) (b : ℚ))

local instance prime31 : Fact (Nat.Prime 31) := ⟨by decide⟩
local instance prime97 : Fact (Nat.Prime 97) := ⟨by decide⟩

/-- Every power of either full fourfold, over every residue extension. -/
def Claim.certifiedFiniteFields : Prop :=
  StrongTuple (fun _ : Fin 1 => (2 : ZMod 31)) ∧
    StrongTuple (fun _ : Fin 1 => (13 : ZMod 97))

end TruthMines.Results.TateDworkProducts
