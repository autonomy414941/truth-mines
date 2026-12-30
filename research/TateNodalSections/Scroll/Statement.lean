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
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# An explicit congruence family of triple covers of the split cubic scroll

The two projective charts give the actual closed surface. The modulus is 91.
Each test includes every power, finite extension and coefficient prime.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open TruthMines.Core.Geometry.EtaleMotives

namespace TruthMines.Results.TateScrollCovers

attribute [local instance] MvPolynomial.gradedAlgebra

abbrev Gal (K : Type) [Field K] := AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K
abbrev Data (K : Type) := Fin 4 → Fin 7 → K

def residue : Data ℕ :=
  ![![13,54,0,1,0,0,0], ![83,0,77,0,86,0,0], ![0,4,26,58,78,75,0], ![57,78,0,0,19,0,58]]

variable {K : Type} [Field K]

def special (K : Type) [Field K] : Data K := fun i j => (residue i j : K)

def branch (a : Data K) (rev : Bool) (x s t : AlgebraicClosure K) : AlgebraicClosure K :=
  ∑ i : Fin 4, (∑ j : Fin 7, if j.val ≤ 3 + i.val then
    algebraMap K (AlgebraicClosure K) (a i j) *
      x ^ (if rev then 3 + i.val - j.val else j.val) else 0) *
      s ^ (3 - i.val) * t ^ i.val

def coords (rev : Bool) (x s t z : K) : Fin 6 → K :=
  if rev then ![x*s,s,x^2*t,x*t,t,z] else ![s,x*s,t,x*t,x^2*t,z]

def Equations (a : Data K) :=
  {g : MvPolynomial (Fin 6) K // (∃ r : ℕ, g.IsHomogeneous r) ∧
    ∀ (rev : Bool) (x s t z : AlgebraicClosure K), z^3 = branch a rev x s t →
      MvPolynomial.aeval (coords rev x s t z) g = 0}

def ideal (a : Data K) : (ProjectiveSpace.scheme (Fin 6) K).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    (⨆ g : Equations a, Proj.basicOpen (ProjectiveSpace.homogeneous K (Fin 6)) g.val).compl

abbrev surface (a : Data K) :=
  (ideal a).subschemeι ≫ ProjectiveSpace.projection (Fin 6) K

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


def AllPowers [PerfectField K] (X : Model K) : Prop :=
  ∀ a : ℕ, DetectsAll (fiberProduct (List.replicate a X))

def Conclusion [PerfectField K] (a : Data K) : Prop :=
  Smooth (surface a) ∧ IsIntegral (geometricScheme K (AlgebraicClosure K) (surface a)) ∧
    topologicalKrullDim (ideal a).subscheme = 2 ∧ AllPowers (K := K) ⟨_, surface a⟩

/-- Only the 22 entries of the bounded coefficient lists are used. -/
def Claim.modulus91 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [PerfectField K] (t : ℕ) (v : Fin t → K),
    (∀ x : K, ∃! b : Fin t → ℚ, (∑ j, (b j : K) * v j) = x) →
      ∀ a : Data K, (∀ i j, j.val ≤ 3 + i.val →
        ∃ b : K, _root_.IsIntegral ℤ b ∧ a i j = special K i j + 91*b) →
        Conclusion a

local instance prime7 : Fact (Nat.Prime 7) := ⟨by decide⟩

def Claim.reduction7 : Prop := Conclusion (special (ZMod 7))

end TruthMines.Results.TateScrollCovers
