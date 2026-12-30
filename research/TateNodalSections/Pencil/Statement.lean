module

public import TruthMines.Core.Geometry.EtaleMotives.AdicGeometricGalois
public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveSpaceScheme
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Topology.KrullDimension
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Tate detection on all products from sparse hypersurface pencils

The quantifier over finite words specifies every ordered product with
arbitrary repetitions. Coefficient primes, finite extensions and all
codimensions occur inside each density condition.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open TruthMines.Core.Geometry.EtaleMotives

namespace TruthMines.Results.TateSparsePencils

attribute [local instance] MvPolynomial.gradedAlgebra

abbrev Gal (K : Type) [Field K] := AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K

abbrev Vars (r : ℕ) := Fin (2*r + 2)

/-- The arrow from the penultimate index to zero closes the loop.
The arrow to the final pure power completes the chain. -/
def equation {K : Type} [Field K] (r d : ℕ) (t : K) : MvPolynomial (Vars r) K :=
  let a := d - 1
  let x := fun i : Vars r => (MvPolynomial.X i : MvPolynomial (Vars r) K)
  let last := Fin.last (2*r + 1)
  let prev := (Fin.last (2*r)).castSucc
  x prev ^ a * (x 0 + x last) + MvPolynomial.C t *
    ((∑ i : Fin (2*r), x i.castSucc.castSucc ^ a * x i.succ.castSucc) + x last ^ d)

def Nonsingular {K : Type} [Field K] (r d : ℕ) (t : K) : Prop :=
  ∀ x : Vars r → AlgebraicClosure K, x ≠ 0 →
    MvPolynomial.aeval x (equation r d t) = 0 →
    ∃ i : Vars r, MvPolynomial.aeval x (MvPolynomial.pderiv i (equation r d t)) ≠ 0

def ideal {K : Type} [Field K] (r d : ℕ) (t : K) :
    (ProjectiveSpace.scheme (Vars r) K).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    (Proj.basicOpen (ProjectiveSpace.homogeneous K (Vars r)) (equation r d t)).compl

abbrev hypersurface {K : Type} [Field K] (r d : ℕ) (t : K) :=
  (ideal r d t).subschemeι ≫ ProjectiveSpace.projection (Vars r) K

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


variable {m : ℕ} (R D : Fin m → ℕ)

def StrongTuple {K : Type} [Field K] [PerfectField K] (t : Fin m → K) : Prop :=
  (∀ i, t i ≠ 0 ∧ Nonsingular (R i) (D i) (t i)) ∧
  ∀ w : List (Fin m), DetectsAll (fiberProduct (K := K)
    (w.map fun i => ⟨_, hypersurface (R i) (D i) (t i)⟩))

def Supported (r d : ℕ) : Prop :=
  2 ≤ r ∧
  ((∃ a : ℕ, d = a + 1 ∧ a.Prime ∧ Odd a ∧ ((a ^ (2*r+1) + 1) / d).Prime) ∨
    (d = 3 ∧ (r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 6 ∨ r = 8 ∨ r = 9 ∨ r = 11)) ∨
    (d = 4 ∧ (r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 6)) ∨
    ((d = 6 ∨ d = 12 ∨ d = 14) ∧ r ≤ 3) ∨ (d = 8 ∧ r ≤ 4) ∨
    ((d = 10 ∨ d = 20 ∨ d = 32) ∧ r = 2))

def proportion (α : Type) [Fintype α] (P : α → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter P).card : ℝ) / (Fintype.card α : ℝ)

abbrev Box (m B : ℕ) := Fin m → Fin (2 * B + 1)

def center {m B : ℕ} (a : Box m B) (i : Fin m) : ℚ :=
  ((a i).val : ℚ) - (B : ℚ)

def ratioDensity (B : ℕ) : ℝ :=
  proportion (Box m B × Box m B) (fun x =>
    (∀ i, center x.2 i ≠ 0) ∧ StrongTuple R D (fun i => center x.1 i / center x.2 i))

def transformedDensity (B : ℕ) : ℝ :=
  proportion (Box m B) (fun x =>
    (∀ i, center x i ≠ 1) ∧ StrongTuple R D (fun i => center x i / (center x i - 1)))

def Claim.numberFields : Prop :=
  ∀ (k : ℕ) (R D : Fin k → ℕ), (∀ i, Supported (R i) (D i)) →
    Tendsto (ratioDensity R D) atTop (nhds 1) ∧
    Tendsto (transformedDensity R D) atTop (nhds 1)

def BadModulus (r d : ℕ) : ℕ := 2 * (d-1) * ((d-1) ^ (2*r+1) + 1)

/-- The lower limit is one if all degrees are even. Each odd degree
requires selection of one determinant component. -/
def Claim.finiteFields : Prop :=
  ∀ (k : ℕ) (R D : Fin k → ℕ), (∀ i, 2 ≤ R i ∧ 3 ≤ D i) →
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
      ∀ (K : Type) [Field K] [Fintype K] [PerfectField K],
        (∀ i, ¬ ringChar K ∣ BadModulus (R i) (D i)) → N ≤ Fintype.card K →
        (1 / 2 : ℝ) ^ (Finset.univ.filter fun i => D i % 2 = 1).card - ε <
          proportion (Fin k → K) (StrongTuple R D)

end TruthMines.Results.TateSparsePencils
