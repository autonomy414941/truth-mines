module

public import TruthMines.Core.Geometry.EtaleMotives.AdicGeometricGalois
public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveSpaceScheme
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.KrullDimension
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Arithmetic monodromy of products of even Dwork quotients

Use the actual finite quotient, given in projective space after eliminating
the product coordinate. Its twisted middle cohomology is the direct sum of
one ambient line and the moving space. The statement specifies the full
joint algebraic image by its polynomial equations over the coefficient field.
The auxiliary closed finite-field claim uses the same projective model.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry
open TruthMines.Core.Geometry.EtaleMotives

namespace TruthMines.Results.TateDworkMirrors

attribute [local instance] MvPolynomial.gradedAlgebra

abbrev deg (r : ℕ) := 2 * r + 2
abbrev Ix (r : ℕ) := Fin (2 * r + 1)
abbrev Vars (r : ℕ) := Fin (deg r)

/-- Eliminate w from ∏ yᵢ = wᵈ and ∑ yᵢ = d t w. Used only when d t ≠ 0. -/
def equation {K : Type} [Field K] (r : ℕ) (t : K) : MvPolynomial (Vars r) K :=
  (∑ j : Vars r, MvPolynomial.X j) ^ (deg r) -
  MvPolynomial.C (((deg r : ℕ) : K) * t) ^ (deg r) * ∏ j : Vars r, MvPolynomial.X j

def mirrorIdeal {K : Type} [Field K] (r : ℕ) (t : K) :
    (ProjectiveSpace.scheme (Vars r) K).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    (Proj.basicOpen (ProjectiveSpace.homogeneous K (Vars r)) (equation r t)).compl

abbrev mirror {K : Type} [Field K] (r : ℕ) (t : K) :=
  (mirrorIdeal r t).subschemeι ≫ ProjectiveSpace.projection (Vars r) K

abbrev Gal (K : Type) [Field K] := AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K

abbrev middle {K : Type} [Field K] (r : ℕ) (t : K) (l : ℕ) [Fact l.Prime] :=
  RationalEllAdicCohomology (geometricScheme K (AlgebraicClosure K) (mirror r t)) l (2 * r)

abbrev Form (r : ℕ) (F : Type) := Matrix (Ix r) (Ix r) F

def Isometry {F : Type} [Field F] {r : ℕ} (S A : Form r F) : Prop :=
  A.transpose * S * A = S

def change {F E : Type} [Field F] [Field E] [Algebra F E] {r : ℕ} (S : Form r F) :
    Form r E := S.map (algebraMap F E)

def contactNumber (r : ℕ) (t : ℚ) : ℤ :=
  t.num ^ (deg r) - (t.den : ℤ) ^ (deg r)

variable {k : ℕ} (r : Fin k → ℕ) (t : Fin k → ℚ)

/-- Two distinct poles and a simple contact away from the other singular fibers.
Simple contact is a sufficient subcase of the odd-contact criterion. -/
def Witnesses : Prop :=
  ∀ i : Fin k, 2 ≤ r i ∧ t i ≠ 0 ∧ (t i) ^ (deg (r i)) ≠ 1 ∧
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
      p ∣ (t i).den ∧ q ∣ (t i).den ∧
      (∀ j, ¬ p ∣ 2 * deg (r j)) ∧ (∀ j, ¬ q ∣ 2 * deg (r j))) ∧
    ∃ p : ℕ, p.Prime ∧ (∀ j, ¬ p ∣ 2 * deg (r j) * (t j).den) ∧
      (p : ℤ) ∣ contactNumber (r i) (t i) ∧
      ¬ (p : ℤ) ^ 2 ∣ contactNumber (r i) (t i) ∧
      ∀ j, j ≠ i → ¬ (p : ℤ) ∣ contactNumber (r j) (t j)

abbrev Entries := Σ i : Fin k, Ix (r i) × Ix (r i)
abbrev Blocks (F : Type) := (i : Fin k) → Form (r i) F
def coordinates {F : Type} (A : Blocks r F) (e : Entries r) : F := A e.1 e.2.1 e.2.2

def DenseOrthogonal {F : Type} [Field F] (S : Blocks r F) (A : Gal ℚ → Blocks r F) : Prop :=
  (∀ i, (S i).transpose = S i ∧ (S i).det ≠ 0) ∧
  (∀ g i, Isometry (S i) (A g i)) ∧
  ∀ P : MvPolynomial (Entries r) F,
    (∀ g, MvPolynomial.eval (coordinates r (A g)) P = 0) →
    ∀ B : Blocks r (AlgebraicClosure F),
      (∀ i, Isometry (change (S i)) (B i)) →
      MvPolynomial.aeval (coordinates r B) P = 0

def FullImage (l : ℕ) [Fact l.Prime] : Prop :=
  ∃ e : ∀ i, middle (r i) (t i) l ≃ₗ[ℚ_[l]] (Option (Ix (r i)) → ℚ_[l]),
  ∃ S : Blocks r ℚ_[l], ∃ A : Gal ℚ → Blocks r ℚ_[l],
    DenseOrthogonal r S A ∧
    ∀ (g : Gal ℚ) (i : Fin k) (v : middle (r i) (t i) l),
      let w := twistedGeometricCohomology ℚ (AlgebraicClosure ℚ)
        (mirror (r i) (t i)) l (2 * r i) (r i : ℤ) g v
      e i w none = e i v none ∧
        ∀ a, e i w (some a) = ∑ b, A g i a b * e i v (some b)

/-- All tuple lengths, repeated dimensions allowed. The group is the joint
product, including its components, for each prime in the same specialization. -/
def Claim.arithmeticProduct : Prop :=
  ∀ (n : ℕ) (R : Fin n → ℕ) (T : Fin n → ℚ), Witnesses R T →
    ∀ l : ℕ, ∀ [Fact l.Prime], FullImage R T l

local instance fivePrime : Fact (Nat.Prime 5) := ⟨by decide⟩

abbrev F5 := ZMod 5

/-- The ambient eigenvalue is +1. On the five remaining coordinates the
forced eigenvalue is -1 and the two moving pairs are independent. -/
def expectedPoly (l : ℕ) [Fact l.Prime] : Polynomial ℚ_[l] :=
  let x := Polynomial.X (R := ℚ_[l])
  (x - 1) * (x ^ 5 + Polynomial.C (34 / 25 : ℚ_[l]) * x ^ 4 +
    Polynomial.C (137 / 125 : ℚ_[l]) * x ^ 3 +
    Polynomial.C (137 / 125 : ℚ_[l]) * x ^ 2 +
    Polynomial.C (34 / 25 : ℚ_[l]) * x + 1)

abbrev Words (m : ℕ) := Fin m → Fin 6
def occurrences {m : ℕ} (w : Words m) (a : Fin 6) :=
  (Finset.univ.filter fun i => w i = a).card

def fixedCount (m h : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun w : Words m =>
    occurrences w 2 = occurrences w 3 ∧ occurrences w 4 = occurrences w 5 ∧
    Even (h * occurrences w 1)).card

def tensorMatrix {F : Type} [Field F] (m : ℕ) (B : Matrix (Fin 6) (Fin 6) F) :
    Matrix (Words m) (Words m) F := fun u v => ∏ i, B (u i) (v i)

def SexticFrobenius (l : ℕ) [Fact l.Prime] [NeZero (l : AlgebraicClosure F5)] : Prop :=
  ∃ g : Gal F5, (∀ x, g x = x ^ 5) ∧
  ∃ e : middle 2 (2 : F5) l ≃ₗ[ℚ_[l]] (Fin 6 → ℚ_[l]),
  ∃ A : Matrix (Fin 6) (Fin 6) ℚ_[l],
    (∀ v, e (twistedGeometricCohomology F5 (AlgebraicClosure F5)
      (mirror 2 (2 : F5)) l 4 2 g v) = A.mulVec (e v)) ∧
    A.charpoly = expectedPoly l ∧
    ∀ m h : ℕ, 0 < h →
      Module.finrank ℚ_[l] (LinearMap.ker
        ((tensorMatrix m (A ^ h)).toLin' - LinearMap.id)) = fixedCount m h

/-- All extension degrees and all tensor lengths on the actual degree-four
Tate-twisted cohomology of one finite-field quotient. -/
def Claim.finiteFieldPowers : Prop :=
  ∀ l : ℕ, ∀ [Fact l.Prime], ∀ [NeZero (l : AlgebraicClosure F5)], SexticFrobenius l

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

/-- Arbitrary lists of factors, including repetitions, over all finite
extensions of the rationals. The models are the finite projective quotients. -/
def Claim.productTate : Prop :=
  ∀ (n : ℕ) (R : Fin n → ℕ) (T : Fin n → ℚ), Witnesses R T →
    ∀ w : List (Fin n),
      DetectsAll (fiberProduct (K := ℚ) (w.map fun j => ⟨_, mirror (R j) (T j)⟩))

/-- All powers and all residue extensions of the example over five. -/
def Claim.finiteFieldProductTate : Prop :=
  ∀ m : ℕ, DetectsAll (fiberProduct (K := F5) (List.replicate m ⟨_, mirror 2 (2 : F5)⟩))

end TruthMines.Results.TateDworkMirrors
