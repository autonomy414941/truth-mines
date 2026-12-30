module

public import TruthMines.Core.Geometry.EtaleMotives.AdicGeometricGalois
public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveSpaceScheme
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Topology.KrullDimension
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Higher Tate classes on products of surfaces of general type

Every homogeneous coefficient is included in the congruences. The
prescribed field is allowed to be any finite extension of the rationals.
All extension fields are tested below the orientation tensor lengths.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry
open TruthMines.Core.Geometry.EtaleMotives

namespace TruthMines.Results.TateOrthogonalSurfaces

attribute [local instance] MvPolynomial.gradedAlgebra

abbrev Gal (K : Type) [Field K] := AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K
abbrev Vars (n : ℕ) := Fin (n + 2)
abbrev Exps (n d : ℕ) :=
  {e : Vars n → Fin (d + 1) // ∑ i, (e i).val = d}
abbrev Coeffs (n d : ℕ) (K : Type) := Exps n d → K

variable {K : Type} [Field K] {n d : ℕ}

def form (a : Coeffs n d K) : MvPolynomial (Vars n) K :=
  ∑ e, MvPolynomial.C (a e) * ∏ i, MvPolynomial.X i ^ (e.val i).val

def Nonsingular (a : Coeffs n d K) : Prop :=
  ∀ x : Vars n → AlgebraicClosure K, x ≠ 0 →
    MvPolynomial.aeval x (form a) = 0 →
    ∃ i : Vars n, MvPolynomial.aeval x (MvPolynomial.pderiv i (form a)) ≠ 0


def ideal (a : Coeffs n d K) : (ProjectiveSpace.scheme (Vars n) K).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    (Proj.basicOpen (ProjectiveSpace.homogeneous K (Vars n)) (form a)).compl

abbrev hypersurface (a : Coeffs n d K) :=
  (ideal a).subschemeι ≫ ProjectiveSpace.projection (Vars n) K

/-- Projective models, with their actual morphisms to the base. -/
abbrev Model (K : Type) [Field K] :=
  Σ X : Scheme.{0}, X ⟶ Spec (CommRingCat.of K)

def fiberProduct {K : Type} [Field K] : List (Model K) → Model K
  | [] => ⟨_, 𝟙 (Spec (CommRingCat.of K))⟩
  | f :: a =>
    let g := fiberProduct a
    ⟨_, Limits.pullback.fst f.2 g.2 ≫ f.2⟩


def Detects [PerfectField K] (X : Model K) (H : Subgroup (Gal K)) : Prop :=
  ∀ l : ℕ, ∀ [Fact l.Prime], ∀ [NeZero (l : AlgebraicClosure K)], ∀ c : ℕ,
    ∀ x ∈ Representation.invariants
      ((twistedGeometricCohomology K (AlgebraicClosure K) X.2 l (2*c) (c : ℤ)).comp
        H.subtype), x ≠ 0 →
      ∃ (S : Scheme.{0}) (i : S ⟶ geometricScheme K (AlgebraicClosure K) X.2),
        IsClosedImmersion i ∧ IrreducibleSpace S ∧ topologicalKrullDim S = c ∧
        cohomPullback ℚ_[l] i (2*c) x ≠ 0

def Supported (d : ℕ) : Prop :=
  d = 5 ∨ ∃ a : ℕ, 5 ≤ a ∧ a.Prime ∧ d = a + 1

def primitiveRank (d : ℕ) : ℕ := ((d-1)^4 + (d-1)) / d

variable {m : ℕ} (D : Fin m → ℕ)

abbrev Tuple (K : Type) := (i : Fin m) → Coeffs 2 (D i) K

def wordModel (a : Tuple D K) (w : List (Fin m)) : Model K :=
  fiberProduct (K := K) (w.map fun i => ⟨_, hypersurface (a i)⟩)

def Congruent (M : ℕ) (a b : Tuple D ℤ) : Prop :=
  ∀ i e, (M : ℤ) ∣ (a i e - b i e)

def asRat (a : Tuple D ℤ) : Tuple D ℚ := fun i e => (a i e : ℚ)

def Strong (a : Tuple D ℚ) (H : Subgroup (Gal ℚ)) : Prop :=
  (∀ i, Nonsingular (a i)) ∧
  ∀ w : List (Fin m), Detects (wordModel D a w) H ∧
    ((∀ i, w.count i < primitiveRank (D i)) →
      ∀ U : Subgroup (Gal ℚ), U.FiniteIndex → Detects (wordModel D a w) U)

/-- Every prescribed field has a full coefficient class with simultaneous
rational detection for every prime, product and codimension. -/
def Claim.surfacePowers : Prop :=
  ∀ (m : ℕ) (D : Fin m → ℕ), (∀ i, Supported (D i)) →
    ∀ H : Subgroup (Gal ℚ), H.FiniteIndex →
    ∀ M : ℕ, 0 < M → (∀ i, D i = 5 → Odd M) →
    ∀ a : Tuple D ℤ, ∃ R : ℕ, 0 < R ∧ M ∣ R ∧
      ∃ b : Tuple D ℤ, Congruent D M b a ∧
        ∀ z : Tuple D ℤ, Congruent D R z b → Strong D (asRat D z) H

end TruthMines.Results.TateOrthogonalSurfaces
