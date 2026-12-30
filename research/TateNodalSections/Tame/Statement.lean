module

public import TruthMines.Core.Geometry.EtaleMotives.AdicGeometricGalois
public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveSpaceScheme
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.KrullDimension
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Tate classes on all powers of general hypersurfaces in congruence classes

The field is prescribed before the refinement of the coefficient
congruences. It can be any number field in the chosen algebraic closure.
There is also a simultaneous assertion over every finite extension if
each factor occurs less often than the corresponding primitive rank.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry
open TruthMines.Core.Geometry.EtaleMotives

namespace TruthMines.Results.TateTamePowers

attribute [local instance] MvPolynomial.gradedAlgebra

abbrev Vars (r : ℕ) := Fin (2 * r + 2)
abbrev Exponents (r d : ℕ) :=
  {e : Vars r → Fin (d + 1) // ∑ i, (e i).val = d}
abbrev Coeffs (r d : ℕ) := Exponents r d → ℤ
abbrev Qbar := AlgebraicClosure ℚ
abbrev Gal := Qbar ≃ₐ[ℚ] Qbar

variable {r d : ℕ}

/-- All degree-d monomials, each indexed once. -/
def form (a : Coeffs r d) : MvPolynomial (Vars r) ℚ :=
  ∑ e, MvPolynomial.C (a e : ℚ) * ∏ i, MvPolynomial.X i ^ (e.val i).val

/-- Smooth over the algebraic closure, checked on every nonzero affine representative. -/
def Nonsingular (a : Coeffs r d) : Prop :=
  ∀ x : Vars r → Qbar, x ≠ 0 →
    MvPolynomial.aeval x (form a) = 0 →
    ∃ i : Vars r, MvPolynomial.aeval x (MvPolynomial.pderiv i (form a)) ≠ 0

abbrev ambient (r : ℕ) := ProjectiveSpace.scheme (Vars r) ℚ
abbrev base (r : ℕ) := ProjectiveSpace.projection (Vars r) ℚ

def hypersurfaceIdeal (a : Coeffs r d) : (ambient r).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    (Proj.basicOpen (ProjectiveSpace.homogeneous ℚ (Vars r)) (form a)).compl

abbrev structureMap (a : Coeffs r d) :=
  (hypersurfaceIdeal a).subschemeι ≫ base r

/-- Models with their actual morphisms to the base. -/
abbrev Model (K : Type) [Field K] :=
  Σ X : Scheme.{0}, X ⟶ Spec (CommRingCat.of K)

def fiberProduct {K : Type} [Field K] : List (Model K) → Model K
  | [] => ⟨_, 𝟙 (Spec (CommRingCat.of K))⟩
  | f :: a =>
    let g := fiberProduct a
    ⟨_, Limits.pullback.fst f.2 g.2 ≫ f.2⟩


def Detects (X : Model ℚ) (H : Subgroup Gal) : Prop :=
  ∀ l : ℕ, ∀ [Fact l.Prime], ∀ c : ℕ,
    ∀ x ∈ Representation.invariants
      ((twistedGeometricCohomology ℚ Qbar X.2 l (2*c) (c : ℤ)).comp H.subtype), x ≠ 0 →
      ∃ (S : Scheme.{0}) (i : S ⟶ geometricScheme ℚ Qbar X.2),
        IsClosedImmersion i ∧ IrreducibleSpace S ∧ topologicalKrullDim S = c ∧
        cohomPullback ℚ_[l] i (2*c) x ≠ 0

def primitiveRank (r d : ℕ) : ℕ :=
  ((d - 1) ^ (2 * r + 2) + (d - 1)) / d

/-- The prime criterion and the finite list of signed orbit calculations. -/
def Supported (r d : ℕ) : Prop :=
  2 ≤ r ∧
  ((∃ a : ℕ, d = a + 1 ∧ a.Prime ∧ Odd a ∧ ((a ^ (2*r+1) + 1) / d).Prime) ∨
    (d = 3 ∧ 3 ≤ r ∧ r ≤ 13) ∨
    (d = 4 ∧ r ≤ 8) ∨ ((d = 6 ∨ d = 8) ∧ r ≤ 4) ∨
    (d = 9 ∧ r = 3) ∨ ((d = 10 ∨ d = 12) ∧ r ≤ 3) ∨
    ((d = 14 ∨ d = 18 ∨ d = 20 ∨ d = 24) ∧ r = 2))

variable {m : ℕ} (R D : Fin m → ℕ)

abbrev Tuple := (i : Fin m) → Coeffs (R i) (D i)

def Congruent (M : ℕ) (a b : Tuple R D) : Prop :=
  ∀ i e, (M : ℤ) ∣ (a i e - b i e)

def wordModel (a : Tuple R D) (w : List (Fin m)) : Model ℚ :=
  fiberProduct (K := ℚ) (w.map fun i => ⟨_, structureMap (a i)⟩)

def AllPowers (a : Tuple R D) (H : Subgroup Gal) : Prop :=
  (∀ i, Nonsingular (a i)) ∧
  ∀ w : List (Fin m), Detects (wordModel R D a w) H ∧
    ((∀ i, w.count i < primitiveRank (R i) (D i)) →
      ∀ U : Subgroup Gal, U.FiniteIndex → Detects (wordModel R D a w) U)

/-- Every initial coefficient congruence class contains an entire
subclass on which the all-prime product assertion holds. -/
def Claim.congruencePowers : Prop :=
  ∀ (k : ℕ) (R D : Fin k → ℕ), (∀ i, Supported (R i) (D i)) →
    ∀ H : Subgroup Gal, H.FiniteIndex →
    ∀ M : ℕ, 0 < M → ∀ a : Tuple R D,
      ∃ N : ℕ, 0 < N ∧ M ∣ N ∧
        ∃ b : Tuple R D, Congruent R D M b a ∧
          ∀ c : Tuple R D, Congruent R D N c b → AllPowers R D c H

end TruthMines.Results.TateTamePowers
