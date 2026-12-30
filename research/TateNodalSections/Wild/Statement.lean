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
# Galois fixed tensors on quintics and other full hypersurfaces

All coefficients vary independently inside one congruence class. The
threefold obstruction is an actual statement about degrees of fields of points.
The fourfold assertion preserves the distinction between the prescribed field
and the simultaneous range over every extension. For odd dimension alone
there is no tensor-length restriction.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open TruthMines.Core.Geometry.EtaleMotives

namespace TruthMines.Results.TateWildHypersurfaces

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

def SupportedOdd (n d : ℕ) : Prop :=
  3 ≤ n ∧ Odd n ∧ 3 ≤ d ∧
  ((((d-1)^(n+2)+1)/d).Prime ∨
    (d = 3 ∧ n ∈ [3, 5, 9, 11, 15, 17, 21, 23]) ∨
    (d = 4 ∧ n ∈ [3, 5, 7, 9, 11, 15]) ∨ (d = 5 ∧ n ∈ [3, 5, 9]) ∨
    (d = 6 ∧ n ∈ [3, 5, 9]) ∨ (d = 8 ∧ n ≤ 7) ∨
    (d ∈ [9, 10, 11, 12, 13, 14, 17, 18] ∧ n ≤ 5) ∨
    (d ∈ [15, 16, 19] ∧ n = 5) ∨
    (d ∈ [20, 21, 22, 23, 24, 26, 29, 30, 31, 32, 33] ∧ n = 3))

variable {m : ℕ} (N D : Fin m → ℕ)

abbrev Tuple (K : Type) := (i : Fin m) → Coeffs (N i) (D i) K

def wordModel (a : Tuple N D K) (w : List (Fin m)) : Model K :=
  fiberProduct (K := K) (w.map fun i => ⟨_, hypersurface (a i)⟩)

def Congruent (M : ℕ) (a b : Tuple N D ℤ) : Prop :=
  ∀ i e, (M : ℤ) ∣ (a i e - b i e)

def asRat (a : Tuple N D ℤ) : Tuple N D ℚ := fun i e => (a i e : ℚ)

def IndexCondition (a : Tuple N D ℚ) : Prop :=
  ∀ i, D i = 5 → N i = 3 → ∀ (L : Type) [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L],
    ∀ x : Vars (N i) → L, x ≠ 0 → MvPolynomial.aeval x (form (a i)) = 0 →
      5 ∣ Module.finrank ℚ L

def Strong (a : Tuple N D ℚ) (H : Subgroup (Gal ℚ)) : Prop :=
  (∀ i, Nonsingular (a i)) ∧ IndexCondition N D a ∧
  ∀ w : List (Fin m), Detects (wordModel N D a w) H ∧
    ((∀ i, N i = 4 → w.count i < 820) →
      ∀ U : Subgroup (Gal ℚ), U.FiniteIndex → Detects (wordModel N D a w) U)

def Claim.numberFields : Prop :=
  ∀ (k : ℕ) (N D : Fin k → ℕ),
    (∀ i, SupportedOdd (N i) (D i) ∨ (D i = 5 ∧ N i = 4)) →
    ∀ H : Subgroup (Gal ℚ), H.FiniteIndex →
    ∀ M : ℕ, 0 < M → (∀ i, D i = 5 → N i ≤ 5 → Odd M) →
    ∀ a : Tuple N D ℤ, ∃ R : ℕ, 0 < R ∧ M ∣ R ∧
      ∃ b : Tuple N D ℤ, Congruent N D M b a ∧
        ∀ z : Tuple N D ℤ, Congruent N D R z b → Strong N D (asRat N D z) H

def AllExtensions [PerfectField K] (a : Tuple N D K) : Prop :=
  (∀ i, Nonsingular (a i)) ∧ ∀ (w : List (Fin m)) (H : Subgroup (Gal K)),
    H.FiniteIndex → Detects (wordModel N D a w) H

def proportion (α : Type) [Fintype α] (Q : α → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter Q).card : ℝ) / (Fintype.card α : ℝ)

def Claim.finiteFields : Prop :=
  ∀ (m : ℕ) (N D : Fin m → ℕ), (∀ i, 3 ≤ N i ∧ Odd (N i) ∧ 3 ≤ D i) →
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ (K : Type) [Field K] [Fintype K] [PerfectField K],
      (∀ i, ¬ ringChar K ∣ 2 * D i) → M ≤ Fintype.card K →
      1 - ε < proportion (Tuple N D K) (AllExtensions N D)

end TruthMines.Results.TateWildHypersurfaces
