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
# A uniform wild congruence in degree one more than a prime power

All coefficients vary inside a specified class modulo p squared. The odd
case states absolute irreducibility as the span of actual Galois operators.
An additional simultaneous refinement gives the unbounded power conclusion.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open TruthMines.Core.Geometry.EtaleMotives

namespace TruthMines.Results.TateHermitianReduction

attribute [local instance] MvPolynomial.gradedAlgebra

abbrev Gal (K : Type) [Field K] := AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K
abbrev Vars (n : ℕ) := Fin (n + 2)
abbrev Exps (n d : ℕ) :=
  {e : Vars n → Fin (d + 1) // ∑ i, (e i).val = d}
abbrev Coeffs (n d : ℕ) (K : Type) := Exps n d → K

variable {K : Type} [Field K] {n d : ℕ}

def form {A : Type} [CommSemiring A] (a : Coeffs n d A) : MvPolynomial (Vars n) A :=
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

def coord (n j : ℕ) : MvPolynomial (Vars n) ℤ :=
  MvPolynomial.X ⟨j % (n+2), Nat.mod_lt _ (by omega)⟩

def prescribed (n p q : ℕ) (u : ℤ) : MvPolynomial (Vars n) ℤ :=
  let r := n + 2 - n % 2
  let x := coord n
  x (r-1) ^ q * x 0 + MvPolynomial.C (p : ℤ) *
    ((∑ i ∈ Finset.range (r-1), x i ^ q * x (i+1)) +
      if n % 2 = 0 then x 0 ^ (q+1) else
        x r ^ (q+1) + MvPolynomial.C u * x 0 * x r ^ q)

def Lift (a : Coeffs n d ℤ) : Prop :=
  2 ≤ n ∧ (n ≠ 2 ∨ d ≠ 3) ∧
  ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ d = p^e+1 ∧
    ∃ u : ℤ, ¬ (p : ℤ) ∣ u ∧ ∃ b : Coeffs n d ℤ,
      form a = prescribed n p (p^e) u + MvPolynomial.C ((p : ℤ)^2) * form b

def rational (a : Coeffs n d ℤ) : Coeffs n d ℚ := fun e => (a e : ℚ)

def FullSpan (a : Coeffs n d ℚ) : Prop :=
  ∀ l : ℕ, ∀ [Fact l.Prime],
    let V := RationalEllAdicCohomology
      (geometricScheme ℚ (AlgebraicClosure ℚ) (hypersurface a)) l n
    let ρ := twistedGeometricCohomology ℚ (AlgebraicClosure ℚ) (hypersurface a) l n 0
    Module.finrank ℚ_[l] V = ((d-1)^(n+2)-(d-1))/d ∧
    Submodule.span ℚ_[l] (Set.range (fun g : Gal ℚ => ρ g)) = ⊤

def Claim.everyOddLift : Prop :=
  ∀ (n d : ℕ) (a : Coeffs n d ℤ), Odd n → Lift a →
    Nonsingular (rational a) ∧ FullSpan (rational a) ∧
    ∀ m : ℕ, m ≤ 3 → Detects (K := ℚ)
      (fiberProduct (List.replicate m ⟨_, hypersurface (rational a)⟩)) ⊤

variable {m : ℕ} (N D : Fin m → ℕ)

abbrev Tuple (K : Type) := (i : Fin m) → Coeffs (N i) (D i) K

def wordModel (a : Tuple N D K) (w : List (Fin m)) : Model K :=
  fiberProduct (K := K) (w.map fun i => ⟨_, hypersurface (a i)⟩)

def Congruent (M : ℕ) (a b : Tuple N D ℤ) : Prop :=
  ∀ i e, (M : ℤ) ∣ (a i e - b i e)

def asRat (a : Tuple N D ℤ) : Tuple N D ℚ := fun i e => (a i e : ℚ)

def Strong (a : Tuple N D ℚ) : Prop :=
  (∀ i, Nonsingular (a i)) ∧
  ∀ w : List (Fin m), Detects (wordModel N D a w) ⊤ ∧
    ((∀ i, Even (N i) → w.count i < ((D i-1)^(N i+2)+(D i-1))/D i) →
      ∀ U : Subgroup (Gal ℚ), U.FiniteIndex → Detects (wordModel N D a w) U)

def Claim.refinement : Prop :=
  ∀ (m : ℕ) (N D : Fin m → ℕ) (a : Tuple N D ℤ), (∀ i, Lift (a i)) →
    ∀ M : ℕ, 0 < M → ∃ R : ℕ, 0 < R ∧ M ∣ R ∧
      ∃ b : Tuple N D ℤ, Congruent N D M b a ∧
        ∀ z : Tuple N D ℤ, Congruent N D R z b →
          (∀ i, Lift (z i)) ∧ Strong N D (asRat N D z)

end TruthMines.Results.TateHermitianReduction
