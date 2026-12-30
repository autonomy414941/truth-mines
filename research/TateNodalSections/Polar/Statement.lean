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
# Three local conditions in even dimension

The pure and mixed power assertions distinguish the field of definition
from arbitrary finite extensions. The simultaneous quintic family has one
member in each dimension from two through nine.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open TruthMines.Core.Geometry.EtaleMotives

namespace TruthMines.Results.TateOrthogonalCongruences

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

def rational (a : Coeffs n d ℤ) : Coeffs n d ℚ := fun e => (a e : ℚ)
def reduce (p : ℕ) (a : Coeffs n d ℤ) : Coeffs n d (ZMod p) := fun e => (a e : ZMod p)

abbrev basic (a : Coeffs n d K) : Model K := ⟨_, hypersurface a⟩

def Same (a : Coeffs n d ℤ) (m : ℕ) (P : MvPolynomial (Vars n) ℤ) : Prop :=
  ∃ b : Coeffs n d ℤ, form a = P + MvPolynomial.C (m : ℤ) * form b

def circuit (n p q c : ℕ) : MvPolynomial (Vars n) ℤ :=
  let v := coord n
  let r := n+1
  let z := v r
  v (r-1) ^ q * v 0 + MvPolynomial.C (p : ℤ) *
    ((∑ i ∈ Finset.range (r-1), v i ^ q * v (i+1)) +
      z ^ (q+1) + MvPolynomial.C (c : ℤ) * v 0 ^ q * z)

def tame (n q l : ℕ) (loop : Bool) : MvPolynomial (Vars n) ℤ :=
  let v := coord n
  let r := n+1
  (∑ i ∈ Finset.range r, v i ^ q * v (i+1)) +
    MvPolynomial.C (l : ℤ) * v r ^ q * (if loop then v 0 else v r)


def splitLoop (n q l : ℕ) : MvPolynomial (Vars n) ℤ :=
  let v := coord n
  (∑ i ∈ Finset.range n, v i ^ q * v (i+1)) +
     MvPolynomial.C (l : ℤ) * v n ^ q * v 0 + v (n+1) ^ (q+1)

def nodeBound (n d : ℕ) : ℕ :=
  (∑ i ∈ Finset.range (n+1), 2^(i*d))^(d-2)

def transverse (n d t : ℕ) : MvPolynomial (Vars n) ℤ :=
  let v := coord n
  let z := v (n+1)
  let e := fun i : ℕ => (-1 : ℤ)^i
  (∑ i ∈ Finset.range (n+1), MvPolynomial.C (2*e i) * v i ^ d) -
    z ^ (d-2) * (∑ i ∈ Finset.range (n+1),
      MvPolynomial.C ((d : ℤ)*e i * 2^(i*(d-2))) * v i ^ 2) +
    MvPolynomial.C (t : ℤ) * z ^ d

def Three (F : Coeffs n d ℤ) : Prop :=
  2 ≤ n ∧ Even n ∧ (n ≠ 2 ∨ d ≠ 3) ∧
  ∃ p a l t : ℕ, p.Prime ∧ 0 < a ∧ d = p^a+1 ∧ l.Prime ∧ t.Prime ∧
    l.Coprime (p*((p^a)^(n+1)+1)) ∧ l ≠ t ∧
    2*d < t ∧ nodeBound n d < t ∧
    Same F (p^2) (prescribed n p (p^a) 1) ∧
    Same F (l^2) (splitLoop n (p^a) l) ∧
    Same F (t^2) (transverse n d t)

def rank (n d : ℕ) := ((d-1)^(n+2)+(d-1))/d

def AllPowers (a : Coeffs n d ℤ) : Prop :=
  Nonsingular (rational a) ∧
  ∀ k : ℕ,
    let X := fiberProduct (List.replicate k (basic (rational a)))
    Detects X ⊤ ∧
    ∀ U : Subgroup (Gal ℚ), U.FiniteIndex → (Odd U.index ∨ k < rank n d) → Detects X U

def Claim.threePlaces : Prop :=
  ∀ (n d : ℕ) (a : Coeffs n d ℤ), Three a → AllPowers a

def nodeFive (n : ℕ) : MvPolynomial (Vars n) ℤ :=
  let v := coord n
  let r := n+1
  v r ^ 3 * (∑ i ∈ Finset.range r, v i ^ 2) +
    (∑ i ∈ Finset.range (r-1), v i ^ 4 * v (i+1)) + v (r-1) ^ 5

def OddResidues (a : Coeffs n 5 ℤ) : Prop :=
  Same a 4 (circuit n 2 4 1) ∧ Same a 9 (tame n 4 3 true) ∧ Same a 5 (nodeFive n)


def node (n t : ℕ) : MvPolynomial (Vars n) ℤ :=
  nodeFive n + MvPolynomial.C (t : ℤ) * coord n (n+1) ^ 5

def chain (n : ℕ) : MvPolynomial (Vars n) ℤ :=
  let v := coord n
  (∑ i ∈ Finset.range (n+1), v i ^ 4 * v (i+1)) + v (n+1) ^ 5

def fullLoop (n : ℕ) : MvPolynomial (Vars n) ℤ :=
  let v := coord n
  (∑ i ∈ Finset.range (n+1), v i ^ 4 * v (i+1)) + v (n+1) ^ 4 * v 0

def FirstTwo (a : Coeffs n 5 ℤ) : Prop :=
  Same a 4 (prescribed n 2 4 1) ∧ Same a 9 (splitLoop n 4 3)

def Claim.mod900 : Prop :=
  ∀ (n : ℕ) (a : Coeffs n 5 ℤ), n ∈ [2,4,6,8] →
    FirstTwo a → Same a 25 (node n 5) → AllPowers a

def Residues (a : Coeffs n 5 ℤ) : Prop :=
  if n % 2 = 1 then OddResidues a else
    FirstTwo a ∧
    (if n = 2 then Same a 5 (chain n) else Same a 25 (node n 5)) ∧
    (if n ≤ 4 then Same a 49 (node n 7) else Same a 7 (fullLoop n))

def dim (i : Fin 8) : ℕ := i.val+2
abbrev Family := ∀ i : Fin 8, Coeffs (dim i) 5 ℤ

def joint (a : Family) (w : List (Fin 8)) : Model ℚ :=
  fiberProduct (w.map fun i => basic (rational (a i)))

def rangeOK (w : List (Fin 8)) : Prop :=
  ∀ i, Even (dim i) → w.count i < rank (dim i) 5

def Claim.mod44100 : Prop :=
  (∃ a : Family, ∀ i, Residues (a i)) ∧
  ∀ a : Family, (∀ i, Residues (a i)) →
    (∀ i, Nonsingular (rational (a i))) ∧
    ∀ w, Detects (joint a w) ⊤ ∧
      ∀ U : Subgroup (Gal ℚ), U.FiniteIndex →
        (Odd U.index ∨ rangeOK w) → Detects (joint a w) U

def GoodPrime (a : Family) (p : ℕ) : Prop :=
  ∃ hp : Fact p.Prime, letI := hp
    (∀ i, Nonsingular (reduce p (a i))) ∧
    ∀ (w : List (Fin 8)) (U : Subgroup (Gal (ZMod p))), U.FiniteIndex →
      Detects (fiberProduct (w.map fun i => basic (reduce p (a i)))) U

def primeDensity (a : Family) (B : ℕ) : ℝ := by
  classical
  let primes := (Finset.range B).filter Nat.Prime
  exact ((primes.filter (GoodPrime a)).card : ℝ) / (primes.card : ℝ)

/-- A lower bound, since further good reductions are not excluded. -/
def Claim.reductions : Prop :=
  ∀ a : Family, (∀ i, Residues (a i)) → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ B in atTop, 1/16 - ε ≤ primeDensity a B

end TruthMines.Results.TateOrthogonalCongruences
