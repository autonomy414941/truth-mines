module

public import TruthMines.Core.Geometry.EtaleMotives.AdicGeometricGalois
public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveSpaceScheme
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.GroupTheory.Index
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.KrullDimension
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Explicit all-coefficient congruences on odd hypersurfaces

The general criteria use a large prime divisor or a prime length with two
tame tests. The simultaneous quintic conditions specify one residue at each
of 2, 3 and 5 on every coefficient. A rational plane gives the support
statement at integral coefficients without any excluded prime.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open scoped ENat
open TruthMines.Core.Geometry.EtaleMotives

namespace TruthMines.Results.TateCongruencePowers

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




abbrev geom (X : Model K) := geometricScheme K (AlgebraicClosure K) X.2

def geomMap {Y X : Model K} (i : Y.1 ⟶ X.1) (h : i ≫ X.2 = Y.2) :
    geom Y ⟶ geom X :=
  Limits.pullback.map Y.2 (fieldSpecMap K (AlgebraicClosure K)) X.2
    (fieldSpecMap K (AlgebraicClosure K)) i (𝟙 _) (𝟙 _)
    (by simpa using h.symm) (by simp)

/-- Cohomology supported on a smooth geometrically integral subvariety of
codimension c. The test includes the open complement itself. -/
def OnCycle (X : Model ℚ) (l c : ℕ) [Fact l.Prime]
    (x : (geom X).EllAdicCohomology l (2*c)) : Prop :=
  ∃ (Y : Model ℚ) (i : Y.1 ⟶ X.1) (h : i ≫ X.2 = Y.2),
    IsClosedImmersion i ∧ Smooth Y.2 ∧ IsIntegral (geom Y) ∧
    topologicalKrullDim (geom Y) + (c : WithBot ℕ∞) = topologicalKrullDim (geom X) ∧
    ∀ (U : Scheme.{0}) (j : U ⟶ geom X),
      Disjoint (Set.range j) (Set.range (geomMap (Y := Y) (X := X) i h)) →
        cohomPullback ℤ_[l] j (2*c) x = 0

def OnRationalCycle (X : Model ℚ) (l c : ℕ) [Fact l.Prime]
    (x : RationalEllAdicCohomology (geom X) l (2*c)) : Prop :=
  ∃ (Y : Model ℚ) (i : Y.1 ⟶ X.1) (h : i ≫ X.2 = Y.2),
    IsClosedImmersion i ∧ Smooth Y.2 ∧ IsIntegral (geom Y) ∧
    topologicalKrullDim (geom Y) + (c : WithBot ℕ∞) = topologicalKrullDim (geom X) ∧
    ∀ (U : Scheme.{0}) (j : U ⟶ geom X),
      Disjoint (Set.range j) (Set.range (geomMap (Y := Y) (X := X) i h)) →
        cohomPullback ℚ_[l] j (2*c) x = 0

def Generated (X : Model ℚ) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (H : Subgroup (Gal ℚ)), H.FiniteIndex → ∀ c : ℕ,
    (∀ x : (geom X).EllAdicCohomology l (2*c),
      (∀ σ : H, (((geometricCyclotomicCharacter ℚ (AlgebraicClosure ℚ) l σ.val) ^ c :
        ℤ_[l]ˣ) : ℤ_[l]) •
        geometricCohomologyRepresentation ℚ (AlgebraicClosure ℚ) X.2 ℤ_[l] (2*c) σ.val x = x) ↔
          x ∈ Submodule.span ℤ_[l] {y | OnCycle X l c y}) ∧
    Representation.invariants
      ((twistedGeometricCohomology ℚ (AlgebraicClosure ℚ) X.2 l (2*c) (c : ℤ)).comp
        H.subtype) = Submodule.span ℚ_[l] {y | OnRationalCycle X l c y}

def coord (n j : ℕ) : MvPolynomial (Vars n) ℤ :=
  MvPolynomial.X ⟨j % (n+2), Nat.mod_lt _ (by omega)⟩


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

def OneNode (p a n c l : ℕ) : Prop :=
  let q := p^a
  let r := n+1
  let period := q^r-1
  let h := period / (q+1)
  let j := (h+r)/(q+1)
  let e := a*q*(j+r*h)-q
  let N := (period : ℤ)^(q*h) * ((q : ℤ)+1)^h -
    (-1 : ℤ)^(period+q*j) * (p : ℤ)^e * (c : ℤ)^period
  l.Prime ∧ 2 < l ∧ l.Coprime (p*period*c) ∧ (l : ℤ) ∣ N

def Explicit (F : Coeffs n d ℤ) : Prop :=
  ∃ p a s l h c : ℕ, p.Prime ∧ 0 < a ∧ 2 ≤ s ∧ n+1 = 2*s ∧
    d = p^a+1 ∧ Same F (p^2) (circuit n p (p^a) 1) ∧
    OneNode p a n c h ∧ Same F h (circuit n p (p^a) c) ∧
    l.Prime ∧ l ≠ h ∧ l.Coprime (p*((p^a)^(n+2)+1)) ∧
    Same F (l^2) (tame n (p^a) l true) ∧
    let P := ((p^a)^(n+2)+1) / d
    (∃ k : ℕ, k.Prime ∧ k ∣ P ∧ P < k^2) ∨
    (a = 1 ∧ s.Prime ∧ p*(p-1) < 2*(n+2) ∧
     ∃ t : ℕ, t.Prime ∧ t.Coprime (p*d*h*l) ∧
       Same F (t^2) (tame n p t false))

def Claim.explicit : Prop :=
  ∀ (n d : ℕ) (a : Coeffs n d ℤ), Explicit a →
    Nonsingular (rational a) ∧
    ∀ k : ℕ, DetectsAll (fiberProduct (List.replicate k (basic (rational a))))

def nodeFive (n : ℕ) : MvPolynomial (Vars n) ℤ :=
  let v := coord n
  let r := n+1
  v r ^ 3 * (∑ i ∈ Finset.range r, v i ^ 2) +
    (∑ i ∈ Finset.range (r-1), v i ^ 4 * v (i+1)) + v (r-1) ^ 5

def Residues (a : Coeffs n 5 ℤ) : Prop :=
  Same a 4 (circuit n 2 4 1) ∧ Same a 9 (tame n 4 3 true) ∧ Same a 5 (nodeFive n)

/-- Vanishing identically on the space in the even numbered nonterminal coordinates. -/
def Plane (a : Coeffs n 5 ℤ) : Prop :=
  ∀ e : Exps n 5, (∀ i : Vars n, (Odd i.val ∨ i.val = n+1) → (e.val i).val = 0) →
    a e = 0

def dim (i : Fin 4) : ℕ := 2*i.val+3
abbrev Family := ∀ i : Fin 4, Coeffs (dim i) 5 ℤ

def RationalProduct (a : Family) (w : List (Fin 4)) : Model ℚ :=
  fiberProduct (w.map fun i => basic (rational (a i)))

def GoodPrime (a : Family) (p : ℕ) : Prop :=
  ∃ hp : Fact p.Prime, letI := hp
    (∀ i, Nonsingular (reduce p (a i))) ∧
    ∀ w : List (Fin 4), DetectsAll (fiberProduct
      (w.map fun i => basic (reduce p (a i))))

def primeDensity (a : Family) (B : ℕ) : ℝ := by
  classical
  let primes := (Finset.range B).filter Nat.Prime
  exact ((primes.filter (GoodPrime a)).card : ℝ) / (primes.card : ℝ)

def Claim.mod180 : Prop :=
  ∀ a : Family, (∀ i, Residues (a i)) →
    (∀ i, Nonsingular (rational (a i))) ∧
    (∀ w, DetectsAll (RationalProduct a w)) ∧
    Tendsto (primeDensity a) atTop (nhds 1)

def Claim.integral : Prop :=
  (∃ a : Family, ∀ i, Residues (a i) ∧ Plane (a i)) ∧
  ∀ a : Family, (∀ i, Residues (a i)) →
    ∀ w, (∀ i ∈ w, Plane (a i)) → Generated (RationalProduct a w)

def IndexCondition (a : Coeffs 3 5 ℤ) : Prop :=
  Same a (7^5) (∑ i ∈ Finset.range 5,
    MvPolynomial.C ((7 : ℤ)^i) * coord 3 i ^ 5)

def Obstruction (X : Model ℚ) : Prop :=
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  let W := Submodule.span ℤ_[5] {y | OnCycle X 5 2 y}
  let fixed := fun x : (geom X).EllAdicCohomology 5 4 =>
    ∀ σ : Gal ℚ, (((geometricCyclotomicCharacter ℚ (AlgebraicClosure ℚ) 5 σ) ^ 2 :
        ℤ_[5]ˣ) : ℤ_[5]) •
        geometricCohomologyRepresentation ℚ (AlgebraicClosure ℚ) X.2 ℤ_[5] 4 σ x = x
  (∃ x, fixed x ∧ x ∉ W) ∧ (∀ x, fixed x → (5 : ℤ_[5]) • x ∈ W)

def Claim.index : Prop :=
  (∃ a : Coeffs 3 5 ℤ, Residues a ∧ IndexCondition a) ∧
  ∀ a : Coeffs 3 5 ℤ, Residues a → IndexCondition a → Obstruction (basic (rational a))

end TruthMines.Results.TateCongruencePowers
