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
# Tate on mixed powers of explicit odd hypersurfaces

On the number-field side the integral and rational invariant modules are
specified using actual pullbacks off smooth geometrically integral closed
subschemes defined over the rationals. The finite-field target uses the
complementary restriction test on every finite extension.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open scoped ENat
open TruthMines.Core.Geometry.EtaleMotives

namespace TruthMines.Results.TateWildCircuits

attribute [local instance] MvPolynomial.gradedAlgebra

abbrev Gal (K : Type) [Field K] := AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K
structure Slot where
  p : ℕ
  a : ℕ
  s : ℕ
  c : ℕ

namespace Slot

variable (x : Slot)

def q := x.p ^ x.a
def r := 2*x.s
def period := x.q^x.r - 1
def h := x.period / (x.q+1)
def j := (x.h+x.r) / (x.q+1)
def e := x.a*x.q*(x.j+x.r*x.h)-x.q

def Valid : Prop :=
  x.p ∈ [2,3,5] ∧ 0 < x.a ∧ 2 ≤ x.s ∧ 0 < x.c ∧ x.c.Coprime (x.p*x.period)

def bad : ℤ :=
  (x.period : ℤ)^(x.q*x.h) * ((x.q : ℤ)+1)^x.h -
    (-1 : ℤ)^(x.period+x.q*x.j) * (x.p : ℤ)^x.e * (x.c : ℤ)^x.period

abbrev Vars := Fin (x.r+1)

def u (K : Type) [Field K] (i : ℕ) : MvPolynomial x.Vars K :=
  MvPolynomial.X ⟨i % (x.r+1), Nat.mod_lt _ (by omega)⟩

def form (K : Type) [Field K] : MvPolynomial x.Vars K :=
  let v := x.u K
  let z := v x.r
  v (x.r-1) ^ x.q * v 0 + MvPolynomial.C (x.p : K) *
    ((∑ i ∈ Finset.range (x.r-1), v i ^ x.q * v (i+1)) +
     z ^ (x.q+1) + MvPolynomial.C (x.c : K) * v 0 ^ x.q * z)

def Nonsingular (K : Type) [Field K] : Prop :=
  ∀ a : x.Vars → AlgebraicClosure K, a ≠ 0 →
    MvPolynomial.aeval a (x.form K) = 0 →
    ∃ i : x.Vars, MvPolynomial.aeval a (MvPolynomial.pderiv i (x.form K)) ≠ 0

def ideal (K : Type) [Field K] : (ProjectiveSpace.scheme x.Vars K).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    (Proj.basicOpen (ProjectiveSpace.homogeneous K x.Vars) (x.form K)).compl

abbrev hypersurface (K : Type) [Field K] :=
  (x.ideal K).subschemeι ≫ ProjectiveSpace.projection x.Vars K

end Slot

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


variable {K : Type} [Field K]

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

def model (K : Type) [Field K] (w : List Slot) : Model K :=
  fiberProduct (K := K) (w.map fun x => ⟨_, x.hypersurface K⟩)

variable {m : ℕ} (A : Fin m → Slot)

def Separate : Prop :=
  (∀ i, (A i).Valid) ∧ ∀ i, ∃ l : ℕ, l.Prime ∧ (l : ℤ) ∣ (A i).bad ∧
    (∀ j, l ≠ (A j).p) ∧ ∀ j, i ≠ j → ¬ (l : ℤ) ∣ (A j).bad

def Claim.individual : Prop :=
  ∀ x : Slot, x.Valid → x.Nonsingular ℚ ∧
    ∀ b : ℕ, Generated (model ℚ (List.replicate b x))

def Claim.mixed : Prop :=
  ∀ (m : ℕ) (A : Fin m → Slot), Separate A →
    ∀ w : List (Fin m), Generated (model ℚ (w.map A))

def GoodPrime (p : ℕ) : Prop :=
  ∃ hp : Fact p.Prime, letI := hp
    (∀ i, (A i).Nonsingular (ZMod p)) ∧
    ∀ w : List (Fin m), DetectsAll (model (ZMod p) (w.map A))

def primeDensity (B : ℕ) : ℝ := by
  classical
  let primes := (Finset.range B).filter Nat.Prime
  exact ((primes.filter (GoodPrime A)).card : ℝ) / (primes.card : ℝ)

def Claim.reductions : Prop :=
  ∀ (m : ℕ) (A : Fin m → Slot), Separate A →
    Tendsto (primeDensity A) atTop (nhds 1)

def quintics (i : Fin 2) : Slot := ⟨2,2,2, if i = 0 then 1 else 7⟩

/-- Every ordered product of the two given full quintic threefolds.
There is no exceptional coefficient prime. -/
def Claim.quinticPair : Prop :=
  (∀ w : List (Fin 2), Generated (model ℚ (w.map quintics))) ∧
  Tendsto (primeDensity quintics) atTop (nhds 1)

end TruthMines.Results.TateWildCircuits
