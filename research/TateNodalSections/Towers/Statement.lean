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
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Tate detection up and down towers of prime cyclic covers

The base is any smooth geometrically integral projective variety of dimension
at least two, given by homogeneous equations. Cover orders may be arbitrarily
large and branch degrees any positive multiples of those orders. Each density
condition is simultaneous in coefficient primes, powers and finite extensions.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open TruthMines.Core.Geometry.EtaleMotives

namespace TruthMines.Results.TateCoverTowers

attribute [local instance] MvPolynomial.gradedAlgebra

abbrev Gal (K : Type) [Field K] := AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K
abbrev Vars (n : ℕ) := Fin (n + 1)
abbrev Exps (n d : ℕ) :=
  {e : Vars n → Fin (d + 1) // ∑ i, (e i).val = d}
abbrev Coeffs (n d : ℕ) (K : Type) := Exps n d → K

variable {K : Type} [Field K] {n d : ℕ}

def form (a : Coeffs n d K) : MvPolynomial (Vars n) K :=
  ∑ e, MvPolynomial.C (a e) * ∏ i, MvPolynomial.X i ^ (e.val i).val

abbrev Equations (n : ℕ) (K : Type) [Field K] :=
  Set (MvPolynomial (Vars n) K)

variable (I : Equations n K)

def Point (x : Vars n → AlgebraicClosure K) : Prop :=
  ∀ g ∈ I, MvPolynomial.aeval x g = 0

def BaseIdeal : (ProjectiveSpace.scheme (Vars n) K).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    (⨆ g : I, Proj.basicOpen (ProjectiveSpace.homogeneous K (Vars n)) g.val).compl

abbrev base := (BaseIdeal I).subschemeι ≫ ProjectiveSpace.projection (Vars n) K

def GoodBase : Prop :=
  (∀ g ∈ I, ∃ d : ℕ, g.IsHomogeneous d) ∧ Smooth (base I) ∧
    IsIntegral (geometricScheme K (AlgebraicClosure K) (base I)) ∧
    2 ≤ topologicalKrullDim (BaseIdeal I).subscheme

abbrev Coord (n b : ℕ) := Option (Exps n b)

def veronese (b : ℕ) (x : Vars n → K) (z : K) : Coord n b → K
  | none => z
  | some e => ∏ i, x i ^ (e.val i).val

/-- All homogeneous equations vanishing on the cone over the cover. -/
def CoverEquations (k b : ℕ) (a : Coeffs n (k*b) K) :=
  {g : MvPolynomial (Coord n b) K // (∃ r : ℕ, g.IsHomogeneous r) ∧
    ∀ (x : Vars n → AlgebraicClosure K) (z : AlgebraicClosure K),
      Point I x → z ^ k = MvPolynomial.aeval x (form a) → MvPolynomial.aeval (veronese b x z) g = 0}

def ideal (k b : ℕ) (a : Coeffs n (k*b) K) :
    (ProjectiveSpace.scheme (Coord n b) K).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    (⨆ g : CoverEquations I k b a,
      Proj.basicOpen (ProjectiveSpace.homogeneous K (Coord n b)) g.val).compl

abbrev cover (k b : ℕ) (a : Coeffs n (k*b) K) :=
  (ideal I k b a).subschemeι ≫ ProjectiveSpace.projection (Coord n b) K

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

variable {m : ℕ} (P B : Fin m → ℕ)

def Orders (bound : ℕ) : Prop :=
  Function.Injective P ∧ ∀ i, (P i).Prime ∧ bound ≤ P i ∧ 0 < B i

abbrev Parameters (n : ℕ) (K : Type) :=
  (i : Fin m) → Coeffs n (P i * B i) K

def StrongTuple [PerfectField K] (a : Parameters P B n K) : Prop :=
  (∀ i, (∃ x, Point I x ∧ MvPolynomial.aeval x (form (a i)) ≠ 0) ∧
    Smooth (cover I (P i) (B i) (a i))) ∧
  (∀ i, AllPowers (K := K) ⟨_, base I⟩ ↔
    AllPowers (K := K) ⟨_, cover I (P i) (B i) (a i)⟩) ∧
  (AllPowers (K := K) ⟨_, base I⟩ →
    ∀ w : List (Option (Fin m)), DetectsAll (fiberProduct (K := K)
      (w.map fun i => match i with
        | none => ⟨_, base I⟩
        | some j => ⟨_, cover I (P j) (B j) (a j)⟩)))

def proportion (α : Type) [Fintype α] (Q : α → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter Q).card : ℝ) / (Fintype.card α : ℝ)

abbrev Box (n t h : ℕ) := Parameters P B n (Fin t → Fin (2*h+1))

def density [PerfectField K] {t : ℕ} (v : Fin t → K) (h : ℕ) : ℝ :=
  proportion (Box P B n t h) fun a =>
    StrongTuple I P B fun i e => ∑ j, (((a i e j).val : K) - (h : K)) * v j

def Claim.numberFields : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [PerfectField K] (t : ℕ) (v : Fin t → K),
    (∀ x : K, ∃! a : Fin t → ℚ, (∑ j, (a j : K) * v j) = x) →
    ∀ (n : ℕ) (I : Equations n K), GoodBase I →
      ∃ b : ℕ, ∀ (m : ℕ) (P B : Fin m → ℕ), Orders P B b →
        Tendsto (density I P B v) atTop (nhds 1)

/-- The cyclic groups generated by p and q agree and have odd order. -/
def OrdinaryOrbit (p q k : ℕ) : Prop :=
  (∃ h : ℕ, Odd h ∧ p ^ h % k = 1) ∧ (∃ a : ℕ, q ^ a % k = p % k)

def Claim.finiteFields : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [PerfectField K], Odd (ringChar K) →
    ∀ (n : ℕ) (I : Equations n K), GoodBase I →
      ∃ b : ℕ, ∀ (m : ℕ) (P B : Fin m → ℕ), Orders P B b →
        (∀ i, OrdinaryOrbit (ringChar K) (Fintype.card K) (P i)) →
        ∀ ε : ℝ, 0 < ε → ∃ M : ℕ,
          ∀ (L : Type) [Field L] [Fintype L] [PerfectField L] (ι : K →+* L),
            (∀ i, OrdinaryOrbit (ringChar K) (Fintype.card L) (P i)) →
            M ≤ Fintype.card L →
              1 - ε < proportion (Parameters P B n L)
                (StrongTuple (MvPolynomial.map ι '' I) P B)

end TruthMines.Results.TateCoverTowers
