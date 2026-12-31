module

public import TruthMines.Core.Geometry.EtaleMotives.AdicGeometricGalois
public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveSpaceScheme
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Topology.KrullDimension
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# The stable fourth Tate rank of symmetric quartic fourfolds

Density in an arbitrary integral basis of a fixed number field. The
single bounded-index subgroup and the surface test work at every prime.
The congruence assertion includes arbitrarily deep refinements of
arbitrary initial coefficient conditions.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open TruthMines.Core.Geometry.EtaleMotives

namespace TruthMines.Results.TateSymmetricQuartic

attribute [local instance] MvPolynomial.gradedAlgebra

abbrev V := Fin 6
abbrev Gal (K : Type) [Field K] := AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K
abbrev O (K : Type) [Field K] [CharZero K] := integralClosure ℤ K
abbrev Coeff (n : ℕ) := Fin 4 → Fin n → ℤ

variable {K : Type} [Field K] [NumberField K] (a : Fin 4 → K)

def equation : MvPolynomial V K :=
  let y : MvPolynomial V K := ∑ i : V, MvPolynomial.X i
  let z := fun i : V => MvPolynomial.X i - MvPolynomial.C ((6 : K)⁻¹) * y
  let p := fun j : ℕ => ∑ i : V, (z i)^j
  p 4 + MvPolynomial.C (a 0) * y * p 3 + MvPolynomial.C (a 1) * (p 2)^2 +
    MvPolynomial.C (a 2) * y^2 * p 2 + MvPolynomial.C (a 3) * y^4

def Regular : Prop :=
  ∀ x : V → AlgebraicClosure K, x ≠ 0 → MvPolynomial.aeval x (equation a) = 0 →
    ∃ j, MvPolynomial.aeval x (MvPolynomial.pderiv j (equation a)) ≠ 0

def ideal : (ProjectiveSpace.scheme V K).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    (Proj.basicOpen (ProjectiveSpace.homogeneous K V) (equation a)).compl

abbrev fourfold := (ideal a).subschemeι ≫ ProjectiveSpace.projection V K
abbrev geom := geometricScheme K (AlgebraicClosure K) (fourfold a)
abbrev ambient : geom a ⟶ ProjectiveSpace.scheme V K :=
  Limits.pullback.fst (fourfold a) (fieldSpecMap K (AlgebraicClosure K)) ≫
    (ideal a).subschemeι

def linear (c : V → K) : MvPolynomial V K :=
  ∑ i, MvPolynomial.C (c i) * MvPolynomial.X i

/-- On an irreducible surface over the algebraic closure this is the
degree bound by two general hyperplanes. Infinite sections count as zero. -/
def Small {S : Scheme.{0}} (i : S ⟶ geom a) : Prop :=
  ∀ f g : V → K,
    Nat.card {x : S // (i ≫ ambient a) x ∉
      (Proj.basicOpen (ProjectiveSpace.homogeneous K V) (linear f) ⊔
       Proj.basicOpen (ProjectiveSpace.homogeneous K V) (linear g))} ≤ 4

abbrev fixed (l : ℕ) [Fact l.Prime] (H : Subgroup (Gal K)) (c : ℕ) :=
  Representation.invariants
    ((twistedGeometricCohomology K (AlgebraicClosure K)
      (fourfold a) l (2*c) (c : ℤ)).comp H.subtype)

def Stable : Prop :=
  Regular a ∧ ∃ H₀ : Subgroup (Gal K), H₀.FiniteIndex ∧
    H₀.index ≤ 2 * (Nat.factorial 56)^2 ∧
    ∀ (l : ℕ) [Fact l.Prime],
      Module.finrank ℚ_[l] (fixed a l H₀ 2) = 68 ∧
      ∀ H : Subgroup (Gal K), H.FiniteIndex →
        fixed a l H 2 ≤ fixed a l H₀ 2 ∧
        ∀ c : ℕ, ∀ x ∈ fixed a l H c, x ≠ 0 →
          ∃ (S : Scheme.{0}) (i : S ⟶ geom a),
            IsClosedImmersion i ∧ IrreducibleSpace S ∧ topologicalKrullDim S = c ∧
            cohomPullback ℚ_[l] i (2*c) x ≠ 0 ∧ (c = 2 → Small a i)

variable {n : ℕ} (v : Fin n → O K)

def IntegralBasis : Prop :=
  Function.Bijective (fun u : Fin n → ℤ => ∑ j, (u j : O K) * v j)

def point (x : Coeff n) : Fin 4 → K :=
  fun i => ∑ j, (x i j : K) * (v j : K)

def fraction (B : ℕ) : ℝ := by
  classical
  let box := (Finset.univ : Finset (Fin 4 → Fin n → Fin (2*B+1)))
  let lift := fun (x : Fin 4 → Fin n → Fin (2*B+1)) (i : Fin 4) (j : Fin n) =>
    ((x i j).val : ℤ) - (B : ℤ)
  exact ((box.filter fun x => Stable (point v (lift x))).card : ℝ) / (box.card : ℝ)

def Refinement : Prop :=
  ∀ (q : ℕ) (x : Coeff n), 0 < q →
    ∃ (m : ℕ) (y : Coeff n), 0 < m ∧ ∀ z : Coeff n,
      Stable (point v (fun i j => x i j + (q : ℤ) * (y i j + (m : ℤ) * z i j)))

def Claim.allCoefficientPrimes : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (n : ℕ) (v : Fin n → O L),
    IntegralBasis v → Tendsto (fraction v) atTop (nhds 1) ∧ Refinement v

end TruthMines.Results.TateSymmetricQuartic
