module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Torsion
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Fintype.BigOperators

/-!
# Full Sylow-two correspondence for arbitrary generic binary Cayley graphs

The doubled 2-primary critical groups of connected generic rank-(d+1)
binary Cayley multigraphs are precisely the 2-primary critical groups of
connected nongeneric rank-d binary Cayley multigraphs. The converse
realizations can be chosen connected, primitive and loopless.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.GenericCayleyOrderTwo

open scoped Classical BigOperators Matrix
open AddMonoidAlgebra

universe u

abbrev Vertex (r : ℕ) := Fin r → ZMod 2

abbrev BRing (R : Type*) [CommRing R] (d : ℕ) := AddMonoidAlgebra R (Vertex d)

section
variable {R : Type*} [CommRing R]
variable {G : Type*} [AddCommGroup G] [Module (ZMod 2) G]

def coeffCoordinates [Finite G] : AddMonoidAlgebra R G ≃ₗ[R] (G → R) :=
  (AddMonoidAlgebra.coeffLinearEquiv R).trans (Finsupp.linearEquivFunOnFinite R R G)

end

/-- Weighted directions projected under a split of the generator sum. -/
def projectedWeights {d : ℕ} (e : Vertex (d+1) ≃ₗ[ZMod 2] ZMod 2 × Vertex d)
    (w : Vertex (d+1) → ℕ) (y : Vertex d) : ℕ :=
  w (e.symm (0,y)) + w (e.symm (1,y))

def ringLaplacian (R : Type*) [CommRing R] {d : ℕ}
    (w : Vertex d → ℕ) : BRing R d :=
  ∑ v, (single 0 (w v : R)-single v (w v : R))

def reduceInt (n : ℕ) {d : ℕ} : BRing ℤ d →+* BRing (ZMod (2^n)) d :=
  AddMonoidAlgebra.mapRingHom _ (Int.castRingHom _)

/-- Coefficientwise integral half of the square; division is exact
when the input has augmentation zero, as proved in `halfSquare_spec`. -/
def halfSquare {d : ℕ} (a : BRing ℤ d) : BRing ℤ d :=
  coeffCoordinates.symm fun v => (a^2).coeff v / 2

abbrev Residue (n : ℕ) := ZMod (2^(n+1))

/-- The actual weighted Cayley multigraph Laplacian; loops cancel. -/
def laplacian (R : Type*) [CommRing R] {r : ℕ} (w : Vertex r → ℕ) :
    Matrix (Vertex r) (Vertex r) R :=
  fun x y => (if x=y then ∑ v, (w v : R) else 0) - (w (x+y) : R)

/-- Nonzero sum of generators, with multiplicity, over the binary group. -/
def generatorSum {r : ℕ} (w : Vertex r → ℕ) : Vertex r :=
  ∑ v, (w v : ZMod 2) • v

def generic {r : ℕ} (w : Vertex r → ℕ) : Prop := generatorSum w ≠ 0

def connected {r : ℕ} (w : Vertex r → ℕ) : Prop :=
  Submodule.span (ZMod 2) {v : Vertex r | w v ≠ 0} = ⊤

def primitive {r : ℕ} (w : Vertex r → ℕ) : Prop :=
  ∀ d : ℕ, (∀ v, d ∣ w v) → d=1

/-- Degree of an integral or modular divisor. -/
def degree (R : Type*) [CommRing R] (d : ℕ) : (Vertex d → R) →+ R where
  toFun x := ∑ v, x v
  map_zero' := by simp
  map_add' := fun x y => by simp [Finset.sum_add_distrib]

abbrev DegreeZero (R : Type*) [CommRing R] (d : ℕ) := (degree R d).ker

theorem laplacian_column_sum (R : Type*) [CommRing R] {d : ℕ}
    (w : Vertex d → ℕ) (z : Vertex d) : ∑ y, laplacian R w y z = 0 := by
  have hsum : ∑ y : Vertex d, (w (y+z) : R) = ∑ y : Vertex d, (w y : R) :=
    Fintype.sum_equiv (Equiv.addRight z) _ _ (by intro y; rfl)
  simp [laplacian,Finset.sum_sub_distrib,hsum]

/-- The actual Laplacian maps divisors into the degree-zero subgroup. -/
def lapIntoDegreeZero (R : Type*) [CommRing R] {d : ℕ} (w : Vertex d → ℕ) :
    (Vertex d → R) →+ DegreeZero R d where
  toFun x := ⟨laplacian R w *ᵥ x, by
    change (∑ y : Vertex d, ∑ z : Vertex d, laplacian R w y z*x z)=0
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul,laplacian_column_sum]⟩
  map_zero' := by apply Subtype.ext; simp
  map_add' := fun x y => by apply Subtype.ext; simp [Matrix.mulVec_add]

/-- Degree-zero divisors modulo the image of the genuine Laplacian.
Over the integers, this is the ordinary critical (sandpile) group. -/
abbrev CriticalCokernel (R : Type*) [CommRing R] {d : ℕ} (w : Vertex d → ℕ) :=
  DegreeZero R d ⧸ (lapIntoDegreeZero R w).range

abbrev CriticalGroup {d : ℕ} (w : Vertex d → ℕ) := CriticalCokernel ℤ w

/-- The entire 2-primary torsion subgroup, not a fixed-precision reduction. -/
abbrev TwoPrimary (A : Type*) [AddCommGroup A] : AddSubgroup A :=
  AddCommGroup.primaryComponent A 2

/-- The image of doubling on the 2-primary subgroup. -/
def TwicePrimary (A : Type*) [AddCommGroup A] : AddSubgroup (TwoPrimary A) :=
  (nsmulAddMonoidHom 2 : TwoPrimary A →+ TwoPrimary A).range

/-- Explicit corrected-fold relation at binary precision `2^(n+1)`.
`V` is the negative group-ring operator of the crossing directions;
`U` is the integral projected Laplacian. The equation is exactly
`V * (U - L(q)) = U²/2`, with integral coefficientwise half-square
and reduction at the stated precision. -/
def CorrectedFoldAt (n : ℕ) {d : ℕ}
    (e : Vertex (d+1) ≃ₗ[ZMod 2] ZMod 2 × Vertex d)
    (w : Vertex (d+1) → ℕ) (q : Vertex d → ℕ) : Prop :=
  let U := ringLaplacian ℤ (projectedWeights e w)
  let V : BRing (Residue n) d := -∑ y : Vertex d, single y (w (e.symm (1,y)) : Residue n)
  V * (reduceInt (n+1) U - ringLaplacian (Residue n) q) =
    reduceInt (n+1) (halfSquare U)

/-- The explicit criterion for the isomorphism type of a finite binary
primary group to occur at generic rank `d+1`: the known number of
cyclic factors and realizability of the doubled type at nongeneric
rank `d`, with a finite bound on the positive multiplicities determined
by the exponent of the doubled input. The count and the smaller type together determine the whole
finite Abelian group. -/
def GenericTypeCondition (d k : ℕ) (P : Type u) [AddCommGroup P] : Prop :=
  Nat.card (P ⧸ (nsmulAddMonoidHom 2 : P →+ P).range)=2^(2^d-1) ∧
  ∃ q : Vertex d → ℕ, ¬generic q ∧ connected q ∧ q 0=0 ∧
    (∀ v : Vertex d, v≠0 → 0<q v ∧ q v≤2^(k+1)) ∧
    Nonempty (TwoPrimary (CriticalGroup q) ≃+ (nsmulAddMonoidHom 2 : P →+ P).range)

/-- The full two-way group correspondence with an explicit graph
realization law. Every sufficiently deep precision of the generic
input and every splitting aligned with its generator sum admit a
corrected fold; every connected graph satisfying that congruence has
the claimed full primary group. Conversely every smaller nongeneric
graph occurs under the same correction from a primitive generic one. -/
def Claim.full_generic_primary_correspondence : Prop :=
  ∀ d : ℕ,
    (∀ (P : Type u) [AddCommGroup P] [Finite P], (∀ p : P, ∃ n : ℕ, (2^n:ℕ) • p=0) →
      (∃ k : ℕ, ∀ p : (nsmulAddMonoidHom 2 : P →+ P).range, (2^k:ℕ) • p=0) ∧
      (∀ k : ℕ, (∀ p : (nsmulAddMonoidHom 2 : P →+ P).range, (2^k:ℕ) • p=0) →
        ((∃ w : Vertex (d+1) → ℕ, generic w ∧ connected w ∧
            Nonempty (TwoPrimary (CriticalGroup w) ≃+ P)) ↔ GenericTypeCondition d k P) ∧
        (GenericTypeCondition d k P → ∃ w : Vertex (d+1) → ℕ, generic w ∧ connected w ∧
          primitive w ∧ w 0=0 ∧ Nonempty (TwoPrimary (CriticalGroup w) ≃+ P)))) ∧
    (∀ w : Vertex (d+1) → ℕ, generic w → connected w →
      (∃ k : ℕ, ∀ p : TwoPrimary (CriticalGroup w), (2^(k+1):ℕ) • p=0) ∧
      (∃ e : Vertex (d+1) ≃ₗ[ZMod 2] ZMod 2 × Vertex d, e (generatorSum w)=(1,0)) ∧
      (∀ (e : Vertex (d+1) ≃ₗ[ZMod 2] ZMod 2 × Vertex d), e (generatorSum w)=(1,0) →
        ∀ k : ℕ, (∀ p : TwoPrimary (CriticalGroup w), (2^(k+1):ℕ) • p=0) →
          (∃ q : Vertex d → ℕ, connected q ∧ q 0=0 ∧ CorrectedFoldAt (k+1) e w q) ∧
          (∀ q : Vertex d → ℕ, connected q → CorrectedFoldAt (k+1) e w q →
            ¬generic q ∧ Nonempty (TwicePrimary (CriticalGroup w) ≃+ TwoPrimary (CriticalGroup q))))) ∧
    (∀ q : Vertex d → ℕ, ¬generic q → connected q →
      ∀ k : ℕ, (∀ p : TwoPrimary (CriticalGroup q), (2^k:ℕ) • p=0) →
      ∃ (w : Vertex (d+1) → ℕ) (e : Vertex (d+1) ≃ₗ[ZMod 2] ZMod 2 × Vertex d),
        e (generatorSum w)=(1,0) ∧ generic w ∧ connected w ∧ primitive w ∧ w 0=0 ∧
        CorrectedFoldAt (k+1) e w q ∧
        Nonempty (TwicePrimary (CriticalGroup w) ≃+ TwoPrimary (CriticalGroup q)))

end TruthMines.Results.GenericCayleyOrderTwo
