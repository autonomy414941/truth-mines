module

public import Mathlib.Algebra.Algebra.Unitization
public import Mathlib.Algebra.Free
public import Mathlib.Algebra.FreeNonUnitalNonAssocAlgebra
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Combinatorics.Enumerative.Catalan.Tree
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Statements for the Smallest Dimension of an Identity-Free Non-Associative Algebra

Declares `leaves`, `IsMultilinear`, the suffix-sum commutative non-associative algebra `W k R`,
the cyclically tagged non-commutative algebra `T k R`, and the nine headline dimension claims
answering Question 2 of Mukhopadhyay, Ramya, and Shastri (`arXiv:2509.11349`).
-/

@[expose] public section

namespace TruthMines.Results.IdentityFreeDimension

open Finset

/-- Multiset of leaves of a binary tree in `FreeMagma α`. -/
def leaves {α : Type*} : FreeMagma α → Multiset α
  | .of a => {a}
  | .mul x y => leaves x + leaves y

/-- A polynomial in `n` variables is *multilinear* if every monomial in its support contains every
variable exactly once. -/
def IsMultilinear {R : Type*} [CommRing R] {n : ℕ}
    (f : FreeNonUnitalNonAssocAlgebra R (Fin n)) : Prop :=
  ∀ w ∈ f.coeff.support, leaves w = (Finset.univ : Finset (Fin n)).val

/-- The suffix-sum algebra on `Fin k → R` with `(x * y) ρ = ∑ l ≥ ρ, x l * y l`. -/
def W (k : ℕ) (R : Type*) := Fin k → R

namespace W

variable {k : ℕ} {R : Type*} [CommRing R]

instance : AddCommGroup (W k R) := inferInstanceAs (AddCommGroup (Fin k → R))
instance : Module R (W k R) := inferInstanceAs (Module R (Fin k → R))

instance : Mul (W k R) := ⟨fun x y ρ => ∑ l : Fin k, if ρ ≤ l then x l * y l else 0⟩

instance : NonUnitalNonAssocCommRing (W k R) :=
  { (inferInstance : AddCommGroup (W k R)), (inferInstance : Mul (W k R)) with
    left_distrib := fun x y z => funext fun ρ => by
      change (∑ l : Fin k, if ρ ≤ l then x l * (y l + z l) else 0) =
        (∑ l : Fin k, if ρ ≤ l then x l * y l else 0) +
        (∑ l : Fin k, if ρ ≤ l then x l * z l else 0)
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by split_ifs <;> simp [mul_add]
    right_distrib := fun x y z => funext fun ρ => by
      change (∑ l : Fin k, if ρ ≤ l then (x l + y l) * z l else 0) =
        (∑ l : Fin k, if ρ ≤ l then x l * z l else 0) +
        (∑ l : Fin k, if ρ ≤ l then y l * z l else 0)
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by split_ifs <;> simp [add_mul]
    zero_mul := fun x => funext fun ρ => by
      change (∑ l : Fin k, if ρ ≤ l then (0 : R) * x l else 0) = 0
      simp
    mul_zero := fun x => funext fun ρ => by
      change (∑ l : Fin k, if ρ ≤ l then x l * (0 : R) else 0) = 0
      simp
    mul_comm := fun x y => funext fun ρ => by
      change (∑ l : Fin k, if ρ ≤ l then x l * y l else 0) =
        (∑ l : Fin k, if ρ ≤ l then y l * x l else 0)
      exact Finset.sum_congr rfl fun l _ => by split_ifs <;> simp [mul_comm] }

instance : IsScalarTower R (W k R) (W k R) :=
  ⟨fun c x y => funext fun ρ => by
    change (∑ l : Fin k, if ρ ≤ l then (c * x l) * y l else 0) =
      c * (∑ l : Fin k, if ρ ≤ l then x l * y l else 0)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by split_ifs <;> simp [mul_assoc]⟩

instance : SMulCommClass R (W k R) (W k R) :=
  ⟨fun c x y => funext fun ρ => by
    change c * (∑ l : Fin k, if ρ ≤ l then x l * y l else 0) =
      (∑ l : Fin k, if ρ ≤ l then x l * (c * y l) else 0)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by split_ifs <;> simp [mul_left_comm]⟩

instance : Module.Free R (W k R) := inferInstanceAs (Module.Free R (Fin k → R))
instance : Module.Finite R (W k R) := inferInstanceAs (Module.Finite R (Fin k → R))

end W

/-- Three copies of the suffix-sum algebra, with the cyclically tagged product
`(x * y) τ = x (τ + 1) * y (τ + 2)`. -/
def T (k : ℕ) (R : Type*) := Fin 3 → W k R

namespace T

variable {k : ℕ} {R : Type*} [CommRing R]

instance : AddCommGroup (T k R) := inferInstanceAs (AddCommGroup (Fin 3 → W k R))
instance : Module R (T k R) := inferInstanceAs (Module R (Fin 3 → W k R))

instance : Mul (T k R) := ⟨fun x y τ => x (τ + 1) * y (τ + 2)⟩

instance : NonUnitalNonAssocRing (T k R) :=
  { (inferInstance : AddCommGroup (T k R)), (inferInstance : Mul (T k R)) with
    left_distrib := fun x y z => funext fun τ => mul_add (x (τ + 1)) (y (τ + 2)) (z (τ + 2))
    right_distrib := fun x y z => funext fun τ => add_mul (x (τ + 1)) (y (τ + 1)) (z (τ + 2))
    zero_mul := fun x => funext fun τ => zero_mul (x (τ + 2))
    mul_zero := fun x => funext fun τ => mul_zero (x (τ + 1)) }

instance : IsScalarTower R (T k R) (T k R) :=
  ⟨fun c x y => funext fun τ => smul_mul_assoc c (x (τ + 1)) (y (τ + 2))⟩

instance : SMulCommClass R (T k R) (T k R) :=
  ⟨fun c x y => funext fun τ => (mul_smul_comm c (x (τ + 1)) (y (τ + 2))).symm⟩

instance : Module.Free R (T k R) := inferInstanceAs (Module.Free R (Fin 3 → W k R))
instance : Module.Finite R (T k R) := inferInstanceAs (Module.Finite R (Fin 3 → W k R))

end T

instance instIsScalarTowerUnitization {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] :
    IsScalarTower R (Unitization R A) (Unitization R A) :=
  ⟨fun r u v => by
    refine Unitization.ext ?_ ?_
    · simp only [smul_eq_mul, Unitization.fst_mul, Unitization.fst_smul, mul_assoc]
    · simp only [smul_eq_mul, Unitization.snd_mul, Unitization.fst_smul, Unitization.snd_smul,
        mul_smul, smul_add, smul_mul_assoc]
      rw [smul_comm v.fst r u.snd]⟩

instance instSMulCommClassUnitization {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] :
    SMulCommClass R (Unitization R A) (Unitization R A) :=
  ⟨fun r u v => by
    refine Unitization.ext ?_ ?_
    · simp only [smul_eq_mul, Unitization.fst_mul, Unitization.fst_smul, mul_left_comm]
    · simp only [smul_eq_mul, Unitization.snd_mul, Unitization.fst_smul, Unitization.snd_smul,
        mul_smul, smul_add, mul_smul_comm]
      rw [smul_comm u.fst r v.snd]⟩

/-! ## Claims -/

def Claim.exists_multilinear_identity_of_finrank_le.{u, v} : Prop :=
  ∀ (K : Type u) [Field K] (k : ℕ) (A : Type v)
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [FiniteDimensional K A], Module.finrank K A ≤ k →
    ∃ f : FreeNonUnitalNonAssocAlgebra K (Fin (k + 2)), IsMultilinear f ∧
      (∀ x : Fin (k + 2) → A, FreeNonUnitalNonAssocAlgebra.lift K x f = 0) ∧
      ∃ x : Fin (k + 2) → W (k + 1) K, FreeNonUnitalNonAssocAlgebra.lift K x f ≠ 0

def Claim.minimal_dimension_of_char_ne_two.{u, v, w, x} : Prop :=
  ∀ (K : Type u) [Field K] [Infinite K], (2 : K) ≠ 0 → ∀ (k : ℕ),
    Module.finrank K (W (k + 1) K) = k + 1 ∧
    (∀ (X : Type x) (f : FreeNonUnitalNonAssocAlgebra K X),
      (∀ t ∈ f.coeff.support, Multiset.card (leaves t) ≤ k + 2) →
      (∀ x : X → W (k + 1) K, FreeNonUnitalNonAssocAlgebra.lift K x f = 0) →
      ∀ (A : Type v) [NonUnitalNonAssocCommRing A] [Module K A] [IsScalarTower K A A]
        [SMulCommClass K A A] (x : X → A), FreeNonUnitalNonAssocAlgebra.lift K x f = 0) ∧
    (∀ (A : Type w) [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A]
        [SMulCommClass K A A] [FiniteDimensional K A], Module.finrank K A ≤ k →
      ∃ f : FreeNonUnitalNonAssocAlgebra K (Fin (k + 2)), IsMultilinear f ∧
        (∀ t ∈ f.coeff.support, Multiset.card (leaves t) = k + 2) ∧
        (∀ x : Fin (k + 2) → A, FreeNonUnitalNonAssocAlgebra.lift K x f = 0) ∧
        ∃ x : Fin (k + 2) → W (k + 1) K, FreeNonUnitalNonAssocAlgebra.lift K x f ≠ 0)

def Claim.unital_dimension_of_char_ne_two.{u, v, x} : Prop :=
  ∀ (K : Type u) [Field K] [Infinite K], (2 : K) ≠ 0 → ∀ (k : ℕ),
    Module.finrank K (Unitization K (W (k + 1) K)) = k + 2 ∧
    (∀ a b : Unitization K (W (k + 1) K), a * b = b * a) ∧
    (∀ (X : Type x) (f : FreeNonUnitalNonAssocAlgebra K X),
      (∀ t ∈ f.coeff.support, Multiset.card (leaves t) ≤ k + 2) →
      (∀ x : X → Unitization K (W (k + 1) K),
        FreeNonUnitalNonAssocAlgebra.lift K x f = 0) →
      ∀ (A : Type v) [NonUnitalNonAssocCommRing A] [Module K A] [IsScalarTower K A A]
        [SMulCommClass K A A] (x : X → A), FreeNonUnitalNonAssocAlgebra.lift K x f = 0)

def Claim.exists_multilinear_identity_of_unital.{u, v} : Prop :=
  ∀ (K : Type u) [Field K] (k : ℕ), Odd k → ∀ (A : Type v)
    [NonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [FiniteDimensional K A], Module.finrank K A ≤ k + 1 →
    ∃ f : FreeNonUnitalNonAssocAlgebra K (Fin (k + 2)), IsMultilinear f ∧
      (∀ x : Fin (k + 2) → A, FreeNonUnitalNonAssocAlgebra.lift K x f = 0) ∧
      ∃ x : Fin (k + 2) → W (k + 1) K, FreeNonUnitalNonAssocAlgebra.lift K x f ≠ 0

def Claim.unital_minimal_dimension_odd.{u, v, w, x} : Prop :=
  ∀ (K : Type u) [Field K] [Infinite K], (2 : K) ≠ 0 → ∀ (k : ℕ), Odd k →
    Module.finrank K (Unitization K (W (k + 1) K)) = k + 2 ∧
    (∀ a b : Unitization K (W (k + 1) K), a * b = b * a) ∧
    (∀ (X : Type x) (f : FreeNonUnitalNonAssocAlgebra K X),
      (∀ t ∈ f.coeff.support, Multiset.card (leaves t) ≤ k + 2) →
      (∀ x : X → Unitization K (W (k + 1) K),
        FreeNonUnitalNonAssocAlgebra.lift K x f = 0) →
      ∀ (A : Type v) [NonUnitalNonAssocCommRing A] [Module K A] [IsScalarTower K A A]
        [SMulCommClass K A A] (x : X → A), FreeNonUnitalNonAssocAlgebra.lift K x f = 0) ∧
    (∀ (A : Type w) [NonAssocRing A] [Module K A] [IsScalarTower K A A]
        [SMulCommClass K A A] [FiniteDimensional K A], Module.finrank K A ≤ k + 1 →
      ∃ f : FreeNonUnitalNonAssocAlgebra K (Fin (k + 2)), IsMultilinear f ∧
        (∀ t ∈ f.coeff.support, Multiset.card (leaves t) = k + 2) ∧
        (∀ x : Fin (k + 2) → A, FreeNonUnitalNonAssocAlgebra.lift K x f = 0) ∧
        ∃ x : Fin (k + 2) → W (k + 1) K, FreeNonUnitalNonAssocAlgebra.lift K x f ≠ 0)

def Claim.minimal_dimension.{u, v, w} : Prop :=
  ∀ (K : Type u) [Field K] (k : ℕ),
    Module.finrank K (W (k + 1) K) = k + 1 ∧
    (∀ (n : ℕ) (f : FreeNonUnitalNonAssocAlgebra K (Fin n)), n ≤ k + 2 → IsMultilinear f →
      (∀ x : Fin n → W (k + 1) K, FreeNonUnitalNonAssocAlgebra.lift K x f = 0) →
      ∀ (A : Type v) [NonUnitalNonAssocCommRing A] [Module K A] [IsScalarTower K A A]
        [SMulCommClass K A A] (x : Fin n → A), FreeNonUnitalNonAssocAlgebra.lift K x f = 0) ∧
    (∀ (A : Type w) [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A]
        [SMulCommClass K A A] [FiniteDimensional K A], Module.finrank K A ≤ k →
      ∃ f : FreeNonUnitalNonAssocAlgebra K (Fin (k + 2)), IsMultilinear f ∧
        (∀ x : Fin (k + 2) → A, FreeNonUnitalNonAssocAlgebra.lift K x f = 0) ∧
        ∃ x : Fin (k + 2) → W (k + 1) K, FreeNonUnitalNonAssocAlgebra.lift K x f ≠ 0)

def Claim.unital_dimension.{u, v} : Prop :=
  ∀ (K : Type u) [Field K] (k : ℕ),
    Module.finrank K (Unitization K (W (k + 1) K)) = k + 2 ∧
    (∀ a b : Unitization K (W (k + 1) K), a * b = b * a) ∧
    (∀ (n : ℕ) (f : FreeNonUnitalNonAssocAlgebra K (Fin n)), n ≤ k + 2 → IsMultilinear f →
      (∀ x : Fin n → Unitization K (W (k + 1) K),
        FreeNonUnitalNonAssocAlgebra.lift K x f = 0) →
      ∀ (A : Type v) [NonUnitalNonAssocCommRing A] [Module K A] [IsScalarTower K A A]
        [SMulCommClass K A A] (x : Fin n → A), FreeNonUnitalNonAssocAlgebra.lift K x f = 0)

def Claim.noncommutative_dimension_of_infinite.{u, w, x} : Prop :=
  ∀ (K : Type u) [Field K] [Infinite K] (k : ℕ),
    Module.finrank K (T (k + 1) K) = 3 * (k + 1) ∧
    (∀ (X : Type x) (f : FreeNonUnitalNonAssocAlgebra K X),
      (∀ t ∈ f.coeff.support, Multiset.card (leaves t) ≤ k + 2) →
      (∀ x : X → T (k + 1) K, FreeNonUnitalNonAssocAlgebra.lift K x f = 0) → f = 0) ∧
    Module.finrank K (Unitization K (T (k + 1) K)) = 3 * (k + 1) + 1 ∧
    (∀ a : Unitization K (T (k + 1) K), 1 * a = a ∧ a * 1 = a) ∧
    (∀ (X : Type x) (f : FreeNonUnitalNonAssocAlgebra K X),
      (∀ t ∈ f.coeff.support, Multiset.card (leaves t) ≤ k + 2) →
      (∀ x : X → Unitization K (T (k + 1) K), FreeNonUnitalNonAssocAlgebra.lift K x f = 0) →
      f = 0) ∧
    (∀ (A : Type w) [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A]
        [SMulCommClass K A A] [FiniteDimensional K A],
      Module.finrank K A * (Module.finrank K A).choose (k + 2) < catalan (k + 1) →
      ∃ f : FreeNonUnitalNonAssocAlgebra K (Fin (k + 2)), IsMultilinear f ∧ f ≠ 0 ∧
        (∀ t ∈ f.coeff.support, Multiset.card (leaves t) = k + 2) ∧
        ∀ x : Fin (k + 2) → A, FreeNonUnitalNonAssocAlgebra.lift K x f = 0)

def Claim.noncommutative_dimension.{u, w} : Prop :=
  ∀ (K : Type u) [Field K] (k : ℕ),
    Module.finrank K (T (k + 1) K) = 3 * (k + 1) ∧
    (∀ (n : ℕ) (f : FreeNonUnitalNonAssocAlgebra K (Fin n)), n ≤ k + 2 → IsMultilinear f →
      (∀ x : Fin n → T (k + 1) K, FreeNonUnitalNonAssocAlgebra.lift K x f = 0) → f = 0) ∧
    Module.finrank K (Unitization K (T (k + 1) K)) = 3 * (k + 1) + 1 ∧
    (∀ a : Unitization K (T (k + 1) K), 1 * a = a ∧ a * 1 = a) ∧
    (∀ (n : ℕ) (f : FreeNonUnitalNonAssocAlgebra K (Fin n)), n ≤ k + 2 → IsMultilinear f →
      (∀ x : Fin n → Unitization K (T (k + 1) K),
        FreeNonUnitalNonAssocAlgebra.lift K x f = 0) → f = 0) ∧
    (∀ (A : Type w) [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A]
        [SMulCommClass K A A] [FiniteDimensional K A],
      Module.finrank K A * (Module.finrank K A).choose (k + 2) < catalan (k + 1) →
      ∃ f : FreeNonUnitalNonAssocAlgebra K (Fin (k + 2)), IsMultilinear f ∧ f ≠ 0 ∧
        ∀ x : Fin (k + 2) → A, FreeNonUnitalNonAssocAlgebra.lift K x f = 0)

end TruthMines.Results.IdentityFreeDimension
