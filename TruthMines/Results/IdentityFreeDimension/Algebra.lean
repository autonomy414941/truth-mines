module

public import TruthMines.Results.IdentityFreeDimension.Defs
public import Mathlib.Algebra.FreeNonUnitalNonAssocAlgebra
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Free

@[expose] public section

/-!
# The suffix-sum algebra

`W k R` is the commutative, non-associative, non-unital algebra on `Fin k → R` with
`(x * y) ρ = ∑ l ≥ ρ, x l * y l`.  On the standard basis: `e i * e j = 0` for `i ≠ j` and
`e j * e j = e 0 + ⋯ + e j`.  It is free of rank `k`.
-/

namespace TruthMines.Results.IdentityFreeDimension

open Finset

namespace W

variable {k : ℕ} {R : Type*} [CommRing R]

theorem mul_apply (x y : W k R) (ρ : Fin k) :
    (x * y) ρ = ∑ l : Fin k, if ρ ≤ l then x l * y l else 0 := rfl

@[simp] theorem add_apply (x y : W k R) (ρ : Fin k) : (x + y) ρ = x ρ + y ρ := rfl
@[simp] theorem zero_apply (ρ : Fin k) : (0 : W k R) ρ = 0 := rfl
@[simp] theorem smul_apply (c : R) (x : W k R) (ρ : Fin k) : (c • x) ρ = c * x ρ := rfl

theorem finrank_eq [Nontrivial R] : Module.finrank R (W k R) = k := by
  show Module.finrank R (Fin k → R) = k
  simp

theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → W k R) (ρ : Fin k) :
    (∑ i ∈ s, f i) ρ = ∑ i ∈ s, f i ρ := by
  induction s using Finset.cons_induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, zero_apply]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, add_apply, ih]

/-- Standard basis vector. -/
def e (i : Fin k) : W k R := (Pi.single i (1 : R) : Fin k → R)

theorem e_apply (i ρ : Fin k) : (e i : W k R) ρ = if ρ = i then 1 else 0 := by
  simp [e, Pi.single_apply]

/-- Evaluating a tree at basis vectors counts weak labellings. -/
theorem lift_e_apply {X : Type*} (μ : X → Fin k) (w : FreeMagma X) (ρ : Fin k) :
    (FreeMagma.lift (fun i => (e (μ i) : W k R)) w) ρ
      = ((wc (range k) (tmap (fun i => (μ i : ℕ)) w) ρ : ℤ) : R) := by
  induction w generalizing ρ with
  | ih1 a =>
    show (e (μ a) : W k R) ρ
      = ((wc (range k) (FreeMagma.of ((μ a : Fin k) : ℕ)) ρ : ℤ) : R)
    rw [e_apply]
    simp only [wc]
    by_cases h : ρ = μ a
    · simp [h]
    · have : ¬ ((μ a : ℕ) = (ρ : ℕ)) := fun h' => h (Fin.ext h'.symm)
      simp [h, this]
  | ih2 x y ihx ihy =>
    show (FreeMagma.lift (fun i => (e (μ i) : W k R)) x
      * FreeMagma.lift (fun i => (e (μ i) : W k R)) y) ρ
      = ((wc (range k) (FreeMagma.mul (tmap (fun i => (μ i : ℕ)) x)
          (tmap (fun i => (μ i : ℕ)) y)) ρ : ℤ) : R)
    rw [mul_apply]
    simp only [wc, ihx, ihy]
    rw [Finset.sum_filter]
    push_cast
    rw [← Fin.sum_univ_eq_sum_range
      (fun l => if (ρ : ℕ) ≤ l then
        ((wc (range k) (tmap (fun i => (μ i : ℕ)) x) l : ℤ) : R)
          * ((wc (range k) (tmap (fun i => (μ i : ℕ)) y) l : ℤ) : R) else 0) k]
    exact Finset.sum_congr rfl fun l _ => by simp

end W

/-- Evaluation of a non-associative polynomial as the sum over its monomials. -/
theorem lift_eq_sum {R X A : Type*} [CommRing R] [NonUnitalNonAssocSemiring A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] (x : X → A)
    (f : FreeNonUnitalNonAssocAlgebra R X) :
    FreeNonUnitalNonAssocAlgebra.lift R x f
      = ∑ w ∈ f.coeff.support, f.coeff w • FreeMagma.lift x w := rfl

end TruthMines.Results.IdentityFreeDimension
