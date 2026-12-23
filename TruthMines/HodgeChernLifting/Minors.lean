module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two linear tests for the quadratic Veronese map

Pairing a symmetric tensor B against the square of a vector c by
the principal two-by-two minors gives a collection of scalars.
For a constant B these scalars detect B. For a linear B(c) their
common kernel consists exactly of derivatives of translations.
-/

@[expose] public section
noncomputable section

namespace TruthMines.HodgeChernLifting

variable {K ι : Type*} [Field K] [CharZero K] [DecidableEq ι]

/-- Polarization of a principal two-by-two minor against a pure square. -/
def minor (B : ι → ι → K) (i j : ι) (x y : K) :=
  B i i * y^2 - 2 * B i j * x*y + B j j * x^2

theorem minor_detects [Nontrivial ι] (B : ι → ι → K)
    (h : ∀ i j, i ≠ j → ∀ c : ι → K, minor B i j (c i) (c j) = 0) :
    ∀ i j, B i j = 0 := by
  have diag (i : ι) : B i i = 0 := by
    obtain ⟨j,hj⟩ := exists_ne i
    simpa [minor, Pi.single_apply, hj.symm] using h i j hj.symm (Pi.single j 1)
  intro i j
  by_cases e : i = j
  · exact e ▸ diag i
  · have a := h i j e (fun _ => 1)
    simpa [minor, diag, show (2:K) ≠ 0 by norm_num] using a

variable [Fintype ι]

/-- The degree-three syzygies force a single common translation.
It suffices to use two-coordinate projections of the quadratic cone. -/
theorem minor_rigidity (B : ι → ι → ι → K)
    (h : ∀ i j, i ≠ j → ∀ c : ι → K,
      ∑ k, c k * minor (B k) i j (c i) (c j) = 0) :
    ∃ a : ι → K, ∀ k i j, B k i j =
      a i * (if j = k then 1 else 0) + (if i = k then 1 else 0) * a j := by
  let e (i : ι) : ι → K := Pi.single i 1
  have delta (i : ι) (p : ι → K) : ∑ k, e i k * p k = p i := by
    simp [e, Pi.single_apply]
  have diag (i j : ι) (hij : i ≠ j) : B j i i = 0 := by
    have t := h i j hij (e j)
    rw [delta] at t
    simpa [minor, e, Pi.single_apply, hij] using t
  have pair (i j : ι) (hij : i ≠ j) :
      2 * B i i j = B j j j ∧ 2 * B j i j = B i i i := by
    have hp := h i j hij (e i + e j)
    have hm := h i j hij (e i - e j)
    simp only [Pi.add_apply, Pi.sub_apply, add_mul, sub_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, delta] at hp hm
    simp only [e, Pi.single_apply, hij, hij.symm, ↓reduceIte, zero_add, add_zero,
      sub_zero, zero_sub, minor, diag i j hij, diag j i hij.symm] at hp hm
    constructor
    · linear_combination (-1/2:K)*hp + (1/2:K)*hm
    · linear_combination (-1/2:K)*hp - (1/2:K)*hm
  have other (i j k : ι) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      B k i j = 0 := by
    have h₁ := h i j hij (e i + e j)
    have h₂ := h i j hij (e i + e j + e k)
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, delta] at h₁ h₂
    rw [show e k i = 0 by simp [e, hik],
      show e k j = 0 by simp [e, hjk], add_zero, add_zero, h₁, zero_add] at h₂
    simpa [e, Pi.single_apply, hij, hij.symm, minor, diag i k hik, diag j k hjk] using h₂
  refine ⟨fun i => B i i i / 2,?_⟩
  intro k i j
  by_cases hij : i = j
  · subst j
    by_cases hik : i = k
    · subst k
      simp only [↓reduceIte]
      ring
    · simp [hik, diag i k hik]
  by_cases hik : i = k
  · subst k
    simp only [Ne.symm hij, ↓reduceIte, mul_zero, zero_add, one_mul]
    linear_combination (1/2:K)*(pair i j hij).1
  by_cases hjk : j = k
  · subst k
    simp only [hij, ↓reduceIte, zero_mul, add_zero, mul_one]
    linear_combination (1/2:K)*(pair i j hij).2
  simp [hik, hjk, other i j k hij hik hjk]

end TruthMines.HodgeChernLifting
