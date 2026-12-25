module

public import TruthMines.Results.IsingGap.Cube
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Walsh expansion in products of spins. Coefficients here use uniform
counting measure even when the observables come from an interacting model. -/

@[expose] public noncomputable section

open scoped Classical
open scoped symmDiff
open Finset
namespace TruthMines.Results.IsingGap

variable {V : Type*}

def word (S : Finset V) : Obs V := fun x => ∏ i ∈ S, spin i x

@[simp] theorem word_empty : word (∅ : Finset V) = 1 := by ext x; simp [word]

@[simp] theorem word_single (i : V) : word {i} = spin i := by ext x; simp [word]

theorem word_abs (S : Finset V) (x : State V) : |word S x| = 1 := by
  simp [word, abs_prod]

theorem word_sign (S : Finset V) (x : State V) : word S x = 1 ∨ word S x = -1 :=
  eq_or_eq_neg_of_abs_eq (by simp [word_abs])

section
variable [DecidableEq V]

theorem word_toggle (S : Finset V) (i : V) : word (S ∆ {i}) = word S * spin i := by
  ext x
  by_cases h : i ∈ S
  · have he : S ∆ {i} = S.erase i := by
      ext k
      simp only [mem_symmDiff, mem_singleton, mem_erase]
      by_cases hk : k = i <;> simp [hk, h, and_comm]
    rw [he, Pi.mul_apply, word, word, ← prod_erase_mul _ _ h, mul_assoc, spin_sq, mul_one]
  · have he : S ∆ {i} = insert i S := by
      ext k
      simp only [mem_symmDiff, mem_singleton, mem_insert]
      by_cases hk : k = i <;> simp [hk, h]
    rw [he, Pi.mul_apply, word, word, prod_insert h, mul_comm]

theorem word_flip (S : Finset V) (i : V) (x : State V) :
    word S (flipAt i x) = if i ∈ S then -word S x else word S x := by
  have he (j : V) : spin j (flipAt i x) = (if i = j then (-1 : ℝ) else 1) * spin j x := by
    by_cases h : i = j
    · subst j; simp
    · simp [spin_other h, h]
  simp only [word, he, prod_mul_distrib, prod_ite_eq]
  split <;> simp

theorem part_word (S : Finset V) (i : V) :
    part i (word S) = if i ∈ S then word S else 0 := by
  ext x
  by_cases h : i ∈ S <;> simp [h, part, word_flip]

end

variable [Fintype V]

def coeff [DecidableEq V] (f : Obs V) (S : Finset V) :=
  ((2 : ℝ) ^ Fintype.card V)⁻¹ * ∑ x, f x * word S x

private theorem kernel (x y : State V) :
    (∑ S : Finset V, word S x * word S y) =
      if x = y then (2 : ℝ) ^ Fintype.card V else 0 := by
  have h := prod_one_add (f := fun i => spin i x * spin i y) univ
  rw [powerset_univ] at h
  simp only [prod_mul_distrib] at h
  unfold word
  rw [← h]
  by_cases he : x = y
  · subst y
    simp
    norm_num
  rw [ite_eq_right he]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp he
  apply prod_eq_zero (mem_univ i)
  unfold spin
  cases hx : x i <;> cases hy : y i <;> simp_all

theorem expansion [DecidableEq V] (f : Obs V) (x : State V) : (∑ S, coeff f S * word S x) = f x := by
  simp only [coeff, mul_assoc, sum_mul, ← mul_sum]
  rw [sum_comm]
  simp only [← mul_sum, kernel]
  simp [mul_ite, mul_comm]

end TruthMines.Results.IsingGap
