module

public import TruthMines.Results.UniformCantor.Cover
public import Mathlib.Tactic.Ring

/-!
# Symmetric integral digits and sign changes
-/

@[expose] public noncomputable section

namespace TruthMines.Results.UniformCantor

open scoped Classical
open Finset

abbrev Digit (q : ℕ) := Fin q ⊕ Fin q

variable {q : ℕ} {ι : Type*}

def value : Digit q → ℤ
  | .inl i => i.val + 1
  | .inr i => -((i.val:ℤ)+1)

theorem value_inj : Function.Injective (value (q := q)) := by
  intro i j h
  cases i <;> cases j <;> simp [value] at h ⊢ <;> omega

theorem value_bound (i : Digit q) : |value i| ≤ q := by
  cases i <;> rw [abs_le] <;> simp [value] <;> omega

abbrev Words (ι : Type*) (q : ℕ) := ι → Digit q

def flipAt (i : ι) (q : ℕ) : Words ι q ≃ Words ι q where
  toFun x j := if j = i then (Equiv.sumComm _ _) (x j) else x j
  invFun x j := if j = i then (Equiv.sumComm _ _) (x j) else x j
  left_inv x := by funext j; by_cases h : j = i <;> simp [h]
  right_inv x := by funext j; by_cases h : j = i <;> simp [h]

def lin (s : Finset ι) (a : ι → ℝ) (x : Words ι q) :=
  ∑ i ∈ s, a i * (value (x i):ℝ)

def weight (s : Finset ι) (a : ι → ℝ) := ∑ i ∈ s, a i ^ 2

theorem flip_insert {i : ι} {s : Finset ι} (hi : i ∉ s) (a : ι → ℝ) (x : Words ι q) :
    lin (insert i s) a (flipAt i q x) = -(a i * (value (x i):ℝ)) + lin s a x := by
  have he : value (flipAt i q x i) = -value (x i) := by
    change value (if i = i then _ else _) = _
    rw [ite_eq_left rfl]
    cases x i <;> simp [value]
  rw [lin,sum_insert hi,he,Int.cast_neg,mul_neg]
  congr 1
  exact sum_congr rfl fun j hj => by
    have h : j ≠ i := ne_of_mem_of_not_mem hj hi
    simp [flipAt,h]

theorem summing_pairs {X : Type*} [Fintype X] (e : X ≃ X) (f g : X → ℝ)
    (h : ∀ x, f x + f (e x) ≤ 2 * g x) :
    ∑ x, f x ≤ ∑ x, g x := by
  have he := sum_le_sum (s := univ) (fun x _ => h x)
  rw [sum_add_distrib,← mul_sum,e.sum_comp] at he
  linarith

theorem term_sq (a : ℝ) (i : Digit q) :
    (a * value i)^2 ≤ (q:ℝ)^2 * a^2 := by
  rw [mul_pow,mul_comm (a^2),← sq_abs (value i:ℝ)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (by exact_mod_cast value_bound i) 2) (sq_nonneg _)

end TruthMines.Results.UniformCantor
