module

public import TruthMines.ContinuedFractions.TracePeriod
public import TruthMines.Core.Combinatorics.Words.SubwordComplexity
import Mathlib.Tactic.FinCases

/-!
# Continuant matrices

The product from i through i+k-1 has first column (q,p) and
second column (q',p'), the previous convergent in the same order.
-/

@[expose] public section
noncomputable section

namespace TruthMines.ContinuedFractions

open Matrix Core.Combinatorics.Words

def letter (a : ℤ) : Mat ℤ := !![a, 1; 1, 0]

def word (d : ℕ → ℤ) (i : ℕ) : ℕ → Mat ℤ
  | 0 => 1
  | k+1 => word d i k * letter (d (i+k))

variable {d : ℕ → ℤ} {i j k l b : ℕ}

def Alphabet (d : ℕ → ℤ) (b : ℕ) : Prop := ∀ i, 1 ≤ d i ∧ d i ≤ (b : ℤ)

theorem Alphabet.finite (h : Alphabet d b) : (Set.range d).Finite := by
  apply (Set.finite_Icc (1 : ℤ) b).subset
  rintro _ ⟨i,rfl⟩
  exact h i

@[simp] theorem word_zero (d : ℕ → ℤ) (i : ℕ) : word d i 0 = 1 := rfl

theorem word_add (d : ℕ → ℤ) (i k l : ℕ) :
    word d i (k+l) = word d i k * word d (i+k) l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [← Nat.add_assoc, word, ih, word, ← mul_assoc, ← Nat.add_assoc]

theorem word_eq (h : block d k i = block d k j) : word d i k = word d j k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have he : d (i+k) = d (j+k) := congrFun h ⟨k, by omega⟩
    rw [word, word, he, ih (block_mono h (Nat.le_succ k))]

theorem word_det (d : ℕ → ℤ) (i k : ℕ) : (word d i k).det = (-1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [word, det_mul, ih, pow_succ]
    simp [letter, det_fin_two]

theorem unit_det (d : ℕ → ℤ) (i k : ℕ) :
    (word d i k).det = 1 ∨ (word d i k).det = -1 := by
  rw [word_det]
  exact neg_one_pow_eq_or ℤ k

theorem word_left (d : ℕ → ℤ) (i k : ℕ) (r : Fin 2) :
    word d i (k+1) r 0 = word d i k r 0 * d (i+k) + word d i k r 1 := by
  simp [word, letter, Matrix.mul_apply, Fin.sum_univ_two]

theorem word_right (d : ℕ → ℤ) (i k : ℕ) (r : Fin 2) :
    word d i (k+1) r 1 = word d i k r 0 := by
  simp [word, letter, Matrix.mul_apply, Fin.sum_univ_two]

namespace Alphabet

variable (h : Alphabet d b)
include h

theorem nonneg (i k : ℕ) (r s : Fin 2) : 0 ≤ word d i k r s := by
  induction k generalizing s with
  | zero => simp [Matrix.one_apply]; split <;> simp
  | succ k ih =>
    fin_cases s
    · change 0 ≤ word d i (k+1) r 0
      rw [word_left]
      exact add_nonneg (mul_nonneg (ih 0) (zero_le_one.trans (h _).1)) (ih 1)
    · change 0 ≤ word d i (k+1) r 1
      rw [word_right]; exact ih 0

theorem col_mono (i k : ℕ) (r : Fin 2) :
    word d i k r 0 ≤ word d i (k+1) r 0 := by
  rw [word_left]
  exact (le_mul_of_one_le_right (h.nonneg ..) (h _).1).trans
    (le_add_of_nonneg_right (h.nonneg ..))

theorem row_le (i k : ℕ) (r : Fin 2) (hk : 0 < k) :
    word d i k r 1 ≤ word d i k r 0 := by
  cases k with
  | zero => omega
  | succ k => rw [word_right]; exact h.col_mono i k r

theorem col_le (i k : ℕ) : word d i k 1 0 ≤ word d i k 0 0 := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simpa [word, letter] using (h i).1
  | more k ih ih' =>
    rw [word_left, word_left d i (k+1) 0, word_right, word_right]
    exact add_le_add (mul_le_mul_of_nonneg_right ih' (zero_le_one.trans (h _).1)) ih

theorem entry_le (i k : ℕ) (r s : Fin 2) : word d i k r s ≤ word d i k 0 0 := by
  cases k with
  | zero => simp [Matrix.one_apply]; split <;> simp
  | succ k =>
    have ht := h.col_le i (k+1)
    have hu := h.row_le i (k+1) r (by omega)
    have hr : word d i (k+1) r 0 ≤ word d i (k+1) 0 0 := by
      fin_cases r
      · exact le_rfl
      · exact ht
    fin_cases s
    · exact hr
    · exact hu.trans hr

theorem mul_le (i k l : ℕ) :
    word d i k 0 0 * word d (i+k) l 0 0 ≤ word d i (k+l) 0 0 := by
  rw [word_add, Matrix.mul_apply, Fin.sum_univ_two]
  exact le_add_of_nonneg_right (mul_nonneg (h.nonneg ..) (h.nonneg ..))


theorem mono (i : ℕ) (hkl : k ≤ l) : word d i k 0 0 ≤ word d i l 0 0 :=
  monotone_nat_of_le_succ (fun j => h.col_mono i j 0) hkl

theorem one_le (i k : ℕ) : 1 ≤ word d i k 0 0 := by
  simpa using h.mono i (Nat.zero_le k)

theorem pos (i k : ℕ) : 0 < word d i k 0 0 := h.one_le i k

theorem lower (i k : ℕ) : (2 : ℤ)^(k/2) ≤ word d i k 0 0 := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => exact h.one_le _ _
  | more k ih _ =>
    rw [show (k+2)/2 = k/2+1 by omega, pow_succ, word_left, word_right]
    have h₁ := h.col_mono i k 0
    have h₂ := le_mul_of_one_le_right (h.nonneg i (k+1) 0 0) (h (i+(k+1))).1
    omega

theorem upper (i k : ℕ) : word d i k 0 0 ≤ ((b : ℤ)+1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [word_left, pow_succ, mul_add, mul_one]
    exact add_le_add (mul_le_mul ih (h _).2 (zero_le_one.trans (h _).1)
      ((h.nonneg ..).trans ih)) ((h.entry_le ..).trans ih)

theorem le_trace (i k : ℕ) : word d i k 0 0 ≤ (word d i k).trace := by
  rw [trace_fin_two]
  exact le_add_of_nonneg_right (h.nonneg ..)

theorem trace_le (i k : ℕ) : (word d i k).trace ≤ 2 * word d i k 0 0 := by
  rw [trace_fin_two, two_mul]
  exact add_le_add le_rfl (h.entry_le ..)

theorem trace_mono (i : ℕ) (hk : 0 < k) (hkl : k ≤ l) :
    (word d i k).trace ≤ (word d i l).trace := by
  induction l, hkl using Nat.le_induction with
  | base => exact le_rfl
  | succ l hl ih =>
    refine ih.trans ?_
    rw [trace_fin_two, trace_fin_two, word_right]
    exact add_le_add (h.col_mono ..) (h.row_le i l 1 (hk.trans_le hl))

end Alphabet

end TruthMines.ContinuedFractions
