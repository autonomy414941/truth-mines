module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.FractionLattices

open Matrix

/-! Scale a triangular matrix with a rank-one correction to an integral basis matrix.
The entries below the diagonal round independently by row. -/

def width (t b a : ℕ) := b * t + a

def count (t b a : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => t / b ^ i * width t b a ^ i + t % b ^ i * count t b a i

theorem width_pos {t b a : ℕ} (ht : 0 < t) (hb : 0 < b) : 0 < width t b a := by
  unfold width
  exact Nat.add_pos_left (Nat.mul_pos hb ht) _

theorem count_pos {t b a : ℕ} (ht : 0 < t) (hb : 0 < b) (d : ℕ) :
    0 < count t b a d := by
  induction d with
  | zero => simp [count]
  | succ i ih =>
    rw [count]
    by_cases h : t / b ^ i = 0
    · have h' := Nat.div_add_mod t (b ^ i)
      rw [h, mul_zero, zero_add] at h'
      simpa [h, h'] using Nat.mul_pos ht ih
    · exact Nat.add_pos_left (Nat.mul_pos (Nat.pos_of_ne_zero h)
        (pow_pos (width_pos ht hb) _)) _

/-- The basis of relations, with row-dependent quotients in the strict lower triangle. -/
def basis (t b a d : ℕ) : Matrix (Fin d) (Fin d) ℤ :=
  .of fun i j =>
    if i = j then t
    else if j < i then ((t / b ^ i.val : ℕ) : ℤ) * (b : ℤ) ^ j.val
    else -(a : ℤ) * (b : ℤ) ^ (j.val - i.val - 1)

def overR {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℝ :=
  B.map fun z => (z : ℝ)

def remAt (t b i : ℕ) : ℝ := ↑(t % b ^ i)

def lower (t b a d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  .of fun i j =>
    if i = j then width t b a
    else if j < i then (width t b a : ℝ) - b * remAt t b i.val
    else 0

def scaled (t b a d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  .of fun i j => lower t b a d i j - a

theorem split_row (t b i : ℕ) :
    (b : ℝ) ^ i * ↑(t / b ^ i) + remAt t b i = t := by
  unfold remAt
  exact_mod_cast Nat.div_add_mod t (b ^ i)

theorem scale (t b a d : ℕ) :
    diagonal (fun i : Fin d => (b : ℝ) ^ i.val * b) * overR (basis t b a d) =
      scaled t b a d * diagonal (fun i : Fin d => (b : ℝ) ^ i.val) := by
  ext i j
  rw [diagonal_mul, mul_diagonal]
  simp only [overR, basis, scaled, lower, map_apply, of_apply, width, Nat.cast_add, Nat.cast_mul]
  split_ifs with he hl
  · subst j
    push_cast
    ring
  · simp only [Int.cast_mul, Int.cast_natCast, Int.cast_pow]
    linear_combination (b : ℝ) * b ^ j.val * split_row t b i.val
  · push_cast
    have hh : i.val + 1 + (j.val - i.val - 1) = j.val := by omega
    rw [← pow_succ]
    rw [show -(a : ℝ) * (b : ℝ) ^ (j.val - i.val - 1) =
            (b : ℝ) ^ (j.val - i.val - 1) * -a from mul_comm ..,
        ← mul_assoc, ← pow_add, hh]
    ring

variable {d : ℕ}

def pref (x : Fin d → ℝ) (k : ℕ) : ℝ := ∑ j : Fin d, if j.val < k then x j else 0

@[simp] theorem pref_zero (x : Fin d → ℝ) : pref x 0 = 0 := by simp [pref]

theorem pref_end (x : Fin d → ℝ) : pref x d = ∑ j, x j := by
  simp [pref]

theorem pref_step (x : Fin d → ℝ) (i : Fin d) :
    pref x (i.val + 1) = pref x i.val + x i := by
  have he : x i = ∑ j : Fin d, if j = i then x j else 0 := by simp
  unfold pref
  conv => rhs; rhs; rw [he]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> first | omega | simp

theorem lower_row (t b a : ℕ) (x : Fin d → ℝ) (i : Fin d) :
    (lower t b a d *ᵥ x) i =
      (width t b a : ℝ) * pref x (i.val + 1) - (b : ℝ) * remAt t b i.val * pref x i.val := by
  simp only [mulVec, dotProduct, pref, mul_sum, ← sum_sub_distrib, lower, of_apply]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> first | omega | ring

end TruthMines.FractionLattices
