module

public import TruthMines.Results.FractionLattices.Basis
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.Results.FractionLattices
open Matrix

private def loss (t b a : ℕ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => ((a : ℝ) + b * remAt t b i * loss t b a i) / width t b a

variable {t b a : ℕ}

private theorem loss_step (ht : 0 < t) (hb : 0 < b) (i : ℕ) :
    (width t b a : ℝ) * loss t b a (i + 1) = a + b * remAt t b i * loss t b a i := by
  rw [loss, mul_div_cancel₀ _ (by exact_mod_cast (width_pos ht hb).ne')]

private theorem loss_count (ht : 0 < t) (hb : 0 < b) (d : ℕ) :
    (width t b a : ℝ) ^ d * (1 - loss t b a d) = (b : ℝ) ^ d * count t b a d := by
  induction d with
  | zero => simp [loss, count]
  | succ i ih =>
    rw [count, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, pow_succ, pow_succ]
    have hn : (width t b a : ℝ) = b * (t : ℝ) + a := by simp [width]
    change _ = _ * (_ + remAt t b i * _)
    linear_combination
      ((width t b a : ℝ) ^ i) * hn -
      ((width t b a : ℝ) ^ i) * loss_step (a := a) ht hb i +
      ((b : ℝ) * remAt t b i) * ih -
      ((width t b a : ℝ) ^ i * b) * split_row t b i

private def diff (t b a d : ℕ) (i : Fin d) : ℝ := loss t b a (i.val + 1) - loss t b a i.val

private theorem pref_diff {d : ℕ} (k : ℕ) (hk : k ≤ d) :
    pref (diff t b a d) k = loss t b a k := by
  induction k with
  | zero => simp [loss]
  | succ k ih =>
    rw [pref_step _ (⟨k, hk⟩ : Fin d)]
    simp only [diff, ih (by omega)]
    ring

private theorem factor (ht : 0 < t) (hb : 0 < b) (d : ℕ) :
    scaled t b a d = lower t b a d *
      (1 + replicateCol Unit (diff t b a d) * replicateRow Unit (fun _ => (-1 : ℝ))) := by
  have hx (i : Fin d) : (lower t b a d *ᵥ diff t b a d) i = a := by
    rw [lower_row, pref_diff _ i.isLt, pref_diff _ i.isLt.le, loss_step ht hb]
    ring
  rw [mul_add, mul_one]
  ext i j
  simp only [scaled, of_apply, Matrix.add_apply, Matrix.mul_apply, Fintype.sum_unique,
    replicateCol_apply, replicateRow_apply, mul_one, mul_neg, sum_neg_distrib]
  rw [sub_eq_add_neg, ← hx i]
  rfl

private theorem det_scaled (ht : 0 < t) (hb : 0 < b) (d : ℕ) :
    (scaled t b a d).det = (b : ℝ) ^ d * count t b a d := by
  have hl : (lower t b a d).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    simp [lower, hij.ne, hij.not_gt]
  have hsum : ∑ i, diff t b a d i = loss t b a d := by
    rw [← pref_end, pref_diff _ le_rfl]
  rw [factor ht hb, det_mul, det_of_isLowerTriangular _ hl,
    det_one_add_replicateCol_mul_replicateRow]
  simp only [lower, of_apply, ↓reduceIte, prod_const, card_univ, Fintype.card_fin,
    dotProduct, neg_one_mul, sum_neg_distrib, hsum, ← sub_eq_add_neg]
  exact loss_count ht hb _

/-- Order of the lattice quotient, as an integer recurrence. -/
theorem det_basis (ht : 0 < t) (hb : 0 < b) (a d : ℕ) :
    (basis t b a d).det = count t b a d := by
  have h := congrArg Matrix.det (scale t b a d)
  rw [det_mul, det_mul, det_diagonal, det_diagonal, prod_mul_distrib, prod_const,
    card_univ, Fintype.card_fin, det_scaled ht hb] at h
  have he : (overR (basis t b a d)).det = (count t b a d : ℝ) := by
    apply mul_left_cancel₀ (show (∏ i : Fin d, (b : ℝ) ^ i.val) * (b : ℝ) ^ d ≠ 0 from
      mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => pow_ne_zero i.val (by exact_mod_cast hb.ne'))
        (pow_ne_zero d (by exact_mod_cast hb.ne')))
    rw [h]
    ring
  unfold overR at he
  rw [← Int.cast_det] at he
  exact_mod_cast he

end TruthMines.Results.FractionLattices
