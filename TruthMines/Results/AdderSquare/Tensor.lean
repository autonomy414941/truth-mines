module

public import TruthMines.Results.AdderSquare.Evaluation

/-!
# The dimension-free operator estimate by iteration
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderSquare

open Finset Function Real
open scoped Classical

open TruthMines.Core.Analysis.ReverseMinkowski
open TruthMines.Core.InformationTheory.BinaryAdder

namespace Param

variable (v : Param) {n : ℕ}

private theorem digit (f : Fin 3 → ℝ) (b : Bool) :
    ∑ k, v.phase b k * (f k : ℂ) =
      (v.realPart f:ℂ) + (if b then Complex.I else -Complex.I) * (v.imagPart f:ℂ) := by
  cases b <;> norm_num [Fin.sum_univ_succ, phase, z, realPart, imagPart] <;> ring

private theorem output_cons (f : Sums (n+1) → ℝ) (b : Bool) (w : Word n) :
    evaluate v.phase f (Fin.cons b w) =
      evaluate v.phase (fun s ↦ v.realPart (fun k ↦ f (Fin.cons k s))) w +
        (if b then Complex.I else -Complex.I) *
      evaluate v.phase (fun s ↦ v.imagPart (fun k ↦ f (Fin.cons k s))) w := by
  rw [evaluate_cons, evaluate, evaluate, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  rw [v.digit (fun k ↦ f (Fin.cons k u))]
  ring

theorem output_bound (f : Sums n → ℝ) :
    (signs n).mean (fun w ↦ ‖evaluate v.phase f w‖^2) ≤ (v.C^n * v.size f)^2 := by
  induction n with
  | zero =>
    have hq := v.a_pos
    simp [evaluate, Sums, Output, size, lp, rpow_rpow_inv (abs_nonneg _) hq.ne']
  | succ n ih =>
    let A (s : Sums n) := v.realPart (fun k ↦ f (Fin.cons k s))
    let B (s : Sums n) := v.imagPart (fun k ↦ f (Fin.cons k s))
    have he (w : Word n) :
        (‖evaluate v.phase f (Fin.cons true w)‖^2 +
         ‖evaluate v.phase f (Fin.cons false w)‖^2)/2 =
        ‖evaluate v.phase A w‖^2 + ‖evaluate v.phase B w‖^2 := by
      rw [output_cons, output_cons]
      simp only [ite_true, Bool.false_eq_true, ite_false, neg_mul, ← sub_eq_add_neg]
      exact energy _ _
    rw [signs_cons]
    simp only [he]
    rw [(signs n).add]
    refine (add_le_add (ih A) (ih B)).trans ?_
    have h : v.size A^2 + v.size B^2 ≤ v.C^2 * v.size f^2 := v.rows f
    rw [mul_pow, mul_pow, ← mul_add, pow_succ v.C n, mul_assoc, mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

end Param

end TruthMines.Results.AdderSquare
