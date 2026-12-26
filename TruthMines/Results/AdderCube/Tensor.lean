module

public import TruthMines.Results.AdderCube.Rows
public import TruthMines.Results.AdderCube.Evaluation

/-!
# The phase transform on sums of three binary words
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderCube

open Finset Function Real
open scoped Classical

open TruthMines.Core.Analysis.ReverseMinkowski
open TruthMines.Core.InformationTheory TruthMines.Core.InformationTheory.BinaryAdder

namespace Sample

variable (s : Sample) {n : ℕ}

private theorem digit_zero (f : Row) :
    ∑ d, s.phase 0 d * (f d : ℂ) = (total f : ℂ) := by
  norm_num [Fin.sum_univ_succ, phase, bit, u, total]
  ring

private theorem digit_pair (f : Row) (k : Fin 3) (hk : k ≠ 0) :
    ∑ d, s.phase k d * (f d : ℂ) =
      (s.re f:ℂ) + (if k = 1 then Complex.I else -Complex.I) * (s.im f:ℂ) := by
  fin_cases k
  · exact (hk rfl).elim
  all_goals
    apply Complex.ext <;> norm_num [Fin.sum_univ_succ, phase, bit, u, re, im, pow_succ,
      Complex.mul_re, Complex.mul_im] <;> ring

private theorem cons_zero (f : Sums (n+1) → ℝ) (w : Draws n) :
    evaluate s.phase f (Fin.cons 0 w) =
      evaluate s.phase (fun u ↦ total (fun k ↦ f (Fin.cons k u))) w := by
  rw [evaluate_cons, evaluate]
  exact sum_congr rfl fun u _ ↦ congrArg (· * _) (s.digit_zero (fun k ↦ f (Fin.cons k u)))

private theorem cons_pair (f : Sums (n+1) → ℝ) (w : Draws n) (k : Fin 3) (hk : k ≠ 0) :
    evaluate s.phase f (Fin.cons k w) =
      evaluate s.phase (fun u ↦ s.re (fun d ↦ f (Fin.cons d u))) w +
        (if k = 1 then Complex.I else -Complex.I) *
      evaluate s.phase (fun u ↦ s.im (fun d ↦ f (Fin.cons d u))) w := by
  rw [evaluate_cons, evaluate, evaluate, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  rw [s.digit_pair (fun d ↦ f (Fin.cons d u)) k hk]
  ring

theorem upper {v : Index} (h : s.Bounded v) (f : Sums n → ℝ) :
    (s.draws n).mean (fun w ↦ ‖evaluate s.phase f w‖^2) ≤ (v.bound^n*v.size f)^2 := by
  induction n with
  | zero =>
    have hp := v.a_pos
    simp [evaluate, Sums, Output, AdderSquare.Param.size, lp, rpow_rpow_inv (abs_nonneg _) hp.ne']
  | succ n ih =>
    let T (u : Sums n) := total (fun k ↦ f (Fin.cons k u))
    let A (u : Sums n) := s.re (fun k ↦ f (Fin.cons k u))
    let B (u : Sums n) := s.im (fun k ↦ f (Fin.cons k u))
    have he (w : Draws n) :
        (‖evaluate s.phase f (Fin.cons 1 w)‖^2 + ‖evaluate s.phase f (Fin.cons 2 w)‖^2)/2 =
          ‖evaluate s.phase A w‖^2 + ‖evaluate s.phase B w‖^2 := by
      rw [cons_pair _ _ _ _ (by decide), cons_pair _ _ _ 2 (by decide)]
      norm_num only [ite_true, show (2:Fin 3) ≠ 1 by decide, ite_false, neg_mul,
        ← sub_eq_add_neg]
      exact AdderSquare.Param.energy _ _
    rw [s.draws_cons]
    simp only [he, s.cons_zero]
    rw [(s.draws n).add, (s.draws n).mul, (s.draws n).mul, (s.draws n).add]
    refine (add_le_add (mul_le_mul_of_nonneg_left (ih T) (sub_nonneg.mpr s.le))
      (mul_le_mul_of_nonneg_left (add_le_add (ih A) (ih B)) s.nonneg)).trans ?_
    have hr : (1-s.beta)*v.size T^2+s.beta*(v.size A^2+v.size B^2) ≤
        v.bound^2*v.size f^2 := rows h f
    rw [pow_succ v.bound n]
    linarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg (v.bound^n))]

end Sample

end TruthMines.Results.AdderCube
