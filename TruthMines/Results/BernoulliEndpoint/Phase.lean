module

public import TruthMines.Results.BernoulliEndpoint.Price
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Phase errors of characters of finite abelian groups
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BernoulliEndpoint

open Finset Real TruthMines.Results.FiniteSums
open scoped Classical

variable {G : Type} [AddCommGroup G] [Fintype G]

def err (χ : AddChar G ℂ) (x : G) : ℝ := ‖χ x - 1‖

omit [Fintype G] in
lemma err_nn (χ : AddChar G ℂ) (x : G) : 0 ≤ err χ x := norm_nonneg _

lemma err_le (χ : AddChar G ℂ) (x : G) : err χ x ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [χ.norm_apply, norm_one]
  norm_num

lemma err_add (χ : AddChar G ℂ) (x y : G) :
    err χ (x+y) ≤ err χ x + err χ y := by
  unfold err
  rw [χ.map_add_eq_mul, show χ x * χ y - 1 = (χ x - 1) * χ y + (χ y - 1) by ring]
  refine (norm_add_le ..).trans_eq ?_
  rw [norm_mul, χ.norm_apply, mul_one]

lemma err_sub (χ : AddChar G ℂ) (x y : G) :
    err χ (x-y) = ‖χ x - χ y‖ := by
  unfold err
  rw [χ.map_sub_eq_div, div_sub_one (show χ y ≠ 0 from norm_ne_zero_iff.mp (by rw [χ.norm_apply]; norm_num)), norm_div, χ.norm_apply, div_one]

lemma err_diff (χ : AddChar G ℂ) (x y : G) :
    err χ (x-y) ≤ err χ x + err χ y := by
  rw [err_sub]
  simpa only [err, norm_sub_rev (1:ℂ) (χ y)] using norm_sub_le_norm_sub_add_norm_sub (χ x) 1 (χ y)

lemma err_smul (χ : AddChar G ℂ) (x : G) (n : ℕ) :
    err χ (n • x) ≤ n * err χ x := by
  induction n with
  | zero => simp [err]
  | succ n ih =>
    rw [succ_nsmul, Nat.cast_succ, add_mul, one_mul]
    exact (err_add ..).trans (add_le_add ih le_rfl)

lemma err_square (χ : AddChar G ℂ) (x : G) :
    err χ x ^ 2 = 2 - 2 * (χ x).re := by
  rw [err, Complex.sq_norm, Complex.normSq_sub, ← Complex.sq_norm, χ.norm_apply]
  simp
  ring

def energy (p : Law G) (χ : AddChar G ℂ) := p.E fun x ↦ err χ x ^ 2

omit [Fintype G] in
lemma energy_nn (p : Law G) (χ : AddChar G ℂ) : 0 ≤ energy p χ :=
  sum_nonneg fun x _ ↦ mul_nonneg (p.nn x) (sq_nonneg _)

end TruthMines.Results.BernoulliEndpoint
