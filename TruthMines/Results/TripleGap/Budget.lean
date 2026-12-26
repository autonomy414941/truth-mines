module

public import TruthMines.Results.TripleGap.Omission
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Conditional weights for the four possible triple counts
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TripleGap

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory.SubsetSum

variable {A : Type} {b : ℕ}

def L := 1 + 4*r/3

theorem L_pos : 0 < L := by unfold L; have := r_pos; positivity

theorem L_gamma : (8/3:ℝ) * gamma = L := by unfold gamma L; ring

def S := log L + beta * log 3

theorem S_pos : 0 < S := by
  have hh : 1 < L := by unfold L; linarith [r_pos]
  exact add_pos (log_pos hh) (mul_pos beta_pos (log_pos (by norm_num)))

def price (d x : Bool) (i : Count 2) : ℝ :=
  kernel (i.val + bit d x) * exp (-log 3 * extreme i.val)

theorem price_nonneg (d x : Bool) (i : Count 2) : 0 ≤ price d x i :=
  mul_nonneg (kernel_nonneg _) (exp_pos _).le

theorem price_sum (d x : Bool) : ∑ i, price d x i = L := by
  change (∑ i : Fin 4, price d x i) = _
  have he : exp (-log 3) = 1/3 := by rw [exp_neg, exp_log (by norm_num : (0:ℝ) < 3), one_div]
  cases d <;> cases x <;> norm_num [Fin.sum_univ_succ, price, kernel, bit, extreme, L, he] <;> ring

def payment (j : I) (x : Word b) (y : Fin b → Count 2) :=
  ∏ k, price j.1 (x k) (y k)

theorem payment_sum (j : I) (x : Word b) : ∑ y, payment j x y = L^b := by
  unfold payment
  rw [← Fintype.prod_sum (fun k ↦ price j.1 (x k))]
  simp only [price_sum, prod_const, card_univ, Fintype.card_fin]

theorem payment_eq (j : I) (g : A → Word b) (u : Quad A) :
    payment j (g (u j)) (digit j g u) = value g u * exp (-log 3 * countExt (digit j g u)) := by
  unfold payment price value countExt
  rw [prod_mul_distrib, ← Real.exp_sum, ← mul_sum]
  simp_rw [kernel_eq j]

def weightLine (j : I) (g : A → Word b) (u : Quad A) :=
  (1 + log 3 * (b * beta - countExt (digit j g u))) * value g u

theorem weight_payment (j : I) (g : A → Word b) (u : Quad A) :
    weightLine j g u ≤ exp (b * beta * log 3) * payment j (g (u j)) (digit j g u) := by
  rw [weightLine,payment_eq, mul_left_comm (exp _), ← exp_add, mul_comm _ (value g u), add_comm 1]
  apply mul_le_mul_of_nonneg_left _ (value_nonneg g u)
  convert add_one_le_exp (log 3 * (b * beta - countExt (digit j g u))) using 2
  ring

def penalty (b : ℕ) := 1 + log 3 * (b * beta)

theorem penalty_pos (b : ℕ) : 0 < penalty b := by
  have := beta_pos
  unfold penalty
  positivity

theorem weight_penalty (j : I) (g : A → Word b) (u : Quad A) :
    weightLine j g u ≤ penalty b * value g u := by
  apply mul_le_mul_of_nonneg_right _ (value_nonneg _ _)
  have he : 0 ≤ countExt (digit j g u) := sum_nonneg (fun _ _ ↦ Nat.cast_nonneg _)
  unfold penalty
  linarith [mul_nonneg (log_nonneg (by norm_num : (1:ℝ) ≤ 3)) he]

end TruthMines.Results.TripleGap
