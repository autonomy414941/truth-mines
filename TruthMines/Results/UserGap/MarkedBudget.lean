module

public import TruthMines.Results.UserGap.MarkedScore

/-!
# Packing the supported tuples and summing the mark budgets
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.UserGap

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory TruthMines.Core.InformationTheory.BinaryAdder
open TruthMines.Core.InformationTheory.ExponentialPacking

variable {h n : ℕ} {R : Fin h → Type} {β : ℝ}

def allowance (h : ℕ) (β : ℝ) : Mark → ℝ
  | none => 1
  | some _ => β * exp (-(h * log 2))

def budget (h : ℕ) (β : ℝ) (m : labels n) :=
  exp (-(t β*(n*q h))) * ∏ j, allowance h β (m j)

theorem budget_nonneg (hβ : 0 ≤ β) (m : labels n) : 0 ≤ budget h β m := by
  refine mul_nonneg (exp_pos _).le (prod_nonneg fun j _ ↦ ?_)
  cases m j <;> simp only [allowance] <;> positivity

def cost (h : ℕ) (β : ℝ) := log (1+β*q h)-t β*q h

theorem total_budget (hβ : 0 ≤ β) (n : ℕ) :
    ∑ m : labels n, budget h β m = exp (n*cost h β) := by
  have he : ∑ l, allowance h β l = 1+β*q h := by
    rw [Fintype.sum_option,Fintype.sum_bool]
    simp only [allowance,exp_neg, exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 2),q]
    ring
  have hq := q_pos h
  simp only [budget,← mul_sum,← Fintype.prod_sum (fun _ : Fin n ↦ allowance h β),
    he,prod_const,card_univ,Fintype.card_fin,cost]
  rw [mul_sub,sub_eq_neg_add,exp_add,exp_nat_mul,exp_log (by positivity)]
  congr 2
  ring

private def entry (β : ℝ) (s : Word h) (m : Mark) (u : ℝ) (k : Count h) : ℝ :=
  match m with
  | none => exp (biasScore u k)
  | some b => if k=count (swap s (flat h b)) then β*exp (-(h * log 2)) else 0

private theorem entry_nonneg (hβ : 0 ≤ β) (s : Word h) (m : Mark) (u : ℝ) (k : Count h) :
    0 ≤ entry β s m u k := by
  cases m <;> simp only [entry] <;> positivity

private theorem entry_sum (β : ℝ) (s : Word h) (m : Mark) (u : ℝ) :
    ∑ k, entry β s m u k ≤ allowance h β m := by
  cases m
  · exact bias_budget _ _
  simp [entry,allowance]

variable (X : Books R n)

private theorem paid (hβ : 0 ≤ β) (m : labels n) (s : Word h) (u : Fin n → ℝ)
    (z : Messages R) :
    raw X β m z * exp (sumScore X m s u z) ≤
      ∏ j, entry β s (m j) (u j) (readout (orient X s) z j) := by
  by_cases ha : raw X β m z = 0
  · rw [ha,zero_mul]
    exact prod_nonneg fun _ _ ↦ entry_nonneg hβ ..
  rw [raw_value X ha,sumScore,exp_sum,← prod_mul_distrib]
  apply le_of_eq
  refine prod_congr rfl fun j _ ↦ ?_
  cases e : m j with
  | none => simp [scale,markScale,localScore,entry]
  | some b => simp [scale,markScale,localScore,entry,readout,column_orient,forced X ha e]

theorem paid_sum [∀ i, Fintype (R i)] (hd : Decodes X) (hβ : 0 ≤ β)
    (m : labels n) (s : Word h) (u : Fin n → ℝ) :
    ∑ z, joint X β m z * exp (sumScore X m s u z) ≤ budget h β m := by
  simp only [joint,mul_assoc,← mul_sum,budget]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  exact (sum_le_sum (fun z _ ↦ paid X hβ m s u z)).trans
    (pack _ (hd.orient s).inj (fun j ↦ entry β s (m j) (u j))
      (fun _ _ ↦ entry_nonneg hβ ..) _ (fun j ↦ entry_sum ..))

end TruthMines.Results.UserGap
