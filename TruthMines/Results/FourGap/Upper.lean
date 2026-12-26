module

public import TruthMines.Results.FourGap.Budget
public import TruthMines.Results.TripleGap.Repeats
public import TruthMines.Core.InformationTheory.SubsetSumPacking

/-!
# An upper bound on the fourth moment from four-subset-sum uniqueness
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.FourGap

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory.SubsetSum TripleGap

variable {A : Type} [Fintype A] {a b : ℕ}

theorem bill {f : A → Word a} {g : A → Word b} (hc : Blocks 2 f g) :
    ∑ u ∈ simple 2 f, weightLine g u ≤ labels 2 * exp (b * S4) := by
  refine (sum_le_sum (fun u _ ↦ weight_payment g u)).trans ?_
  rw [← mul_sum]
  have h := multiplicity (by decide : 1 ≤ 2) hc (payment (b := b)) payment_nonneg
  rw [payment_sum] at h
  refine (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans_eq ?_
  rw [S4, mul_add, exp_add, exp_nat_mul, exp_log L_pos, mul_assoc (b : ℝ) mu]
  ring

theorem charge {f : A → Word a} {g : A → Word b} (hc : Blocks 2 f g) :
    Q f g ≤ labels 2 * exp (b * S4) + penalty b * ∑ u ∈ bad 2 f, value g u := by
  have hj := odd_bound f g
  have he : Q f g ≤ ∑ u ∈ hits 2 f, weightLine g u := by
    have hh := mul_le_mul_of_nonneg_left hj (log_nonneg (by norm_num : (1 : ℝ) ≤ 3 / 2))
    unfold weightLine
    simp only [add_mul, one_mul, mul_assoc (log (3 / 2 : ℝ)), sub_mul, sum_add_distrib, ← mul_sum,
      sum_sub_distrib]
    unfold Q at *
    linarith
  have hb : ∑ u ∈ bad 2 f, weightLine g u ≤ penalty b * ∑ u ∈ bad 2 f, value g u := by
    rw [mul_sum]
    exact sum_le_sum (fun u _ ↦ weight_penalty g u)
  have hh := add_le_add (bill hc) hb
  rw [simple, bad, sum_filter_add_sum_filter_not] at hh
  exact he.trans hh

theorem upper_Q {f : A → Word a} {g : A → Word b} (hc : Blocks 2 f g) :
    Q f g ≤ 2 * labels 2 * exp (b * S4) + (32 * penalty b * Fintype.card A) ^ 2 := by
  have hb := repeated f g (mul_pos (by norm_num : (0 : ℝ) < 2) (penalty_pos b)).le
  linarith [charge hc]

end TruthMines.Results.FourGap
