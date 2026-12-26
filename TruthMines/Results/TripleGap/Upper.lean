module

public import TruthMines.Results.TripleGap.Budget
public import TruthMines.Results.TripleGap.Repeats

/-!
# An upper bound on the fourth moment from triple-sum uniqueness
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TripleGap

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory.SubsetSum

variable {A : Type} [Fintype A] {a b : ℕ}

theorem bill (j : I) {f : A → Word a} {g : A → Word b} (hc : Shared 2 f g) :
    ∑ u ∈ simple 2 f, weightLine j g u ≤ labels 2 * Fintype.card A * exp (b*S) := by
  refine (sum_le_sum (fun u _ ↦ weight_payment j g u)).trans ?_
  rw [← mul_sum]
  have h := packing_for_item j hc (fun x z ↦ payment j (g x) z)
    (fun _ _ ↦ prod_nonneg (fun _ _ ↦ price_nonneg _ _ _))
  simp_rw [payment_sum, sum_const, card_univ,nsmul_eq_mul] at h
  refine (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans_eq ?_
  rw [S, mul_add, exp_add, exp_nat_mul, exp_log L_pos, mul_assoc (b:ℝ) beta]
  ring

theorem charge {f : A → Word a} {g : A → Word b} (hc : Shared 2 f g) :
    Q f g ≤ labels 2 * Fintype.card A * exp (b*S) +
      penalty b * ∑ u ∈ bad 2 f, value g u := by
  obtain ⟨j,hj⟩ := omission f g
  have he : Q f g ≤ ∑ u ∈ hits 2 f, weightLine j g u := by
    have hh := mul_le_mul_of_nonneg_left hj (log_nonneg (by norm_num : (1:ℝ) ≤ 3))
    unfold weightLine
    simp only [add_mul, one_mul, mul_assoc (log 3), sub_mul, sum_add_distrib, ← mul_sum,
      sum_sub_distrib]
    unfold Q at *
    linarith
  have hb : ∑ u ∈ bad 2 f, weightLine j g u ≤ penalty b * ∑ u ∈ bad 2 f, value g u := by
    rw [mul_sum]
    exact sum_le_sum (fun u _ ↦ weight_penalty j g u)
  have hh := add_le_add (bill j hc) hb
  rw [simple,bad,sum_filter_add_sum_filter_not] at hh
  exact he.trans hh

theorem upper_Q {f : A → Word a} {g : A → Word b} (hc : Shared 2 f g) :
    Q f g ≤ 2 * labels 2 * Fintype.card A * exp (b*S)
      + (32 * penalty b * Fintype.card A)^2 := by
  have hb := repeated f g (mul_pos (by norm_num : (0:ℝ) < 2) (penalty_pos b)).le
  linarith [charge hc]

end TruthMines.Results.TripleGap
