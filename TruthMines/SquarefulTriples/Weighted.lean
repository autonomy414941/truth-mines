import TruthMines.SquarefulTriples.Blocks

/-!
# Weighted total variation, first on arbitrary finite sets of labels
-/

open Finset Real

noncomputable section

namespace SquarefulTriples

variable {T D σ η C : ℝ} {S : Finset Form}

def discrepancy (σ T : ℝ) (f : Form) :=
  (f.weight : ℝ)^σ * |mass (T^36) f - f.coefficient|

lemma discrepancy_nonneg (σ T : ℝ) (f : Form) : 0 ≤ discrepancy σ T f := by
  unfold discrepancy
  positivity

lemma weighted_bound (hσ : 0 ≤ σ) (hS : ∀ f ∈ S, (f.weight : ℝ) ≤ D) :
    ∑ f ∈ S, discrepancy σ T f ≤ D^σ * ∑ f ∈ S, |mass (T^36) f - f.coefficient| := by
  rw [mul_sum]
  exact sum_le_sum (fun f hf =>
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) (hS f hf) hσ) (abs_nonneg _))

lemma small_weighted (hσ : 0 ≤ σ) (hη : 0 < η) (hT : 1 ≤ T)
    (hS : ∀ f ∈ S, (f.weight : ℝ) ≤ T) :
    ∑ f ∈ S, discrepancy σ T f ≤ Form.cost * T^(σ+η-1/2) := by
  have ht := zero_lt_one.trans_le hT
  have hc := Form.cost_pos
  refine (weighted_bound hσ hS).trans ?_
  calc
    _ ≤ T^σ * (Form.cost / T) := mul_le_mul_of_nonneg_left (small hT hS) (by positivity)
    _ = Form.cost * T^(σ-1) := by rw [Real.rpow_sub ht,Real.rpow_one]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT (by linarith)) hc.le

lemma weighted_block (h : MassBound C η) (hC : 0 < C) (hσ : 0 ≤ σ) (hη : 0 < η)
    (hT : 1 ≤ T) (hD : T ≤ D) (hS : ∀ f ∈ S, D ≤ f.weight ∧ (f.weight : ℝ) ≤ 2*D) :
    ∑ f ∈ S, discrepancy σ T f ≤ (2*C + Form.cost) * 2^(σ+η) * D^(σ+η-1/2) := by
  have hd := zero_lt_one.trans_le (hT.trans hD)
  refine (weighted_bound hσ (fun f hf => (hS f hf).2)).trans ?_
  refine (mul_le_mul_of_nonneg_left (block_error h hC hη hT hD hS)
    (by positivity : 0 ≤ (2*D)^σ)).trans_eq ?_
  rw [Real.sqrt_eq_rpow,Real.rpow_sub hd,Real.rpow_add hd,Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hd.le,Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hd.le]
  ring

theorem finite_variation (hσ : 0 ≤ σ) (hη : 0 < η) (he : σ+η < 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 1 ≤ T → ∀ S : Finset Form,
      ∑ f ∈ S, discrepancy σ T f ≤ K * T^(σ+η-1/2) := by
  obtain ⟨C,hC,h⟩ := mass_bound hη
  let A := (2*C + Form.cost) * 2^(σ+η)
  have he' := sub_neg.mpr he
  have hc := Form.cost_pos
  have ha : 0 < A := by unfold A; positivity
  have hp := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) he')
  refine ⟨Form.cost + A/(1-2^(σ+η-1/2)),by positivity,?_⟩
  intro T hT S
  let P (f : Form) := (f.weight : ℝ) ≤ T
  rw [← sum_filter_add_sum_filter_not S P,add_mul]
  apply add_le_add (small_weighted hσ hη hT (fun f hf => (mem_filter.mp hf).2))
  refine dyadic hT ha.le he' _ ?_ _ (fun f hf => le_of_not_ge (mem_filter.mp hf).2)
  exact fun _ hD _ hS => weighted_block h hC hσ hη hT hD hS

end SquarefulTriples
