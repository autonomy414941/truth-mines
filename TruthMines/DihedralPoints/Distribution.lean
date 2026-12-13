import TruthMines.DihedralPoints.Comparison

/-!
# Summing the weighted errors over arbitrary sets of labels
-/

open Finset SquarefulTriples Real

noncomputable section

namespace DihedralPoints

variable {m : ℝ → Form → ℝ} {a : Form → ℝ} {L C T σ η τ : ℝ} {S : Finset Form}

lemma Comparison.weighted_small (h : Comparison m a L C η τ) (hσ : 0 ≤ σ) (hT : 1 ≤ T)
    (hS : ∀ f ∈ S, (f.weight : ℝ) ≤ T) :
    ∑ f ∈ S, (f.weight : ℝ)^σ * |m T f - a f| ≤ L * T^(σ+η-τ) := by
  have ht := zero_lt_one.trans_le hT
  have hc := h.hL
  have hη := h.hη
  have hτ := h.hτ
  refine (Comparison.weight hσ hS).trans ?_
  calc
    _ ≤ T^σ * (L / T) := mul_le_mul_of_nonneg_left (h.small hT hS) (by positivity)
    _ = L * T^(σ-1) := by rw [Real.rpow_sub ht,Real.rpow_one]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT (by linarith)) hc.le

theorem Comparison.finite (h : Comparison m a L C η τ) (hσ : 0 ≤ σ) (he : σ+η < τ) :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 1 ≤ T → ∀ S : Finset Form,
      ∑ f ∈ S, (f.weight : ℝ)^σ * |m T f - a f| ≤ K * T^(σ+η-τ) := by
  let A := (2*C + L) * 2^(σ+η)
  have he' := sub_neg.mpr he
  have hL := h.hL
  have hC := h.hC
  have ha : 0 < A := by unfold A; positivity
  have hp := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) he')
  refine ⟨L + A/(1-2^(σ+η-τ)),by positivity,?_⟩
  intro T hT S
  let P (f : Form) := (f.weight : ℝ) ≤ T
  rw [← sum_filter_add_sum_filter_not S P,add_mul]
  apply add_le_add (h.weighted_small hσ hT (fun f hf => (mem_filter.mp hf).2))
  refine dyadic hT ha.le he' _ ?_ _ (fun f hf => le_of_not_ge (mem_filter.mp hf).2)
  exact fun _ hD _ hS => h.weighted_block hσ hT hD hS

theorem distribution {k : ℕ} (hk : 2 ≤ k) (hσ : 0 ≤ σ) (hη : 0 < η) (he : σ+η < gain k) :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 1 ≤ T → ∀ S : Finset Form,
      ∑ f ∈ S, (f.weight : ℝ)^σ * |normalized k T f - coefficient k f| ≤
        K * T^(σ+η-gain k) := by
  have hp : 0 < k := by omega
  obtain ⟨C,hC,h⟩ := tail hk hη
  have hh : Comparison (normalized k) (coefficient k) (localCost k) C η (gain k) :=
    ⟨normalized_nonneg _,coefficient_nonneg _,localCost_pos _,hC,hη,gain_le hp,
      fun hT hS => light hp hT hS,h⟩
  exact hh.finite hσ he

end DihedralPoints
