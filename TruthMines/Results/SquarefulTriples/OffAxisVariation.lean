module

public import TruthMines.Results.SquarefulTriples.OffAxisLight

/-!
# Weighted variation away from conics with coordinate points

The natural scale of the squarefree labels in this range is B^(1/3).
-/

open Filter Finset Real

@[expose] public noncomputable section

namespace SquarefulTriples

variable {σ ε : ℝ}

lemma regular_variation (hσ : 0 ≤ σ) (hs : σ < 1/2) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B → ∀ S : Finset Form, (∀ f ∈ S, f.Regular) →
      ∑ f ∈ S, error σ B f ≤ C * B^(1/3+σ/3+ε) := by
  let η := min (ε/2) ((1/2-σ)/2)
  have hη : 0 < η := lt_min (by positivity) (by linarith)
  have h₀ : η ≤ (1/2-σ)/2 := min_le_right _ _
  have h₁ : η ≤ ε/2 := min_le_left _ _
  obtain ⟨K,hK,hl⟩ := off_axis_light hσ hη (by linarith)
  obtain ⟨L,hL,hh⟩ := heavy hσ hη (by linarith)
  refine ⟨K+L,by positivity,?_⟩
  intro B hB S hS
  have hb := zero_lt_one.trans_le hB
  have hd := one_le_rpow hB (show (0:ℝ) ≤ 1/3 by norm_num)
  let P (f : Form) := (f.weight:ℝ) ≤ B^((1:ℝ)/3)
  classical
  rw [← sum_filter_add_sum_filter_not S P,add_mul]
  apply add_le_add
  · have hx := one_le_rpow hB (show (0:ℝ) ≤ 1/4 by norm_num)
    have ht := hl _ _ hx hd (S.filter P)
      (fun f hf => ⟨hS f (mem_filter.mp hf).1,(mem_filter.mp hf).2⟩)
    rw [← rpow_mul_natCast hb.le,show (1:ℝ)/4*↑(4:ℕ) = 1 by norm_num,rpow_one] at ht
    refine ht.trans ?_
    rw [mul_assoc,← rpow_mul hb.le,← rpow_mul hb.le,← rpow_add hb]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hB (by linarith)) hK.le
  · refine (hh _ _ hB hd _ (fun _ hf => (lt_of_not_ge (mem_filter.mp hf).2).le)).trans ?_
    rw [mul_div_assoc,← rpow_mul hb.le,← rpow_sub hb]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hB (by linarith)) hL.le

theorem off_axis_variation (hσ : 0 ≤ σ) (hs : σ < 1/2) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B → ∀ S : Finset Form, (∀ f ∈ S, f.OffAxis) →
      ∑ f ∈ S, error σ B f ≤ C * B^(1/3+σ/3+ε) := by
  classical
  obtain ⟨C,hC,h⟩ := regular_variation hσ hs hε
  refine ⟨C,hC,?_⟩
  intro B hB S hS
  rw [← sum_filter_add_sum_filter_not S Form.Regular]
  have hu (f : Form) (hf : f ∈ S.filter (fun f => ¬f.Regular)) : error σ B f = 0 := by
    obtain ⟨hf,hn⟩ := mem_filter.mp hf
    have hv : ¬ (f.Reduced ∧ f.Coprime) := fun hc => hn ⟨hS f hf,hc⟩
    have he := Form.no_fiber hv (B^((1:ℝ)/4))
    rw [← rpow_mul_natCast (show 0 ≤ B by linarith),
      show (1:ℝ)/4*↑(4:ℕ) = 1 by norm_num,rpow_one] at he
    simp [error,he,Form.coefficient_zero hv]
  rw [sum_eq_zero hu,add_zero]
  exact h B hB _ (fun _ hf => (mem_filter.mp hf).2)

end SquarefulTriples
