import TruthMines.SquarefulTriples.WeightedCut
import TruthMines.SquarefulTriples.LowerVariation

/-!
# Optimal exponent in weighted total variation for squareful triples

Split at product weight B^(1/6). The missing prime labels give the
reverse inequality up to subpower factors, for every fixed moment
between zero and one half.
-/

open Filter Finset Real Topology

noncomputable section

namespace SquarefulTriples

variable {σ ε : ℝ}

lemma variation_bound (hσ : 0 ≤ σ) (hs : σ < 1/2) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B → ∀ S : Finset Form,
      ∑ f ∈ S, error σ B f ≤ C * B^(5/12+σ/6+ε) := by
  let η := min ε ((1/2-σ)/2)
  have hη : 0 < η := lt_min hε (by linarith)
  have h₀ : η ≤ (1/2-σ)/2 := min_le_right _ _
  have h₁ : η ≤ ε := min_le_left _ _
  obtain ⟨K,hK,hl⟩ := light hσ hη (by linarith)
  obtain ⟨L,hL,hh⟩ := heavy hσ hη (by linarith)
  refine ⟨K+L,by positivity,?_⟩
  intro B hB S
  have hb := zero_lt_one.trans_le hB
  have hd := one_le_rpow hB (show (0:ℝ) ≤ 1/6 by norm_num)
  let P (f : Form) := (f.weight:ℝ) ≤ B^((1:ℝ)/6)
  classical
  rw [← sum_filter_add_sum_filter_not S P,add_mul]
  apply add_le_add
  · have hx := one_le_rpow hB (show (0:ℝ) ≤ 1/4 by norm_num)
    have ht := hl _ _ hx hd (S.filter P) (fun _ hf => (mem_filter.mp hf).2)
    rw [← rpow_mul_natCast hb.le,show (1:ℝ)/4*↑(4:ℕ) = 1 by norm_num,rpow_one] at ht
    refine ht.trans ?_
    rw [mul_assoc,← rpow_mul hb.le,← rpow_mul hb.le,← rpow_add hb]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hB (by linarith)) hK.le
  · refine (hh _ _ hB hd _ (fun _ hf => (lt_of_not_ge (mem_filter.mp hf).2).le)).trans ?_
    rw [mul_div_assoc,← rpow_mul hb.le,← rpow_sub hb]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hB (by linarith)) hL.le

theorem sharp_variation (hσ : 0 ≤ σ) (hs : σ < 1/2) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B → Summable (error σ B) ∧
      (∑' f, error σ B f) ≤ C * B^(5/12+σ/6+ε) := by
  obtain ⟨C,hC,h⟩ := variation_bound hσ hs hε
  exact ⟨C,hC,fun B hB => ⟨summable_of_sum_le (error_nonneg σ B) (h B hB),
    Real.tsum_le_of_sum_le (error_nonneg σ B) (h B hB)⟩⟩

theorem predicted_count (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B →
      |(#(triples B) : ℝ) - (∑' f : Form, f.predicted) * √B| ≤ C * B^(5/12+ε) := by
  obtain ⟨K,hK,h⟩ := sharp_variation (le_refl 0) (by norm_num) hε
  refine ⟨K,hK,?_⟩
  intro B hB
  have he := (fiber_card B).sub (summable_coefficient.hasSum.mul_right (√B))
  rw [sum_predicted.tsum_eq,constant,← he.tsum_eq,← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm he.summable.norm).trans ?_
  simpa only [Real.norm_eq_abs,error,rpow_zero,one_mul,zero_div,add_zero] using (h B hB).2

end SquarefulTriples
