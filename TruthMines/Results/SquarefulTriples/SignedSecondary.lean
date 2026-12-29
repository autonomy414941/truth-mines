module

public import TruthMines.Results.SquarefulTriples.CombinedEstimate
public import TruthMines.Results.SquarefulTriples.BrowningVanValckenborgh

/-!
# A signed secondary term for primitive squareful triples

The full leading constant is the one predicted by Browning and
Van Valckenborgh. The first lower-order term is nonzero and negative.
In particular the count eventually lies strictly below the prediction.
-/

open Filter Finset Real Topology

@[expose] public noncomputable section

namespace SquarefulTriples

lemma combined_eq : combined = constant := by
  obtain ⟨C,hC,h⟩ := combined_estimate
  refine tendsto_nhds_unique (limit_of_saving (c:=combined)
    (K:=C-secondaryConstant) (by norm_num : (0:ℝ) < 1/12) ?_) asymptotic
  intro B hB
  have he := abs_le.mp (h B hB)
  have hl := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hB
    (by norm_num : (7:ℝ)/20 ≤ 5/12)) hC.le
  have hn := mul_neg_of_neg_of_pos secondaryConstant_neg (rpow_pos_of_pos
    (zero_lt_one.trans_le hB) ((5:ℝ)/12))
  rw [show (1:ℝ)/2-1/12 = 5/12 by norm_num,abs_le]
  constructor <;> linarith

theorem signed_secondary :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B →
      |(#(triples B):ℝ) - (∑' f : Form, f.predicted) * √B -
        secondaryConstant * B^((5:ℝ)/12)| ≤ C * B^((7:ℝ)/20) := by
  rw [sum_predicted.tsum_eq,← combined_eq]
  exact combined_estimate

theorem secondary_limit :
    Tendsto (fun B : ℝ =>
      ((#(triples B):ℝ) - (∑' f : Form, f.predicted) * √B)/B^((5:ℝ)/12))
      atTop (𝓝 secondaryConstant) := by
  obtain ⟨C,_,h⟩ := signed_secondary
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hl := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/15)).const_mul C
  rw [mul_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
  · exact Eventually.of_forall fun _ => norm_nonneg _
  filter_upwards [eventually_ge_atTop (1:ℝ)] with B hB
  have hb := zero_lt_one.trans_le hB
  have hs := rpow_pos_of_pos hb ((5:ℝ)/12)
  rw [Real.norm_eq_abs,div_sub' hs.ne',mul_comm (B^((5:ℝ)/12)) secondaryConstant,
    abs_div,abs_of_pos hs,div_le_iff₀ hs]
  refine (h B hB).trans_eq ?_
  rw [mul_assoc,← rpow_add hb]
  norm_num

theorem eventually_below :
    ∀ᶠ B : ℝ in atTop, (#(triples B):ℝ) < (∑' f : Form, f.predicted) * √B := by
  filter_upwards [secondary_limit.eventually (gt_mem_nhds secondaryConstant_neg),
    eventually_gt_atTop 0] with B he hp
  have h := (div_lt_iff₀ (by positivity : 0 < B^((5:ℝ)/12))).mp he
  rw [zero_mul] at h
  exact sub_neg.mp h

end SquarefulTriples
