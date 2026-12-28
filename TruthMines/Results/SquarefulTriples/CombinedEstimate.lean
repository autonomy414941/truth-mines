module

public import TruthMines.Results.SquarefulTriples.OutsideEstimate

/-!
# Combining the estimates on the disjoint pieces
-/

open Filter Finset Real Topology

@[expose] public noncomputable section

namespace SquarefulTriples

open Hyperbola

lemma intersection_estimate :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B →
      |(#(intersectionLabel.fiber B):ℝ) - intersectionLabel.coefficient * √B| ≤
        C * B^((7:ℝ)/20) := by
  obtain ⟨C,hC,h⟩ := Form.uniform_fiber (by norm_num : (0:ℝ) < 2/5) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro B hB
  have hp := zero_le_one.trans hB
  have he := h intersectionLabel 1 (B^((1:ℝ)/4)) zero_lt_one
    (one_le_rpow hB (by norm_num)) (Form.minimum_one _)
  have hw : intersectionLabel.weight = 1 := rfl
  rw [← rpow_mul_natCast hp,← rpow_mul_natCast hp,hw,Nat.cast_one,one_rpow,mul_one,div_one,
    ← rpow_mul hp] at he
  rw [sqrt_eq_rpow]
  norm_num at he ⊢
  exact he

def combined := outsideConstant + axisSlope - intersectionLabel.coefficient

lemma combined_estimate :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B →
      |(#(triples B):ℝ) - combined * √B - secondaryConstant * B^((5:ℝ)/12)| ≤
        C * B^((7:ℝ)/20) := by
  obtain ⟨D,hD,hd⟩ := outside_estimate
  obtain ⟨E,hE,he⟩ := intersection_estimate
  have ha := axisCost_nonneg
  refine ⟨D+E+axisCost+1,by positivity,?_⟩
  intro B hB
  have h : (#(triples B):ℝ) + #(intersectionLabel.fiber B) = #(outside B) + 2*(#(axis B):ℝ) :=
    by exact_mod_cast partition_count B
  have hd' := abs_le.mp (hd B hB)
  have he' := abs_le.mp (he B hB)
  have ha' := abs_le.mp (axis_expansion hB)
  have hk := one_le_rpow hB (by norm_num : (0:ℝ) ≤ 7/20)
  rw [combined,abs_le]
  constructor <;> linarith

end SquarefulTriples
