module

public import TruthMines.Results.SquarefulTriples.Radical
public import TruthMines.Core.NumberTheory.AbcCounting.RatioCount

/-!
# Large squarefree parts from the uniform radical count

The count is divided by `X²` when the height is `X⁴`. The estimate
holds for any finite collection of labels above the threshold.
-/

open Finset TruthMines.Core.NumberTheory ABC.Effective TruthMines.Core.NumberTheory.AbcCounting Real

@[expose] public noncomputable section

namespace SquarefulTriples

def mass (X : ℝ) (f : Form) := (#(f.fiber (X^4)) : ℝ) / X^2

lemma mass_nonneg (X : ℝ) (f : Form) : 0 ≤ mass X f := by unfold mass; positivity

lemma mass_sum (X : ℝ) (S : Finset Form) :
    ∑ f ∈ S, mass X f = (#((triples (X^4)).filter (fun t => key t ∈ S)) : ℝ) / X^2 := by
  simp only [mass,Form.fiber,← sum_div,← Nat.cast_sum,sum_card_fiberwise_eq_card_filter]

def MassBound (C η : ℝ) : Prop :=
  ∀ (X T : ℝ), 1 ≤ X → 1 ≤ T → ∀ S : Finset Form, (∀ f ∈ S, T ≤ f.weight) →
    ∑ f ∈ S, mass X f ≤ C * X^(η/36) / √T

theorem mass_bound {η : ℝ} (hη : 0 < η) : ∃ C : ℝ, 0 < C ∧ MassBound C η := by
  obtain ⟨C,hC,h⟩ := ratio_count (show 0 < η / 144 by positivity)
  refine ⟨C,hC,?_⟩
  intro X T hX hT S hS
  have hx := zero_lt_one.trans_le hX
  have ht := zero_lt_one.trans_le hT
  let s := (triples (X^4)).filter (fun t => key t ∈ S)
  have he : (#s : ℝ) ≤ C * (X^4)^(η/144) * (X^2 / √T) := by
    refine h _ _ (one_le_pow₀ hX) (by positivity) s ?_
    intro t ht'
    obtain ⟨hm,hk⟩ := mem_filter.mp ht'
    obtain ⟨hg,hh⟩ := mem_triples.mp hm
    exact ⟨hg.1,hh,radical_ratio hg hh ht (hS _ hk)⟩
  have hp : (X^4) ^ (η/144) = X ^ (η/36) := by
    rw [← Real.rpow_natCast_mul hx.le]
    congr 1
    norm_num
    ring
  rw [hp] at he
  rw [mass_sum,div_le_iff₀ (by positivity)]
  exact he.trans_eq (by ring)

end SquarefulTriples
