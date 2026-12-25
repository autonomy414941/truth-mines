module

public import TruthMines.Results.NikodymNeighborhoods.Heights
public import TruthMines.Results.NikodymNeighborhoods.Schedule

/-!
# Choosing how far into each band the construction can see

Starting from prescribed speeds u and dyadic widths c with ∑ u c
finite, we raise the speeds to v so that u/v tends to zero and
the sum stays finite. The cutoff at 4ᵏ preserves the slope bound.
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.Results.NikodymNeighborhoods.Uniform

theorem stretch {u c : ℕ → ℝ} (hu : ∀ i, 1 ≤ u i) (hc : ∀ k, 0 < c k)
    (hs : Summable (fun k => u k * c k))
    (ht : Tendsto (fun k => u k / size k) atTop (𝓝 0)) :
    ∃ v : ℕ → ℝ, (∀ k, 1 ≤ v k ∧ v k ≤ size k) ∧ Tendsto v atTop atTop ∧
      Summable (fun k => v k * c k) ∧ Tendsto (fun k => u k / v k) atTop (𝓝 0) := by
  have hp (k) := zero_lt_one.trans_le (hu k)
  obtain ⟨b,hb,hbs,h0⟩ := slack (fun i => mul_pos (hp i) (hc i)) hs
  let v := fun k => min (size k:ℝ) (u k + b k / c k)
  have hv (k : ℕ) : 1 ≤ v k ∧ v k ≤ size k :=
    ⟨le_min (by exact_mod_cast size_pos k) ((hu k).trans (le_add_of_nonneg_right
      (div_pos (hb k) (hc k)).le)),min_le_left _ _⟩
  have hv' (k : ℕ) := zero_lt_one.trans_le (hv k).1
  have hvu : Tendsto (fun k => u k / v k) atTop (𝓝 0) := by
    have H := ht.max h0
    rw [max_self] at H
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H
    · exact fun k => (div_pos (hp k) (hv' k)).le
    intro k
    simp only [v]
    rcases min_choice (size k:ℝ) (u k + b k/c k) with hh|hh <;> rw [hh]
    · exact le_max_left _ _
    apply le_trans _ (le_max_right _ _)
    apply (div_le_div_of_nonneg_left (hp k).le (div_pos (hb k) (hc k))
      (le_add_of_nonneg_left (hp k).le)).trans
    rw [div_div_eq_mul_div]
  refine ⟨v,hv,?_,?_,hvu⟩
  · have H : Tendsto (fun k => u k / v k) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hvu,Eventually.of_forall fun i => div_pos (hp i) (hv' i)⟩
    apply tendsto_atTop_mono _ H.inv_tendsto_nhdsGT_zero
    intro i
    change (u i / v i)⁻¹ ≤ v i
    rw [inv_div]
    exact div_le_self (hv' i).le (hu i)
  apply (hs.add hbs).of_nonneg_of_le
  · exact fun k => (mul_pos (hv' k) (hc k)).le
  intro i
  apply (mul_le_mul_of_nonneg_right (min_le_right _ _) (hc i).le).trans
  rw [add_mul,div_mul_cancel₀ _ (hc i).ne']

end TruthMines.Results.NikodymNeighborhoods.Uniform
