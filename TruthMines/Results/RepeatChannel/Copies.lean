module

public import TruthMines.Results.RepeatChannel.Channel

/-!
# Arbitrary copy counts, with finite observation resolutions

An ordinary probability law on all nonnegative integers. Zero means
deletion. At resolution m, the observation reports every run length
capped at m+1, so it suffices to cap the individual positive counts too.
-/

@[expose] public section

namespace TruthMines.Results.RepeatChannel

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real LargeAlphabetDeletion

namespace Copies

variable (P : Copies)

lemma draw_atom (m a : ℕ) : P.extra a ≤ (P.draw m).mass (min a m) := by
  have he : (P.draw m).mass (min a m) =
      (∑ i ∈ range m, P.extra i * (if min a m = i then 1 else 0)) +
      (1-∑ i ∈ range m, P.extra i)*(if min a m = m then (1:ℝ) else 0) := by
    unfold Experiment.mass
    have eq : (fun i : ℕ => @ite ℝ (min a m = i) (Classical.propDecidable _) 1 0) =
        (fun i : ℕ => if min a m = i then 1 else 0) := by
      funext i
      by_cases h : min a m = i <;> simp [h]
    rw [eq]
    rfl
  rw [he]
  by_cases h : a < m
  · simp [min_eq_left h.le,h,h.ne,mul_ite]
  have ha : a ∉ range m := by simp [h]
  have hh : ∑ i ∈ insert a (range m), P.extra i ≤ 1 := by
    apply le_trans _ (P.remaining (a+1))
    apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => P.extra_nn i)
    intro i hi
    simp only [mem_insert, mem_range] at *
    omega
  rw [sum_insert ha] at hh
  rw [min_eq_right (by omega : m ≤ a)]
  simp only [ite_true, mul_one, mul_ite, mul_zero, sum_ite_eq, mem_range, lt_self_iff_false,
    ite_false, zero_add]
  linarith

end Copies

end

end TruthMines.Results.RepeatChannel
