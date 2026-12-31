module

public import TruthMines.Results.RepeatChannel.Statement
import TruthMines.Results.RepeatChannel.Copies
import TruthMines.Results.RepeatChannel.Sufficient

/-!
# Proof assembly for sharp large-alphabet synchronization loss for iid repeat channels
-/

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words

namespace TruthMines.Results.RepeatChannel

open Finset Real LargeAlphabetDeletion Filter Topology

private lemma single (P : Copies) (m a : ℕ) :
    P.extra a ≤ (P.lengths m 0).mass (min a m + 1) := by
  apply (P.draw_atom m a).trans
  unfold Experiment.mass
  rw [Copies.lengths, Experiment.bind_eval]
  apply Experiment.mono
  intro j
  by_cases h : min a m = j <;> simp [h]

private lemma pair (P : Copies) (m a b : ℕ) :
    P.extra a * P.extra b ≤ (P.lengths m 1).mass (min (a+b+1) m + 1) := by
  apply (mul_le_mul (P.draw_atom m a) (single P m b) (P.extra_nn b)
    ((P.draw m).mass_nonneg _)).trans
  rw [mul_comm]
  unfold Experiment.mass
  rw [Copies.lengths, Experiment.bind_eval, ← Experiment.mul]
  apply Experiment.mono
  intro j
  rw [Experiment.bind_eval]
  by_cases h : min a m = j
  · subst j
    rw [ite_eq_left rfl, mul_one]
    apply Experiment.mono
    intro k
    simp only [Experiment.point_eval]
    split <;> split <;> first | omega | norm_num
  rw [ite_eq_right h, mul_zero]
  apply Experiment.nonneg
  intro k
  rw [Experiment.point_eval]
  split <;> norm_num

private theorem overlap (P : Copies) (h : P.Confusable) : Overlap P.lengths := by
  obtain ⟨a,b,ha,hb,hc⟩ := h
  have hp := sub_pos.mpr P.survives
  exact ⟨P.extra (a+b+1), P.extra a * P.extra b, div_pos hc hp,
    mul_pos (div_pos ha hp) (div_pos hb hp), fun m =>
      ⟨_,single P m (a+b+1),pair P m a b⟩⟩

/-- At fixed copy law the coefficient of log log q / q is universal. -/
public theorem capacity_expansion_proof : Claim.capacity_expansion := by
  intro P h
  apply tendsto_order.mpr
  exact ⟨fun _ hc => necessary_loss P.deletes P.survives (overlap P h) hc,
    fun _ hc => sufficient_loss P.lengths P.deletes P.survives hc⟩

/-- Specialization of `Claim.capacity_expansion` to Poisson repetition. -/
public theorem poisson_expansion_proof : Claim.poisson_expansion := by
  intro s hs
  have h : (Copies.poisson hs).Confusable :=
    ⟨0,0,by unfold Copies.poisson; dsimp; positivity,
      by unfold Copies.poisson; dsimp; positivity, by unfold Copies.poisson; dsimp; positivity⟩
  have he : (Copies.poisson hs).prob 0 = exp (-s) := by simp [Copies.poisson]
  simpa only [he, log_exp, neg_neg] using capacity_expansion_proof (Copies.poisson hs) h

end TruthMines.Results.RepeatChannel
