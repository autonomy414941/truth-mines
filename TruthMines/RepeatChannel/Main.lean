module

public import TruthMines.RepeatChannel.Copies
public import TruthMines.RepeatChannel.Sufficient
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Sharp large-alphabet synchronization loss for iid repeat channels

When one copy count can also be the sum of two positive copy counts, the
first correction to the deletion-mask benchmark is negative and of order
log log q / q. Its coefficient depends only on the deletion probability.
-/

@[expose] public section

namespace TruthMines.RepeatChannel

noncomputable section

open Finset Real LargeAlphabetDeletion

open Filter Topology

namespace Copies

variable (P : Copies)

lemma single (m a : ℕ) :
    P.extra a ≤ (P.lengths m 0).mass (min a m + 1) := by
  apply (P.draw_atom m a).trans
  unfold Experiment.mass
  rw [lengths, Experiment.bind_eval]
  apply Experiment.mono
  intro j
  by_cases h : min a m = j <;> simp [h]

lemma pair (m a b : ℕ) :
    P.extra a * P.extra b ≤ (P.lengths m 1).mass (min (a+b+1) m + 1) := by
  apply (mul_le_mul (P.draw_atom m a) (P.single m b) (P.extra_nn b)
    ((P.draw m).mass_nonneg _)).trans
  rw [mul_comm]
  unfold Experiment.mass
  rw [lengths, Experiment.bind_eval, ← Experiment.mul]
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

theorem overlap (h : P.Confusable) : Overlap P.lengths := by
  obtain ⟨a,b,ha,hb,hc⟩ := h
  have hp := sub_pos.mpr P.survives
  exact ⟨P.extra (a+b+1), P.extra a * P.extra b, div_pos hc hp,
    mul_pos (div_pos ha hp) (div_pos hb hp), fun m =>
      ⟨_,P.single m (a+b+1),P.pair m a b⟩⟩

/-- At fixed copy law the coefficient of log log q / q is universal. -/
theorem capacity_expansion (h : P.Confusable) :
    Tendsto (fun q : ℕ => q * (benchmark q (P.prob 0) - P.capacity q) / log (log q))
      atTop (𝓝 ((1-P.prob 0)^2 / (-log (P.prob 0)))) := by
  apply tendsto_order.mpr
  exact ⟨fun _ hc => necessary_loss P.deletes P.survives (P.overlap h) hc,
    fun _ hc => sufficient_loss P.lengths P.deletes P.survives hc⟩

/-- Every input letter independently produces Poisson λ copies. -/
def poisson {s : ℝ} (hs : 0 < s) : Copies where
  prob k := exp (-s) * (s^k / k.factorial)
  nonneg _ := by positivity
  total := by
    have h := (NormedSpace.expSeries_div_hasSum_exp s).mul_left (exp (-s))
    rw [← Real.exp_eq_exp_ℝ, ← exp_add,neg_add_cancel,exp_zero] at h
    exact h
  deletes := by simp [exp_pos]
  survives := by simpa using hs

theorem poisson_expansion {s : ℝ} (hs : 0 < s) :
    Tendsto (fun q : ℕ =>
        q * (benchmark q (exp (-s)) - (poisson hs).capacity q) / log (log q))
      atTop (𝓝 ((1-exp (-s))^2 / s)) := by
  have h : (poisson hs).Confusable :=
    ⟨0,0,by unfold poisson; dsimp; positivity,
      by unfold poisson; dsimp; positivity, by unfold poisson; dsimp; positivity⟩
  have he : (poisson hs).prob 0 = exp (-s) := by simp [poisson]
  simpa only [he, log_exp, neg_neg] using (poisson hs).capacity_expansion h

end Copies

end

end TruthMines.RepeatChannel
