module

public import TruthMines.Results.LargeAlphabetDeletion.Main

/-!
# Isolated swaps and their shortfall

The first occurrence of a letter later in the input allows the two
deletion decisions to be swapped, provided the interior is deleted.
Further occurrences are the only possible source of a shortfall in this
lower estimate.
-/

@[expose] public section

namespace TruthMines.Results.LargeAlphabetDeletion

noncomputable section

open TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real

variable {q n : ℕ} {d : ℝ}

/-- Reward per adjacent equal pair of output symbols. -/
def swapPrice (d : ℝ) : ℝ := 2*d*log 2/(1-d)

lemma swapPrice_pos (hd : 0 < d) (hd' : d < 1) : 0 < swapPrice d :=
  div_pos (mul_pos (by positivity) (log_pos (by norm_num))) (sub_pos.mpr hd')

lemma swapPrice_mul (hd' : d < 1) : (1-d)*swapPrice d = 2*d*log 2 :=
  mul_div_cancel₀ _ (sub_pos.mpr hd').ne'

/-- The expected partition sum in excess of q in the leading term. -/
def tilt (d : ℝ) : ℝ := exp (swapPrice d) - 1

lemma tilt_pos (hd : 0 < d) (hd' : d < 1) : 0 < tilt d :=
  sub_pos.mpr (one_lt_exp_iff.mpr (swapPrice_pos hd hd'))

lemma mix_mono {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : a ≤ u) (hv : b ≤ v) :
    mix a b ≤ mix u v := by
  rcases ha.eq_or_lt with h|h
  · rw [← h, mix_zero_left]
    exact mix_nonneg (ha.trans hu) (hb.trans hv)
  rcases hb.eq_or_lt with h'|h'
  · rw [← h', mix_zero_right]
    exact mix_nonneg (ha.trans hu) (hb.trans hv)
  have hp := h.trans_le hu
  have hq := h'.trans_le hv
  apply (mix_plane ha hb hp hq).trans
  rw [mix_eq]
  exact add_le_add
    (mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr (log_le_log hp (by linarith))))
    (mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr (log_le_log hq (by linarith))))

lemma mix_scale (t a b : ℝ) : mix (t*a) (t*b) = t*mix a b := by
  unfold mix
  rw [← mul_add, phi_mul, phi_mul, phi_mul]
  ring

lemma channel_drop (hd : 0 < d) (hd' : d < 1) (a : Fin q) (x y : Word q) :
    d*channel d x y ≤ channel d (a::x) y := by
  cases y with
  | nil => simp [channel]
  | cons b y =>
    rw [channel]
    exact le_add_of_nonneg_right (ite_nonneg
      (mul_nonneg (sub_nonneg.mpr hd'.le) (channel_nonneg hd hd' _ _)) le_rfl)

lemma loss_skip (hd : 0 < d) (hd' : d < 1) (a b : Fin q) (x : Word q) :
    d*loss d a x ≤ loss d a (b::x) := by
  have hs := sub_pos.mpr hd'
  unfold loss
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := traces q x.length) ?_ ?_)
  · apply sum_le_sum
    intro y _
    rw [← mix_scale]
    apply mix_mono
    · exact mul_nonneg hd.le (mul_nonneg hd.le (channel_nonneg hd hd' _ _))
    · exact mul_nonneg hd.le (mul_nonneg hs.le (channel_nonneg hd hd' _ _))
    · exact mul_le_mul_of_nonneg_left (channel_drop hd hd' b x (a::y)) hd.le
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (channel_drop hd hd' b x y) hs.le
  · intro y hy
    simp only [mem_traces, List.length_cons] at *
    omega
  · intro y _ _
    exact mix_nonneg (mul_nonneg hd.le (channel_nonneg hd hd' _ _))
      (mul_nonneg hs.le (channel_nonneg hd hd' _ _))

/-- The part of the predicted credit that swaps may fail to realize. -/
def shortfall (d : ℝ) (a : Fin q) (x : Word q) : ℝ :=
  max ((1-d)*swapPrice d * prob d a 0 x - loss d a x) 0

lemma shortfall_step (hd : 0 < d) (hd' : d < 1) (a b : Fin q) (x : Word q) :
    shortfall d a (b::x) ≤ d * shortfall d a x +
      if b = a then (1-d)*swapPrice d * prob d a 0 x else 0 := by
  have h0 := mul_nonneg hd.le (show 0 ≤ shortfall d a x from le_max_right _ _)
  rw [shortfall, prob_first]
  split
  · subst b
    have h := loss_repeat hd hd' a x
    rw [bonus] at h
    have hp := mul_nonneg (mul_nonneg (sub_nonneg.mpr hd'.le) (swapPrice_pos hd hd').le)
      (prob_nonneg hd hd' a 0 x)
    apply max_le _ (add_nonneg h0 hp)
    rw [swapPrice_mul hd']
    rw [swapPrice_mul hd'] at hp
    linarith only [h, h0, mul_le_of_le_one_left hp hd'.le]
  rw [add_zero, add_zero]
  have h := mul_le_mul_of_nonneg_left (show (1-d)*swapPrice d * prob d a 0 x - loss d a x ≤
    shortfall d a x from le_max_left _ _) hd.le
  exact max_le (by linarith only [h, loss_skip hd hd' a b x]) h0

/-- Adjacent equal pairs in a trace. -/
def adjacentPairs : Word q → ℝ
  | [] => 0
  | a::y => hit a 0 y + adjacentPairs y

def netRow (d : ℝ) (x : Word q) : ℝ :=
  row d x - swapPrice d * avg d x adjacentPairs

lemma netRow_step (a : Fin q) (x : Word q) :
    netRow d x + noise d - shortfall d a x ≤ netRow d (a::x) := by
  rw [netRow, netRow, row_cons, avg_cons]
  have h : (1-d)*swapPrice d * prob d a 0 x - loss d a x ≤ shortfall d a x := le_max_left _ _
  simp only [adjacentPairs, avg_add, prob] at h ⊢
  linarith

end

end TruthMines.Results.LargeAlphabetDeletion
