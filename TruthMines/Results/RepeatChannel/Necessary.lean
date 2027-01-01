module

public import TruthMines.Results.RepeatChannel.Scale

/-!
# A necessary loss for every overlapping repetition law
-/

@[expose] public section

namespace TruthMines.Results.RepeatChannel

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real LargeAlphabetDeletion

open Filter Topology

variable {d δ r t B A c : ℝ} {R : Family}

lemma choose_prices (hd : 0 < d) (hd' : d < 1) (hc : c < (1-d)^2 / (-log d)) :
    ∃ A B : ℝ, 0 < A ∧ A < (1-d)/(-log d) ∧ 0 ≤ B ∧ c < (1-d)*saving B*A := by
  have hp := sub_pos.mpr hd'
  have hf := neg_pos.mpr (log_neg hd hd')
  have he : c / (1-d) < (1-d)/(-log d) := by
    rw [div_lt_iff₀ hp, div_mul_eq_mul_div, ← sq]
    exact hc
  obtain ⟨A,hA,hA'⟩ := exists_between (max_lt (div_pos hp hf) he)
  have ha := (le_max_left _ _).trans_lt hA
  have ht := (div_lt_iff₀ hp).mp ((le_max_right _ _).trans_lt hA)
  have lim : Tendsto (fun B : ℝ => (1-d)*saving B*A) atTop (𝓝 ((1-d)*A)) := by
    simpa [saving] using
      (((tendsto_const_nhds (x := (1:ℝ))).sub tendsto_exp_neg_atTop_nhds_zero).const_mul
        (1-d)).mul_const A
  rw [mul_comm] at ht
  obtain ⟨B,hB,h⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (lim.eventually (lt_mem_nhds ht))).exists
  exact ⟨A,B,ha,hA',hB,h⟩

/-- The gap below the full-mask benchmark, rescaled by q/log log q. -/
def scaledLoss (R : Family) (hd : 0 < d) (hd' : d < 1) (q : ℕ) :=
  q * (benchmark q d - repeatCapacity q R hd hd') / depth q

lemma ceiling_gap (_hd : 0 < d) (hd' : d < 1)
    (hB : 0 ≤ B) (hc : c < (1-d)*saving B*A) (t : ℝ) :
    ∀ᶠ q : ℕ in atTop, c <
      q * (benchmark q d - ceilingRate q (width A q) d B t) / depth q := by
  have hz := sub_pos.mpr hc
  have hp := sub_pos.mpr hd'
  have h := depth_growth.eventually (eventually_gt_atTop
    (((1-d)*saving B + (1-d)*spread t + 3)/((1-d)*saving B*A-c)))
  filter_upwards [h,depth_pos,eventually_ge_atTop 2] with q hq hq' hq2
  have ht := (div_lt_iff₀ hz).mp hq
  have hw : A*depth q < (width A q : ℝ) + 1 := Nat.lt_floor_add_one _
  have hw' := mul_le_mul_of_nonneg_left hw.le (mul_nonneg hp.le (saving_bounds hB).1)
  have he : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  rw [lt_div_iff₀ hq']
  have hu : q * (benchmark q d - ceilingRate q (width A q) d B t) =
      (1-d)*saving B*(width A q : ℝ) - (1-d)*spread t - 3 := by
    unfold benchmark ceilingRate noise phi fee
    field_simp
    ring
  rw [hu]
  linarith only [ht, hw']

theorem necessary_loss (hd : 0 < d) (hd' : d < 1) (h : Overlap R)
    (hc : c < (1-d)^2 / (-log d)) :
    ∀ᶠ q : ℕ in atTop, c < scaledLoss R hd hd' q := by
  obtain ⟨δ,hδ,hδ',hk⟩ := discounted_cost h
  obtain ⟨A,B,ha,ha',hB,he⟩ := choose_prices hd hd' hc
  obtain ⟨r,t,hp⟩ := prices_eventually hd hd' hδ hδ' hB ha ha'
  filter_upwards [hk,hp,ceiling_gap hd hd' hB he t,depth_pos] with q hq H hl hz
  have hu := converse (V := R) hd hd' H (hq H.alphabet)
  apply hl.trans_le
  unfold scaledLoss
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hu _) (Nat.cast_nonneg q)) hz.le

end

end TruthMines.Results.RepeatChannel
