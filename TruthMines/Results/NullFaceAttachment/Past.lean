module

public import TruthMines.Results.NullFaceAttachment.Labels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The open vertical segment below every limiting label -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open Chart
namespace Sheet

variable {g : Optical} {Y : Chart} {m : Event → Form} {d : Crossing g Y m} {F : Floor d}
  (S : Sheet F) {a b : Event} {s t : ℝ}

def W (b : Event) := ray Y (S.Zbar b).2

def down (s : ℝ) (p : Event) := ray Y (S.Z p).2 s

lemma past_guard (ha : a ∈ side S.r) (hs : s ∈ Icc F.b a.2.2) :
    ‖S.down s a‖ ≤ 1/2 := by
  rw [← S.t_eq ha] at hs
  exact (F.guard_segment (S.safe ha) hs).1

lemma past_rate (ha : a ∈ side S.r) (hs : s ∈ Icc F.b a.2.2) :
    Rates d.K (S.down s a) (S.q a) (a.2.2-s) := by
  have h := d.rates ((S.line_bottom ha).mono hs.1 le_rfl) hs.2
  rw [S.return_top ha] at h
  exact h

lemma past_short (ha : a ∈ side S.r) (hs : s ∈ Icc F.b a.2.2) :
    (a.2.2-s)^2 ≤ 3*d.K*(a.1 - (S.down s a).1) ∧
    ‖a.2.1 - (S.down s a).2.1‖^2 ≤ 3*d.K*(a.1 - (S.down s a).1) := by
  have h := d.rates_short ((S.line_bottom ha).mono hs.1 le_rfl) hs.2
  rw [S.return_top ha,S.x_eq ha,S.v_eq ha] at h
  exact h

lemma earlier (hb : b ∈ closedSide S.r) (hs : s ∈ Ico F.b b.2.2) :
    (s,(S.Zbar b).2) ∈ Y.target := by
  have := S.neBot hb
  have hY : (s,(S.Zbar b).2) ∈ ball (0:Event) 1 := by
    have h := S.labels_size hb
    rw [mem_ball_zero_iff,Prod.norm_def,max_lt_iff,Real.norm_eq_abs]
    refine ⟨abs_lt.mpr ⟨F.bnd.trans_le hs.1,?_⟩,(norm_snd_le (S.Zbar b)).trans_lt (h.trans_lt F.r_small)⟩
    rw [← S.labels_time hb] at hs
    exact hs.2.trans ((le_abs_self _).trans_lt ((abs_v _).trans_lt (h.trans_lt F.r_small)))
  have hp := d.K_pos
  have hd : 0 < b.2.2 - s := sub_pos.mpr hs.2
  have hk : 0 < 3*d.K := by positivity
  let k := -(((b.2.2-s)/2)^2 / (3*d.K))
  have hn : k < 0 := neg_neg_of_pos (by positivity)
  have hl : Tendsto id (𝓝[side S.r] b) (𝓝 b) := tendsto_id.mono_left nhdsWithin_le_nhds
  refine d.target_limit (clip_compact (1/2) k) (clip_sub (by norm_num) hn)
    hY (tendsto_const_nhds.prodMk_nhds (S.labels hb).snd_nhds) ?_
  apply Eventually.frequently
  filter_upwards [eventually_mem_nhdsWithin,
    hl.snd_nhds.snd_nhds.eventually_const_lt (show (s+b.2.2)/2 < b.2.2 by linarith)]
    with p hp' ht
  have hs' : s ∈ Icc F.b p.2.2 := ⟨hs.1,by change (s+b.2.2)/2 < p.2.2 at ht;linarith⟩
  refine ⟨S.line_bottom hp' s hs',S.past_guard hp' hs',?_⟩
  change (S.down s p).1 ≤ -(_ / (3*d.K))
  rw [le_neg,div_le_iff₀ hk]
  have hsq : ((b.2.2-s)/2)^2 ≤ (p.2.2-s)^2 := by
    have hpt : (s+b.2.2)/2 < p.2.2 := ht
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  linarith only [hsq,(S.past_short hp' hs').1,mul_neg_of_pos_of_neg hk hp'.2]

lemma segment_limit (hb : b ∈ closedSide S.r) (hs : s ∈ Ico F.b b.2.2) :
    Tendsto (S.down s) (𝓝[side S.r] b) (𝓝 (S.W b s)) :=
  (Y.symm.continuousAt (S.earlier hb hs)).tendsto.comp
    (tendsto_const_nhds.prodMk_nhds (S.labels hb).snd_nhds)

lemma eventual_earlier (hs : s ∈ Ico F.b b.2.2) :
    ∀ᶠ p in 𝓝[side S.r] b, p ∈ side S.r ∧ s ∈ Icc F.b p.2.2 := by
  have hl : Tendsto id (𝓝[side S.r] b) (𝓝 b) := tendsto_id.mono_left nhdsWithin_le_nhds
  filter_upwards [eventually_mem_nhdsWithin,hl.snd_nhds.snd_nhds.eventually_const_lt hs.2]
    with p hp ht
  exact ⟨hp,hs.1,ht.le⟩

lemma W_size (hb : b ∈ closedSide S.r) (hs : s ∈ Ico F.b b.2.2) :
    ‖S.W b s‖ ≤ 1/2 := by
  have := S.neBot hb
  exact le_of_tendsto (S.segment_limit hb hs).norm
    ((S.eventual_earlier hs).mono fun _ hp => S.past_guard hp.1 hp.2)

lemma W_angle (hb : b ∈ closedSide S.r) (hs : s ∈ Ico F.b b.2.2) :
    ‖b.2.1 - (S.W b s).2.1‖ ^ 2 ≤ 3*d.K*(b.1 - (S.W b s).1) := by
  have := S.neBot hb
  have hl : Tendsto id (𝓝[side S.r] b) (𝓝 b) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hf := S.segment_limit hb hs
  exact le_of_tendsto_of_tendsto ((hl.snd_nhds.fst_nhds.sub hf.snd_nhds.fst_nhds).norm.pow 2)
    ((hl.fst_nhds.sub hf.fst_nhds).const_mul _)
    ((S.eventual_earlier hs).mono fun _ hp => (S.past_short hp.1 hp.2).2)

end Sheet

end TruthMines.Results.NullFaceAttachment
