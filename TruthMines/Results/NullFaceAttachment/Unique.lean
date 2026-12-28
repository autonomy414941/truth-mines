module

public import TruthMines.Results.NullFaceAttachment.Return
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # All mixed approaches give the vertical u limit -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open Chart
namespace Sheet

variable {g : Optical} {Y : Chart} {m : Event → Form} {d : Crossing g Y m} {F : Floor d}
  (S : Sheet F) {a b : Event} {s t : ℝ}

lemma approach_below (hb : b ∈ closedSide S.r) {x : ℝ} (hx : x < S.last b) :
    ∀ᶠ p in 𝓝[side S.r] b, x < S.u p := by
  obtain ⟨s,hs,h⟩ := ((S.tail_mem hb).and ((S.W_u hb).eventually_const_lt hx)).exists
  have hu := (S.segment_limit hb hs).snd_nhds.snd_nhds.eventually_const_lt h
  filter_upwards [S.eventual_earlier hs,hu] with p hp h'
  exact h'.trans_le (S.past_rate hp.1 hp.2).u

lemma approach_cost (hb : b ∈ closedSide S.r) (hv : b.1 = 0)
    (hs : s ∈ Ico F.b b.2.2) :
    d.K * action (mixed Y (S.W b s)) b ≤ (b.1-(S.W b s).1) *
      (d.K * ((0-(S.W b s).1) + d.K*((0-(S.W b s).1) +
        (S.last b-(S.W b s).2.2)) + d.K*(S.last b-(S.W b s).2.2))) := by
  have h := S.W_sharp hb hv hs
  have he : time Y (S.W b s) = s := congrArg Prod.fst (ray_image (S.earlier hb hs))
  have h1 := h.angle
  have h2 := h.time
  unfold apex at h1 h2
  simp only [action,mixed,hv,he]
  linarith only [mul_le_mul_of_nonneg_left h1 d.K_pos.le,mul_le_mul_of_nonneg_left h2 d.K_pos.le]

lemma cheap_start (hb : b ∈ closedSide (S.r/2)) (hv : b.1 = 0)
    {x : ℝ} (hx : S.last b < x) :
    ∃ a ∈ side S.r, a.1 < b.1 ∧ d.K * action a b < (b.1-a.1) * (x - S.u a) := by
  have hc := S.wider hb
  have hw := (S.W_v hc hv).const_sub 0
  have hu := (S.W_u hc).const_sub (S.last b)
  have hd := ((hw.add ((hw.add hu).const_mul d.K)).add (hu.const_mul d.K)).const_mul d.K
  have hp := (S.W_u hc).const_sub x
  have ht := hd.eventually_lt hp (by simp [hx])
  obtain ⟨s,⟨hs,hs',he⟩,ht⟩ := (((S.tail_mem hc).and (S.W_return hb hv)).and ht).exists
  have h := (S.W_opt hc hs).2.1.trans_eq hv.symm
  refine ⟨mixed Y (S.W b s),hs',h,?_⟩
  unfold u
  rw [he]
  exact (S.approach_cost hc hv hs).trans_lt
    (mul_lt_mul_of_pos_left ht (sub_pos.mpr h))

lemma approach_above (hb : b ∈ closedSide (S.r/2)) (hv : b.1 = 0)
    {x : ℝ} (hx : S.last b < x) :
    ∀ᶠ p in 𝓝[side S.r] b, S.u p < x := by
  obtain ⟨a,ha,hv',hk⟩ := S.cheap_start hb hv hx
  have ht : Tendsto id (𝓝[side S.r] b) (𝓝 b) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hl := ((action_cont a).continuousAt.tendsto.comp ht).const_mul d.K
  have hr := (ht.fst_nhds.sub_const a.1).mul_const (x - S.u a)
  filter_upwards [eventually_mem_nhdsWithin,ht.fst_nhds.eventually_const_lt hv',
    hl.eventually_lt hr hk] with p hp hvp he
  have h : S.u p - S.u a < x - S.u a :=
    lt_of_mul_lt_mul_left ((S.estimate ha hp).trans_lt he) (sub_nonneg.mpr hvp.le)
  linarith only [h]

lemma approach (hb : b ∈ closedSide (S.r/2)) (hv : b.1 = 0) :
    Tendsto S.u (𝓝[side S.r] b) (𝓝 (S.last b)) :=
  tendsto_order.mpr ⟨fun _ => S.approach_below (S.wider hb),fun _ => S.approach_above hb hv⟩

end Sheet

end TruthMines.Results.NullFaceAttachment
