module

public import TruthMines.Results.NullFaceAttachment.Separate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # An entire closed half-box of original points is covered -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open Chart
namespace Sheet

variable {g : Optical} {Y : Chart} {m : Event → Form} {d : Crossing g Y m} {F : Floor d}
  (S : Sheet F) {a b : Event} {s t : ℝ}

lemma level_mem (ha : a ∈ closedSide (S.r/2)) (ht : |t| ≤ S.r/2) :
    level t a ∈ closedSide (S.r/2) :=
  ⟨(norm_iff _).mpr ⟨(abs_v a).trans ha.1,(norm_x a).trans ha.1,ht⟩,ha.2⟩

lemma shift_limit (ht : |t| ≤ S.r/2) :
    Tendsto (S.height ∘ level t) (𝓝[closedSide (S.r/2)] 0) (𝓝 (S.height (level t 0))) :=
  (S.height_cont _ (S.level_mem S.small_zero ht)).comp
    (level_cont t).continuousWithinAt (fun _ ha => S.level_mem ha ht)

lemma covers_near :
    ∀ᶠ p : Event in 𝓝[closedSide (S.r/2)] 0, p ∈ S.P '' closedSide (S.r/2) := by
  let r := S.r/2
  have hr : 0 < r := half_pos S.hr.1
  have ht : |r| ≤ S.r/2 := (abs_of_pos hr).le
  have hs : |-r| ≤ S.r/2 := by rwa [abs_neg]
  have h1 : S.height (level (-r) 0) < S.height 0 :=
    S.height_mono (S.level_mem S.small_zero hs) S.small_zero (neg_lt_zero.mpr hr)
  have h2 : S.height 0 < S.height (level r 0) :=
    S.height_mono S.small_zero (S.level_mem S.small_zero ht) hr
  rw [S.height_zero] at h1 h2
  have hp : Tendsto (fun p : Event => p.2.2) (𝓝[closedSide r] 0) (𝓝 0) :=
    (continuous_snd.snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [eventually_mem_nhdsWithin,(S.shift_limit hs).eventually_lt hp h1,
    hp.eventually_lt (S.shift_limit ht) h2] with p hm h1' h2'
  let f := fun w => level w p
  have hf : Continuous f := by unfold f level;fun_prop
  have hi : MapsTo f (Icc (-r) r) (closedSide r) :=
    fun _ hw => S.level_mem hm (abs_le.mpr hw)
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (neg_le_self hr.le)
    (S.height_cont.comp hf.continuousOn hi) (show p.2.2 ∈ Icc _ _ from ⟨h1'.le,h2'.le⟩)
  exact ⟨f t,hi ht,Prod.ext rfl (Prod.ext rfl he)⟩

lemma covers :
    ∃ r ∈ Ioo (0:ℝ) 1, closedSide r ⊆ S.P '' closedSide (S.r/2) := by
  obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhdsWithin_iff.mp S.covers_near
  let r := min (δ/2) (S.r/2)
  have hr : 0 < r := lt_min (half_pos hδ) (half_pos S.hr.1)
  have hs : r ≤ S.r/2 := min_le_right _ _
  have hu : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  refine ⟨r,⟨hr,hs.trans_lt (by linarith [S.hr.2])⟩,fun p hp => ?_⟩
  exact hh ⟨mem_ball_zero_iff.mpr (hp.1.trans_lt hu),hp.1.trans hs,hp.2⟩

def invP := invFunOn S.P (closedSide (S.r/2))

lemma invP_cont : ContinuousOn S.invP (S.P '' closedSide (S.r/2)) := by
  intro y hy
  obtain ⟨hm,he⟩ := invFunOn_pos hy
  rw [ContinuousWithinAt]
  apply tendsto_def.mpr
  intro O ho
  obtain ⟨U,hU,hopen,hh⟩ := _root_.mem_nhds_iff.mp ho
  have hy' : y ∉ S.P '' (closedSide (S.r/2) \ U) := by
    rintro ⟨p,hp,hp'⟩
    have hx : S.invP y = p := S.P_inj hm hp.1 (he.trans hp'.symm)
    exact hp.2 (hx ▸ hh)
  have hc := ((closed_compact (S.r/2)).diff hopen).image_of_continuousOn
    (S.P_cont.mono sdiff_subset)
  filter_upwards [eventually_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (hc.isClosed.isOpen_compl.mem_nhds hy')] with x hx hx'
  apply hU
  by_contra hn
  exact hx' ⟨S.invP x,⟨invFunOn_mem hx,hn⟩,invFunOn_eq hx⟩

end Sheet

end TruthMines.Results.NullFaceAttachment
