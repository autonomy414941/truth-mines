module

public import TruthMines.Results.NullFaceAttachment.Past
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Recovery of angular labels without differentiating the angular metric -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open Chart
namespace Sheet

variable {g : Optical} {Y : Chart} {m : Event → Form} {d : Crossing g Y m} {F : Floor d}
  (S : Sheet F) {a b : Event} {s t : ℝ}

lemma tail_mem (hb : b ∈ closedSide S.r) : ∀ᶠ s in 𝓝[<] b.2.2, s ∈ Ico F.b b.2.2 :=
  mem_nhdsLT_iff_exists_Ico_subset.mpr ⟨F.b,S.before hb,subset_rfl⟩

lemma W_opt (hb : b ∈ closedSide S.r) (hs : s ∈ Ico F.b b.2.2) :
    S.W b s ∈ interiorBox := d.hit.source (ray_src (S.earlier hb hs))

lemma W_v (hb : b ∈ closedSide S.r) (hv : b.1 = 0) :
    Tendsto (fun s => (S.W b s).1) (𝓝[<] b.2.2) (𝓝 0) := by
  have he := S.tail_mem hb
  refine tendsto_order.mpr ⟨?_,fun u hu => he.mono fun _ hs =>
    (S.W_opt hb hs).2.1.trans hu⟩
  intro v h
  by_contra! bad
  apply S.labels_out hb hv
  have ht : Tendsto id (𝓝[<] b.2.2) (𝓝 b.2.2) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hy : Tendsto (fun t => (t,(S.Zbar b).2)) (𝓝[<] b.2.2) (𝓝 (S.Zbar b)) := by
    convert ht.prodMk_nhds (tendsto_const_nhds (x := (S.Zbar b).2)) using 2 <;> first | rfl | rw [← S.labels_time hb]
  apply d.target_limit (clip_compact (1/2) v) (clip_sub (by norm_num) h)
    (mem_ball_zero_iff.mpr ((S.labels_size hb).trans_lt F.r_small)) hy
  exact (bad.and_eventually he).mono fun _ hs => ⟨S.earlier hb hs.2,S.W_size hb hs.2,hs.1⟩

lemma W_x (hb : b ∈ closedSide S.r) (hv : b.1 = 0) :
    Tendsto (fun s => (S.W b s).2.1) (𝓝[<] b.2.2) (𝓝 b.2.1) := by
  have ht := (S.W_v hb hv).const_sub b.1 |>.const_mul (3*d.K)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hr : 3*d.K*(b.1-0) < ε^2 := by simpa [hv] using sq_pos_of_pos hε
  filter_upwards [S.tail_mem hb,ht.eventually_lt_const hr] with s hs hl
  rw [dist_comm,dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le ((S.W_angle hb hs).trans_lt hl)

lemma top_inj (ha : a ∈ closedSide S.r) (hb : b ∈ closedSide S.r)
    (hva : a.1 = 0) (hvb : b.1 = 0) (h : S.Zbar a = S.Zbar b) : a = b := by
  have ht : a.2.2 = b.2.2 :=
    (S.labels_time ha).symm.trans ((congrArg Prod.fst h).trans (S.labels_time hb))
  have hl := S.W_x ha hva
  unfold W at hl
  rw [h,ht] at hl
  exact Prod.ext (hva.trans hvb.symm) (Prod.ext (tendsto_nhds_unique hl (S.W_x hb hvb)) ht)

lemma labels_in (ha : a ∈ side S.r) : S.Zbar a ∈ Y.target := by
  rw [S.labels_eq ha]
  exact Y.map_source (S.src ha)

lemma labels_inj : InjOn S.Zbar (closedSide S.r) := by
  intro a ha b hb h
  rcases ha.2.eq_or_lt with hva|hva <;> rcases hb.2.eq_or_lt with hvb|hvb
  · exact S.top_inj ha hb hva hvb h
  · exact False.elim (S.labels_out ha hva (h.symm ▸ S.labels_in ⟨hb.1,hvb⟩))
  · exact False.elim (S.labels_out hb hvb (h ▸ S.labels_in ⟨ha.1,hva⟩))
  have ha' : a ∈ side S.r := ⟨ha.1,hva⟩
  have hb' : b ∈ side S.r := ⟨hb.1,hvb⟩
  rw [S.labels_eq ha',S.labels_eq hb'] at h
  exact (S.inv _ ha').symm.trans
    ((congrArg (mixed Y) (Y.injOn (S.src ha') (S.src hb') h)).trans (S.inv _ hb'))

end Sheet

end TruthMines.Results.NullFaceAttachment
