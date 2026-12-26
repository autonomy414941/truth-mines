module

public import TruthMines.Results.NullFaceAttachment.Disc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A lower bound for the missing coordinate -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open Chart

namespace Floor

variable {g : Optical} {Y : Chart} {m : Event → Form} {d : Crossing g Y m}
  (F : Floor d) {p : Event}

lemma safe_closed (hr : p ∈ F.room) (h : p ∈ closure F.safe) : p ∈ F.safe := by
  refine ⟨hr,?_⟩
  intro t ht
  rcases ht.2.eq_or_lt with he|he
  · rw [he,Prod.mk.eta]
    exact Y.map_source hr.1
  have hv := (d.hit.source hr.1).2.1
  have hY := (Y.continuousAt hr.1).tendsto
  refine d.target_limit (clip_compact (1/2) (p.1/2)) (clip_sub (by norm_num) (by linarith))
    (F.straight hr ht) (tendsto_const_nhds.prodMk_nhds hY.snd_nhds) ?_
  have hi : ∀ᶠ q : Event in 𝓝 p, q.1 < p.1 / 2 :=
    continuousAt_fst.tendsto.eventually_lt_const (by linarith)
  apply (((mem_closure_iff_frequently.mp h).and_eventually hi).and_eventually
    (hY.fst_nhds.eventually_const_lt he)).mono
  rintro q ⟨⟨hq,hqv⟩,hqt⟩
  have ht' : t ∈ Icc F.b (Y q).1 := ⟨ht.1,hqt.le⟩
  have hs := F.guard_segment hq ht'
  exact ⟨hq.2 t ht', hs.1, hs.2.1.trans hqv.le⟩

lemma stays {A : Set Event} (h : IsPreconnected A) (hr : A ⊆ F.room)
    (h0 : (A ∩ F.safe).Nonempty) : A ⊆ F.safe :=
  h.subset_of_closure_inter_subset F.safe_open h0
    (fun _ h => F.safe_closed (hr h.2) h.1)

lemma central_safe {t : ℝ} (ht : t ∈ Ico F.b 0)
    (hi : ray Y 0 t ∈ F.room) : ray Y 0 t ∈ F.safe := by
  refine ⟨hi,?_⟩
  rw [ray_image (show (t, (0 : Space)) ∈ Y.target from F.center t ht)]
  intro s hs
  exact F.center s ⟨hs.1,hs.2.trans_lt ht.2⟩

/-- Uniform earlier vertical access persists along any connected family of
points that stays in the small room. This protects lifts from escaping
through the lower u-face without imposing global hyperbolicity. -/
lemma barrier {A : Set Event} (h : IsPreconnected A) (hr : A ⊆ F.room)
    (h0 : (A ∩ F.safe).Nonempty) (hp : p ∈ A) : -(1/8) < p.2.2 :=
  F.lower (F.stays h hr h0 hp)

end Floor

end TruthMines.Results.NullFaceAttachment
