module

public import TruthMines.Results.NullFaceAttachment.Vertical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Two local consequences of the Hausdorff overlap condition -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open Chart

variable {g : Optical} {Y : Chart} {m : Event → Form}

def clip (r s : ℝ) : Set Event := {p | ‖p‖ ≤ r ∧ p.1 ≤ s}

lemma clip_compact (r s : ℝ) : IsCompact (clip r s) := by
  rw [show clip r s = closedBall 0 r ∩ {p : Event | p.1 ≤ s} by
    ext p; simp [clip]]
  exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_fst continuous_const)

lemma clip_sub {r s : ℝ} (hr : r < 1) (hs : s < 0) : clip r s ⊆ interiorBox :=
  fun p hp => (interior_iff p).mpr ⟨hp.1.trans_lt hr,hp.2.trans_lt hs⟩

/-- A compact subregion of the transition. -/
def pieces (Y : Chart) (A : Set Event) (r : ℝ) :=
  {p ∈ A | p ∈ Y.source ∧ ‖Y p‖ ≤ r}

namespace Crossing

variable (d : Crossing g Y m) {A : Set Event} {r : ℝ}
include d

lemma pieces_compact (hA : IsCompact A) (ha : A ⊆ interiorBox) (hr : r < 1) :
    IsCompact (pieces Y A r) := by
  let G := {z : Event × Event | z.1 ∈ Y.source ∧ Y z.1 = z.2}
  let B := (A ×ˢ closedBall (0 : Event) r) ∩ closure G
  have hb : IsCompact B :=
    (hA.prod (isCompact_closedBall _ _)).inter_right isClosed_closure
  suffices Prod.fst '' B = pieces Y A r from this ▸ hb.image continuous_fst
  ext p
  constructor
  · rintro ⟨⟨x,y⟩, ⟨⟨hx,hy⟩,hg⟩,rfl⟩
    change x ∈ A at hx
    have hy' : ‖y‖ ≤ r := by simpa using (show y ∈ closedBall (0 : Event) r from hy)
    obtain ⟨hs,he⟩ := d.hit.graph _ (ha hx) y
      (mem_ball_zero_iff.mpr (hy'.trans_lt hr)) hg
    exact ⟨hx,hs,he.symm ▸ hy'⟩
  · rintro ⟨ha',hs,hr'⟩
    exact ⟨(p,Y p),⟨⟨ha',mem_closedBall_zero_iff.mpr hr'⟩,
      subset_closure (s := G) ⟨hs,rfl⟩⟩,rfl⟩

/-- Relative properness on the source side of the chart transition. -/
lemma target_limit {α : Type*} {l : Filter α} {f : α → Event} {y : Event}
    (hA : IsCompact A) (ha : A ⊆ interiorBox) (hy : y ∈ ball (0 : Event) 1)
    (hf : Tendsto f l (𝓝 y))
    (h : ∃ᶠ i in l, f i ∈ Y.target ∧ Y.symm (f i) ∈ A) : y ∈ Y.target := by
  obtain ⟨r,hr,hr'⟩ := exists_between (mem_ball_zero_iff.mp hy)
  have hc := d.pieces_compact hA ha hr'
  have hi : IsCompact (Y '' pieces Y A r) :=
    hc.image_of_continuousOn (Y.continuousOn.mono (fun _ hp => hp.2.1))
  have h1 := h.and_eventually (hf.norm.eventually (gt_mem_nhds hr))
  have h2 : y ∈ closure (Y '' pieces Y A r) := by
    apply mem_closure_iff_frequently.mpr
    apply hf.frequently
    refine h1.mono ?_
    rintro i ⟨⟨hi',ha'⟩,hr''⟩
    exact ⟨Y.symm (f i),⟨ha',Y.map_target hi', by rw [Y.right_inv hi'];exact hr''.le⟩,
      Y.right_inv hi'⟩
  obtain ⟨p,hp,rfl⟩ := hi.isClosed.closure_subset h2
  exact Y.map_source hp.2.1

end Crossing

lemma line.near {z : Space} {a b : ℝ} (hl : line Y z a b) (hab : a ≤ b) :
    ∀ᶠ y : Event in 𝓝 (b,z), line Y y.2 a y.1 := by
  have hs : Icc a b ×ˢ {z} ⊆ Y.target := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    have hz : x = z := hx
    exact hz.symm ▸ hl t ht
  obtain ⟨A,D,hA,hD,ha,hz,hAD⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton Y.open_target hs
  have ha' := hA.mem_nhds (ha (right_mem_Icc.mpr hab))
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp ha'
  filter_upwards [prod_mem_nhds (ball_mem_nhds b hr)
    (hD.mem_nhds (mem_of_mem_of_subset (mem_singleton z) hz))] with y hy
  intro t ht
  refine hAD ⟨?_,hy.2⟩
  rcases le_total t b with hb|hb
  · exact ha ⟨ht.1,hb⟩
  apply hr'
  rw [mem_ball, Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hb)]
  have hm := hy.1
  rw [mem_ball,Real.dist_eq] at hm
  linarith [ht.2, (abs_lt.mp hm).2]

end TruthMines.Results.NullFaceAttachment
