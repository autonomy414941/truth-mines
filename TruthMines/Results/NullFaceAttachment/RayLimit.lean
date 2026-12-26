module

public import TruthMines.Results.NullFaceAttachment.Recover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Sharp endpoint bounds on the limiting vertical -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open Chart
namespace Sheet

variable {g : Optical} {Y : Chart} {m : Event → Form} {d : Crossing g Y m} {F : Floor d}
  (S : Sheet F) {a b : Event} {s t : ℝ}

def ends (b : Event) :=
  (fun s => (S.W b s).2.2) '' Ico F.b b.2.2

def last (b : Event) := sSup (S.ends b)

lemma W_rates (hb : b ∈ closedSide S.r) (hs : s ∈ Ico F.b b.2.2)
    (ht : t ∈ Ico s b.2.2) : Rates d.K (S.W b s) (S.W b t) (t-s) :=
  d.rates (fun _ hu => S.earlier hb ⟨hs.1.trans hu.1,hu.2.trans_lt ht.2⟩) ht.1

lemma W_u (hb : b ∈ closedSide S.r) :
    Tendsto (fun s => (S.W b s).2.2) (𝓝[<] b.2.2) (𝓝 (S.last b)) := by
  have hn : (S.ends b).Nonempty := (nonempty_Ico.mpr (S.before hb)).image _
  have hu : BddAbove (S.ends b) := by
    refine ⟨1/2,?_⟩
    rintro _ ⟨s,hs,rfl⟩
    exact (le_abs_self _).trans ((abs_u _).trans (S.W_size hb hs))
  refine tendsto_order.mpr ⟨?_,fun _ h => (S.tail_mem hb).mono fun s hs =>
    (le_csSup hu (mem_image_of_mem _ hs)).trans_lt h⟩
  intro x hx
  obtain ⟨_,⟨s,hs,rfl⟩,h⟩ := exists_lt_of_lt_csSup hn hx
  filter_upwards [Ioo_mem_nhdsLT hs.2] with t ht
  exact h.trans_le (S.W_rates hb hs ⟨ht.1.le,ht.2⟩).u

def apex (b : Event) : Event := (0,b.2.1,S.last b)

lemma W_limit (hb : b ∈ closedSide S.r) (hv : b.1 = 0) :
    Tendsto (S.W b) (𝓝[<] b.2.2) (𝓝 (S.apex b)) :=
  (S.W_v hb hv).prodMk_nhds ((S.W_x hb hv).prodMk_nhds (S.W_u hb))

lemma W_mixed (hb : b ∈ closedSide S.r) (hv : b.1 = 0) :
    Tendsto (mixed Y ∘ S.W b) (𝓝[<] b.2.2) (𝓝 b) := by
  have ht : Tendsto id (𝓝[<] b.2.2) (𝓝 b.2.2) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h : Tendsto (fun s => (S.W b s).1) (𝓝[<] b.2.2) (𝓝 b.1) := by
    rw [hv]
    exact S.W_v hb hv
  apply (h.prodMk_nhds ((S.W_x hb hv).prodMk_nhds ht)).congr'
  filter_upwards [S.tail_mem hb] with s hs
  unfold mixed time W
  rw [comp_apply,ray_image (S.earlier hb hs)]
  rfl

/-- Retain the small factor Δu when passing to the limiting vertical.
The coarser square-root bound would lose uniqueness of the u limit. -/
lemma W_sharp (hb : b ∈ closedSide S.r) (hv : b.1 = 0) (hs : s ∈ Ico F.b b.2.2) :
    Rates d.K (S.W b s) (S.apex b) (b.2.2-s) := by
  have hl := S.W_limit hb hv
  have ht : Tendsto id (𝓝[<] b.2.2) (𝓝 b.2.2) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h : ∀ᶠ t in 𝓝[<] b.2.2, Rates d.K (S.W b s) (S.W b t) (t-s) := by
    filter_upwards [Ioo_mem_nhdsLT hs.2] with t ht'
    exact S.W_rates hb hs ⟨ht'.1.le,ht'.2⟩
  have hx := hl.snd_nhds.fst_nhds.sub_const (S.W b s).2.1
  have hw := hl.fst_nhds.sub_const (S.W b s).1
  have hu := hl.snd_nhds.snd_nhds.sub_const (S.W b s).2.2
  exact ⟨ge_of_tendsto hl.fst_nhds (h.mono fun _ hi => hi.v),
    ge_of_tendsto hl.snd_nhds.snd_nhds (h.mono fun _ hi => hi.u),
    le_of_tendsto_of_tendsto ((ht.sub_const s).pow 2) ((hw.const_mul d.K).mul hu)
      (h.mono fun _ hi => hi.time),
    le_of_tendsto_of_tendsto (hx.norm.pow 2) ((hw.const_mul d.K).mul (hw.add hu))
      (h.mono fun _ hi => hi.angle)⟩

end Sheet

end TruthMines.Results.NullFaceAttachment
