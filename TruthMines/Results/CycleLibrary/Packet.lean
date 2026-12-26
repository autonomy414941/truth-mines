module

public import TruthMines.Results.CycleLibrary.Early

/-!
# All possible first names at one source page
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

variable {I R V : Type} {S : Set ℕ} {b k m : ℕ} {e : Test b} {i : I} {p q : Reader}
  {l : List Reader} {d : Hue}
variable {x : OpeningPlay S I R V} {t : Reader → Pt}

theorem Last.fork (h : Last b x t) (hs : Sound b x k) (e : Test b) :
    Fork markers e.watchers (request x e) t := by
  refine ⟨e.crowd,?_,?_,h.diff,?_⟩
  · intro p hp
    obtain ⟨c,f,hf⟩ := pending h.closed hp
    simp [request,appendCode,hf]
  · intro p hp q v g hg
    obtain ⟨c,f,hf⟩ := pending h.closed hp
    simp only [request,appendCode,hf,Tree.bind_ask] at hg
    have eq := (Tree.ask.inj hg).1
    subst c; exact (hs.plain [] (.nil _) p hp _ _ _ hf).elim
  · intro p hp q hq ne
    obtain ⟨c,f,hf⟩ := pending h.closed hp
    obtain ⟨d,g,hg⟩ := pending h.closed hq
    unfold request; rw [append_step hf,append_step hg]
    exact (h.step p hp).dist (h.step q hq) ne e

theorem Last.opens (hb : 0 < b) (h : Last b x t) (hs : Sound b x k) :
    ∃ (i : I) (a : Reader → Name), Set.InjOn a ↑markers ∧ Nonempty (Opening markers x i a) := by
  let e := Test.standard hb 0
  have hh := h.fork hs e
  have hy : (request x e).Bound k := hs.queries [] (.nil _) _
  obtain ⟨i,a,⟨o⟩⟩ := hh.opens hy
  have ready (p : Reader) : ∃ f, p ∈ markers → x.pc p = .ask (.use i (.job (.mark (a p)))) f := by
    by_cases hp : p ∈ markers
    · obtain ⟨c,f,hf⟩ := pending h.closed hp
      have hh := o.ready p hp
      simp only [request,appendCode,hf,Tree.bind_ask] at hh
      have eq := (Tree.ask.inj hh).1
      subst c; exact ⟨_,fun _ => hf⟩
    · exact ⟨fun _ => x.pc p,fun h => (hp h).elim⟩
  choose f hf using ready
  exact ⟨i,a,o.inj hh hy,⟨⟨o.fresh,f,hf⟩⟩⟩

def live {D : Type} (x : Run Reader S I R V D) (i : I) (a : Name) (c : Book) (s : Trials) :=
  put x i (.live a Set.univ c s)

theorem packet (hb : 0 < b) (h : Last b x t) (hs : Sound b x k) :
    ∃ (y : OpeningPlay S I R V) (i : I) (f : Name → Pt),
      (∃ a b, f a ≠ f b) ∧ ∀ a, Sound b (live y i a ∅ ∅) k ∧ Early b (live y i a ∅ ∅) (f a) := by
  obtain ⟨i,a,hi,⟨o⟩⟩ := h.opens hb hs
  have full : markers.image a = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [card_image_of_injOn hi,card_univ,marker_count])
  have he : a '' (↑markers : Set Reader) = Set.univ := by rw [←coe_image,full,coe_univ]
  choose r hr using fun z => (show ∃ p ∈ markers, a p = z from
    mem_image.mp (full.symm ▸ mem_univ z))
  let y := o.partialCode ↑markers
  refine ⟨y,i,t ∘ r,?_,?_⟩
  · obtain ⟨p,hp,q,hq,ne⟩ := h.diff
    refine ⟨a p,a q,?_⟩
    have er (j) (hj : j ∈ markers) := hi (hr (a j)).1 hj (hr (a j)).2
    simpa only [comp_apply,er p hp,er q hq] using ne
  · intro z
    obtain ⟨l,hl,e⟩ := o.all (hr z).1
    simp only [Opening.atSet,Opening.stage,ite_eq_left hi,he,(hr z).2] at e
    unfold live y; rw [←e]
    exact ⟨(hs.next (hr z).1).run hl,(h.step _ (hr z).1).run hl⟩

end TruthMines.Results.CycleLibrary
