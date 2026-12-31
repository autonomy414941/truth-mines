module

public import TruthMines.Results.SetAgreement.Space.Marking

/-!
# The team selected by the marks

Once all workers have been processed, the marked actors include a
different fixed actor for every slot. Every other marked factor has
dimension at most one. All factors outside the marked team are vertical.
-/

@[expose] public section

namespace TruthMines.Results.SetAgreement.Space.Marked

open TruthMines.Core.Distributed.ExecutionCells TruthMines.Core.Distributed.ExecutionCells.Space

open Finset Function

variable {P A V S D : Type} [Fintype P] [DecidableEq P] [DecidableEq A] [DecidableEq S]
  {W : Scene P A V S} {M : Protocol P A V S D} {x : Marked P A V S}
  {p i : P} {a : Disk.Place P S}

def crew (x : Marked P A V S) : Finset P := univ.filter fun i => x.tag i ≠ none

def degree (x : Marked P A V S) := x.disk.dim x.crew

omit [DecidableEq P] [DecidableEq A] [DecidableEq S] in
theorem mem_crew : i ∈ x.crew ↔ x.tag i ≠ none := by simp [crew]

omit [DecidableEq P] [DecidableEq A] [DecidableEq S] in
theorem not_crew : i ∉ x.crew ↔ x.tag i = none := by simp [mem_crew]

theorem crew_sub (x : Marked P A V S) (a : Disk.Place P S) :
    (x.cut a).crew ⊆ x.crew :=
  fun _ hi => mem_crew.mpr fun h => mem_crew.mp hi (unmarked h a)

theorem crew_same (x : Marked P A V S) (ha : a.1 ∉ x.crew) :
    (x.cut a).crew = x.crew := by
  refine Subset.antisymm (crew_sub ..) ?_
  intro j hj
  have hn : j ≠ a.1 := fun e => ha (e ▸ hj)
  exact mem_crew.mpr ((tag_away x hn).symm ▸ mem_crew.mp hj)

omit [DecidableEq P] [DecidableEq A] in
theorem Progress.tagged (h : Progress W M W.team x) (hi : i ∈ x.crew) :
    i ∈ W.team ∧ i ∉ W.probe ∧ (x.disk.box i).card ≤ 2 := by
  obtain ⟨q,hq⟩ := Option.ne_none_iff_exists'.mp (mem_crew.mp hi)
  obtain ⟨ha,hb,hc,_⟩ := h.marked _ _ hq
  exact ⟨ha,hb,hc⟩

omit [DecidableEq P] [DecidableEq A] in
theorem Progress.subset (h : Progress W M W.team x) : x.crew ⊆ W.team :=
  fun _ hi => (h.tagged hi).1

omit [DecidableEq P] [DecidableEq A] in
theorem Progress.smaller (h : Progress W M W.team x) (g : W.probe ⊆ W.team)
    (hp : W.probe.Nonempty) : x.crew.card < W.team.card := by
  obtain ⟨p,hp⟩ := hp
  exact card_lt_card ⟨h.subset,fun he => (h.tagged (he (g hp))).2.1 hp⟩

omit [DecidableEq A] in
theorem Progress.bound (h : Progress W M W.team x) :
    x.degree + W.slots.card ≤ x.crew.card := by
  let L := x.crew.filter fun i => (x.disk.box i).card = 1
  have hs : W.slots.card ≤ L.card := by
    choose j s hj hs using fun a ha => h.locked a ha
    -- Choose a slot for each mark by reading its recorded address.
    classical
    let label i := (x.tag i).map Prod.fst
    have hc : W.slots.image some ⊆ L.image label := by
      intro q hq
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hq
      have hm : j a ha ∈ x.crew := mem_crew.mpr (by rw [hj a ha]; simp)
      exact mem_image.mpr ⟨_,mem_filter.mpr ⟨hm,hs a ha⟩,by simp [label,hj a ha]⟩
    have le : (W.slots.image some).card ≤ L.card := (card_le_card hc).trans card_image_le
    rwa [card_image_of_injective _ (fun _ _ h => Option.some.inj h)] at le
  have hc : L ⊆ x.crew := filter_subset ..
  have hd : x.disk.dim L = 0 := by
    exact sum_eq_zero fun j hj => by simp [(mem_filter.mp hj).2]
  have hw : x.disk.dim (x.crew \ L) ≤ (x.crew \ L).card := by
    unfold Disk.dim weight
    have h1 (j) (hj : j ∈ x.crew \ L) : (x.disk.box j).card - 1 = 1 := by
      have := (h.tagged (mem_sdiff.mp hj).1).2.2
      have h2 := card_pos.mpr (h.fit.full j (h.subset (mem_sdiff.mp hj).1))
      have h3 : (x.disk.box j).card ≠ 1 := fun e => (mem_sdiff.mp hj).2
        (mem_filter.mpr ⟨(mem_sdiff.mp hj).1,e⟩)
      omega
    rw [sum_congr rfl (g := fun _ => 1) h1]
    simp
  have he := Disk.dim_union (T := x.crew \ L) (U := L) sdiff_disjoint x.disk
  rw [sdiff_union_of_subset hc,hd] at he
  rw [card_sdiff_of_subset hc] at hw
  have := card_le_card hc
  unfold degree
  omega

end TruthMines.Results.SetAgreement.Space.Marked
