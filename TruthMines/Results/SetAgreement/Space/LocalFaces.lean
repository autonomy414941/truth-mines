module

public import TruthMines.Results.SetAgreement.Space.Local

/-!
# Restriction and faces of a marked cell

An inner cut can drop a mark, in which case that coordinate is now
outside the smaller team. An exterior cut is vertical and leaves the
restricted cell exactly unchanged.
-/

@[expose] public section

namespace TruthMines.Results.SetAgreement.Space.Marked

open TruthMines.Core.Distributed.ExecutionCells TruthMines.Core.Distributed.ExecutionCells.Space

open Finset Function

variable {P A V S D : Type} [Fintype P] [DecidableEq P] [DecidableEq A] [DecidableEq S]
  {W B : Scene P A V S} {M : Protocol P A V S D} {x y : Marked P A V S}
  {p i : P} {a : Disk.Place P S} {R : Finset P}

theorem Context.cut (h : Context W B M x) (g : B.Good M) (ha : a ∈ x.disk.cuts B.team) :
    Context W B M (x.cut a) := by
  refine ⟨h.fit.cut g ha,h.slots,h.floor,h.cap,(crew_sub ..).trans h.sub,
    fun _ hi => h.ordinary _ (crew_sub _ _ hi),?_⟩
  intro j hj hn
  by_cases e : j = a.1
  · rw [e,cut_disk,Disk.cut_self]
  have hu : j ∉ x.crew := fun he => hn (mem_crew.mpr fun ht =>
    mem_crew.mp he ((tag_away _ e).symm.trans ht))
  rw [cut_disk,Disk.cut_other e,h.idle _ hj hu,Post.trim_none]

theorem Context.inner (h : Context W B M x) :
    Context W (localScene W M x.core) M x.core :=
  ⟨h.root,rfl,rfl,rfl,Subset.rfl,fun _ _ => notMem_empty _,fun _ hi he => (he hi).elim⟩

theorem lower_degree (ha : a ∈ x.disk.cuts x.crew) : (x.cut a).degree < x.degree := by
  have he := Disk.dim_union (T := x.crew \ (x.cut a).crew) (U := (x.cut a).crew)
    sdiff_disjoint (x.cut a).disk
  rw [sdiff_union_of_subset (crew_sub ..),cut_disk] at he
  have := Disk.dim_cut ha
  unfold degree
  rw [cut_disk]
  omega

theorem core_cut (h : a.1 ∈ x.crew) :
    (x.core.cut a).core = (x.cut a).core := by
  have he : (x.core.cut a).crew = (x.cut a).crew := rfl
  have hd : (x.core.cut a).disk.restrict (x.cut a).crew =
      (x.cut a).disk.restrict (x.cut a).crew :=
    Disk.restrict_eq (Disk.cut_mem (a := a) (x := x.core.disk) (y := x.disk) rfl (core_same h))
      (fun _ hi => Disk.same_cut (core_same h) (core_same (crew_sub _ _ hi)))
  exact congrArg (fun d => Marked.mk d (x.cut a).tag) hd

theorem Context.exterior (h : Context W B M x) (ha : a ∈ x.disk.cuts (B.team \ x.crew)) :
    (x.cut a).core = x.core := by
  obtain ⟨hi,hn⟩ := mem_sdiff.mp (Disk.mem_cuts.mp ha).1
  have hv := h.idle _ hi hn
  have ht : (x.cut a).tag = x.tag := by
    funext j
    by_cases e : j = a.1
    · subst j
      exact (unmarked (not_crew.mp hn) a).trans (not_crew.mp hn).symm
    exact tag_away _ e
  have hh : (x.cut a).disk.mem = x.disk.mem := by simp [Disk.cut,Disk.hit,hv]
  have hd : (x.cut a).disk.restrict x.crew = x.disk.restrict x.crew :=
    Disk.restrict_eq hh fun _ hj => Disk.cut_idle hv (fun e => hn (e ▸ hj))
  unfold core
  rw [crew_same _ hn,ht,hd]

theorem Context.restore (h : Context W B M x) (g : B.Good M) (ha : a ∈ x.disk.cuts x.crew)
    (z : Disk P A V S) :
    Disk.graft x.crew x.disk
      (Disk.graft (x.core.cut a).crew (x.core.cut a).disk z) =
    Disk.graft (x.cut a).crew (x.cut a).disk z := by
  apply Disk.ext_same
  · rfl
  intro j
  have hj : (x.core.cut a).crew = (x.cut a).crew := rfl
  rw [hj]
  by_cases he : j ∈ x.crew
  · apply (Disk.graft_in he _ _).trans
    by_cases hn : j ∈ (x.cut a).crew
    · exact (Disk.graft_in hn _ _).trans (Disk.graft_in hn _ _).symm
    exact ((Disk.graft_out hn _ _).trans
      (Disk.same_cut (core_same (Disk.mem_cuts.mp ha).1) (core_same he))).trans
      (Disk.graft_out hn _ _).symm
  have hn : j ∉ (x.cut a).crew := fun hj => he (crew_sub _ _ hj)
  exact ((Disk.graft_out he _ _).trans (RegisterDisk.cut_outside g h.fit h.sub h.idle ha he).symm).trans
    (Disk.graft_out hn _ _).symm

theorem Context.level (h : Context W B M x) (g : B.Good M) {z : Disk P A V S}
    (hz : (localScene W M x.core).Level M (x.core.degree + 1) z) :
    B.Level M (x.disk.dim B.team + 1) (Disk.graft x.crew x.disk z) := by
  refine ⟨h.graft g hz.1,?_⟩
  have hw : z.dim x.crew ≤ x.core.degree + 1 := hz.2
  rw [core_degree] at hw
  have he := Disk.dim_union (T := B.team \ x.crew) (U := x.crew) sdiff_disjoint x.disk
  rw [sdiff_union_of_subset h.sub] at he
  rw [Disk.dim_graft h.sub]
  unfold degree at hw
  omega

theorem Context.stop (h : Context W B M x) (hi : i ∈ x.crew) (s : S) :
    (localScene W M x.core).Stop M i s ↔ B.Stop M i s := by
  have hp := h.ordinary _ hi
  simp [Scene.Stop,Scene.Allow,localScene,hp,h.slots]

theorem Context.dead_in (h : Context W B M x) {z : Disk P A V S}
    (hd : (localScene W M x.core).Dead M z) :
    B.Dead M (Disk.graft x.crew x.disk z) := by
  obtain ⟨i,hi,s,hs,he⟩ := hd
  exact ⟨i,h.sub hi,s,(Disk.graft_in hi _ _).1.trans hs,(h.stop hi _).mp he⟩

theorem Context.dead_out (h : Context W B M x) (hd : B.Dead M x.disk) :
    (localScene W M x.core).Dead M x.core.disk ∨
      ∀ z, B.Dead M (Disk.graft x.crew x.disk z) := by
  obtain ⟨i,hi,s,hs,he⟩ := hd
  by_cases hm : i ∈ x.crew
  · exact .inl ⟨i,hm,s,(core_same hm).1.trans hs,(h.stop hm _).mpr he⟩
  exact .inr fun z => ⟨i,hi,s,(Disk.graft_out hm _ _).1.trans hs,he⟩

end TruthMines.Results.SetAgreement.Space.Marked
