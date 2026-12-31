module

public import TruthMines.Core.Distributed.ExecutionCells.Chains
public import Mathlib.Data.Finset.Powerset

/-!
# Splitting ordered sets of simultaneous events

A completed batch has degree one less than its size. It can split
at any nonempty proper lower ideal, or lose any nonmaximal event.
A pending batch (the parameter `p` is true) has a formal last element
above every event, omitted from the representation. Consequently it can
also split off its entire set of events or lose any event.
-/

@[expose] public section

namespace TruthMines.Results.Interference

open Finset Function
open TruthMines.Core.Distributed.ExecutionCells.Space (Ch cancel)

namespace Batch

variable {E X : Type} [DecidableEq E] {r : E → E → Prop} {p : Prop}
  {a b s : Finset E} {i j : E}

def Below (r : E → E → Prop) (i : E) (s : Finset E) :=
  ∃ j ∈ s, r i j

def Lower (r : E → E → Prop) (s a : Finset E) :=
  ∀ i ∈ s, Below r i a → i ∈ a

noncomputable def loose (r : E → E → Prop) (p : Prop) (s : Finset E) : Finset E := by
  classical
  exact s.filter fun i => p ∨ Below r i s

noncomputable def cuts (r : E → E → Prop) (p : Prop) (s : Finset E) : Finset (Finset E) := by
  classical
  exact s.powerset.filter fun a => a.Nonempty ∧ Lower r s a ∧ (p ∨ (s \ a).Nonempty)

omit [DecidableEq E] in
theorem mem_loose : i ∈ loose r p s ↔ i ∈ s ∧ (p ∨ Below r i s) := by
  classical
  exact mem_filter

theorem mem_cuts :
    a ∈ cuts r p s ↔ a ⊆ s ∧ a.Nonempty ∧ Lower r s a ∧ (p ∨ (s \ a).Nonempty) := by
  classical
  simp only [cuts,mem_filter,mem_powerset]

omit [DecidableEq E] in
theorem loose_pending (r : E → E → Prop) (s : Finset E) : loose r True s = s := by
  ext
  simp [mem_loose]

omit [DecidableEq E] in
theorem Below.mono (h : Below r i a) (sub : a ⊆ b) : Below r i b := by
  obtain ⟨j,hj,e⟩ := h
  exact ⟨j,sub hj,e⟩

variable [IsStrictOrder E r]

theorem remains (h : i ∈ loose r False s) : (s.erase i).Nonempty := by
  obtain ⟨j,hj,e⟩ := (mem_loose.mp h).2.resolve_left id
  exact ⟨j,mem_erase.mpr ⟨fun eq => irrefl i (eq ▸ e : r i i),hj⟩⟩

private theorem reverse (hi : i ∈ loose r p s) (hj : j ∈ loose r p (s.erase i)) :
    j ∈ loose r p s ∧ i ∈ loose r p (s.erase j) := by
  obtain ⟨hi,g⟩ := mem_loose.mp hi
  obtain ⟨hj,h⟩ := mem_loose.mp hj
  obtain ⟨ne,hj⟩ := mem_erase.mp hj
  refine ⟨mem_loose.mpr ⟨hj,h.imp_right (·.mono (erase_subset ..))⟩,
    mem_loose.mpr ⟨mem_erase.mpr ⟨ne.symm,hi⟩,?_⟩⟩
  by_cases hp : p
  · exact .inl hp
  obtain ⟨k,hk,hik⟩ := g.resolve_left hp
  right
  by_cases e : k = j
  · subst k
    obtain ⟨l,hl,hjl⟩ := h.resolve_left hp
    exact ⟨l,mem_erase.mpr ⟨fun he => irrefl j (he ▸ hjl : r j j),
      (mem_erase.mp hl).2⟩,trans_of r hik hjl⟩
  exact ⟨k,mem_erase.mpr ⟨e,hk⟩,hik⟩

theorem lose_twice (r : E → E → Prop) [IsStrictOrder E r] (p : Prop) (s : Finset E)
    (F : Finset E → Ch X) :
    ∑ i ∈ loose r p s, ∑ j ∈ loose r p (s.erase i), F ((s.erase i).erase j) = 0 := by
  rw [sum_sigma']
  refine sum_involution (fun x _ => ⟨x.2,x.1⟩) ?_ ?_ ?_ ?_
  · intro x _
    simp only [erase_right_comm (s := s) (a := x.1) (b := x.2), cancel]
  · rintro ⟨i,j⟩ hx _ he
    have eq : j = i := congrArg Sigma.fst he
    exact (mem_erase.mp (mem_loose.mp (mem_sigma.mp hx).2).1).1 eq
  · intro x hx
    exact mem_sigma.mpr (reverse (mem_sigma.mp hx).1 (mem_sigma.mp hx).2)
  · intros; rfl

omit [IsStrictOrder E r] in
private theorem refine_left (hu : b ∈ cuts r p s) (ha : a ∈ cuts r False b) :
    a ∈ cuts r p s ∧ b \ a ∈ cuts r p (s \ a) := by
  obtain ⟨bs,_,lb,rest⟩ := mem_cuts.mp hu
  obtain ⟨ab,na,la,h⟩ := mem_cuts.mp ha
  have nb := h.resolve_left id
  have incl : b \ a ⊆ s \ a := sdiff_subset_sdiff bs (Subset.refl _)
  refine ⟨mem_cuts.mpr ⟨ab.trans bs,na,?_,.inr (nb.mono incl)⟩,
    mem_cuts.mpr ⟨incl,nb,?_,rest.imp_right (fun g => g.mono ?_)⟩⟩
  · exact fun i hi e => la i (lb i hi (e.mono ab)) e
  · intro i hi e
    obtain ⟨his,hia⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨lb i his (e.mono sdiff_subset),hia⟩
  intro i hi
  obtain ⟨his,hib⟩ := mem_sdiff.mp hi
  exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨his,fun h => hib (ab h)⟩,
    fun h => hib (mem_sdiff.mp h).1⟩

omit [IsStrictOrder E r] in
private theorem refine_right (ha : a ∈ cuts r p s) (hb : b ∈ cuts r p (s \ a)) :
    a ∪ b ∈ cuts r p s ∧ a ∈ cuts r False (a ∪ b) := by
  obtain ⟨as',na,la,_⟩ := mem_cuts.mp ha
  obtain ⟨bs,nb,lb,rest⟩ := mem_cuts.mp hb
  have us := union_subset as' (bs.trans sdiff_subset)
  refine ⟨mem_cuts.mpr ⟨us,na.mono subset_union_left,?_,?_⟩,
    mem_cuts.mpr ⟨subset_union_left,na,fun i hi => la i (us hi),.inr (nb.mono ?_)⟩⟩
  · rintro i hi ⟨j,hj,hij⟩
    by_cases h : i ∈ a
    · exact mem_union_left _ h
    rcases mem_union.mp hj with hj | hj
    · exact (h (la _ hi ⟨j,hj,hij⟩)).elim
    exact mem_union_right _ (lb i (mem_sdiff.mpr ⟨hi,h⟩) ⟨j,hj,hij⟩)
  · apply rest.imp_right
    intro g
    apply g.mono
    intro i hi
    simp only [mem_sdiff,mem_union] at *
    tauto
  exact fun i hi => mem_sdiff.mpr ⟨mem_union_right _ hi,(mem_sdiff.mp (bs hi)).2⟩

theorem split_twice (r : E → E → Prop) (p : Prop) (s : Finset E)
    (F : Finset E → Finset E → Finset E → Ch X) :
    (∑ u ∈ cuts r p s, ∑ a ∈ cuts r False u, F a (u \ a) (s \ u)) =
    ∑ a ∈ cuts r p s, ∑ b ∈ cuts r p (s \ a), F a b ((s \ a) \ b) := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun x _ => ⟨x.2,x.1 \ x.2⟩) (fun y _ => ⟨y.1 ∪ y.2,y.1⟩)
    (fun _ hx => mem_sigma.mpr (refine_left (mem_sigma.mp hx).1 (mem_sigma.mp hx).2))
    (fun _ hy => mem_sigma.mpr (refine_right (mem_sigma.mp hy).1 (mem_sigma.mp hy).2))
    ?_ ?_ ?_
  · rintro ⟨u,a⟩ h
    have sub : a ⊆ u := (mem_cuts.mp (mem_sigma.mp h).2).1
    simp only [union_sdiff_of_subset sub]
  · rintro ⟨a,b⟩ h
    have sub : b ⊆ s \ a := (mem_cuts.mp (mem_sigma.mp h).2).1
    have eq : (a ∪ b) \ a = b := by
      ext i
      simp only [mem_sdiff,mem_union]
      exact ⟨fun e => e.1.resolve_left e.2,fun e => ⟨.inr e,(mem_sdiff.mp (sub e)).2⟩⟩
    simp only [eq]
  · rintro ⟨u,a⟩ h
    have sub : a ⊆ u := (mem_cuts.mp (mem_sigma.mp h).2).1
    have he : s \ u = (s \ a) \ (u \ a) := by
      ext i
      simp only [mem_sdiff]
      have h := @sub i
      tauto
    exact congrArg (F a (u \ a)) he

end Batch

end TruthMines.Results.Interference
