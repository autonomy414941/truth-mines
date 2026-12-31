module

public import TruthMines.Results.Interference.Faces

/-!
# A deletion and a split

After deleting i and choosing an initial segment A there is exactly
one place for i in the corresponding split before deletion. It belongs
to the left block if it is below some member of A and to the right
block otherwise.
-/

@[expose] public section

namespace TruthMines.Results.Interference

open Finset Function
open TruthMines.Core.Distributed.ExecutionCells.Space (Ch)

namespace Batch

variable {E X : Type} [DecidableEq E] {r : E → E → Prop} {p : Prop}
  {a b s : Finset E} {i j : E}

variable [IsStrictOrder E r]

private theorem left_insert (hi : i ∈ loose r p s) (ha : a ∈ cuts r p (s.erase i))
    (h : Below r i a) :
    insert i a ∈ cuts r p s ∧ i ∈ loose r False (insert i a) := by
  obtain ⟨sub,na,la,g⟩ := mem_cuts.mp ha
  have si := (mem_loose.mp hi).1
  refine ⟨mem_cuts.mpr ⟨insert_subset si (sub.trans (erase_subset ..)),insert_nonempty ..,?_,?_⟩,
    mem_loose.mpr ⟨mem_insert_self ..,.inr (h.mono (subset_insert ..))⟩⟩
  · rintro j hj ⟨k,hk,hjk⟩
    by_cases ne : j = i
    · exact mem_insert.mpr (.inl ne)
    apply mem_insert_of_mem
    apply la j (mem_erase.mpr ⟨ne,hj⟩)
    rcases mem_insert.mp hk with rfl | hk
    · obtain ⟨l,hl,e⟩ := h
      exact ⟨l,hl,trans_of r hjk e⟩
    exact ⟨k,hk,hjk⟩
  rwa [sdiff_insert,← erase_sdiff_comm]

theorem diff_left (hi : i ∈ a) :
    s.erase i \ a.erase i = s \ a := by
  ext j
  simp only [mem_sdiff,mem_erase]
  by_cases e : j = i
  · subst j; simp [hi]
  simp [e]

private theorem left_erase (ha : a ∈ cuts r p s) (hi : i ∈ loose r False a) :
    (i ∈ loose r p s ∧ a.erase i ∈ cuts r p (s.erase i)) ∧ Below r i (a.erase i) := by
  obtain ⟨sub,_,la,g⟩ := mem_cuts.mp ha
  obtain ⟨ia,he⟩ := mem_loose.mp hi
  have h := he.resolve_left id
  refine ⟨⟨mem_loose.mpr ⟨sub ia,.inr (h.mono sub)⟩,mem_cuts.mpr
    ⟨erase_subset_erase i sub,remains hi,?_,by rwa [diff_left ia]⟩⟩,?_⟩
  · intro j hj e
    obtain ⟨ne,hj⟩ := mem_erase.mp hj
    exact mem_erase.mpr ⟨ne,la j hj (e.mono (erase_subset ..))⟩
  obtain ⟨j,hj,e⟩ := h
  exact ⟨j,mem_erase.mpr ⟨fun eq => irrefl i (eq ▸ e : r i i),hj⟩,e⟩

omit [IsStrictOrder E r] in
private theorem right_insert (hi : i ∈ loose r p s) (ha : a ∈ cuts r p (s.erase i))
    (h : ¬ Below r i a) :
    a ∈ cuts r p s ∧ i ∈ loose r p (s \ a) := by
  obtain ⟨sub,na,la,_⟩ := mem_cuts.mp ha
  obtain ⟨si,e⟩ := mem_loose.mp hi
  obtain ⟨sub,ia⟩ := subset_erase.mp sub
  have k := mem_sdiff.mpr ⟨si,ia⟩
  refine ⟨mem_cuts.mpr ⟨sub,na,?_,.inr ⟨i,k⟩⟩,mem_loose.mpr ⟨k,e.imp_right ?_⟩⟩
  · exact fun j hj b => la j (mem_erase.mpr ⟨fun eq => h (eq ▸ b),hj⟩) b
  rintro ⟨j,hj,e⟩
  exact ⟨j,mem_sdiff.mpr ⟨hj,fun hj' => h ⟨j,hj',e⟩⟩,e⟩

private theorem right_erase (ha : a ∈ cuts r p s) (hi : i ∈ loose r p (s \ a)) :
    (i ∈ loose r p s ∧ a ∈ cuts r p (s.erase i)) ∧ ¬ Below r i a := by
  obtain ⟨sub,na,la,_⟩ := mem_cuts.mp ha
  obtain ⟨ia,e⟩ := mem_loose.mp hi
  obtain ⟨si,h⟩ := mem_sdiff.mp ia
  refine ⟨⟨mem_loose.mpr ⟨si,e.imp_right (·.mono sdiff_subset)⟩,mem_cuts.mpr
    ⟨subset_erase.mpr ⟨sub,h⟩,na,fun j hj => la j (mem_erase.mp hj).2,?_⟩⟩,fun b => h (la i si b)⟩
  rw [erase_sdiff_comm]
  exact e.imp_right fun h' => remains (r := r) (mem_loose.mpr ⟨ia,.inr h'⟩)

theorem mixed (r : E → E → Prop) [IsStrictOrder E r] (p : Prop) (s : Finset E)
    (F : Finset E → Finset E → Ch X) :
    (∑ i ∈ loose r p s, ∑ a ∈ cuts r p (s.erase i), F a (s.erase i \ a)) =
    (∑ a ∈ cuts r p s, ∑ i ∈ loose r False a, F (a.erase i) (s \ a)) +
    ∑ a ∈ cuts r p s, ∑ i ∈ loose r p (s \ a), F a ((s \ a).erase i) := by
  classical
  rw [sum_sigma',sum_sigma',sum_sigma']
  rw [← sum_filter_add_sum_filter_not _ (fun x => Below r x.1 x.2)]
  apply congrArg₂ (· + ·)
  · refine sum_bij' (fun x _ => ⟨insert x.1 x.2,x.1⟩) (fun y _ => ⟨y.2,y.1.erase y.2⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hx,h⟩ := mem_filter.mp hx
      exact mem_sigma.mpr (left_insert (mem_sigma.mp hx).1 (mem_sigma.mp hx).2 h)
    · intro y hy
      obtain ⟨hh,h⟩ := left_erase (mem_sigma.mp hy).1 (mem_sigma.mp hy).2
      exact mem_filter.mpr ⟨mem_sigma.mpr hh,h⟩
    · rintro ⟨i,a⟩ hx
      have h : i ∉ a := (subset_erase.mp (mem_cuts.mp
        (mem_sigma.mp (mem_filter.mp hx).1).2).1).2
      simp only [erase_insert h]
    · rintro ⟨a,i⟩ hy
      have h : i ∈ a := (mem_loose.mp (mem_sigma.mp hy).2).1
      simp only [insert_erase h]
    · rintro ⟨i,a⟩ hx
      have h : i ∉ a := (subset_erase.mp (mem_cuts.mp
        (mem_sigma.mp (mem_filter.mp hx).1).2).1).2
      simp only [erase_insert h,sdiff_insert,erase_sdiff_comm]
  · refine sum_bij' (fun x _ => ⟨x.2,x.1⟩) (fun y _ => ⟨y.2,y.1⟩)
      ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) ?_
    · intro x hx
      obtain ⟨hx,h⟩ := mem_filter.mp hx
      exact mem_sigma.mpr (right_insert (mem_sigma.mp hx).1 (mem_sigma.mp hx).2 h)
    · intro y hy
      obtain ⟨hh,h⟩ := right_erase (mem_sigma.mp hy).1 (mem_sigma.mp hy).2
      exact mem_filter.mpr ⟨mem_sigma.mpr hh,h⟩
    · intro x _
      simp only [erase_sdiff_comm]

end Batch

end TruthMines.Results.Interference
