module

public import TruthMines.Core.Automata.PermutationWords.Placement.Partition

/-!
# Grouping labels without transitivity

Take a partition into parts with small orbits using the fewest
possible parts. Reserve supports only for nonempty unions of whole
parts. Every union of two or more parts has a large orbit, since
otherwise the parts in it could have been merged.
-/

@[expose] public section

open Finset TruthMines.Core.Automata TruthMines.Core.Automata.PermutationWords TruthMines.Core.Automata.PermutationWords.Placement

namespace TruthMines.Results.OrbitReset

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {P : Automaton Q α}
    {F : Finset Q} {M L : ℕ} {t : Finset (Finset Q)}

private structure SmallParts (P : Automaton Q α) (F : Finset Q) (M : ℕ)
    (t : Finset (Finset Q)) : Prop where
  cover : t.biUnion id = F
  disjoint : (t : Set (Finset Q)).PairwiseDisjoint id
  nonempty : ∀ I ∈ t, I.Nonempty
  small : ∀ I ∈ t, #(orbit P I) ≤ M

private lemma parts_exist (P : Automaton Q α) (F : Finset Q) (h : Fintype.card Q ≤ M) :
    ∃ t, SmallParts P F M t ∧ ∀ u, SmallParts P F M u → #t ≤ #u := by
  let T := F.image (fun x => ({x} : Finset Q))
  have hs : SmallParts P F M T := by
    constructor
    · ext x
      simp [T]
    · intro I hi J hj hne
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp (show I ∈ T from hi)
      obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp (show J ∈ T from hj)
      exact disjoint_singleton.mpr (fun he => hne (by rw [he]))
    · intro I hi
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
      exact singleton_nonempty x
    · intro I hi
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
      exact (singleton_le P x).trans h
  let S : Set ℕ := {a | ∃ t, SmallParts P F M t ∧ #t = a}
  obtain ⟨t,ht,he⟩ := Nat.sInf_mem (show S.Nonempty from ⟨_,T,hs,rfl⟩)
  exact ⟨t,ht,fun u hu => he.trans_le (Nat.sInf_le (show _ ∈ S from ⟨u,hu,rfl⟩))⟩

private def Whole (t : Finset (Finset Q)) (I : Finset Q) :=
  ∀ U ∈ t, Disjoint U I ∨ U ⊆ I

private lemma SmallParts.mem_part (H : SmallParts P F M t) {x : Q} (hx : x ∈ F) :
    ∃ I ∈ t, x ∈ I := mem_biUnion.mp (H.cover.symm ▸ hx)

private lemma SmallParts.merge (H : SmallParts P F M t)
    {I J : Finset Q} (hI : Whole t I) (hJ : Whole t J) (hi : I.Nonempty)
    (hij : I ⊂ J) (hj : J ⊆ F) (ho : #(orbit P J) ≤ M) :
    ∃ u, SmallParts P F M u ∧ #u < #t := by
  classical
  let R := t.filter (fun U => Disjoint U J)
  have he : J.Nonempty := hi.mono hij.1
  refine ⟨insert J R,⟨?_,?_,?_,?_⟩,?_⟩
  · ext x
    rw [mem_biUnion]
    constructor
    · rintro ⟨U,hu,hx⟩
      rcases mem_insert.mp hu with rfl|hu
      · exact hj hx
      rw [← H.cover]
      exact mem_biUnion.mpr ⟨_,(mem_filter.mp hu).1,hx⟩
    intro hx
    by_cases h : x ∈ J
    · exact ⟨J,mem_insert_self ..,h⟩
    obtain ⟨U,hu,hx⟩ := H.mem_part hx
    exact ⟨U,mem_insert_of_mem (mem_filter.mpr ⟨hu,
      (hJ U hu).resolve_right (fun hs => h (hs hx))⟩),hx⟩
  · intro U hu V hv hne
    change Disjoint U V
    rcases mem_insert.mp hu with rfl|hu <;> rcases mem_insert.mp hv with rfl|hv
    · exact (hne rfl).elim
    · exact (mem_filter.mp hv).2.symm
    · exact (mem_filter.mp hu).2
    exact H.disjoint (mem_filter.mp hu).1 (mem_filter.mp hv).1 hne
  · intro U hu
    rcases mem_insert.mp hu with rfl|hu
    · exact he
    exact H.nonempty _ (mem_filter.mp hu).1
  · intro U hu
    rcases mem_insert.mp hu with rfl|hu
    · exact ho
    exact H.small _ (mem_filter.mp hu).1
  · obtain ⟨x,hx⟩ := hi
    obtain ⟨y,hy,hy'⟩ := exists_of_ssubset hij
    obtain ⟨U,hu,hxu⟩ := H.mem_part (hj (hij.1 hx))
    obtain ⟨V,hv,hyv⟩ := H.mem_part (hj hy)
    have hne : V ≠ U := by
      rintro rfl
      exact hy' (((hI V hv).resolve_left (fun hn => disjoint_left.mp hn hxu hx)) hyv)
    have hu' : U ∉ R := fun h => disjoint_left.mp (mem_filter.mp h).2 hxu (hij.1 hx)
    have hv' : V ∉ R := fun h => disjoint_left.mp (mem_filter.mp h).2 hyv hy
    have hs : insert U R ⊂ t :=
      ⟨insert_subset_iff.mpr ⟨hu,filter_subset ..⟩,fun h => hv' ((mem_insert.mp (h hv)).resolve_left hne)⟩
    have hl := card_lt_card hs
    rw [card_insert_of_notMem hu'] at hl
    exact (card_insert_le ..).trans_lt hl

theorem group_labels (P : Automaton Q α) (F : Finset Q) (h : Fintype.card Q ≤ M)
    (gap : ∀ I ⊆ F, #(orbit P I) ≤ L → #(orbit P I) ≤ M) :
    ∃ t s, Groups P F t s M L := by
  classical
  obtain ⟨t,H,hmin⟩ := parts_exist P F h
  let s := F.powerset.filter fun I => I.Nonempty ∧ Whole t I
  have mem (I : Finset Q) : I ∈ s ↔ I ⊆ F ∧ I.Nonempty ∧ Whole t I := by simp [s]
  refine ⟨t,s,H.cover,H.disjoint,?_,filter_subset ..,H.small,?_,?_⟩
  · intro I hi
    refine (mem _).mpr ⟨?_,H.nonempty _ hi,?_⟩
    · rw [← H.cover]
      exact fun _ hx => mem_biUnion.mpr ⟨I,hi,hx⟩
    intro J hj
    by_cases hn : J = I
    · exact Or.inr hn.subset
    exact Or.inl (H.disjoint hj hi hn)
  · intro I hi J hj
    obtain ⟨hu,hne,hI⟩ := (mem I).mp hi
    obtain ⟨hv,_,hJ⟩ := (mem J).mp hj
    refine (mem _).mpr ⟨union_subset hu hv,hne.mono subset_union_left,fun U hU => ?_⟩
    rcases hI U hU with h₁|h₁
    · rcases hJ U hU with h₂|h₂
      · exact Or.inl (disjoint_union_right.mpr ⟨h₁,h₂⟩)
      exact Or.inr (h₂.trans subset_union_right)
    exact Or.inr (h₁.trans subset_union_left)
  intro I hi J hj hij
  obtain ⟨_,hne,hI⟩ := (mem I).mp hi
  obtain ⟨hv,_,hJ⟩ := (mem J).mp hj
  by_contra! hle
  obtain ⟨u,hu,hl⟩ := H.merge hI hJ hne hij hv (gap _ hv hle)
  exact hl.not_ge (hmin _ hu)

end TruthMines.Results.OrbitReset
