module

public import TruthMines.Results.TransitiveReset.Gap

/-!
# Grouping labels in maximal small orbits

At the gap, the maximal subsets with small orbits partition the
given set of labels. We start with one cost per part and reserve
all proper supersets of parts for exceptional penalties.
-/

@[expose] public section

open Finset TruthMines.Core.Automata

namespace TruthMines.Results.TransitiveReset

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {F : Finset Q} {r K B D a : ℕ}

structure Groups (A : Automaton Q α) (F : Finset Q) (t s : Finset (Finset Q))
    (M L : ℕ) : Prop where
  cover : t.biUnion id = F
  disjoint : (t : Set (Finset Q)).PairwiseDisjoint id
  sub : t ⊆ s
  within : s ⊆ F.powerset
  small : ∀ I ∈ t, #(orbit A I) ≤ M
  family : Family A s L

lemma singleton_le (A : Automaton Q α) (x : Q) :
    #(orbit A {x}) ≤ Fintype.card Q := by
  let f := fun y : Q => ({y} : Finset Q)
  have he : orbit A {x} ⊆ univ.image f := by
    intro I hI
    obtain ⟨w,rfl⟩ := mem_orbit.mp hI
    exact Finset.mem_image.mpr ⟨A.eval x w,mem_univ _,by simp [f,Automaton.image]⟩
  exact (card_le_card he).trans (card_image_le.trans (card_univ.le))

theorem groups [Nonempty Q] (G : Permutes A) (hc : A.IsStronglyConnected)
    (hr : #F ≤ r) (ha : 0 < a)
    (hg : ∀ I ⊆ F, #(orbit A I) ≤ Fintype.card Q * step r K B D a →
      #(orbit A I) ≤ Fintype.card Q * a) :
    ∃ t s, Groups A F t s (Fintype.card Q * a)
      (Fintype.card Q * step r K B D a) := by
  classical
  let V := F.powerset.filter fun I => #(orbit A I) ≤ Fintype.card Q * a
  let t := V.filter fun I => ∀ J ∈ V, I ⊆ J → J = I
  let s := F.powerset.filter fun J => ∃ I ∈ t, I ⊆ J
  have mv (I) : I ∈ V ↔ I ⊆ F ∧ #(orbit A I) ≤ Fintype.card Q * a := by simp [V]
  have lt' (I) (hi : I ∈ t) := (mv _).mp (mem_filter.mp hi).1
  have ms (J) : J ∈ s ↔ J ⊆ F ∧ ∃ I ∈ t, I ⊆ J := by simp [s]
  refine ⟨t,s,?_,?_,?_,filter_subset ..,fun I hi => (lt' I hi).2,?_,?_⟩
  · ext x
    rw [mem_biUnion]
    constructor
    · rintro ⟨I,hi,hx⟩
      exact (lt' I hi).1 hx
    intro hx
    let W := V.filter fun I => x ∈ I
    have hw : W.Nonempty := by
      refine ⟨{x},mem_filter.mpr ⟨(mv _).mpr ⟨singleton_subset_iff.mpr hx,?_⟩,
        mem_singleton_self _⟩⟩
      exact (singleton_le A x).trans (Nat.le_mul_of_pos_right _ ha)
    obtain ⟨I,hi,hmax⟩ := W.exists_max_image card hw
    obtain ⟨hI,hx⟩ := mem_filter.mp hi
    refine ⟨I,mem_filter.mpr ⟨hI,?_⟩,hx⟩
    exact fun J hj hs => (eq_of_subset_of_card_le hs
      (hmax _ (mem_filter.mpr ⟨hj,hs hx⟩))).symm
  · intro I hi J hj hne
    change Disjoint I J
    by_contra hn
    obtain ⟨hI,hI'⟩ := lt' I hi
    obtain ⟨hJ,hJ'⟩ := lt' J hj
    have hu : I ∪ J ∈ V := (mv _).mpr ⟨union_subset hI hJ,
      G.union_small hc hr hg hI hJ (not_disjoint_iff_nonempty_inter.mp hn) hI' hJ'⟩
    exact hne (((mem_filter.mp hi).2 _ hu subset_union_left).symm.trans
      ((mem_filter.mp hj).2 _ hu subset_union_right))
  · exact fun I hi => (ms _).mpr ⟨(lt' I hi).1,I,hi,Subset.refl _⟩
  · intro I hi J hj
    obtain ⟨hI,U,hU,hu⟩ := (ms I).mp hi
    exact (ms _).mpr ⟨union_subset hI ((ms J).mp hj).1,U,hU,hu.trans subset_union_left⟩
  intro I hi J hj his
  obtain ⟨_,U,hU,hu⟩ := (ms I).mp hi
  have hJ := ((ms J).mp hj).1
  by_contra! h
  have he : J = U := (mem_filter.mp hU).2 _ ((mv J).mpr ⟨hJ,hg _ hJ h⟩)
    (hu.trans his.1)
  exact his.2 (he ▸ hu)

end TruthMines.Results.TransitiveReset
