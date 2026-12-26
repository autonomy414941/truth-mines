module

public import TruthMines.Results.HyperDeck.Statement
public import TruthMines.Results.HyperDeck.Degree
public import TruthMines.Results.HyperTrace.Visible

/-!
# Transporting a pattern to positions inside a card

An ordered subarray is represented by selecting the retained positions
in increasing order. Restricting again selects positions within that
ordered list, preserving both the cardinality and the order of every
pattern it contains.
-/

@[expose] public section

namespace TruthMines.Results.HyperDeck

noncomputable section

open Finset Real

variable {i j : ℕ} {I J A : Mask}
open MatrixTrace (entry entry_range)

@[simp] lemma mem_ord : i ∈ ord A ↔ i ∈ A := mem_sort _

@[simp] lemma length_ord : (ord A).length = A.card := length_sort _

lemma ord_range (n : ℕ) : ord (range n) = List.range n := sort_range _

def chooseWithin (A I : Mask) := I.image (entry (ord A))

lemma increasing (hi : i ∈ range A.card) (hj : j ∈ range A.card) (h : i < j) :
    entry (ord A) i < entry (ord A) j := by
  have hi' : i < (ord A).length := by simpa using hi
  have hj' : j < (ord A).length := by simpa using hj
  rw [entry,entry,List.getElem?_eq_getElem hi',List.getElem?_eq_getElem hj']
  exact (sortedLT_sort A).getElem_lt_getElem_of_lt h

lemma inj_pos (A : Mask) : Set.InjOn (entry (ord A)) (range A.card : Finset ℕ) := by
  intro i hi j hj he
  rcases lt_trichotomy i j with h|h|h
  · exact ((increasing hi hj h).ne he).elim
  · exact h
  exact ((increasing hj hi h).ne he.symm).elim

lemma ord_choose (hi : I ⊆ range A.card) :
    ord (chooseWithin A I) = (ord I).map (entry (ord A)) := by
  apply (sortedLT_sort _).eq_of_mem_iff
  · rw [List.sortedLT_iff_pairwise,List.pairwise_map]
    exact (List.sortedLT_iff_pairwise.mp (sortedLT_sort I)).imp_of_mem
      (fun hi' hj' => increasing (hi (mem_ord.mp hi')) (hi (mem_ord.mp hj')))
  intro i
  simp [chooseWithin]

lemma choose_all (A : Mask) : chooseWithin A (range A.card) = A := by
  have hh := ord_choose (A := A) (Finset.Subset.refl _)
  rw [ord_range,show List.range A.card = List.range (ord A).length by simp,entry_range] at hh
  ext i
  rw [← mem_ord,hh,mem_ord]

lemma choose_sub (hi : I ⊆ range A.card) : chooseWithin A I ⊆ A :=
  (image_mono (f := entry (ord A)) hi).trans (choose_all A).le

lemma reindex (hJ : J ⊆ A) :
    ∃ T ⊆ range A.card, T.card = J.card ∧
      ∀ I ⊆ range A.card, J ⊆ chooseWithin A I ↔ T ⊆ I := by
  have hh := mem_powerset.mpr hJ
  rw [← choose_all A,chooseWithin,powerset_image] at hh
  obtain ⟨T,ht,rfl⟩ := mem_image.mp hh
  have ht' := mem_powerset.mp ht
  refine ⟨T,ht',(card_image_of_injOn ((inj_pos A).mono ht')).symm,fun I hi => ⟨?_,fun h => image_mono _ h⟩⟩
  intro h i hi'
  obtain ⟨j,hj,he⟩ := mem_image.mp (h (mem_image_of_mem _ hi'))
  exact (inj_pos A (hi hj) (ht' hi') he) ▸ hj

end

end TruthMines.Results.HyperDeck
