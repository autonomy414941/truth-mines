module

public import TruthMines.Results.FourRendezvous.Deadlines

/-!
# Changes of co-presence

Partition the states by which short words have them in their image.
Strict refinements account for at most `n` exceptional times. For
two triples with the same pair, the two remaining states stay in
the same class until at least the earlier deadline.
-/

@[expose] public section

open Finset TruthMines.Core.Automata
open TruthMines.Results.TripleRendezvous.Pricing
open scoped Classical

namespace TruthMines.Results.FourRendezvous.Cover

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {M j k : ℕ} {x y z p : Q} {w : List α}

def signature (A : Automaton Q α) (j : ℕ) (x : Q) : Set (List α) :=
  {w | w.length < j ∧ x ∈ A.image univ w}

noncomputable def parts (A : Automaton Q α) (j : ℕ) :=
  univ.image (signature A j)

private lemma refine_parts (h : j ≤ k) :
    (parts A k).image (fun s => s ∩ {w | w.length < j}) = parts A j := by
  unfold parts
  rw [Finset.image_image]
  apply Finset.image_congr
  intro x _
  ext w
  simp only [Function.comp_apply,signature,Set.mem_inter_iff,Set.mem_ofPred_eq]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h' => ⟨⟨h'.1.trans_le h,h'.2⟩,h'.1⟩⟩

private lemma parts_mono (h : j ≤ k) : #(parts A j) ≤ #(parts A k) := by
  rw [← refine_parts h]
  exact card_image_le

noncomputable def splits (A : Automaton Q α) (B : ℕ) :=
  (range B).filter fun j => #(parts A j) < #(parts A (j+1))

lemma splits_bound {B : ℕ} : #(splits A B) ≤ Fintype.card Q := by
  have hb (i : ℕ) : #(parts A i) ≤ Fintype.card Q := card_image_le.trans (card_univ.le)
  rw [← card_range (Fintype.card Q)]
  apply card_le_card_of_injOn (fun i => #(parts A i))
  · exact fun i hi => mem_range.mpr ((mem_filter.mp hi).2.trans_le (hb _))
  · intro i hi l hl he
    rcases lt_trichotomy i l with h|h|h
    · exact (((mem_filter.mp hi).2.trans_le (parts_mono h)).ne he).elim
    · exact h
    · exact (((mem_filter.mp hl).2.trans_le (parts_mono h)).ne he.symm).elim

lemma splits_of_separation {B : ℕ} (hj : j < B)
    (h : ∀ r : List α, r.length < j → (z ∈ A.image univ r ↔ p ∈ A.image univ r))
    (hw : w.length = j)
    (hs : ¬ (z ∈ A.image univ w ↔ p ∈ A.image univ w)) : j ∈ splits A B := by
  refine mem_filter.mpr ⟨mem_range.mpr hj,?_⟩
  have hj' : j ≤ j+1 := Nat.le_succ _
  suffices hh : ¬ #(parts A j) = #(parts A (j+1)) from
    lt_of_le_of_ne (parts_mono hj') hh
  intro he
  rw [← refine_parts hj'] at he
  have hi := card_image_iff.mp he
  have heq : signature A (j+1) z = signature A (j+1) p := by
    refine hi (Finset.mem_image_of_mem _ (mem_univ z))
      (Finset.mem_image_of_mem _ (mem_univ p)) ?_
    ext r
    simp only [Set.mem_inter_iff,signature,Set.mem_ofPred_eq]
    exact ⟨fun hr => ⟨⟨hr.1.1,(h r hr.2).mp hr.1.2⟩,hr.2⟩,
      fun hr => ⟨⟨hr.1.1,(h r hr.2).mpr hr.1.2⟩,hr.2⟩⟩
  apply hs
  simpa [signature,hw] using Set.ext_iff.mp heq w

lemma pull_triple_subset (A : Automaton Q α) (w : List α) (x y z : Q) :
    A.preimage {x,y} w ⊆ A.preimage {x,y,z} w := by
  intro a ha
  simp only [Automaton.mem_preimage,mem_insert,mem_singleton] at *
  tauto

lemma pull_triple_eq (h : z ∉ A.image univ w) (x y : Q) :
    A.preimage {x,y,z} w = A.preimage {x,y} w := by
  apply Subset.antisymm _ (pull_triple_subset _ _ _ _ _)
  intro a ha
  have he : A.eval a w ≠ z := fun e => h (A.mem_image.mpr ⟨_,mem_univ _,e⟩)
  simpa [he] using ha

lemma pull_triple_lt (hz : z ∈ A.image univ w) (hx : z ≠ x) (hy : z ≠ y) :
    (A.preimage {x,y} w).card < (A.preimage {x,y,z} w).card := by
  obtain ⟨a,_,ha⟩ := A.mem_image.mp hz
  exact card_lt_card ⟨pull_triple_subset _ _ _ _ _,fun h =>
    (show a ∉ A.preimage {x,y} w by simp [ha,hx,hy]) (h (by simp [ha]))⟩

lemma present_together (hs : A.IsSynchronizing)
    (hzx : z ≠ x) (hzy : z ≠ y) (hd : far A {x,y,z} + w.length ≤ M)
    (hw : w.length < due A M {x,y,z}) (hw' : w.length < due A M {x,y,p})
    (hz : z ∈ A.image univ w) : p ∈ A.image univ w := by
  by_contra hp
  have hl := pull_triple_lt hz hzx hzy
  have hc : (A.preimage {x,y,z} w).card ≤ 3 :=
    le_of_not_gt (fun h => hw.not_ge (due_le (.inl h)))
  apply hw'.not_ge
  apply due_le
  rw [pull_triple_eq hp]
  obtain ⟨q,_,hq⟩ := A.mem_image.mp hz
  refine Or.inr ⟨by omega,q,fun r hr => A.mem_mergeNeighbors.mpr ?_⟩
  have hq' : q ∉ A.preimage {x,y} w := by simp [hq,hzx,hzy]
  have hne : q ≠ r := fun e => hq' (e ▸ hr)
  have ht := (far_pull hs {x,y,z} w).trans hd
  have he := (pair_le A (show q ∈ A.preimage {x,y,z} w by simp [hq])
    (pull_triple_subset A w x y z hr)).trans ht
  exact edge hs he (by simp) (by simp) hne

end TruthMines.Results.FourRendezvous.Cover
