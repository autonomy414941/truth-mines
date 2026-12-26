module

public import TruthMines.Results.FourRendezvous.Markers

/-!
# Exceptional joint merging times

Draw an arrow from each state to the outputs missing under its
marked word. A fast triple contains an arrow from each of its
vertices. Having chosen one arrow, the third vertex must point to
one of its two endpoints. Hence at most `2 n D²` triples have all
indegrees below `D`.
-/

@[expose] public section

open Finset TruthMines.Core.Automata
open TruthMines.Results.TripleRendezvous.Pricing

namespace TruthMines.Results.FourRendezvous.Cover

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {T D : ℕ} {v : Q → List α} {F : Finset Q} {x y : Q}

omit [Fintype Q] in
lemma third_point (hc : F.card = 3) (hx : x ∈ F) (hy : y ∈ F) (hne : x ≠ y) :
    ∃ z ∈ F, z ≠ x ∧ z ≠ y ∧ F = {x,y,z} := by
  have he : ({x,y} : Finset Q) ⊆ F := by simp [insert_subset_iff,hx,hy]
  have hl : (F \ {x,y}).card = 1 := by rw [card_sdiff_of_subset he,hc,card_pair hne]
  obtain ⟨z,hz⟩ := card_eq_one.mp hl
  obtain ⟨hz',hne'⟩ := mem_sdiff.mp (show z ∈ F \ {x,y} by simp [hz])
  simp only [mem_insert,mem_singleton,not_or] at hne'
  exact ⟨z,hz',hne'.1,hne'.2,(eq_of_subset_of_card_le
    (show ({x,y,z} : Finset Q) ⊆ F by simp [insert_subset_iff,hx,hy,hz'])
    (by rw [card_insert_of_notMem (by simp [hne,Ne.symm hne'.1]),card_pair (Ne.symm hne'.2),hc])).symm⟩

noncomputable def predecessors (A : Automaton Q α) (v : Q → List α) (y : Q) :=
  univ.filter (fun x => y ∉ A.image univ (v x))

noncomputable def rarePred (A : Automaton Q α) (v : Q → List α) (D : ℕ) (y : Q) :=
  if #(predecessors A v y) < D then predecessors A v y else ∅

noncomputable def jointSkip (A : Automaton Q α) (v : Q → List α) (D : ℕ) : Finset ℕ :=
  univ.biUnion fun y : Q => (rarePred A v D y).biUnion fun x =>
    ((rarePred A v D x) ∪ (rarePred A v D y)).image (fun z => time A {x,y,z})

lemma rarePred_bound (x : Q) : #(rarePred A v D x) ≤ D := by
  unfold rarePred; split
  · exact le_of_lt (by assumption)
  · simp

lemma jointSkip_bound : #(jointSkip A v D) ≤ 2 * Fintype.card Q * D^2 := by
  refine card_biUnion_le.trans ?_
  rw [show 2 * Fintype.card Q * D^2 = #(univ : Finset Q) * (D*(D+D)) by
    rw [card_univ]; ring]
  apply sum_le_card_nsmul
  intro y _
  refine card_biUnion_le.trans (le_trans ?_ (Nat.mul_le_mul_right _ (rarePred_bound (A := A) (v := v) y)))
  apply sum_le_card_nsmul
  intro x _
  exact card_image_le.trans ((card_union_le _ _).trans
    (Nat.add_le_add (rarePred_bound _) (rarePred_bound _)))

lemma joint_many (hv : Marks A v) (hs : A.IsSynchronizing) (hf : NoFour A T)
    (ht : time A F + Fintype.card Q ≤ T) (hc : F.card = 3)
    (he : time A F ∉ jointSkip A v D) :
    ∃ y ∈ F, D ≤ #(predecessors A v y) := by
  by_contra! h
  have arrow (p : Q) (hp : p ∈ F) : ∃ q ∈ F, p ≠ q ∧ p ∈ rarePred A v D q := by
    obtain ⟨q,hq,hq'⟩ := hv.miss hs hf ht hc hp
    refine ⟨q,hq,fun e => hq' (e ▸ (hv p).2.mem_image),?_⟩
    rw [rarePred,ite_eq_left (h q hq)]
    exact mem_filter.mpr ⟨mem_univ _,hq'⟩
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < F.card)
  obtain ⟨y,hy,hxy,ha⟩ := arrow x hx
  obtain ⟨z,hz,_,_,heq⟩ := third_point hc hx hy hxy
  obtain ⟨q,hq,hne,hb⟩ := arrow z hz
  apply he
  refine mem_biUnion.mpr ⟨y,mem_univ _,mem_biUnion.mpr ⟨x,ha,
    Finset.mem_image.mpr ⟨z,?_,by rw [← heq]⟩⟩⟩
  simp only [heq,mem_insert,mem_singleton] at hq
  rcases hq with rfl|rfl|rfl
  · exact mem_union_left _ hb
  · exact mem_union_right _ hb
  · exact (hne rfl).elim

end TruthMines.Results.FourRendezvous.Cover
