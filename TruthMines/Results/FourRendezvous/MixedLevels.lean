module

public import TruthMines.Results.FourRendezvous.DeadlinePairs

/-!
# Exempting deadline levels

All relevant diameters are at most `K`. We can exempt every
deadline at a triple with no high-degree vertex using at most
`n + n D` levels. Apart from strict refinements of co-presence we
need only the last deadline for each low-degree incident pair.
-/

@[expose] public section

open Finset TruthMines.Core.Automata
open TruthMines.Results.TripleRendezvous.Pricing

namespace TruthMines.Results.FourRendezvous.Cover

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {M K B D : ℕ} {F : Finset Q}

noncomputable def risk (A : Automaton Q α) (M B : ℕ) (F : Finset Q) :=
  B - due A M F

noncomputable def mixedSkip (A : Automaton Q α) (M K B D : ℕ) :=
  (splits A B ∪ univ.biUnion (fun x : Q => if A.mergeDeg M x < D then
    (A.mergeNeighbors M x).image (lastDue A M K x) else ∅)).image (B - ·)

lemma mixedSkip_bound : #(mixedSkip A M K B D) ≤ Fintype.card Q + Fintype.card Q * D := by
  refine card_image_le.trans ((card_union_le _ _).trans (Nat.add_le_add splits_bound ?_))
  refine card_biUnion_le.trans ?_
  rw [← card_univ (α := Q)]
  apply sum_le_card_nsmul
  intro x _
  split
  · exact card_image_le.trans (le_of_lt (by assumption : A.mergeDeg M x < D))
  · simp

lemma mixed_many (hs : A.IsSynchronizing) (hn : 4 ≤ Fintype.card Q)
    (hM : K+B ≤ M) (hc : F.card = 3) (hk : far A F ≤ K) (hd : due A M F < B)
    (he : risk A M B F ∉ mixedSkip A M K B D) :
    ∃ x ∈ F, D ≤ A.mergeDeg M x := by
  have hh : due A M F ∉ splits A B :=
    fun h => he (Finset.mem_image_of_mem _ (mem_union_left _ h))
  obtain ⟨x,hx,y,hy,hxy,ht⟩ := deadline_pair hs hn hM hc hk hd hh
  refine ⟨x,hx,?_⟩
  by_contra! h
  apply he
  refine Finset.mem_image_of_mem _ (mem_union_right _ (mem_biUnion.mpr ⟨x,mem_univ _,?_⟩))
  rw [ite_eq_left h]
  have hl := (pair_le A hx hy).trans (hk.trans (show K ≤ M by omega))
  exact Finset.mem_image.mpr ⟨y,A.mem_mergeNeighbors.mpr
    (edge hs hl (by simp) (by simp) hxy),ht.symm⟩

lemma risk_pull (hs : A.IsSynchronizing) (hn : 4 ≤ Fintype.card Q)
    (M B : ℕ) (F : Finset Q) (w : List α) :
    risk A M B (A.preimage F w) ≤ risk A M B F + w.length := by
  have := due_pull hs hn M F w
  unfold risk
  omega

end TruthMines.Results.FourRendezvous.Cover
