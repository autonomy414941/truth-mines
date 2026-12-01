import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Insert

/-!
# Edge-Deletion Independent Set Lemma

A standalone finite-graph lemma: if `V` is a finite vertex set and `E` is a finite set of ordered
pairs covering every unordered edge of a symmetric conflict relation `adj` on `V`, then `V` admits
an `adj`-independent subset `I ⊆ V` satisfying `V.card ≤ I.card + E.card`.
-/

set_option autoImplicit false

namespace TruthMines.RadoDiskCovering

open Finset

/-- If `E` covers every colliding pair of distinct vertices in `V` (in at least one orientation),
then deleting at most one endpoint per edge in `E` leaves an independent subset `I ⊆ V` with
`V.card ≤ I.card + E.card`. -/
theorem exists_indep_card_add_edges_ge {α : Type*} [DecidableEq α]
    (adj : α → α → Prop) (V : Finset α) (E : Finset (α × α))
    (hcover : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → adj u v → (u, v) ∈ E ∨ (v, u) ∈ E) :
    ∃ I ⊆ V, (∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ adj u v) ∧ V.card ≤ I.card + E.card := by
  classical
  induction E using Finset.induction_on generalizing V with
  | empty =>
    refine ⟨V, Subset.rfl, ?_, by simp⟩
    intro u hu v hv huv hadj
    rcases hcover u hu v hv huv hadj with h | h <;> exact absurd h (Finset.notMem_empty _)
  | @insert e E' he ih =>
    rcases e with ⟨a, b⟩
    by_cases ha : a ∈ V
    · let V' : Finset α := V.erase a
      have hcover' : ∀ u ∈ V', ∀ v ∈ V', u ≠ v → adj u v → (u, v) ∈ E' ∨ (v, u) ∈ E' := by
        intro u hu v hv huv hadj
        have hua : u ≠ a := (Finset.mem_erase.mp hu).1
        have hva : v ≠ a := (Finset.mem_erase.mp hv).1
        have huV : u ∈ V := (Finset.mem_erase.mp hu).2
        have hvV : v ∈ V := (Finset.mem_erase.mp hv).2
        rcases hcover u huV v hvV huv hadj with h | h
        · rcases Finset.mem_insert.mp h with hpair | hmem
          · exact absurd (congr_arg Prod.fst hpair) hua
          · exact Or.inl hmem
        · rcases Finset.mem_insert.mp h with hpair | hmem
          · exact absurd (congr_arg Prod.fst hpair) hva
          · exact Or.inr hmem
      obtain ⟨I, hIV', hindep, hcard⟩ := ih V' hcover'
      refine ⟨I, hIV'.trans (Finset.erase_subset a V), hindep, ?_⟩
      have hVcard : V.card = V'.card + 1 := (Finset.card_erase_add_one ha).symm
      rw [hVcard, Finset.card_insert_of_notMem he]
      omega
    · have hcover' : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → adj u v → (u, v) ∈ E' ∨ (v, u) ∈ E' := by
        intro u hu v hv huv hadj
        rcases hcover u hu v hv huv hadj with h | h
        · rcases Finset.mem_insert.mp h with hpair | hmem
          · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
            exact absurd hu ha
          · exact Or.inl hmem
        · rcases Finset.mem_insert.mp h with hpair | hmem
          · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
            exact absurd hv ha
          · exact Or.inr hmem
      obtain ⟨I, hIV, hindep, hcard⟩ := ih V hcover'
      refine ⟨I, hIV, hindep, ?_⟩
      rw [Finset.card_insert_of_notMem he]
      omega

end TruthMines.RadoDiskCovering
