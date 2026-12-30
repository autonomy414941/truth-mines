module

public import TruthMines.Results.PairedPartitions.PrimeDegree
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace TruthMines.Results.PairedPartitions

open Finset
open scoped BigOperators Classical

variable {K : Type} [Field K] [Algebra P K] [Fintype K]

def assemble (T : Finset K) (u : P × T) : K := u.2.val + algebraMap P K u.1

lemma packing (hp : Nat.Prime (Module.finrank P K)) {T : Finset K}
    (ht : compatible T) : 5 * #T ≤ Fintype.card K := by
  have hi : Function.Injective (assemble T) := by
    rintro ⟨a,l⟩ ⟨b,r⟩ he
    change l.val + algebraMap P K a = r.val + algebraMap P K b at he
    have hl : l = r := by
      apply Subtype.ext
      by_contra hn
      apply incompatible hp (ht _ l.property _ r.property hn)
      have hz : r.val - l.val = algebraMap P K (a-b) := by
        rw [map_sub]
        exact sub_eq_sub_iff_add_eq_add.mpr (by rw [← he, add_comm])
      rw [hz]
      exact (⊥ : Subalgebra P K).algebraMap_mem _
    subst r
    have hab := (algebraMap P K).injective (add_left_cancel he)
    rw [hab]
  simpa only [Fintype.card_prod, Fintype.card_coe, ZMod.card] using
    Fintype.card_le_of_injective (assemble T) hi

lemma transversal (hp : Nat.Prime (Module.finrank P K)) (hk : 25 < Fintype.card K) :
    ∃ T : Finset K, 5 * #T = Fintype.card K ∧ compatible T := by
  let L := univ.filter (compatible (K := K))
  have hn : L.Nonempty := ⟨∅, by simp [L, compatible]⟩
  obtain ⟨T, ht, hm⟩ := L.exists_max_image card hn
  have ht' : compatible T := (mem_filter.mp ht).2
  refine ⟨T, le_antisymm (packing hp ht') ?_, ht'⟩
  have hs : Function.Surjective (assemble T) := by
    intro z
    by_contra h
    have ha (l : K) (hl : l ∈ T) : z - l ∉ (⊥ : Subalgebra P K) := by
      intro hb
      obtain ⟨a, he⟩ := Algebra.mem_bot.mp hb
      exact h ⟨(a, ⟨l,hl⟩), by change l + algebraMap P K a = z; rw [he, add_sub_cancel]⟩
    have hz : z ∉ T := fun hz => ha z hz (by simp)
    have hg : compatible (insert z T) := by
      intro l hl r hr hne
      rcases mem_insert.mp hl with rfl|hl' <;> rcases mem_insert.mp hr with rfl|hr'
      · exact (hne rfl).elim
      · apply makes_gap hp (no_extra hp hk _)
        intro hnew
        exact ha r hr' (by simpa only [neg_sub] using (⊥ : Subalgebra P K).neg_mem hnew)
      · exact makes_gap hp (no_extra hp hk (ha l hl'))
      · exact ht' l hl' r hr' hne
    exact (card_lt_card (ssubset_insert hz)).not_ge (hm _ (mem_filter.mpr ⟨mem_univ _, hg⟩))
  simpa only [Fintype.card_prod, Fintype.card_coe, ZMod.card] using
    Fintype.card_le_of_surjective (assemble T) hs

lemma family_bound : Claim.family := by
  intro F _ _ _ hp
  refine ⟨?_, fun _ ht => packing hp ht⟩
  rcases (extension_card hp).eq_or_lt with he|hlt
  · obtain ⟨T,ht,hs⟩ := line hp
    exact ⟨T, by rw [ht, ← he], hs⟩
  · exact transversal hp hlt

end TruthMines.Results.PairedPartitions
