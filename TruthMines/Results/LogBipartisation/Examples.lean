module

public import TruthMines.Results.LogBipartisation.GeometricBudget
public import TruthMines.Results.LogBipartisation.Rotation

/-!
# A logarithmic example stable under finite edge deletions
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.LogBipartisation

namespace Rings

open SimpleGraph

abbrev Vertex := ℕ × Site

/-- Countably many disjoint blocks of increasing size, plus isolated vertices. -/
def exampleGraph : SimpleGraph Vertex :=
  fromRel (fun u v => u.1 = v.1 ∧ Step (size u.1) u.2 v.2)

lemma adj_iff {k l : ℕ} {u v : Site} :
    exampleGraph.Adj (k,u) (l,v) ↔ k = l ∧ (block (size k)).Adj u v := by
  by_cases h : k = l
  · subst l
    simp [exampleGraph, block, fromRel_adj]
  · simp [exampleGraph, fromRel_adj, h, Ne.symm h]

private def liftPairs (k : ℕ) (E : Finset (Sym2 Site)) :=
  E.image (Sym2.map (Prod.mk k))

theorem example_bound : DeletionBound exampleGraph (fun n => 20 * Nat.log 2 n) := by
  intro X
  have hb (k : ℕ) := block_budget (show 3 ≤ size k by have := size_lower k; omega)
    (odd_size k) (X.image Prod.snd) card_image_le
  choose d E hcost hgood using hb
  let F := (range X.card).biUnion fun k => liftPairs k (E k)
  refine ⟨F, ?_, ?_⟩
  · apply card_biUnion_le.trans
    apply LE.le.trans _ (sum_budget X.card X.card)
    exact sum_le_sum (fun k _ => card_image_le.trans (hcost k))
  have lift {k : ℕ} {u v : Site} (he : s(u,v) ∈ E k) : s((k,u),(k,v)) ∈ F := by
    have hk : k < X.card := by
      by_contra! h
      have h₁ := size_lower k
      have h₂ := (card_pos.mpr ⟨_, he⟩).trans_le (hcost k)
      rw [cost, ite_eq_left (show X.card < size k by omega)] at h₂
      omega
    exact mem_biUnion.mpr ⟨k, mem_range.mpr hk, mem_image.mpr ⟨s(u,v), he, rfl⟩⟩
  refine ⟨Coloring.mk (fun v => d v.val.1 v.val.2) ?_⟩
  rintro ⟨⟨k,u⟩, hu⟩ ⟨⟨l,v⟩, hv⟩ e
  obtain ⟨he, hn⟩ := deleteEdges_adj.mp (induce_adj.mp e)
  obtain ⟨rfl, e'⟩ := adj_iff.mp he
  have hu' := mem_image_of_mem Prod.snd (show (k,u) ∈ X from hu)
  have hv' := mem_image_of_mem Prod.snd (show (k,v) ∈ X from hv)
  rcases e'.2 with h | h
  · exact hgood k _ hu' _ hv' h (fun hh => hn (lift hh))
  · exact Ne.symm (hgood k _ hv' _ hu' h (fun hh => hn (lift (Sym2.eq_swap ▸ hh))))

private lemma fresh (F : Finset (Sym2 Vertex)) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ u v : Site, s((k,u),(k,v)) ∉ F := by
  induction F using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert e F _ ih =>
    obtain ⟨K, hK⟩ := ih
    obtain ⟨⟨x,y⟩, rfl⟩ := Sym2.mk_surjective e
    refine ⟨K+x.1+1, ?_⟩
    intro k hk u v h
    rcases mem_insert.mp h with he | hF
    · rcases Sym2.eq_iff.mp he with h₁ | h₂
      · have : k = x.1 := congrArg Prod.fst h₁.1
        omega
      · have : k = x.1 := congrArg Prod.fst h₂.2
        omega
    · exact hK k (by omega) u v hF

theorem example_survives (F : Finset (Sym2 Vertex)) :
    ¬ (exampleGraph.deleteEdges (F : Set (Sym2 Vertex))).Colorable 3 := by
  obtain ⟨k, hk⟩ := fresh F
  rintro ⟨d⟩
  apply block_not_three (show 3 ≤ size k by have := size_lower k; omega) (odd_size k)
  refine ⟨Coloring.mk (fun v => d (k,v)) ?_⟩
  intro u v huv
  exact d.valid (deleteEdges_adj.mpr ⟨adj_iff.mpr ⟨rfl, huv⟩, hk k le_rfl u v⟩)

end Rings
end TruthMines.Results.LogBipartisation
