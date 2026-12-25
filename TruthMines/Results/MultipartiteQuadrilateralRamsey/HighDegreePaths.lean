module

public import TruthMines.Results.MultipartiteQuadrilateralRamsey.QuadrilateralTuranLadder

/-!
# Paths with prescribed endpoints in quadrilateral-free graphs

For a set of vertices H, write x(v) for the number of neighbours of v in H. We count
ordered paths of length two starting in H. Their other endpoint may be restricted
to H as well. The two bounds constrain the same local data (d(v), x(v)).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.MultipartiteQuadrilateralRamsey

open Finset

variable {V : Type*} [DecidableEq V]

private def distinctPairs (H T : Finset V) : Finset (V × V) :=
  (H ×ˢ T).filter fun e => e.1 ≠ e.2

private theorem card_distinctPairs {H T : Finset V} (h : H ⊆ T) :
    (distinctPairs H T).card = H.card * (T.card - 1) := by
  rw [distinctPairs, card_filter, sum_product]
  calc
    _ = ∑ _u ∈ H, (T.card - 1) := by
      refine sum_congr rfl fun u hu => ?_
      change (∑ v ∈ T, if u ≠ v then 1 else 0) = _
      rw [← card_filter]
      have he : T.filter (fun v => u ≠ v) = T.erase u := by ext; simp [ne_comm, and_comm]
      rw [he, card_erase_of_mem (h hu)]
    _ = _ := by simp

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Number of neighbours in a specified set. -/
def neighboursIn (H : Finset V) (v : V) : ℕ := (neighborFinsetOf G v ∩ H).card

theorem neighboursIn_le (H : Finset V) (v : V) : neighboursIn G H v ≤ degreeOf G v :=
  card_le_card inter_subset_left

theorem sum_neighboursIn (H : Finset V) :
    ∑ v, neighboursIn G H v = ∑ u ∈ H, degreeOf G u := by
  have he (v : V) : neighborFinsetOf G v ∩ H = H.filter (fun u => G.Adj u v) := by
    ext u
    simp [neighborFinsetOf, G.adj_comm, and_comm]
  simp only [neighboursIn, he]
  simp only [degreeOf, neighborFinsetOf, card_filter]
  rw [sum_comm]

/-- An ordered pair of distinct endpoints determines at most one middle vertex. -/
theorem sum_paths_subset (hG : ¬ HasQuadrilateral G) {H T : Finset V} (h : H ⊆ T) :
    ∑ v, neighboursIn G H v * (neighboursIn G T v - 1) ≤ H.card * (T.card - 1) := by
  let paths (v : V) := distinctPairs (neighborFinsetOf G v ∩ H) (neighborFinsetOf G v ∩ T)
  have hc : (univ.biUnion paths).card =
      ∑ v, neighboursIn G H v * (neighboursIn G T v - 1) := by
    rw [card_biUnion]
    · exact sum_congr rfl fun _ _ => card_distinctPairs (inter_subset_inter (Subset.refl _) h)
    intro v _ w _ hvw
    simp only [Function.onFun, disjoint_left, paths, distinctPairs, mem_filter, mem_product,
      mem_inter, neighborFinsetOf, mem_univ, true_and]
    rintro ⟨a,b⟩ ⟨⟨⟨hva,_⟩,hvb,_⟩,hab⟩ ⟨⟨⟨hwa,_⟩,hwb,_⟩,_⟩
    exact hG ((hasQuadrilateral_iff G).mpr ⟨v,a,w,b,hvw,hab,hva,hwa.symm,hwb,hvb.symm⟩)
  rw [← hc, ← card_distinctPairs h]
  apply card_le_card
  intro e he
  rcases mem_biUnion.mp he with ⟨v, _, hv⟩
  simp only [paths, distinctPairs, mem_filter, mem_product, mem_inter] at hv ⊢
  exact ⟨⟨hv.1.1.2, hv.1.2.2⟩, hv.2⟩

theorem sum_paths_from (hG : ¬ HasQuadrilateral G) (H : Finset V) :
    ∑ v, neighboursIn G H v * (degreeOf G v - 1) ≤ H.card * (Fintype.card V - 1) := by
  simpa [neighboursIn, degreeOf] using sum_paths_subset G hG (subset_univ H)

end TruthMines.Results.MultipartiteQuadrilateralRamsey
