module

public import TruthMines.Results.HyperDeck.Statement
public import TruthMines.Results.HyperDeck.View

/-!
# Evaluation from the multiset of cards

All evaluations within a single card use its own positions. Summing
one fixed score over the multiset gives the full-array statistic.
In particular the scorer does not know which original indices survived.
-/

@[expose] public section

namespace TruthMines.Results.HyperDeck

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment Finset Real

variable {n d m k D : ℕ}
open HyperTrace

variable {X Y : Tensor d} {c : Mask → ℂ} {F : Tensor d → ℂ}

def score (σ : Fin d → Fin m) (k : ℕ) (c : Mask → ℂ) (F : Tensor d → ℂ) (Y : Tensor d) :=
  ∑ U : Fin m → SubsetSet k, (∏ i, c (U i).val)*F (view σ (fun i => (U i).val) Y)

lemma bounded_set (A : CardSet n k) (U : SubsetSet k) :
    U.val ⊆ range A.val.card := by
  rw [(mem_powersetCard.mp A.property).2]
  exact mem_powerset.mp U.property

lemma Correct.read (hc : Correct n k c) (hk : k ≤ n) (σ : Fin d → Fin m)
    (hx : Full n d X) (hF : Controlled n d k F) :
    ((groupedDeck n k σ X).map (score σ k c F)).sum = F X := by
  let G (A : Fin m → Mask) := F (view σ (fun j => A j ∩ range n) X)
  have hg : Joint k G := fun V hv => hF.2 _ (layout_varies X (fun i => hv (σ i)))
  have he : G (fun _ => range n) = F X := by
    simp only [G,view,inter_self,layout_all,restrict_whole hx]
  rw [groupedDeck,Multiset.map_map,← sum_eq_multiset_sum,← he,← hc.product hk hg]
  apply sum_congr rfl
  intro A _
  unfold Function.comp score
  apply sum_congr rfl
  intro U _
  have hs (j : Fin m) :
      chooseWithin (A j).val (U j).val ⊆ range n :=
    (choose_sub (bounded_set (A j) (U j))).trans (mem_powersetCard.mp (A j).property).1
  simp only [G,view,inter_eq_left.mpr (hs _)]
  rw [layout_twice (A := fun i => (A (σ i)).val) (U := fun i => (U (σ i)).val)
    (fun i => bounded_set (A (σ i)) (U (σ i)))]

lemma equal_value (hk : k ≤ n) (σ : Fin d → Fin m) (hx : Full n d X) (hy : Full n d Y)
    (he : groupedDeck n k σ X = groupedDeck n k σ Y)
    (hF : Controlled n d D F) (hd : D ≤ k) : F X = F Y := by
  obtain ⟨c,hc⟩ := correction n k
  have hh : Controlled n d k F := ⟨hF.1,fun U hu => (hF.2 U hu).widen hd⟩
  rw [← hc.read hk σ hx hh,he,hc.read hk σ hy hh]

end

end TruthMines.Results.HyperDeck
