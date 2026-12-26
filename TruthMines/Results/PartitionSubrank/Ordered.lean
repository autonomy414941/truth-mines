module

public import TruthMines.Results.PartitionSubrank.Statement
public import TruthMines.Results.PartitionSubrank.Extraction
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Sum

/-!
Each column now uses one increasing n-tuple from a single list of r
vectors. Mark the forced labels and record only the remaining labels.
-/

@[expose] public section

open Finset
open TruthMines.Core.Algebra.PartitionRank

namespace TruthMines.Results.PartitionSubrank
noncomputable section

variable {n r : ℕ}

def ordered (n r : ℕ) : Pattern n (Words n r) (Fin r) where
  row j := j.val.orderEmbOfFin j.property
  inj j := (j.val.orderEmbOfFin j.property).injective
  separate u j h := by
    rw [range_orderEmbOfFin,range_orderEmbOfFin] at h
    exact Subtype.ext (eq_of_subset_of_card_le (coe_subset.mp h) (by rw [u.property,j.property]))

theorem ordered_count (u : Words n r) :
    ((ordered n r).terms u).card + 2^n ≤ (r + n).choose n := by
  let L := ordered n r
  let S := L.terms u
  let D := ({u} : Finset (Words n r)) ×ˢ (univ : Finset (Finset (Fin n)))
  have hd : D.card = 2^n := by simp [D,Fintype.card_finset]
  have hs : Disjoint S D := by
    refine disjoint_left.mpr fun p hp hp' => (L.mem_terms u p |>.mp hp).1 ?_
    exact mem_singleton.mp (mem_product.mp hp').1
  let forced (s : Finset (Fin n)) := sᶜ.image (L.row u)
  have sub (p) (hp : p ∈ S ∪ D) : forced p.2 ⊆ p.1.val := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    have hr : Set.range (L.row p.1) = ↑p.1.val := range_orderEmbOfFin _ _
    change L.row u i ∈ (↑p.1.val : Set (Fin r))
    rw [← hr]
    rcases mem_union.mp hp with hp | hp
    · exact ((L.mem_terms _ _).mp hp).2 i (mem_compl.mp hi)
    · rw [show p.1 = u from mem_singleton.mp (mem_product.mp hp).1]
      exact ⟨i,rfl⟩
  let code (p : Words n r × Finset (Fin n)) := p.2ᶜ.disjSum (p.1.val \ forced p.2)
  have hcard (p) (hp : p ∈ S ∪ D) : (code p).card = n := by
    rw [show code p = _ from rfl,card_disjSum,card_sdiff_of_subset (sub p hp),p.1.property,
      show (forced p.2).card = p.2ᶜ.card from card_image_of_injective _ (L.inj u)]
    exact Nat.add_sub_of_le (by simpa using card_le_univ p.2ᶜ)
  have hinj : Set.InjOn code ↑(S ∪ D) := by
    intro p hp q hq h
    obtain ⟨h₁,h₂⟩ := disjSum_inj.mp h
    have he : p.2 = q.2 := compl_injective h₁
    refine Prod.ext (Subtype.ext ?_) he
    have eq (z) (hz : z ∈ S ∪ D) : z.1.val \ forced z.2 ∪ forced z.2 = z.1.val :=
      sdiff_union_of_subset (sub z hz)
    exact (eq p hp).symm.trans (by rw [h₂,he,eq q hq])
  have hc : ((S ∪ D).image code).card ≤ ((univ : Finset (Fin n ⊕ Fin r)).powersetCard n).card :=
    card_le_card (by
      intro c hc
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hc
      exact mem_powersetCard.mpr ⟨subset_univ _,hcard p hp⟩)
  rw [card_image_of_injOn hinj,card_union_of_disjoint hs,hd,card_powersetCard,card_univ,
    Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,add_comm n r] at hc
  exact hc

end
end TruthMines.Results.PartitionSubrank
