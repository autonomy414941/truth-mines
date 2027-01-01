/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.WickClassicalProducts

/-! # Exact enumeration of the true connected two-legged Wick pairings.
The enumeration uses the least remaining position and its partner.
Every enumerated object is the parts of a native pair partition and
conversely; the connected component criterion is the actual cut test. -/

@[expose] public section

set_option autoImplicit false
open Finset
open TruthMines.Core.Probability.GaussianWick
open scoped BigOperators

namespace TruthMines.Results.YangMills4DMassGap

variable {α β : Type*} [LinearOrder α]

def enumeratePartPairs : ℕ → Finset α → Finset (Finset (Finset α))
  | 0,s => if s=∅ then {∅} else ∅
  | fuel+1,s => if h : s.Nonempty then
      let a := s.min' h
      (s.erase a).biUnion fun b =>
        (enumeratePartPairs fuel (pairResidual s a b)).image (insert {a,b})
    else {∅}

private theorem empty_pair_parts (P : PairPartition (∅ : Finset α)) :
    P.val.parts=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.2
  intro B hB
  have h := P.val.subset hB
  have hcard := P.property B hB
  have he : B=∅ := Finset.subset_empty.mp h
  simp [he] at hcard

private theorem exists_empty_pair :
    ∃ P : PairPartition (∅ : Finset α), P.val.parts=∅ := by
  classical
  refine ⟨⟨Finpartition.empty (Finset α),?_⟩,rfl⟩
  intro B hB
  simp at hB

set_option maxHeartbeats 1200000 in
/-- The executable enumeration is exactly the native pair partition carrier. -/
theorem mem_enumeratePartPairs_iff (fuel : ℕ) (s : Finset α)
    (hf : s.card ≤ fuel) (Q : Finset (Finset α)) :
    Q ∈ enumeratePartPairs fuel s ↔ ∃ P : PairPartition s,P.val.parts=Q := by
  induction fuel generalizing s Q with
  | zero =>
    have he : s=∅ := card_eq_zero.mp (by omega)
    subst s
    simp only [enumeratePartPairs, ↓reduceIte,mem_singleton]
    constructor
    · rintro rfl
      exact exists_empty_pair
    · rintro ⟨P,rfl⟩
      exact empty_pair_parts P
  | succ fuel ih =>
    by_cases h : s.Nonempty
    · let a := s.min' h
      have ha : a∈s := min'_mem _ _
      have he : enumeratePartPairs (fuel+1) s =
          (s.erase a).biUnion (fun b=>
            (enumeratePartPairs fuel (pairResidual s a b)).image (insert {a,b})) := by
        simp [enumeratePartPairs,h,a]
      rw [he]
      simp only [mem_biUnion,mem_image]
      constructor
      · rintro ⟨b,hb,R,hR,rfl⟩
        have hcard := pairResidual_card ha hb
        obtain ⟨P,rfl⟩ := (ih _ (by omega) R).1 hR
        exact ⟨insertPair ha hb P,insertPair_parts ha hb P⟩
      · rintro ⟨P,rfl⟩
        let b := pairPartner P a ha
        let R := deletePair P ha (pairPartner_spec P a ha)
        have hcard := pairResidual_card ha b.property
        refine ⟨b.val,b.property,R.val.parts,(ih _ (by omega) _).2 ⟨R,rfl⟩,?_⟩
        rw [show R.val.parts = P.val.parts.erase {a,b.val} from
          deletePair_parts P ha (pairPartner_spec P a ha),insert_erase]
        rw [← pairPartner_spec P a ha]
        exact P.val.part_mem.mpr ha
    · have he : s=∅ := not_nonempty_iff_eq_empty.mp h
      subst s
      simp only [enumeratePartPairs,Finset.not_nonempty_empty, ↓reduceDIte,mem_singleton]
      constructor
      · rintro rfl
        exact exists_empty_pair
      · rintro ⟨P,rfl⟩
        exact empty_pair_parts P

section Connected
variable [Fintype α] [LinearOrder β] [Fintype β] [Nonempty β]

/-- A genuine boundary graph cut is crossed if one native two-leg block
has an endpoint on either side. -/
def pairCutCrossed (l : α→β) (Q : Finset (Finset α)) : Prop :=
  ∀ S : Finset β,S.Nonempty→S≠univ→∃ B∈Q,∃ a∈B,∃ b∈B,l a∈S ∧ l b∉S

instance (l : α→β) (Q : Finset (Finset α)) : Decidable (pairCutCrossed l Q) := by
  unfold pairCutCrossed
  infer_instance

theorem pairCutCrossed_iff_connected (l : α→β) (P : FullPairing α)
    : pairCutCrossed l P.val.parts ↔ boundaryComponents P l=⊤ := by
  classical
  rw [boundaryComponents_top_iff]
  constructor
  · intro h a b
    by_contra hn
    let S := univ.filter (Relation.EqvGen (boundaryEdgeRel P l) a)
    have ha : a∈S := by simp [S,Relation.EqvGen.refl]
    have hb : b∉S := by simpa [S] using hn
    obtain ⟨B,hB,u,hu,v,hv,huS,hvS⟩ := h S ⟨a,ha⟩ (fun he=>hb (he.symm ▸ mem_univ b))
    have he : P.val.part u = P.val.part v :=
      (P.val.part_eq_of_mem hB hu).trans (P.val.part_eq_of_mem hB hv).symm
    have hr : Relation.EqvGen (boundaryEdgeRel P l) (l u) (l v) := by
      rcases (samePart_iff_pairingPerm P u v).mp he with rfl|rfl
      · exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.rel _ _ ⟨u,rfl,rfl⟩
    exact hvS (mem_filter.mpr ⟨mem_univ _,Relation.EqvGen.trans _ _ _ (mem_filter.mp huS).2 hr⟩)
  · intro h S hS hne
    obtain ⟨a,ha⟩ := hS
    obtain ⟨b,hb⟩ : ∃ b,b∉S := by
      by_contra! hn
      exact hne (eq_univ_of_forall hn)
    by_contra! hno
    have hc : ∀ u v,boundaryEdgeRel P l u v→(u∈S↔v∈S) := by
      rintro u v ⟨i,rfl,rfl⟩
      let j := pairingPerm P i
      have hpart := P.val.part_mem.mpr (mem_univ i)
      have hi := P.val.mem_part (mem_univ i)
      have hj : j∈P.val.part i := by rw [pair_part]; simp [j,pairingPerm_apply]
      constructor
      · intro h₁
        by_contra h₂
        exact h₂ (hno _ hpart _ hi _ hj h₁)
      · intro h₂
        by_contra h₁
        exact h₁ (hno _ hpart _ hj _ hi h₂)
    have hrel : ∀ u v,Relation.EqvGen (boundaryEdgeRel P l) u v→(u∈S↔v∈S) := by
      intro u v H
      induction H with
      | rel u v H => exact hc u v H
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact hb ((hrel a b (h a b)).1 ha)

end Connected
end TruthMines.Results.YangMills4DMassGap