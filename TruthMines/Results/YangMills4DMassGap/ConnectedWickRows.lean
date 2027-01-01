/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.ConnectedWickRowPilot

/-! # Disjoint first-partner rows of the true connected Wick sum. -/

@[expose] public section
set_option autoImplicit false

open Finset
open TruthMines.Core.Probability.GaussianWick
open scoped BigOperators

namespace TruthMines.Results.YangMills4DMassGap

variable {α β : Type*} [LinearOrder α] [Fintype α]
  [LinearOrder β] [Fintype β] [Nonempty β]

def rawPairRow (a b : α) : Finset (Finset (Finset α)) :=
  if b=a then ∅ else
    (enumeratePartPairs (Fintype.card α-2) (pairResidual univ a b)).image (insert {a,b})

def connectedPairRow (l : α→β) (a b : α) : Finset (Finset (Finset α)) :=
  (rawPairRow a b).filter (fun Q=>vertexCutCrossed (boundaryEdgeImage l Q))

theorem mem_connectedPairRow (l : α→β) (a b : α) (Q : Finset (Finset α)) :
    Q∈connectedPairRow l a b ↔ ∃ P : FullPairing α,
      P.val.parts=Q ∧ P.val.part a={a,b} ∧ boundaryComponents P l=⊤ := by
  classical
  by_cases hab : b=a
  · subst b
    simp only [connectedPairRow,rawPairRow,↓reduceIte,filter_empty,notMem_empty,false_iff]
    rintro ⟨P,_,hP,_⟩
    have hc := P.property _ (P.val.part_mem.mpr (mem_univ a))
    simp [hP] at hc
  · have ha : a∈(univ:Finset α) := mem_univ a
    have hb : b∈univ.erase a := mem_erase.mpr ⟨hab,mem_univ _⟩
    have hcard := pairResidual_card ha hb
    have hle : (pairResidual (univ:Finset α) a b).card≤Fintype.card α-2 := by
      rw [card_univ] at hcard
      omega
    simp only [connectedPairRow,rawPairRow,hab,↓reduceIte,mem_filter,mem_image]
    constructor
    · rintro ⟨⟨R,hR,rfl⟩,hc⟩
      obtain ⟨P,rfl⟩ := (mem_enumeratePartPairs_iff _ _ hle R).1 hR
      refine ⟨insertPair ha hb P,insertPair_parts ha hb P,insertPair_part ha hb P,?_⟩
      apply (pairCutCrossed_iff_connected l _).1
      rw [insertPair_parts]
      exact (pairCutCrossed_iff_vertexCutCrossed l _).2 hc
    · rintro ⟨P,rfl,hP,hC⟩
      let R := deletePair P ha hP
      refine ⟨⟨R.val.parts,(mem_enumeratePartPairs_iff _ _ hle _).2 ⟨R,rfl⟩,?_⟩,
        (pairCutCrossed_iff_vertexCutCrossed l _).1 ((pairCutCrossed_iff_connected l P).2 hC)⟩
      rw [show R.val.parts=P.val.parts.erase {a,b} from deletePair_parts P ha hP,insert_erase]
      exact hP ▸ P.val.part_mem.mpr ha

theorem connectedPairRow_disjoint (l : α→β) (a : α) :
    (Set.univ : Set α).PairwiseDisjoint (connectedPairRow l a) := by
  intro b _ c _ hbc
  change Disjoint (connectedPairRow l a b) (connectedPairRow l a c)
  rw [Finset.disjoint_left]
  intro Q hb hc
  obtain ⟨P,hP,hb',_⟩ := (mem_connectedPairRow l a b Q).1 hb
  obtain ⟨R,hR,hc',_⟩ := (mem_connectedPairRow l a c Q).1 hc
  have he : P=R := Subtype.ext (Finpartition.ext (hP.trans hR.symm))
  subst R
  have hsets := hb'.symm.trans hc'
  have hne : b≠a := by
    intro h
    subst b
    have hh := P.property _ (P.val.part_mem.mpr (mem_univ a))
    simp [hb'] at hh
  have hm : b∈({a,c}:Finset α) := hsets ▸ (by simp)
  exact hbc (mem_singleton.mp ((mem_insert.mp hm).resolve_left hne))

theorem sum_connectedPair_rows (l : α→β) (a : α)
    (W : Finset (Finset α)→ℂ) :
    (∑ P : FullPairing α, if boundaryComponents P l=⊤ then W P.val.parts else 0) =
      ∑ b : α, ∑ Q∈connectedPairRow l a b,W Q := by
  classical
  rw [← Finset.sum_biUnion (s:=univ) (t:=connectedPairRow l a)
    (f:=W) (by simpa using connectedPairRow_disjoint l a),← Finset.sum_filter]
  refine Finset.sum_bij (fun P _=>P.val.parts) ?_ ?_ ?_ ?_
  · intro P hP
    apply mem_biUnion.mpr
    refine ⟨partner P a,mem_univ _,(mem_connectedPairRow l a _ _).2
      ⟨P,rfl,pair_part P a,(mem_filter.mp hP).2⟩⟩
  · intro P _ R _ he
    exact Subtype.ext (Finpartition.ext he)
  · intro Q hQ
    obtain ⟨b,_,hb⟩ := mem_biUnion.mp hQ
    obtain ⟨P,hP,_,hC⟩ := (mem_connectedPairRow l a b Q).1 hb
    exact ⟨P,mem_filter.mpr ⟨mem_univ _,hC⟩,hP⟩
  · intro P _
    rfl

def wickLegVertex {n : ℕ} (a : Fin (n*2)) : Fin n :=
  ⟨a.val/2,by omega⟩

def wickCycle3 : Finset (Finset (Fin 3)) := {{0,1},{1,2},{0,2}}
def wickCycle4a : Finset (Finset (Fin 4)) := {{0,1},{1,2},{2,3},{0,3}}
def wickCycle4b : Finset (Finset (Fin 4)) := {{0,1},{1,3},{2,3},{0,2}}
def wickCycle4c : Finset (Finset (Fin 4)) := {{0,2},{1,2},{1,3},{0,3}}

end TruthMines.Results.YangMills4DMassGap
