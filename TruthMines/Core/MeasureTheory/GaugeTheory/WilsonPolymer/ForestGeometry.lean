module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraphForest
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPlaquetteAction
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-! # Forest cuts in the actual periodic four-dimensional link lattice

When every period is at least four, positive links realize distinct
unoriented nonloop edges. Three link steps cannot form a cycle:
their lifted coordinate displacements would have to be zero in every
coordinate, which contradicts the odd total signed displacement.
-/

@[expose] public section

noncomputable section
open Finset SimpleGraph
open TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonGradient

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer

variable {L : Fin 4 → ℕ}

/-- The actual unoriented graph of a set of positive periodic links. -/
def periodicLinkGraph (A : Finset (Link4D L)) : SimpleGraph (Site4D L) :=
  linkGraph Prod.fst (fun e => shiftSite e.1 e.2) A

private theorem shift_diff (x : Site4D L) (a b : Fin 4) :
    shiftSite x a b - x b = if b = a then 1 else 0 := by
  by_cases hb : b = a
  · subst b
    simp [shiftSite]
  · simp [shiftSite,hb]

private theorem short_intCast_zero {n : ℕ} (hn : 4 ≤ n) {k : ℤ}
    (hk : k.natAbs ≤ 3) (h : (k : ZMod n) = 0) : k = 0 := by
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd k n).mp h
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simpa using (show k.natAbs < n by omega))

theorem periodicLink_noLoop (hL : ∀ i,4 ≤ L i) (e : Link4D L) :
    e.1 ≠ shiftSite e.1 e.2 := by
  intro he
  have h := shift_diff e.1 e.2 e.2
  rw [← he,sub_self,ite_eq_left rfl] at h
  have hi : ((1 : ℤ) : ZMod (L e.2)) = 0 := by simpa using h.symm
  have := short_intCast_zero (hL e.2) (by decide : (1:ℤ).natAbs ≤ 3) hi
  omega

/-- At periods at least four (in fact three suffice), a positive link
is recovered from its unordered pair of endpoints. -/
theorem periodicLink_endpoints_injective (hL : ∀ i,4 ≤ L i) :
    Function.Injective (fun e : Link4D L => s(e.1,shiftSite e.1 e.2)) := by
  intro a b he
  rcases Sym2.eq_iff.mp he with h | h
  · have hx : a.1 = b.1 := h.1
    have hj : a.2 = b.2 := by
      by_contra hn
      have h1 := shift_diff a.1 a.2 a.2
      have h2 := shift_diff b.1 b.2 a.2
      rw [ite_eq_left rfl] at h1
      rw [ite_eq_right hn] at h2
      rw [h.2,hx] at h1
      have hz : ((1 : ℤ) : ZMod (L a.2)) = 0 := by simpa using h1.symm.trans h2
      have := short_intCast_zero (hL a.2) (by decide : (1:ℤ).natAbs ≤ 3) hz
      omega
    exact Prod.ext hx hj
  · have h1 := shift_diff a.1 a.2 a.2
    have h2 := shift_diff b.1 b.2 a.2
    rw [ite_eq_left rfl,h.2] at h1
    rw [← h.1] at h2
    by_cases hj : a.2 = b.2
    · rw [ite_eq_left hj] at h2
      have hz : ((2 : ℤ) : ZMod (L a.2)) = 0 := by
        push_cast
        linear_combination -h1-h2
      have := short_intCast_zero (hL a.2) (by decide : (2:ℤ).natAbs ≤ 3) hz
      omega
    · rw [ite_eq_right hj] at h2
      have hz : ((1 : ℤ) : ZMod (L a.2)) = 0 := by
        push_cast
        linear_combination -h1-h2
      have := short_intCast_zero (hL a.2) (by decide : (1:ℤ).natAbs ≤ 3) hz
      omega

private theorem adj_displacement {A : Finset (Link4D L)} {x y : Site4D L}
    (h : (periodicLinkGraph A).Adj x y) :
    ∃ a : Fin 4, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∀ i, y i - x i = ((if i = a then ε else 0 : ℤ) : ZMod (L i)) := by
  rw [periodicLinkGraph,linkGraph,SimpleGraph.fromEdgeSet_adj] at h
  obtain ⟨e,_,he⟩ := h.1
  rcases Sym2.eq_iff.mp he with hxy | hxy
  · refine ⟨e.2,1,Or.inl rfl,fun i => ?_⟩
    rw [← hxy.1,← hxy.2,shift_diff]
    split <;> simp
  · refine ⟨e.2,-1,Or.inr rfl,fun i => ?_⟩
    rw [← hxy.1,← hxy.2]
    have h := shift_diff e.1 e.2 i
    split_ifs at h ⊢ with hi <;> push_cast <;> linear_combination -h

/-- No triangle can occur in the actual link graph, irrespective of
which subset of its edges is retained. -/
theorem periodicLink_triangle_free (hL : ∀ i,4 ≤ L i) (A : Finset (Link4D L))
    {x y z : Site4D L} (hxy : (periodicLinkGraph A).Adj x y)
    (hyz : (periodicLinkGraph A).Adj y z) (hzx : (periodicLinkGraph A).Adj z x) : False := by
  obtain ⟨a,ε,hε,ha⟩ := adj_displacement hxy
  obtain ⟨b,η,hη,hb⟩ := adj_displacement hyz
  obtain ⟨c,ρ,hρ,hc⟩ := adj_displacement hzx
  let d (i : Fin 4) : ℤ :=
    (if i = a then ε else 0)+(if i = b then η else 0)+(if i = c then ρ else 0)
  have hd (i : Fin 4) : d i = 0 := by
    have hshort : (d i).natAbs ≤ 3 := by
      dsimp [d]
      split_ifs <;> omega
    apply short_intCast_zero (hL i) hshort
    dsimp [d]
    rw [Int.cast_add,Int.cast_add]
    linear_combination -(ha i)-(hb i)-(hc i)
  have hs : (∑ i : Fin 4,d i) = ε+η+ρ := by
    simp [d,sum_add_distrib]
  have hz : (∑ i : Fin 4,d i) = 0 := by simp [hd]
  omega

/-- At most three actual shared links are necessarily a forest. -/
theorem periodicLink_acyclic_of_card_le_three (hL : ∀ i,4 ≤ L i)
    (A : Finset (Link4D L)) (hA : A.card ≤ 3) :
    (periodicLinkGraph A).IsAcyclic := by
  classical
  intro v w hw
  have hbound : w.edges.toFinset ⊆ A.image (fun e => s(e.1,shiftSite e.1 e.2)) := by
    intro e he
    have hh := w.edges_subset_edgeSet (List.mem_toFinset.mp he)
    rw [periodicLinkGraph,linkGraph,SimpleGraph.edgeSet_fromEdgeSet] at hh
    exact mem_image.mpr hh.1
  have hlen : w.edges.toFinset.card = w.length :=
    w.length_edges ▸ List.toFinset_card_of_nodup hw.isTrail.edges_nodup
  have hlen' : w.length ≤ 3 := by
    rw [← hlen]
    exact (card_le_card hbound).trans (card_image_le.trans hA)
  have h3 : w.length = 3 := by
    have h := hw.three_le_length
    omega
  obtain ⟨S,hS⟩ := SimpleGraph.is3Clique_iff_exists_cycle_length_three.mpr ⟨v,w,hw,h3⟩
  obtain ⟨x,y,z,hxy,hxz,hyz,_⟩ := SimpleGraph.is3Clique_iff.mp hS
  exact periodicLink_triangle_free hL A hxy hyz hxz.symm

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer
