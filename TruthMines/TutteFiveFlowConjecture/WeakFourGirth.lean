import TruthMines.TutteFiveFlowConjecture.PetersenTwoFactor
import TruthMines.TutteFiveFlowConjecture.WeakFourShores

/-!
# Size and small vertex sets when ordinary oddness exceeds four

* `fifteen_le_card`: a cyclically 6-edge-connected loopless cubic graph without a 2-factor
  having at most four odd components has at least fifteen vertices, by Petersen's theorem.
* `card_internalEdges_lt`: with at least ten vertices, every nonempty set of at most five
  vertices spans fewer edges than it has vertices.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture.WeakFour

open TruthMines.TutteFiveFlowUnitVectors

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : OrientedGraph V E}

/-- Petersen's theorem bounds the order from below when oddness exceeds four. -/
theorem fifteen_le_card (hc : IsLooplessCubic G) (hcy : IsCyclicallyKEdgeConnected G 6)
    (hno : ¬ HasOddnessLe G 4) : 15 ≤ Fintype.card V := by
  have hbr := isBridgeless_of_isLooplessCubic_of_cyclicallySixConnected hc hcy
  obtain ⟨F, hF⟩ := exists_isTwoFactor_of_isBridgeless_of_isLooplessCubic hbr hc
  have h5 : 5 ≤ ((factorComponents G F).filter (fun C => Odd C.card)).card := by
    by_contra h
    refine hno ⟨F, hF, ?_⟩
    change ((factorComponents G F).filter (fun C => Odd C.card)).card ≤ 4
    omega
  have h3 : ∀ C ∈ (factorComponents G F).filter (fun C => Odd C.card), 3 ≤ C.card := by
    intro C hC
    obtain ⟨hC, hodd⟩ := Finset.mem_filter.mp hC
    rw [factorComponents, Finset.mem_image] at hC
    obtain ⟨v, -, rfl⟩ := hC
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by rw [hF v]; decide :
      0 < (incidentEdges G v ∩ F).card)
    obtain ⟨he, heF⟩ := Finset.mem_inter.mp he
    obtain ⟨w, hwv, hj⟩ := exists_joins hc.1 he
    have hw : w ∈ compOf G F v :=
      (mem_compOf_iff G F v w).mpr (Relation.ReflTransGen.single ⟨e, heF, hj⟩)
    have h2 : 2 ≤ (compOf G F v).card := by
      have hsub : ({v, w} : Finset V) ⊆ compOf G F v := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact mem_compOf_self G F _
        · exact hw
      have hle := Finset.card_le_card hsub
      rwa [Finset.card_pair (Ne.symm hwv)] at hle
    obtain ⟨k, hk⟩ := hodd
    omega
  have hdisj : ∀ C₁ ∈ (factorComponents G F).filter (fun C => Odd C.card),
      ∀ C₂ ∈ (factorComponents G F).filter (fun C => Odd C.card), C₁ ≠ C₂ → Disjoint C₁ C₂ := by
    intro C₁ h₁ C₂ h₂ hne
    have h₁' := (Finset.mem_filter.mp h₁).1
    have h₂' := (Finset.mem_filter.mp h₂).1
    rw [factorComponents, Finset.mem_image] at h₁' h₂'
    obtain ⟨v₁, -, rfl⟩ := h₁'
    obtain ⟨v₂, -, rfl⟩ := h₂'
    exact disjoint_compOf_of_ne G F hne
  have hsum := Finset.card_biUnion (t := fun C : Finset V => C) hdisj
  have hle := Finset.card_le_univ
    (((factorComponents G F).filter (fun C => Odd C.card)).biUnion (fun C => C))
  have hmul := Finset.card_nsmul_le_sum ((factorComponents G F).filter (fun C => Odd C.card))
    (fun C => C.card) 3 h3
  rw [smul_eq_mul] at hmul
  omega

/-- **Small sets span forests.** With at least ten vertices, a nonempty set of at most five
vertices spans fewer edges than it has vertices. -/
theorem card_internalEdges_lt (hc : IsLooplessCubic G) (hcy : IsCyclicallyKEdgeConnected G 6)
    (hn : 10 ≤ Fintype.card V) {S : Finset V} (hne : S.Nonempty) (hS : S.card ≤ 5) :
    (internalEdges G S).card < S.card := by
  by_contra hcon
  push Not at hcon
  have hloop := hc.1
  obtain ⟨m, -, -, -, hcycS⟩ := exists_short_closedTrailIn_of_card_le_internalEdges hloop hne hcon
  have h3 := three_mul_card_eq_two_mul_internalEdges_add_cutEdges hc S
  have hcompl := Finset.card_sdiff_add_card_inter (Finset.univ : Finset V) S
  rw [Finset.univ_inter, Finset.card_univ] at hcompl
  by_cases hcycC : ContainsCycleIn G (Finset.univ \ S)
  · have h6 := hcy S hcycS hcycC
    omega
  · have hneC : (Finset.univ \ S).Nonempty := Finset.card_pos.mp (by omega)
    have hlt : (internalEdges G (Finset.univ \ S)).card < (Finset.univ \ S).card := by
      by_contra hge
      push Not at hge
      obtain ⟨m', -, -, -, hcyc⟩ :=
        exists_short_closedTrailIn_of_card_le_internalEdges hloop hneC hge
      exact hcycC hcyc
    have h3' := three_mul_card_eq_two_mul_internalEdges_add_cutEdges hc (Finset.univ \ S)
    rw [cutEdges_compl_eq_hub] at h3'
    omega

/-- A set of at most five vertices cannot span as many distinct edges as it has vertices. -/
theorem not_card_le_of_subset_internalEdges (hc : IsLooplessCubic G)
    (hcy : IsCyclicallyKEdgeConnected G 6) (hn : 10 ≤ Fintype.card V) {S : Finset V}
    {T : Finset E} (hne : S.Nonempty) (hS : S.card ≤ 5) (hT : T ⊆ internalEdges G S)
    (hcard : S.card ≤ T.card) : False := by
  have h₁ := card_internalEdges_lt hc hcy hn hne hS
  have h₂ := Finset.card_le_card hT
  omega

end TruthMines.TutteFiveFlowConjecture.WeakFour
