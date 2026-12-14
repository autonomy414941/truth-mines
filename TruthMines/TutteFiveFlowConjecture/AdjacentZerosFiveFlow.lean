import TruthMines.TutteFiveFlowConjecture.LowResistanceFiveFlow

/-!
# Unconditional `5`-Flow Theorem for Two-Zero `4`-Flows with Adjacent Zeros

Proves `hasNowhereZeroIntFlow_five_of_isBridgeless_of_intFourFlow_two_adjacentZeros`: if a finite
bridgeless oriented multigraph `G` admits an integer `4`-flow `f` whose two zero edges
`zeroEdges f = {z₁, z₂}` share at least one endpoint, then orienting `z₁` into the shared endpoint
and `z₂` out of it yields a Hoffman `[1, 4]`-balanced orientation and an unconditional nowhere-zero
integer `5`-flow on `G`.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-- **Unconditional Adjacent-Zero `5`-Flow Theorem (`|zeroEdges f| = 2`, Shared Endpoint)**:
if `G` is any finite bridgeless oriented multigraph admitting an integer `4`-flow `f` with
`zeroEdges f = {z₁, z₂}` (`z₁ ≠ z₂`) such that `z₁` and `z₂` share at least one endpoint `w`,
then orienting `z₁` into `w` and `z₂` out of `w` prevents `z₁` and `z₂` from ever crossing any cut
in parallel, yielding an unconditional nowhere-zero integer `5`-flow on `G`. -/
theorem hasNowhereZeroIntFlow_five_of_isBridgeless_of_intFourFlow_two_adjacentZeros
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G)
    {f : E → ℤ} (hf : IsIntFourFlow G f)
    {z₁ z₂ : E} (hne : z₁ ≠ z₂) (hZ : zeroEdges f = {z₁, z₂})
    {w : V} (hw₁ : G.src z₁ = w ∨ G.dst z₁ = w) (hw₂ : G.src z₂ = w ∨ G.dst z₂ = w) :
    HasNowhereZeroIntFlow G 5 := by
  let zFlip : E → Bool := fun e =>
    if e = z₁ then decide (G.dst z₁ ≠ w)
    else if e = z₂ then decide (G.src z₂ ≠ w)
    else false
  set Dz := flipOrientation G zFlip
  have hz1_dst : Dz.dst z₁ = w := by
    dsimp [Dz, flipOrientation, zFlip]
    rcases hw₁ with hs | hd
    · by_cases hd' : G.dst z₁ = w <;> simp [hd', hs]
    · simp [hd]
  have hz2_src : Dz.src z₂ = w := by
    dsimp [Dz, flipOrientation, zFlip]
    simp only [hne.symm, ↓reduceIte]
    rcases hw₂ with hs | hd
    · simp [hs]
    · by_cases hs' : G.src z₂ = w <;> simp [hs', hd]
  have hnot_both_out : ∀ S : Finset V, ¬ (z₁ ∈ outCutEdges Dz S ∧ z₂ ∈ outCutEdges Dz S) := by
    intro S ⟨h1, h2⟩
    have hw_not : w ∉ S := hz1_dst ▸ (Finset.mem_filter.mp h1).2.2
    have hw_in : w ∈ S := hz2_src ▸ (Finset.mem_filter.mp h2).2.1
    exact hw_not hw_in
  have hnot_both_in : ∀ S : Finset V, ¬ (z₁ ∈ inCutEdges Dz S ∧ z₂ ∈ inCutEdges Dz S) := by
    intro S ⟨h1, h2⟩
    have hw_in : w ∈ S := hz1_dst ▸ (Finset.mem_filter.mp h1).2.2
    have hw_not : w ∉ S := hz2_src ▸ (Finset.mem_filter.mp h2).2.1
    exact hw_not hw_in
  have hZcard_le : ∀ (A : Finset E),
      ¬ (z₁ ∈ A ∧ z₂ ∈ A) → (A ∩ zeroEdges f).card ≤ 1 := by
    intro A hnot
    have hsub : A ∩ zeroEdges f ⊆ ({z₁} : Finset E) ∨ A ∩ zeroEdges f ⊆ ({z₂} : Finset E) := by
      by_cases h1 : z₁ ∈ A
      · left
        intro e he
        rcases Finset.mem_inter.mp he with ⟨heA, heZ⟩
        rw [hZ, Finset.mem_insert, Finset.mem_singleton] at heZ
        rcases heZ with rfl | rfl
        · exact Finset.mem_singleton_self _
        · exact False.elim (hnot ⟨h1, heA⟩)
      · right
        intro e he
        rcases Finset.mem_inter.mp he with ⟨heA, heZ⟩
        rw [hZ, Finset.mem_insert, Finset.mem_singleton] at heZ
        rcases heZ with rfl | rfl
        · exact False.elim (h1 heA)
        · exact Finset.mem_singleton_self _
    rcases hsub with hs | hs
    · exact (Finset.card_le_card hs).trans (by simp)
    · exact (Finset.card_le_card hs).trans (by simp)
  refine hasNowhereZeroIntFlow_five_of_intFourFlow_signed_cut_margin hf zFlip
    (fun S h0 => ?_) (fun S hpos => ?_)
  · change (outCutEdges Dz S ∩ zeroEdges f).card ≤ 4 * (inCutEdges Dz S ∩ zeroEdges f).card ∧
      (inCutEdges Dz S ∩ zeroEdges f).card ≤ 4 * (outCutEdges Dz S ∩ zeroEdges f).card
    set Zout := outCutEdges Dz S ∩ zeroEdges f
    set Zin := inCutEdges Dz S ∩ zeroEdges f
    have hle_out : Zout.card ≤ 1 := hZcard_le _ (hnot_both_out S)
    have hle_in : Zin.card ≤ 1 := hZcard_le _ (hnot_both_in S)
    have htot : (cutEdges G S).card = Zout.card + Zin.card := by
      have hc : cutEdges Dz S = cutEdges G S := cutEdges_flipOrientation G zFlip S
      have hsub : cutEdges G S ⊆ zeroEdges f := Finset.sdiff_eq_empty_iff_subset.mp
        (Finset.card_eq_zero.mp h0)
      have hinter : cutEdges Dz S ∩ zeroEdges f = cutEdges G S := by
        rw [hc]; exact Finset.inter_eq_left.mpr hsub
      have hsplit : cutEdges Dz S ∩ zeroEdges f = Zout ∪ Zin := by
        dsimp [cutEdges, Zout, Zin]
        exact Finset.union_inter_distrib_right _ _ _
      have hdisj : Disjoint Zout Zin :=
        (disjoint_outCutEdges_inCutEdges Dz S).mono Finset.inter_subset_left Finset.inter_subset_left
      rw [← hinter, hsplit, Finset.card_union_of_disjoint hdisj]
    by_cases hcz : (cutEdges G S).card = 0
    · omega
    · rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hcz) with ⟨e₀, he₀⟩
      rcases hbr S e₀ ((mem_cutEdges_iff G S e₀).mp he₀) with ⟨e₁, hne₀₁, he₁⟩
      have h2 : 2 ≤ (cutEdges G S).card :=
        Finset.one_lt_card.mpr ⟨e₀, he₀, e₁, (mem_cutEdges_iff G S e₁).mpr he₁, hne₀₁.symm⟩
      omega
  · change 5 * (outCutEdges Dz S ∩ zeroEdges f).card ≤
        (cutEdges G S).card + 15 * (inCutEdges Dz S ∩ zeroEdges f).card + 3 ∧
      5 * (inCutEdges Dz S ∩ zeroEdges f).card ≤
        (cutEdges G S).card + 15 * (outCutEdges Dz S ∩ zeroEdges f).card + 3
    have hle_out : (outCutEdges Dz S ∩ zeroEdges f).card ≤ 1 :=
      hZcard_le _ (hnot_both_out S)
    have hle_in : (inCutEdges Dz S ∩ zeroEdges f).card ≤ 1 :=
      hZcard_le _ (hnot_both_in S)
    have hge1 : 1 ≤ (cutEdges G S).card :=
      hpos.trans (Finset.card_le_card Finset.sdiff_subset)
    by_cases hcz1 : (cutEdges G S).card = 1
    · rcases Finset.card_pos.mp hge1 with ⟨e₀, he₀⟩
      rcases hbr S e₀ ((mem_cutEdges_iff G S e₀).mp he₀) with ⟨e₁, hne₀₁, he₁⟩
      have h2 : 2 ≤ (cutEdges G S).card :=
        Finset.one_lt_card.mpr ⟨e₀, he₀, e₁, (mem_cutEdges_iff G S e₁).mpr he₁, hne₀₁.symm⟩
      omega
    · omega

end TruthMines.TutteFiveFlowConjecture
