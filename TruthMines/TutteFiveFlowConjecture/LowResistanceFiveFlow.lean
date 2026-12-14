import TruthMines.TutteFiveFlowConjecture.ZeroSetCutMargin

/-!
# Uncrossing `2`-Cut and `6`-Cut-Free Nowhere-Zero `5`-Flow Theorems for `r_f(G) ≤ 2`

Proves unconditional `5`-flow existence for bridgeless graphs whose `2`-edge zero set forms a
`2`-edge cut (`hasNowhereZeroIntFlow_five_of_isBridgeless_of_intFourFlow_twoCut`) and for bridgeless
graphs with `r_f(G) ≤ 2` without zero-saturated `6`-cuts (`hasNowhereZeroIntFlow_five_of_isBridgeless_of_intFourFlow_le_two_of_no_sixCut`).
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-- **Unconditional `r_f(G) ≤ 2` Two-Edge-Cut Nowhere-Zero `5`-Flow Theorem**:
if `G` is any finite bridgeless oriented multigraph admitting an integer `4`-flow `f` whose two
zero edges `zeroEdges f = {z₁, z₂}` (`z₁ ≠ z₂`) form a `2`-edge cut `cutEdges G S₀ = {z₁, z₂}`,
then `G` unconditionally admits a nowhere-zero integer `5`-flow (proved by anti-parallel
orientation across `S₀` and cut uncrossing on `S ∩ S₀` and `S \ S₀`). -/
theorem hasNowhereZeroIntFlow_five_of_isBridgeless_of_intFourFlow_twoCut
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G)
    {f : E → ℤ} (hf : IsIntFourFlow G f)
    {z₁ z₂ : E} (hne : z₁ ≠ z₂) (hZ : zeroEdges f = {z₁, z₂})
    {S₀ : Finset V} (hS₀ : cutEdges G S₀ = {z₁, z₂}) :
    HasNowhereZeroIntFlow G 5 := by
  let zFlip : E → Bool := fun e =>
    if e = z₁ then decide (G.src z₁ ∉ S₀)
    else if e = z₂ then decide (G.src z₂ ∈ S₀)
    else false
  set D := flipOrientation G (fourFlowFlip f zFlip)
  set Z := zeroEdges f
  have hZ_def : Z = {z₁, z₂} := hZ
  have hz1_Z : z₁ ∈ Z := by rw [hZ_def]; simp
  have hz2_Z : z₂ ∈ Z := by rw [hZ_def]; simp
  have hz1_cut0 : CrossesCut G S₀ z₁ := by
    rw [← mem_cutEdges_iff, hS₀]; simp
  have hz2_cut0 : CrossesCut G S₀ z₂ := by
    rw [← mem_cutEdges_iff, hS₀]; simp
  have hz1_D0 : D.src z₁ ∈ S₀ ∧ D.dst z₁ ∉ S₀ := by
    have hz1_zf : z₁ ∈ zeroEdges f := hz1_Z
    have hfl : fourFlowFlip f zFlip z₁ = decide (G.src z₁ ∉ S₀) := by
      simp [fourFlowFlip, hz1_zf, zFlip]
    dsimp [D, flipOrientation]
    rw [hfl]
    rcases hz1_cut0 with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> simp [hs, hd]
  have hz2_D0 : D.src z₂ ∉ S₀ ∧ D.dst z₂ ∈ S₀ := by
    have hz2_zf : z₂ ∈ zeroEdges f := hz2_Z
    have hfl : fourFlowFlip f zFlip z₂ = decide (G.src z₂ ∈ S₀) := by
      simp [fourFlowFlip, hz2_zf, zFlip, hne.symm]
    dsimp [D, flipOrientation]
    rw [hfl]
    rcases hz2_cut0 with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> simp [hs, hd]
  have hcutD0 : cutEdges D S₀ = Z := by
    rw [cutEdges_flipOrientation, hS₀, hZ_def]
  have hsingle_z_pos : ∀ (U : Finset V) (z₀ z_other : E),
      Z = {z₀, z_other} → z₀ ∈ cutEdges D U → z_other ∉ cutEdges D U →
      1 ≤ (outCutEdges D U \ Z).card ∧ 1 ≤ (inCutEdges D U \ Z).card := by
    intro U z₀ z_other hZpair hz₀_in hz_not
    have hcU : cutEdges D U = cutEdges G U := cutEdges_flipOrientation G (fourFlowFlip f zFlip) U
    have hz₀_G : CrossesCut G U z₀ := (mem_cutEdges_iff G U z₀).mp (hcU ▸ hz₀_in)
    rcases hbr U z₀ hz₀_G with ⟨e', hne', hcross'⟩
    have he'_D : e' ∈ cutEdges D U := hcU.symm ▸ (mem_cutEdges_iff G U e').mpr hcross'
    have he'_notZ : e' ∉ Z := by
      rw [hZpair, Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl)
      · exact hne' rfl
      · exact hz_not he'_D
    rcases fourFlow_cut_pos_bounds hf zFlip U with ⟨hAB_U, hBA_U, _, _⟩
    change (outCutEdges D U \ Z).card ≤ 3 * (inCutEdges D U \ Z).card at hAB_U
    change (inCutEdges D U \ Z).card ≤ 3 * (outCutEdges D U \ Z).card at hBA_U
    have hne_sdiff : e' ∈ (outCutEdges D U \ Z) ∪ (inCutEdges D U \ Z) := by
      rw [← Finset.union_sdiff_distrib]
      exact Finset.mem_sdiff.mpr ⟨he'_D, he'_notZ⟩
    have hsum_pos : 1 ≤ (outCutEdges D U \ Z).card + (inCutEdges D U \ Z).card := by
      rcases Finset.mem_union.mp hne_sdiff with h1 | h2
      · have := Finset.card_pos.mpr ⟨e', h1⟩; omega
      · have := Finset.card_pos.mpr ⟨e', h2⟩; omega
    omega
  rw [hasNowhereZeroIntFlow_iff_balancedOrientation G (by norm_num : 2 ≤ 5)]
  refine ⟨fourFlowFlip f zFlip, fun S => ?_⟩
  rcases fourFlow_cut_pos_bounds hf zFlip S with ⟨hAB, hBA, _, _⟩
  set A := outCutEdges D S \ Z
  set B := inCutEdges D S \ Z
  change A.card ≤ 3 * B.card at hAB
  change B.card ≤ 3 * A.card at hBA
  set Zout := outCutEdges D S ∩ Z
  set Zin := inCutEdges D S ∩ Z
  have hout_card : (outCutEdges D S).card = A.card + Zout.card := by
    rw [← Finset.sdiff_union_inter (outCutEdges D S) Z,
      Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter _ _)]
  have hin_card : (inCutEdges D S).card = B.card + Zin.card := by
    rw [← Finset.sdiff_union_inter (inCutEdges D S) Z,
      Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter _ _)]
  have hZcard : Z.card = 2 := by rw [hZ_def, Finset.card_pair hne]
  have hZdisj : Disjoint Zout Zin :=
    (disjoint_outCutEdges_inCutEdges D S).mono Finset.inter_subset_left Finset.inter_subset_left
  have hZsum_le : Zout.card + Zin.card ≤ 2 := by
    rw [← Finset.card_union_of_disjoint hZdisj, ← hZcard]
    exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
  have hz_swap : Z = {z₂, z₁} := by rw [hZ_def, Finset.pair_comm]
  have hp4q : (outCutEdges D S).card ≤ 4 * (inCutEdges D S).card ∧
      (inCutEdges D S).card ≤ 4 * (outCutEdges D S).card := by
    rw [hout_card, hin_card]
    by_cases hsum0 : A.card + B.card = 0
    · have hnot_out2 : Zout.card ≠ 2 := by
        intro h2
        have hZout_eq : Zout = Z :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        have hz1_out : z₁ ∈ outCutEdges D S :=
          (Finset.mem_inter.mp (hZout_eq ▸ hz1_Z)).1
        have hz2_out : z₂ ∈ outCutEdges D S :=
          (Finset.mem_inter.mp (hZout_eq ▸ hz2_Z)).1
        rw [outCutEdges, Finset.mem_filter] at hz1_out hz2_out
        have hz1_inter : z₁ ∈ cutEdges D (S ∩ S₀) := by
          refine Finset.mem_union_left _ ?_
          rw [outCutEdges, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, Finset.mem_inter.mpr ⟨hz1_out.2.1, hz1_D0.1⟩,
            fun h => hz1_out.2.2 (Finset.mem_inter.mp h).1⟩
        have hz2_not_inter : z₂ ∉ cutEdges D (S ∩ S₀) := by
          rw [mem_cutEdges_iff, CrossesCut]
          rintro (⟨h1, _⟩ | ⟨_, h2'⟩)
          · exact hz2_D0.1 (Finset.mem_inter.mp h1).2
          · exact hz2_out.2.2 (Finset.mem_inter.mp h2').1
        have h1 := (hsingle_z_pos (S ∩ S₀) z₁ z₂ hZ_def hz1_inter hz2_not_inter).2
        rcases Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one h1) with ⟨e, he⟩
        rw [Finset.mem_sdiff, inCutEdges, Finset.mem_filter] at he
        have he_dst_S : D.dst e ∈ S := (Finset.mem_inter.mp he.1.2.2).1
        have he_dst_S0 : D.dst e ∈ S₀ := (Finset.mem_inter.mp he.1.2.2).2
        by_cases hsrc_S : D.src e ∈ S
        · have hsrc_not_S0 : D.src e ∉ S₀ :=
            fun hs0 => he.1.2.1 (Finset.mem_inter.mpr ⟨hsrc_S, hs0⟩)
          have he_Z : e ∈ Z := by
            rw [← hcutD0, mem_cutEdges_iff]
            exact Or.inr ⟨hsrc_not_S0, he_dst_S0⟩
          exact he.2 he_Z
        · have he_B : e ∈ B := by
            refine Finset.mem_sdiff.mpr ⟨?_, he.2⟩
            rw [inCutEdges, Finset.mem_filter]
            exact ⟨Finset.mem_univ _, hsrc_S, he_dst_S⟩
          have := Finset.card_pos.mpr ⟨e, he_B⟩
          omega
      have hnot_in2 : Zin.card ≠ 2 := by
        intro h2
        have hZin_eq : Zin = Z :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        have hz1_in : z₁ ∈ inCutEdges D S :=
          (Finset.mem_inter.mp (hZin_eq ▸ hz1_Z)).1
        have hz2_in : z₂ ∈ inCutEdges D S :=
          (Finset.mem_inter.mp (hZin_eq ▸ hz2_Z)).1
        rw [inCutEdges, Finset.mem_filter] at hz1_in hz2_in
        have hz2_inter : z₂ ∈ cutEdges D (S ∩ S₀) := by
          refine Finset.mem_union_right _ ?_
          rw [inCutEdges, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, fun h => hz2_in.2.1 (Finset.mem_inter.mp h).1,
            Finset.mem_inter.mpr ⟨hz2_in.2.2, hz2_D0.2⟩⟩
        have hz1_not_inter : z₁ ∉ cutEdges D (S ∩ S₀) := by
          rw [mem_cutEdges_iff, CrossesCut]
          rintro (⟨h1, _⟩ | ⟨_, h2'⟩)
          · exact hz1_in.2.1 (Finset.mem_inter.mp h1).1
          · exact hz1_D0.2 (Finset.mem_inter.mp h2').2
        have h1 := (hsingle_z_pos (S ∩ S₀) z₂ z₁ hz_swap hz2_inter hz1_not_inter).1
        rcases Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one h1) with ⟨e, he⟩
        rw [Finset.mem_sdiff, outCutEdges, Finset.mem_filter] at he
        have he_src_S : D.src e ∈ S := (Finset.mem_inter.mp he.1.2.1).1
        have he_src_S0 : D.src e ∈ S₀ := (Finset.mem_inter.mp he.1.2.1).2
        by_cases hdst_S : D.dst e ∈ S
        · have hdst_not_S0 : D.dst e ∉ S₀ :=
            fun hs0 => he.1.2.2 (Finset.mem_inter.mpr ⟨hdst_S, hs0⟩)
          have he_Z : e ∈ Z := by
            rw [← hcutD0, mem_cutEdges_iff]
            exact Or.inl ⟨he_src_S0, hdst_not_S0⟩
          exact he.2 he_Z
        · have he_A : e ∈ A := by
            refine Finset.mem_sdiff.mpr ⟨?_, he.2⟩
            rw [outCutEdges, Finset.mem_filter]
            exact ⟨Finset.mem_univ _, he_src_S, hdst_S⟩
          have := Finset.card_pos.mpr ⟨e, he_A⟩
          omega
      have hnot_1 : Zout.card + Zin.card ≠ 1 := by
        intro h1
        have htot1 : (cutEdges G S).card = 1 := by
          rw [← cutEdges_flipOrientation G (fourFlowFlip f zFlip) S, card_cutEdges,
            hout_card, hin_card]
          omega
        rcases Finset.card_eq_one.mp htot1 with ⟨e₀, he₀⟩
        have hc0 : CrossesCut G S e₀ :=
          (mem_cutEdges_iff G S e₀).mp (he₀ ▸ Finset.mem_singleton_self e₀)
        rcases hbr S e₀ hc0 with ⟨e', hne', hc'⟩
        have hm' : e' ∈ cutEdges G S := (mem_cutEdges_iff G S e').mpr hc'
        rw [he₀, Finset.mem_singleton] at hm'
        exact hne' hm'
      omega
    · have hA1 : 1 ≤ A.card := by omega
      have hB1 : 1 ≤ B.card := by omega
      constructor
      · by_cases hzo2 : Zout.card = 2
        · have hZout_eq : Zout = Z :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
          have hz1_out : z₁ ∈ outCutEdges D S :=
            (Finset.mem_inter.mp (hZout_eq ▸ hz1_Z)).1
          have hz2_out : z₂ ∈ outCutEdges D S :=
            (Finset.mem_inter.mp (hZout_eq ▸ hz2_Z)).1
          rw [outCutEdges, Finset.mem_filter] at hz1_out hz2_out
          have hz1_inter : z₁ ∈ cutEdges D (S ∩ S₀) := by
            refine Finset.mem_union_left _ ?_
            rw [outCutEdges, Finset.mem_filter]
            exact ⟨Finset.mem_univ _, Finset.mem_inter.mpr ⟨hz1_out.2.1, hz1_D0.1⟩,
              fun h => hz1_out.2.2 (Finset.mem_inter.mp h).1⟩
          have hz2_not_inter : z₂ ∉ cutEdges D (S ∩ S₀) := by
            rw [mem_cutEdges_iff, CrossesCut]
            rintro (⟨h1, _⟩ | ⟨_, h2'⟩)
            · exact hz2_D0.1 (Finset.mem_inter.mp h1).2
            · exact hz2_out.2.2 (Finset.mem_inter.mp h2').1
          have hz2_sdiff : z₂ ∈ cutEdges D (S \ S₀) := by
            refine Finset.mem_union_left _ ?_
            rw [outCutEdges, Finset.mem_filter]
            exact ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hz2_out.2.1, hz2_D0.1⟩,
              fun h => hz2_out.2.2 (Finset.mem_sdiff.mp h).1⟩
          have hz1_not_sdiff : z₁ ∉ cutEdges D (S \ S₀) := by
            rw [mem_cutEdges_iff, CrossesCut]
            rintro (⟨h1, _⟩ | ⟨_, h2'⟩)
            · exact (Finset.mem_sdiff.mp h1).2 hz1_D0.1
            · exact hz1_out.2.2 (Finset.mem_sdiff.mp h2').1
          have hb_inter := (hsingle_z_pos (S ∩ S₀) z₁ z₂ hZ_def hz1_inter hz2_not_inter).2
          have hb_sdiff := (hsingle_z_pos (S \ S₀) z₂ z₁ hz_swap hz2_sdiff hz1_not_sdiff).2
          have hsub_inter : inCutEdges D (S ∩ S₀) \ Z ⊆ B := by
            intro e he
            rw [Finset.mem_sdiff, inCutEdges, Finset.mem_filter] at he
            by_cases hs : D.src e ∈ S
            · have hs0 : D.src e ∉ S₀ :=
                fun h0 => he.1.2.1 (Finset.mem_inter.mpr ⟨hs, h0⟩)
              have heZ : e ∈ Z := by
                rw [← hcutD0, mem_cutEdges_iff]
                exact Or.inr ⟨hs0, (Finset.mem_inter.mp he.1.2.2).2⟩
              exact False.elim (he.2 heZ)
            · refine Finset.mem_sdiff.mpr ⟨?_, he.2⟩
              rw [inCutEdges, Finset.mem_filter]
              exact ⟨Finset.mem_univ _, hs, (Finset.mem_inter.mp he.1.2.2).1⟩
          have hsub_sdiff : inCutEdges D (S \ S₀) \ Z ⊆ B := by
            intro e he
            rw [Finset.mem_sdiff, inCutEdges, Finset.mem_filter] at he
            by_cases hs : D.src e ∈ S
            · have hs0 : D.src e ∈ S₀ := by
                by_contra hns0
                exact he.1.2.1 (Finset.mem_sdiff.mpr ⟨hs, hns0⟩)
              have heZ : e ∈ Z := by
                rw [← hcutD0, mem_cutEdges_iff]
                exact Or.inl ⟨hs0, (Finset.mem_sdiff.mp he.1.2.2).2⟩
              exact False.elim (he.2 heZ)
            · refine Finset.mem_sdiff.mpr ⟨?_, he.2⟩
              rw [inCutEdges, Finset.mem_filter]
              exact ⟨Finset.mem_univ _, hs, (Finset.mem_sdiff.mp he.1.2.2).1⟩
          have hdisj_B : Disjoint (inCutEdges D (S ∩ S₀) \ Z) (inCutEdges D (S \ S₀) \ Z) := by
            rw [Finset.disjoint_left]
            intro e h1 h2
            rw [Finset.mem_sdiff, inCutEdges, Finset.mem_filter] at h1 h2
            exact (Finset.mem_sdiff.mp h2.1.2.2).2 (Finset.mem_inter.mp h1.1.2.2).2
          have hB2 : 2 ≤ B.card := by
            have hcu := Finset.card_le_card (Finset.union_subset hsub_inter hsub_sdiff)
            rw [Finset.card_union_of_disjoint hdisj_B] at hcu
            omega
          omega
        · omega
      · by_cases hzi2 : Zin.card = 2
        · have hZin_eq : Zin = Z :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
          have hz1_in : z₁ ∈ inCutEdges D S :=
            (Finset.mem_inter.mp (hZin_eq ▸ hz1_Z)).1
          have hz2_in : z₂ ∈ inCutEdges D S :=
            (Finset.mem_inter.mp (hZin_eq ▸ hz2_Z)).1
          rw [inCutEdges, Finset.mem_filter] at hz1_in hz2_in
          have hz2_inter : z₂ ∈ cutEdges D (S ∩ S₀) := by
            refine Finset.mem_union_right _ ?_
            rw [inCutEdges, Finset.mem_filter]
            exact ⟨Finset.mem_univ _, fun h => hz2_in.2.1 (Finset.mem_inter.mp h).1,
              Finset.mem_inter.mpr ⟨hz2_in.2.2, hz2_D0.2⟩⟩
          have hz1_not_inter : z₁ ∉ cutEdges D (S ∩ S₀) := by
            rw [mem_cutEdges_iff, CrossesCut]
            rintro (⟨h1, _⟩ | ⟨_, h2'⟩)
            · exact hz1_in.2.1 (Finset.mem_inter.mp h1).1
            · exact hz1_D0.2 (Finset.mem_inter.mp h2').2
          have hz1_sdiff : z₁ ∈ cutEdges D (S \ S₀) := by
            refine Finset.mem_union_right _ ?_
            rw [inCutEdges, Finset.mem_filter]
            exact ⟨Finset.mem_univ _, fun h => hz1_in.2.1 (Finset.mem_sdiff.mp h).1,
              Finset.mem_sdiff.mpr ⟨hz1_in.2.2, hz1_D0.2⟩⟩
          have hz2_not_sdiff : z₂ ∉ cutEdges D (S \ S₀) := by
            rw [mem_cutEdges_iff, CrossesCut]
            rintro (⟨h1, _⟩ | ⟨_, h2'⟩)
            · exact hz2_in.2.1 (Finset.mem_sdiff.mp h1).1
            · exact (Finset.mem_sdiff.mp h2').2 hz2_D0.2
          have ha_inter := (hsingle_z_pos (S ∩ S₀) z₂ z₁ hz_swap hz2_inter hz1_not_inter).1
          have ha_sdiff := (hsingle_z_pos (S \ S₀) z₁ z₂ hZ_def hz1_sdiff hz2_not_sdiff).1
          have hsub_inter : outCutEdges D (S ∩ S₀) \ Z ⊆ A := by
            intro e he
            rw [Finset.mem_sdiff, outCutEdges, Finset.mem_filter] at he
            by_cases hd : D.dst e ∈ S
            · have hd0 : D.dst e ∉ S₀ :=
                fun h0 => he.1.2.2 (Finset.mem_inter.mpr ⟨hd, h0⟩)
              have heZ : e ∈ Z := by
                rw [← hcutD0, mem_cutEdges_iff]
                exact Or.inl ⟨(Finset.mem_inter.mp he.1.2.1).2, hd0⟩
              exact False.elim (he.2 heZ)
            · refine Finset.mem_sdiff.mpr ⟨?_, he.2⟩
              rw [outCutEdges, Finset.mem_filter]
              exact ⟨Finset.mem_univ _, (Finset.mem_inter.mp he.1.2.1).1, hd⟩
          have hsub_sdiff : outCutEdges D (S \ S₀) \ Z ⊆ A := by
            intro e he
            rw [Finset.mem_sdiff, outCutEdges, Finset.mem_filter] at he
            by_cases hd : D.dst e ∈ S
            · have hd0 : D.dst e ∈ S₀ := by
                by_contra hnd0
                exact he.1.2.2 (Finset.mem_sdiff.mpr ⟨hd, hnd0⟩)
              have heZ : e ∈ Z := by
                rw [← hcutD0, mem_cutEdges_iff]
                exact Or.inr ⟨(Finset.mem_sdiff.mp he.1.2.1).2, hd0⟩
              exact False.elim (he.2 heZ)
            · refine Finset.mem_sdiff.mpr ⟨?_, he.2⟩
              rw [outCutEdges, Finset.mem_filter]
              exact ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp he.1.2.1).1, hd⟩
          have hdisj_A : Disjoint (outCutEdges D (S ∩ S₀) \ Z) (outCutEdges D (S \ S₀) \ Z) := by
            rw [Finset.disjoint_left]
            intro e h1 h2
            rw [Finset.mem_sdiff, outCutEdges, Finset.mem_filter] at h1 h2
            exact (Finset.mem_sdiff.mp h2.1.2.1).2 (Finset.mem_inter.mp h1.1.2.1).2
          have hA2 : 2 ≤ A.card := by
            have hcu := Finset.card_le_card (Finset.union_subset hsub_inter hsub_sdiff)
            rw [Finset.card_union_of_disjoint hdisj_A] at hcu
            omega
          omega
        · omega
  change (5 : ℤ) * |((outCutEdges D S).card : ℤ) - ((inCutEdges D S).card : ℤ)| ≤
    ((5 : ℤ) - 2) * ((cutEdges G S).card : ℤ)
  have hcard_sum : (cutEdges G S).card = (outCutEdges D S).card + (inCutEdges D S).card := by
    rw [← cutEdges_flipOrientation G (fourFlowFlip f zFlip) S, card_cutEdges]
  rw [hcard_sum]
  rcases le_or_gt 0 (((outCutEdges D S).card : ℤ) - ((inCutEdges D S).card : ℤ)) with h0 | h0
  · rw [abs_of_nonneg h0]; omega
  · rw [abs_of_neg h0]; omega

/-- **`r_f(G) ≤ 2` Six-Cut Exclusion `5`-Flow Theorem**:
every finite bridgeless oriented multigraph `G` admitting an integer `4`-flow `f` with at most `2`
zero edges (`(zeroEdges f).card ≤ 2`) such that no `6`-edge cut contains two zero edges of `f`
(`∀ S, (cutEdges G S ∩ zeroEdges f).card = 2 → (cutEdges G S).card ≠ 6`) admits a nowhere-zero
integer `5`-flow. (Note that `2`-, `3`-, `4`-, `5`-, and `(≥ 7)`-edge cuts containing both zero
edges are handled unconditionally.) -/
theorem hasNowhereZeroIntFlow_five_of_isBridgeless_of_intFourFlow_le_two_of_no_sixCut
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G)
    {f : E → ℤ} (hf : IsIntFourFlow G f) (hcard : (zeroEdges f).card ≤ 2)
    (hno6 : ∀ S : Finset V, (cutEdges G S ∩ zeroEdges f).card = 2 → (cutEdges G S).card ≠ 6) :
    HasNowhereZeroIntFlow G 5 := by
  by_cases hle1 : (zeroEdges f).card ≤ 1
  · refine hasNowhereZeroIntFlow_five_of_isBridgeless_of_flowResistance_le_one hbr ?_
    rw [flowResistance_le_iff]
    exact ⟨f, hf, hle1⟩
  · have heq2 : (zeroEdges f).card = 2 := by omega
    rcases Finset.card_eq_two.mp heq2 with ⟨z₁, z₂, hne, hZ⟩
    by_cases h2cut : ∃ S₀ : Finset V, cutEdges G S₀ = {z₁, z₂}
    · rcases h2cut with ⟨S₀, hS₀⟩
      exact hasNowhereZeroIntFlow_five_of_isBridgeless_of_intFourFlow_twoCut hbr hf hne hZ hS₀
    · push Not at h2cut
      rw [hasNowhereZeroIntFlow_iff_balancedOrientation G (by norm_num : 2 ≤ 5)]
      refine ⟨fourFlowFlip f (fun _ => false), fun S => ?_⟩
      set D := flipOrientation G (fourFlowFlip f (fun _ => false))
      set Z := zeroEdges f
      set A := outCutEdges D S \ Z
      set B := inCutEdges D S \ Z
      rcases fourFlow_cut_pos_bounds hf (fun _ => false) S with ⟨hAB, hBA, _, _⟩
      change A.card ≤ 3 * B.card at hAB
      change B.card ≤ 3 * A.card at hBA
      set Zout := outCutEdges D S ∩ Z
      set Zin := inCutEdges D S ∩ Z
      have hout_card : (outCutEdges D S).card = A.card + Zout.card := by
        rw [← Finset.sdiff_union_inter (outCutEdges D S) Z,
          Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter _ _)]
      have hin_card : (inCutEdges D S).card = B.card + Zin.card := by
        rw [← Finset.sdiff_union_inter (inCutEdges D S) Z,
          Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter _ _)]
      have hcut_eq_D : cutEdges D S = cutEdges G S :=
        cutEdges_flipOrientation G (fourFlowFlip f (fun _ => false)) S
      have hz_card : (cutEdges G S ∩ Z).card = Zout.card + Zin.card := by
        have hzeq : cutEdges D S ∩ Z = Zout ∪ Zin := by
          dsimp [cutEdges, Zout, Zin]
          exact Finset.union_inter_distrib_right _ _ _
        have hdisj : Disjoint Zout Zin :=
          (disjoint_outCutEdges_inCutEdges D S).mono Finset.inter_subset_left Finset.inter_subset_left
        rw [← hcut_eq_D, hzeq, Finset.card_union_of_disjoint hdisj]
      have htot_card : (cutEdges G S).card = A.card + B.card + Zout.card + Zin.card := by
        rw [← hcut_eq_D, card_cutEdges, hout_card, hin_card]; omega
      have hZle2 : (cutEdges G S ∩ Z).card ≤ 2 :=
        (Finset.card_le_card Finset.inter_subset_right).trans hcard
      have hp4q : (outCutEdges D S).card ≤ 4 * (inCutEdges D S).card ∧
          (inCutEdges D S).card ≤ 4 * (outCutEdges D S).card := by
        rw [hout_card, hin_card]
        by_cases hz0 : (cutEdges G S ∩ Z).card = 0
        · omega
        · by_cases hz1 : (cutEdges G S ∩ Z).card = 1
          · rcases Finset.card_eq_one.mp hz1 with ⟨e₀, he₀⟩
            have he₀_in : e₀ ∈ cutEdges G S ∩ Z := he₀ ▸ Finset.mem_singleton_self e₀
            have he₀_cut : e₀ ∈ cutEdges G S := (Finset.mem_inter.mp he₀_in).1
            rcases hbr S e₀ ((mem_cutEdges_iff G S e₀).mp he₀_cut) with ⟨e', hne', hc'⟩
            have he'_cut : e' ∈ cutEdges G S := (mem_cutEdges_iff G S e').mpr hc'
            have hge2 : 2 ≤ (cutEdges G S).card :=
              Finset.one_lt_card.mpr ⟨e', he'_cut, e₀, he₀_cut, hne'⟩
            omega
          · have hz2 : (cutEdges G S ∩ Z).card = 2 := by omega
            have hne6 := hno6 S hz2
            have hAB_pos : 1 ≤ A.card + B.card := by
              by_contra h0
              have hcz : cutEdges G S = {z₁, z₂} := by
                have hZ_eq : Z = {z₁, z₂} := hZ
                have hZ_card2 : Z.card = 2 := heq2
                have hsub : Z ⊆ cutEdges G S := by
                  have heqZ : cutEdges G S ∩ Z = Z :=
                    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
                  rw [← heqZ]; exact Finset.inter_subset_left
                have hcle : (cutEdges G S).card ≤ Z.card := by omega
                rw [← hZ_eq]
                exact (Finset.eq_of_subset_of_card_le hsub hcle).symm
              exact h2cut S hcz
            have hA1 : 1 ≤ A.card := by omega
            have hB1 : 1 ≤ B.card := by omega
            have htot6 : A.card + B.card + Zout.card + Zin.card ≠ 6 := by
              rw [← htot_card]; exact hne6
            have hzz2 : Zout.card + Zin.card = 2 := by rw [← hz_card]; exact hz2
            constructor <;> omega
      change (5 : ℤ) * |((outCutEdges D S).card : ℤ) - ((inCutEdges D S).card : ℤ)| ≤
        ((5 : ℤ) - 2) * ((cutEdges G S).card : ℤ)
      have hcard_sum : (cutEdges G S).card = (outCutEdges D S).card + (inCutEdges D S).card := by
        rw [← hcut_eq_D, card_cutEdges]
      rw [hcard_sum]
      rcases le_or_gt 0 (((outCutEdges D S).card : ℤ) - ((inCutEdges D S).card : ℤ)) with h0 | h0
      · rw [abs_of_nonneg h0]; omega
      · rw [abs_of_neg h0]; omega

end TruthMines.TutteFiveFlowConjecture
