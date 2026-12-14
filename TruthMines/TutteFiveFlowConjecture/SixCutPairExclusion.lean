import Mathlib.Tactic.Linarith
import TruthMines.TutteFiveFlowConjecture.CubicCutParity
import TruthMines.TutteFiveFlowConjecture.TwoZeroQuadrantUncrossing

/-!
# Refined `(3, 1)` Oriented `6`-Cut Characterization and Independent-Pair `6`-Cut Exclusion

Isolates the exact `(3, 1)` nonzero-edge + `(2, 0)` zero-edge `6`-cut obstruction for `r_f(G) ≤ 2`
(`hasNowhereZeroIntFlow_five_of_isBridgeless_of_intFourFlow_le_two_of_no_threeOne_sixCut`) and
proves via cubic handshaking parity and Kirchhoff balance that every `(3, 1)` blocking `6`-cut on a
loopless cubic multigraph satisfies `Even S.card`, `4 ≤ S.card`, and `4 ≤ (Finset.univ \ S).card`
(`four_le_card_both_sides_of_threeOne_sixCut_cubic`, ruling out all `|S| ≤ 3` cuts, including
independent vertex pairs `|S| = 2` whose `4` nonzero cut edges always balance `2`-to-`2`).
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-- **Independent-Pair `6`-Cut Balance & `|S| ≥ 4` Blocking-Cut Lower Bound**:
on any loopless cubic multigraph `G` with an integer `4`-flow `f` of `≤ 2` zeros, every `(3, 1)`
zero-saturated `6`-edge cut `S` (the unique cut profile capable of violating Hoffman's `[1, 4]`
orientation balance under `fourFlowFlip f zFlip`) satisfies `Even S.card`, `4 ≤ S.card`, and
`4 ≤ (Finset.univ \ S).card`. In particular, an independent vertex pair `|S| = 2` (or
`|V \ S| = 2`) with `|(cutEdges G S)| = 6` always balances its `4` nonzero cut edges `2`-to-`2`
and can never obstruct a nowhere-zero `5`-flow. -/
theorem four_le_card_both_sides_of_threeOne_sixCut_cubic
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {f : E → ℤ} (hf : IsIntFourFlow G f) (hZle2 : (zeroEdges f).card ≤ 2)
    (zFlip : E → Bool) {S : Finset V}
    (hcut6 : (cutEdges G S).card = 6)
    (hout3 : (outCutEdges (flipOrientation G (fourFlowFlip f zFlip)) S \ zeroEdges f).card = 3)
    (hin1 : (inCutEdges (flipOrientation G (fourFlowFlip f zFlip)) S \ zeroEdges f).card = 1) :
    Even S.card ∧ 4 ≤ S.card ∧ 4 ≤ (Finset.univ \ S).card := by
  set D := flipOrientation G (fourFlowFlip f zFlip)
  set Z := zeroEdges f
  have hhand_S := three_mul_card_eq_two_mul_internalEdges_add_cutEdges hcubic S
  have hcut_compl_eq : cutEdges G (Finset.univ \ S) = cutEdges G S := by
    ext e
    simp only [cutEdges, outCutEdges, inCutEdges, Finset.mem_union, Finset.mem_filter,
      Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  have hcut_compl : (cutEdges G (Finset.univ \ S)).card = 6 := by
    rw [hcut_compl_eq, hcut6]
  have hhand_T := three_mul_card_eq_two_mul_internalEdges_add_cutEdges hcubic (Finset.univ \ S)
  have heven_S : Even S.card := by
    refine ⟨S.card * 2 - (internalEdges G S).card - 3, ?_⟩
    omega
  -- `|f|` is a circulation on `D` with `|f e| ≥ 1` for `e ∉ Z` and `|f e| = 0` for `e ∈ Z`
  have habs_circ : IsCirculation D (fun e => |f e|) := by
    rw [signed_circulation_iff_flipped]
    have heq : (fun e => if fourFlowFlip f zFlip e = true then -|f e| else |f e|) = f := by
      funext e
      dsimp [fourFlowFlip]
      by_cases heZ : e ∈ zeroEdges f
      · have hf0 : f e = 0 := (Finset.mem_filter.mp heZ).2
        simp [heZ, hf0]
      · have hf0 : f e ≠ 0 := fun h0 => heZ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
        simp only [heZ, ↓reduceIte]
        by_cases hneg : f e < 0
        · simp [decide_eq_true hneg, abs_of_neg hneg]
        · have hpos : 0 < f e := lt_of_le_of_ne (not_lt.mp hneg) (Ne.symm hf0)
          simp [decide_eq_false hneg, abs_of_pos hpos]
    rw [heq]; exact hf.1
  -- All `2` zero edges of `f` cross `cutEdges G S` (`Z ⊆ cutEdges G S` and `Z.card = 2`)
  have hZ_in_cut : Z ⊆ cutEdges G S ∧ Z.card = 2 := by
    have hcutD : cutEdges D S = cutEdges G S :=
      cutEdges_flipOrientation G (fourFlowFlip f zFlip) S
    have hsplit :
        (cutEdges D S).card =
          (outCutEdges D S \ Z).card + (inCutEdges D S \ Z).card + (cutEdges D S ∩ Z).card := by
      have h1 : cutEdges D S \ Z = (outCutEdges D S \ Z) ∪ (inCutEdges D S \ Z) := by
        dsimp [cutEdges]; exact Finset.union_sdiff_distrib _ _ _
      have hdisj1 : Disjoint (outCutEdges D S \ Z) (inCutEdges D S \ Z) :=
        (disjoint_outCutEdges_inCutEdges D S).mono Finset.sdiff_subset Finset.sdiff_subset
      have h2 := Finset.card_sdiff_add_card_inter (cutEdges D S) Z
      rw [← h2, h1, Finset.card_union_of_disjoint hdisj1]
    rw [hcutD] at hsplit
    have hinter2 : (cutEdges G S ∩ Z).card = 2 := by omega
    have hZ2 : Z.card = 2 := by
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := cutEdges G S) (s₂ := Z))
      omega
    have heqZ : cutEdges G S ∩ Z = Z :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact ⟨by rw [← heqZ]; exact Finset.inter_subset_left, hZ2⟩
  -- Key helper: if `U` has `U.card = 2`, `(cutEdges G U).card = 6`, and `Z ⊆ cutEdges G U`,
  -- then `(outCutEdges D U \ Z).card ≤ 2` and `(inCutEdges D U \ Z).card ≤ 2`!
  have hno_card2 :
      ∀ (U : Finset V), U.card = 2 → (cutEdges G U).card = 6 → Z ⊆ cutEdges G U →
        (outCutEdges D U \ Z).card ≤ 2 ∧ (inCutEdges D U \ Z).card ≤ 2 := by
    intro U hU2 hUcut6 hZsubU
    have hUhand := three_mul_card_eq_two_mul_internalEdges_add_cutEdges hcubic U
    have hUint0 : (internalEdges G U).card = 0 := by omega
    have hpos_notZ : ∀ e : E, e ∉ Z → 1 ≤ |f e| := by
      intro e heZ
      have hnz : f e ≠ 0 := fun h0 => heZ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
      exact Int.one_le_abs hnz
    have hsum_eq :
        ∀ P : E → Prop, [DecidablePred P] →
          ∑ e ∈ Finset.univ.filter P, |f e| = ∑ e ∈ Finset.univ.filter P \ Z, |f e| := by
      intro P _
      symm
      refine Finset.sum_subset Finset.sdiff_subset fun e he hnot => ?_
      by_contra hne0
      have heZ : e ∈ zeroEdges f := by
        by_contra hnotZ; exact hnot (Finset.mem_sdiff.mpr ⟨he, hnotZ⟩)
      rw [zeroEdges, Finset.mem_filter] at heZ
      exact hne0 (by simp [heZ.2])
    have hloopD : ∀ e : E, D.src e ≠ D.dst e := by
      intro e; dsimp [D, flipOrientation]
      cases fourFlowFlip f zFlip e
      · exact hcubic.1 e
      · exact (hcubic.1 e).symm
    have hincD_eq : ∀ v : V, incidentEdges D v = incidentEdges G v := by
      intro v; ext e
      simp only [incidentEdges, D, flipOrientation, Finset.mem_filter, Finset.mem_univ, true_and]
      cases fourFlowFlip f zFlip e <;> tauto
    -- First, no vertex `v : V` can be incident to both edges of `Z`!
    have hincZ_le1 : ∀ v : V, (incidentEdges D v ∩ Z).card ≤ 1 := by
      intro v
      by_contra hgt1
      set Sv := Finset.univ.filter (fun e : E => D.src e = v) \ Z
      set Dv := Finset.univ.filter (fun e : E => D.dst e = v) \ Z
      have hinc3 : (incidentEdges D v).card = 3 := by
        rw [hincD_eq v]; exact card_incidentEdges_of_isLooplessCubic hcubic v
      have hZ_le2_v : (incidentEdges D v ∩ Z).card ≤ 2 :=
        (Finset.card_le_card Finset.inter_subset_right).trans hZ_in_cut.2.le
      have hZ_eq2_v : (incidentEdges D v ∩ Z).card = 2 := by omega
      have hdiff1 : (incidentEdges D v \ Z).card = 1 := by
        have := Finset.card_sdiff_add_card_inter (incidentEdges D v) Z
        omega
      have hSD_union : incidentEdges D v \ Z = Sv ∪ Dv := by
        ext e
        simp only [incidentEdges, Sv, Dv, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and]
        tauto
      have hdisj_v : Disjoint Sv Dv := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        rw [Finset.mem_sdiff, Finset.mem_filter] at h1 h2
        exact hloopD e (h1.1.2.trans h2.1.2.symm)
      have hSD1 : Sv.card + Dv.card = 1 := by
        rw [← Finset.card_union_of_disjoint hdisj_v, ← hSD_union, hdiff1]
      have hbal_v := habs_circ v
      rw [hsum_eq (fun e => D.dst e = v), hsum_eq (fun e => D.src e = v)] at hbal_v
      change ∑ e ∈ Dv, |f e| = ∑ e ∈ Sv, |f e| at hbal_v
      rcases Finset.card_eq_one.mp hdiff1 with ⟨e₀, he₀⟩
      have he₀_notZ : e₀ ∉ Z := (Finset.mem_sdiff.mp (he₀ ▸ Finset.mem_singleton_self e₀)).2
      have h1_e₀ : 1 ≤ |f e₀| := hpos_notZ e₀ he₀_notZ
      rw [hSD_union] at he₀
      by_cases hSv1 : Sv.card = 1
      · have hDv0 : Dv = ∅ := Finset.card_eq_zero.mp (by omega)
        have hSv_eq : Sv = {e₀} := by rw [hDv0, Finset.union_empty] at he₀; exact he₀
        rw [hDv0, hSv_eq, Finset.sum_empty, Finset.sum_singleton] at hbal_v
        linarith
      · have hSv0 : Sv = ∅ := Finset.card_eq_zero.mp (by omega)
        have hDv_eq : Dv = {e₀} := by rw [hSv0, Finset.empty_union] at he₀; exact he₀
        rw [hDv_eq, hSv0, Finset.sum_singleton, Finset.sum_empty] at hbal_v
        linarith
    -- Write `U = {u₁, u₂}`; since `Z` has `2` edges in `cutEdges G U`, each of `u₁, u₂` is incident to `1`!
    rcases Finset.card_eq_two.mp hU2 with ⟨u₁, u₂, hu_ne, hU_pair⟩
    have hZ_sub_inc : Z ⊆ (incidentEdges D u₁ ∩ Z) ∪ (incidentEdges D u₂ ∩ Z) := by
      intro z hz
      have hcut_z := hZsubU hz
      rw [mem_cutEdges_iff, hU_pair] at hcut_z
      have hincG : z ∈ incidentEdges G u₁ ∨ z ∈ incidentEdges G u₂ := by
        rcases hcut_z with ⟨hs, _⟩ | ⟨_, hd⟩
        · rcases Finset.mem_insert.mp hs with h1 | h2
          · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h1⟩)
          · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Finset.mem_singleton.mp h2)⟩)
        · rcases Finset.mem_insert.mp hd with h1 | h2
          · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h1⟩)
          · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (Finset.mem_singleton.mp h2)⟩)
      rcases hincG with h1 | h2
      · rw [← hincD_eq u₁] at h1
        exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h1, hz⟩)
      · rw [← hincD_eq u₂] at h2
        exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h2, hz⟩)
    have hincZ_eq1 : ∀ u ∈ U, (incidentEdges D u ∩ Z).card = 1 := by
      have hc := (Finset.card_le_card hZ_sub_inc).trans (Finset.card_union_le _ _)
      have h1 := hincZ_le1 u₁
      have h2 := hincZ_le1 u₂
      have hZ2 := hZ_in_cut.2
      intro u hu
      rw [hU_pair] at hu
      rcases Finset.mem_insert.mp hu with rfl | hu2
      · omega
      · rw [Finset.mem_singleton.mp hu2]; omega
    -- Hence at every `u ∈ U`, `Su.card + Du.card = 2`, and `∑_{Du} |f| = ∑_{Su} |f|` forces `Su.card ≤ 1` and `Du.card ≤ 1`!
    have hdeg_le1 :
        ∀ u ∈ U,
          (Finset.univ.filter (fun e : E => D.src e = u) \ Z).card ≤ 1 ∧
          (Finset.univ.filter (fun e : E => D.dst e = u) \ Z).card ≤ 1 := by
      intro u hu
      set Su := Finset.univ.filter (fun e : E => D.src e = u) \ Z
      set Du := Finset.univ.filter (fun e : E => D.dst e = u) \ Z
      have hinc3 : (incidentEdges D u).card = 3 := by
        rw [hincD_eq u]; exact card_incidentEdges_of_isLooplessCubic hcubic u
      have hSD_union : incidentEdges D u \ Z = Su ∪ Du := by
        ext e
        simp only [incidentEdges, Su, Du, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and]
        tauto
      have hdisj_SD : Disjoint Su Du := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        rw [Finset.mem_sdiff, Finset.mem_filter] at h1 h2
        exact hloopD e (h1.1.2.trans h2.1.2.symm)
      have hSD2 : Su.card + Du.card = 2 := by
        have h1 := Finset.card_sdiff_add_card_inter (incidentEdges D u) Z
        have h2 := hincZ_eq1 u hu
        rw [← Finset.card_union_of_disjoint hdisj_SD, ← hSD_union]; omega
      have hbal_u := habs_circ u
      rw [hsum_eq (fun e => D.dst e = u), hsum_eq (fun e => D.src e = u)] at hbal_u
      change ∑ e ∈ Du, |f e| = ∑ e ∈ Su, |f e| at hbal_u
      have hSu_sum_ge : (Su.card : ℤ) ≤ ∑ e ∈ Su, |f e| := by
        have := Finset.card_nsmul_le_sum Su _ (1 : ℤ)
          (fun e he => hpos_notZ e (Finset.mem_sdiff.mp he).2)
        simpa using this
      have hDu_sum_ge : (Du.card : ℤ) ≤ ∑ e ∈ Du, |f e| := by
        have := Finset.card_nsmul_le_sum Du _ (1 : ℤ)
          (fun e he => hpos_notZ e (Finset.mem_sdiff.mp he).2)
        simpa using this
      constructor
      · by_contra hgt
        have hDu0 : Du = ∅ := Finset.card_eq_zero.mp (by omega)
        rw [hDu0, Finset.sum_empty] at hbal_u
        have : (2 : ℤ) ≤ Su.card := by exact_mod_cast (show 2 ≤ Su.card by omega)
        linarith
      · by_contra hgt
        have hSu0 : Su = ∅ := Finset.card_eq_zero.mp (by omega)
        rw [hSu0, Finset.sum_empty] at hbal_u
        have : (2 : ℤ) ≤ Du.card := by exact_mod_cast (show 2 ≤ Du.card by omega)
        linarith
    have hout_sub :
        outCutEdges D U \ Z ⊆
          (Finset.univ.filter (fun e : E => D.src e = u₁) \ Z) ∪
          (Finset.univ.filter (fun e : E => D.src e = u₂) \ Z) := by
      intro e he
      rcases Finset.mem_sdiff.mp he with ⟨hout, hnotZ⟩
      rw [outCutEdges, Finset.mem_filter, hU_pair] at hout
      rcases Finset.mem_insert.mp hout.2.1 with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, hnotZ⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton.mp h2⟩, hnotZ⟩)
    have hin_sub :
        inCutEdges D U \ Z ⊆
          (Finset.univ.filter (fun e : E => D.dst e = u₁) \ Z) ∪
          (Finset.univ.filter (fun e : E => D.dst e = u₂) \ Z) := by
      intro e he
      rcases Finset.mem_sdiff.mp he with ⟨hin, hnotZ⟩
      rw [inCutEdges, Finset.mem_filter, hU_pair] at hin
      rcases Finset.mem_insert.mp hin.2.2 with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, hnotZ⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton.mp h2⟩, hnotZ⟩)
    have hu1_mem : u₁ ∈ U := by rw [hU_pair]; exact Finset.mem_insert_self _ _
    have hu2_mem : u₂ ∈ U := by rw [hU_pair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hd1 := hdeg_le1 u₁ hu1_mem
    have hd2 := hdeg_le1 u₂ hu2_mem
    have ho_le := (Finset.card_le_card hout_sub).trans (Finset.card_union_le _ _)
    have hi_le := (Finset.card_le_card hin_sub).trans (Finset.card_union_le _ _)
    exact ⟨by omega, by omega⟩
  have hS_ge4 : 4 ≤ S.card := by
    by_contra hlt4
    have hS2 : S.card = 2 := by omega
    have h2 := (hno_card2 S hS2 hcut6 hZ_in_cut.1).1
    omega
  have hT_ge4 : 4 ≤ (Finset.univ \ S).card := by
    by_contra hlt4
    have hT2 : (Finset.univ \ S).card = 2 := by omega
    have hZsubT : Z ⊆ cutEdges G (Finset.univ \ S) := by
      rw [hcut_compl_eq]; exact hZ_in_cut.1
    have hin_compl : inCutEdges D (Finset.univ \ S) = outCutEdges D S := by
      ext e; simp [inCutEdges, outCutEdges]
    have h2 := (hno_card2 (Finset.univ \ S) hT2 hcut_compl hZsubT).2
    rw [hin_compl] at h2
    omega
  exact ⟨heven_S, hS_ge4, hT_ge4⟩


/-- **Refined `(3, 1)` Oriented `6`-Cut Exclusion `5`-Flow Theorem**:
every finite bridgeless oriented multigraph `G` admitting an integer `4`-flow `f` with
`(zeroEdges f).card ≤ 2` admits a nowhere-zero integer `5`-flow unless for **every** zero-edge
orientation `zFlip : E → Bool` there exists a zero-saturated `6`-edge cut `S` whose `4` nonzero cut
edges split `3`-out and `1`-in (`(outCutEdges D S \ zeroEdges f).card = 3` and
`(inCutEdges D S \ zeroEdges f).card = 1`) with all zero edges leaving `S`
(`zeroEdges f ⊆ outCutEdges D S`). In particular, `6`-edge cuts whose `4` nonzero edges split
`2`-to-`2` (or whose zero edges do not both align with the `3`-edge majority direction) never
obstruct a nowhere-zero `5`-flow. -/
theorem hasNowhereZeroIntFlow_five_of_isBridgeless_of_intFourFlow_le_two_of_no_threeOne_sixCut
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G)
    {f : E → ℤ} (hf : IsIntFourFlow G f) (hcard : (zeroEdges f).card ≤ 2)
    (zFlip : E → Bool)
    (hno31 : ∀ S : Finset V, (cutEdges G S).card = 6 →
      let D := flipOrientation G (fourFlowFlip f zFlip)
      ¬ (zeroEdges f ⊆ outCutEdges D S ∧
         (outCutEdges D S \ zeroEdges f).card = 3 ∧
         (inCutEdges D S \ zeroEdges f).card = 1)) :
    HasNowhereZeroIntFlow G 5 := by
  by_contra hnot
  by_cases hle1 : (zeroEdges f).card ≤ 1
  · exact hnot (hasNowhereZeroIntFlow_five_of_isBridgeless_of_flowResistance_le_one hbr
      ((flowResistance_le_iff G 1).mpr ⟨f, hf, hle1⟩))
  · have heq2 : (zeroEdges f).card = 2 := by omega
    rcases Finset.card_eq_two.mp heq2 with ⟨z₁, z₂, hne, hZ⟩
    by_cases h2cut : ∃ S₀ : Finset V, cutEdges G S₀ = {z₁, z₂}
    · rcases h2cut with ⟨S₀, hS₀⟩
      exact hnot (hasNowhereZeroIntFlow_five_of_isBridgeless_of_intFourFlow_twoCut hbr hf hne hZ hS₀)
    · push Not at h2cut
      rcases exists_saturated_sixCut_of_not_balanced hbr hf hne hZ h2cut zFlip hnot with
        ⟨S, hz1, hz2, hout3, hin1, hcut6⟩
      apply hno31 S hcut6
      refine ⟨?_, hout3, hin1⟩
      rw [hZ]
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he2
      · exact hz1
      · rw [Finset.mem_singleton.mp he2]; exact hz2

/-- **Cubic `r_f(G) ≤ 2` Large-Side `(3, 1)` `6`-Cut Exclusion `5`-Flow Theorem**:
on any finite bridgeless loopless cubic multigraph `G` with an integer `4`-flow `f` of `≤ 2` zeros,
`G` admits a nowhere-zero integer `5`-flow whenever there is a zero-edge orientation `zFlip`
admitting no `(3, 1)` zero-saturated `6`-edge cut `S` of **even cardinality `4 ≤ S.card` and
`4 ≤ (Finset.univ \ S).card`** (all `|S| = 2` independent-pair `6`-cuts are automatically balanced
`2`-to-`2` and excluded unconditionally). -/
theorem hasNowhereZeroIntFlow_five_of_isBridgeless_of_isLooplessCubic_of_intFourFlow_le_two_of_no_large_threeOne_sixCut
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G) (hcubic : IsLooplessCubic G)
    {f : E → ℤ} (hf : IsIntFourFlow G f) (hcard : (zeroEdges f).card ≤ 2)
    (zFlip : E → Bool)
    (hno31_large : ∀ S : Finset V,
      Even S.card → 4 ≤ S.card → 4 ≤ (Finset.univ \ S).card → (cutEdges G S).card = 6 →
      let D := flipOrientation G (fourFlowFlip f zFlip)
      ¬ (zeroEdges f ⊆ outCutEdges D S ∧
         (outCutEdges D S \ zeroEdges f).card = 3 ∧
         (inCutEdges D S \ zeroEdges f).card = 1)) :
    HasNowhereZeroIntFlow G 5 := by
  refine hasNowhereZeroIntFlow_five_of_isBridgeless_of_intFourFlow_le_two_of_no_threeOne_sixCut
    hbr hf hcard zFlip fun S hcut6 hbad => ?_
  rcases four_le_card_both_sides_of_threeOne_sixCut_cubic hcubic hf hcard zFlip hcut6 hbad.2.1 hbad.2.2 with
    ⟨heven, h4S, h4T⟩
  exact hno31_large S heven h4S h4T hcut6 hbad

end TruthMines.TutteFiveFlowConjecture
