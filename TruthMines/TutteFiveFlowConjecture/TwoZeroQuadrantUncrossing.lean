import TruthMines.TutteFiveFlowConjecture.AdjacentZerosFiveFlow

/-!
# Submodular `4`-Quadrant Uncrossing Theorem for `r_f(G) ≤ 2`

Sharpens the `r_f(G) ≤ 2` cut-margin regime via non-negative slack uncrossing
(`exists_quadrant_cuts_le_ten_of_not_fiveFlow_of_intFourFlow_le_two`,
`hasNowhereZeroIntFlow_five_of_isBridgeless_of_flowResistance_le_two_of_nontrivial_cut_ge_six`):
if `G` is bridgeless with `|zeroEdges f| ≤ 2` and `¬ HasNowhereZeroIntFlow G 5`, then
`zeroEdges f = {z₁, z₂}` has four pairwise-distinct endpoints partitioned into four nonempty
pairwise-disjoint quadrants `Q₁₁, Q₁₀, Q₀₁, Q₀₀` (each with `3 ≤ (univ \ Q).card`) satisfying
`(cutEdges G Q₁₀).card + (cutEdges G Q₀₁).card ≤ 10` and
`(cutEdges G Q₁₁).card + (cutEdges G Q₁₀).card + (cutEdges G Q₀₁).card + (cutEdges G Q₀₀).card ≤ 20`.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors


/-- Helper extracting a normalized saturated `(3, 1)` blocking `6`-cut `S ⊆ V` whenever a specific
zero-edge reorientation `zFlip` fails to satisfy Hoffman's `[1, 4]` balanced-orientation bound
and `zeroEdges f = {z₁, z₂}` is not itself a `2`-edge cut. -/
private lemma exists_saturated_sixCut_of_not_balanced
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G)
    {f : E → ℤ} (hf : IsIntFourFlow G f)
    {z₁ z₂ : E} (hne : z₁ ≠ z₂) (hZ : zeroEdges f = {z₁, z₂})
    (hno2 : ∀ S₀ : Finset V, cutEdges G S₀ ≠ {z₁, z₂})
    (zFlip : E → Bool)
    (hnot : ¬ HasNowhereZeroIntFlow G 5) :
    ∃ S : Finset V,
      let D := flipOrientation G (fourFlowFlip f zFlip)
      z₁ ∈ outCutEdges D S ∧ z₂ ∈ outCutEdges D S ∧
      (outCutEdges D S \ zeroEdges f).card = 3 ∧
      (inCutEdges D S \ zeroEdges f).card = 1 ∧
      (cutEdges G S).card = 6 := by
  set Z := zeroEdges f
  set D := flipOrientation G (fourFlowFlip f zFlip)
  have hfail : ∃ T : Finset V,
      ¬ ((outCutEdges D T).card ≤ 4 * (inCutEdges D T).card ∧
         (inCutEdges D T).card ≤ 4 * (outCutEdges D T).card) := by
    by_contra hall
    push Not at hall
    apply hnot
    rw [hasNowhereZeroIntFlow_iff_balancedOrientation G (by norm_num : 2 ≤ 5)]
    refine ⟨fourFlowFlip f zFlip, fun T => ?_⟩
    have hpq := hall T
    have hc : (cutEdges G T).card = (outCutEdges D T).card + (inCutEdges D T).card := by
      rw [← cutEdges_flipOrientation G (fourFlowFlip f zFlip) T, card_cutEdges]
    change (5 : ℤ) * |((outCutEdges D T).card : ℤ) - ((inCutEdges D T).card : ℤ)| ≤
      ((5 : ℤ) - 2) * ((cutEdges G T).card : ℤ)
    rw [hc]
    rcases le_or_gt 0 (((outCutEdges D T).card : ℤ) - ((inCutEdges D T).card : ℤ)) with h0 | h0
    · rw [abs_of_nonneg h0]; omega
    · rw [abs_of_neg h0]; omega
  rcases hfail with ⟨T, hT_fail⟩
  -- Normalize `S := T` if `outCutEdges > 4 * inCutEdges`, else `S := Finset.univ \ T`
  have hcompl_out : ∀ U : Finset V, outCutEdges D (Finset.univ \ U) = inCutEdges D U := by
    intro U; ext e; simp [outCutEdges, inCutEdges]
  have hcompl_in : ∀ U : Finset V, inCutEdges D (Finset.univ \ U) = outCutEdges D U := by
    intro U; ext e; simp [outCutEdges, inCutEdges]
  have hexS : ∃ S : Finset V, 4 * (inCutEdges D S).card < (outCutEdges D S).card := by
    by_cases h1 : (outCutEdges D T).card ≤ 4 * (inCutEdges D T).card
    · refine ⟨Finset.univ \ T, ?_⟩
      rw [hcompl_in, hcompl_out]; omega
    · exact ⟨T, by omega⟩
  rcases hexS with ⟨S, hS_gt⟩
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
  have hZcard : Z.card = 2 := by rw [show Z = {z₁, z₂} from hZ, Finset.card_pair hne]
  have hZdisj : Disjoint Zout Zin :=
    (disjoint_outCutEdges_inCutEdges D S).mono Finset.inter_subset_left Finset.inter_subset_left
  have hZsum : Zout.card + Zin.card ≤ 2 := by
    have hsub : Zout ∪ Zin ⊆ Z :=
      Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
    have := Finset.card_le_card hsub
    rwa [Finset.card_union_of_disjoint hZdisj, hZcard] at this
  -- If `B.card = 0`, then `A.card = 0`, so `cutEdges G S ⊆ Z`; bridgelessness forces `= {z₁, z₂}`!
  have hB_pos : 1 ≤ B.card := by
    by_contra hB0
    have hAB0 : A.card = 0 ∧ B.card = 0 := by omega
    have hZout_pos : 1 ≤ Zout.card := by omega
    have hsubZ : cutEdges G S ⊆ Z := by
      rw [← cutEdges_flipOrientation G (fourFlowFlip f zFlip) S]
      intro e he
      rcases Finset.mem_union.mp he with ho | hi
      · by_contra hnotZ
        have : e ∈ A := Finset.mem_sdiff.mpr ⟨ho, hnotZ⟩
        have := Finset.card_pos.mpr ⟨e, this⟩; omega
      · by_contra hnotZ
        have : e ∈ B := Finset.mem_sdiff.mpr ⟨hi, hnotZ⟩
        have := Finset.card_pos.mpr ⟨e, this⟩; omega
    rcases Finset.card_pos.mp hZout_pos with ⟨e₀, he₀⟩
    have he₀_cut : e₀ ∈ cutEdges G S := by
      rw [← cutEdges_flipOrientation G (fourFlowFlip f zFlip) S]
      exact Finset.mem_union_left _ (Finset.mem_inter.mp he₀).1
    rcases hbr S e₀ ((mem_cutEdges_iff G S e₀).mp he₀_cut) with ⟨e₁, hne₀₁, he₁⟩
    have hge2 : 2 ≤ (cutEdges G S).card :=
      Finset.one_lt_card.mpr ⟨e₀, he₀_cut, e₁, (mem_cutEdges_iff G S e₁).mpr he₁, hne₀₁.symm⟩
    have heqZ : cutEdges G S = {z₁, z₂} := by
      rw [← hZ]
      exact Finset.eq_of_subset_of_card_le hsubZ (by omega)
    exact hno2 S heqZ
  -- Now `B.card ≥ 1`, `A.card ≤ 3 * B.card`, `Zout.card + Zin.card ≤ 2`, and `4*(B + Zin) < A + Zout`
  -- forces `B.card = 1`, `A.card = 3`, `Zout.card = 2`, `Zin.card = 0`!
  have hvals : B.card = 1 ∧ A.card = 3 ∧ Zout.card = 2 ∧ Zin.card = 0 := by omega
  have hZout_eq : Zout = Z :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  have hz1_out : z₁ ∈ outCutEdges D S := by
    have : z₁ ∈ Zout := by rw [hZout_eq, show Z = {z₁, z₂} from hZ]; simp
    exact (Finset.mem_inter.mp this).1
  have hz2_out : z₂ ∈ outCutEdges D S := by
    have : z₂ ∈ Zout := by rw [hZout_eq, show Z = {z₁, z₂} from hZ]; simp
    exact (Finset.mem_inter.mp this).1
  have hcut6 : (cutEdges G S).card = 6 := by
    rw [← cutEdges_flipOrientation G (fourFlowFlip f zFlip) S, card_cutEdges, hout_card, hin_card]
    omega
  exact ⟨S, hz1_out, hz2_out, hvals.2.1, hvals.1, hcut6⟩

/-- **Submodular `4`-Quadrant Uncrossing Theorem for `|zeroEdges f| ≤ 2`**:
if `G` is a finite bridgeless oriented multigraph admitting an integer `4`-flow `f` with
`(zeroEdges f).card ≤ 2` and `¬ HasNowhereZeroIntFlow G 5`, then `zeroEdges f = {z₁, z₂}` (`z₁ ≠ z₂`)
and there exist two crossing `6`-cuts `S₁, S₂ ⊆ V` whose four pairwise-disjoint quadrants
`Q₁₁ = S₁ ∩ S₂`, `Q₁₀ = S₁ \ S₂`, `Q₀₁ = S₂ \ S₁`, `Q₀₀ = univ \ (S₁ ∪ S₂)` each contain a
distinct endpoint of `{z₁, z₂}` (so each quadrant is nonempty with `3 ≤ (univ \ Q).card`) and
satisfy `(cutEdges G Q₁₀).card + (cutEdges G Q₀₁).card ≤ 10` and
`(cutEdges G Q₁₁).card + (cutEdges G Q₁₀).card + (cutEdges G Q₀₁).card + (cutEdges G Q₀₀).card ≤ 20`. -/
theorem exists_quadrant_cuts_le_ten_of_not_fiveFlow_of_intFourFlow_le_two
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G)
    {f : E → ℤ} (hf : IsIntFourFlow G f) (hle : (zeroEdges f).card ≤ 2)
    (hnot : ¬ HasNowhereZeroIntFlow G 5) :
    ∃ (z₁ z₂ : E) (S₁ S₂ : Finset V),
      z₁ ≠ z₂ ∧ zeroEdges f = {z₁, z₂} ∧
      (cutEdges G S₁).card = 6 ∧ (cutEdges G S₂).card = 6 ∧
      G.src z₁ ∈ S₁ ∩ S₂ ∧
      G.src z₂ ∈ S₁ \ S₂ ∧
      G.dst z₂ ∈ S₂ \ S₁ ∧
      G.dst z₁ ∈ Finset.univ \ (S₁ ∪ S₂) ∧
      (cutEdges G (S₁ \ S₂)).card + (cutEdges G (S₂ \ S₁)).card ≤ 10 ∧
      (cutEdges G (S₁ ∩ S₂)).card + (cutEdges G (S₁ \ S₂)).card +
        (cutEdges G (S₂ \ S₁)).card + (cutEdges G (Finset.univ \ (S₁ ∪ S₂))).card ≤ 20 := by
  have hcard2 : (zeroEdges f).card = 2 := by
    by_contra hne2
    have hle1 : flowResistance G ≤ 1 :=
      (flowResistance_le_iff G 1).mpr ⟨f, hf, by omega⟩
    exact hnot (hasNowhereZeroIntFlow_five_of_isBridgeless_of_flowResistance_le_one hbr hle1)
  rcases Finset.card_eq_two.mp hcard2 with ⟨z₁, z₂, hne, hZ⟩
  have hno2 : ∀ S₀ : Finset V, cutEdges G S₀ ≠ {z₁, z₂} := fun S₀ hS₀ =>
    hnot (hasNowhereZeroIntFlow_five_of_isBridgeless_of_intFourFlow_twoCut hbr hf hne hZ hS₀)
  let zFlip₁ : E → Bool := fun _ => false
  let zFlip₂ : E → Bool := fun e => decide (e = z₂)
  rcases exists_saturated_sixCut_of_not_balanced hbr hf hne hZ hno2 zFlip₁ hnot with
    ⟨S₁, hz1_S1, hz2_S1, hA1, hB1, hcut1⟩
  rcases exists_saturated_sixCut_of_not_balanced hbr hf hne hZ hno2 zFlip₂ hnot with
    ⟨S₂, hz1_S2, hz2_S2, hA2, hB2, hcut2⟩
  set Z := zeroEdges f
  have hz1_Z : z₁ ∈ zeroEdges f := by change z₁ ∈ Z; rw [hZ]; simp
  have hz2_Z : z₂ ∈ zeroEdges f := by change z₂ ∈ Z; rw [hZ]; simp
  -- Extract exact endpoint memberships of `z₁` and `z₂` in `S₁` and `S₂`
  have hu1_S1 : G.src z₁ ∈ S₁ ∧ G.dst z₁ ∉ S₁ := by
    have h := (Finset.mem_filter.mp hz1_S1).2
    simpa [flipOrientation, fourFlowFlip, hz1_Z, zFlip₁] using h
  have hu2_S1 : G.src z₂ ∈ S₁ ∧ G.dst z₂ ∉ S₁ := by
    have h := (Finset.mem_filter.mp hz2_S1).2
    simpa [flipOrientation, fourFlowFlip, hz2_Z, zFlip₁] using h
  have hu1_S2 : G.src z₁ ∈ S₂ ∧ G.dst z₁ ∉ S₂ := by
    have h := (Finset.mem_filter.mp hz1_S2).2
    simpa [flipOrientation, fourFlowFlip, hz1_Z, zFlip₂, hne] using h
  have hv2_S2 : G.dst z₂ ∈ S₂ ∧ G.src z₂ ∉ S₂ := by
    have h := (Finset.mem_filter.mp hz2_S2).2
    simpa [flipOrientation, fourFlowFlip, hz2_Z, zFlip₂] using h
  have hq11 : G.src z₁ ∈ S₁ ∩ S₂ := Finset.mem_inter.mpr ⟨hu1_S1.1, hu1_S2.1⟩
  have hq10 : G.src z₂ ∈ S₁ \ S₂ := Finset.mem_sdiff.mpr ⟨hu2_S1.1, hv2_S2.2⟩
  have hq01 : G.dst z₂ ∈ S₂ \ S₁ := Finset.mem_sdiff.mpr ⟨hv2_S2.1, hu2_S1.2⟩
  have hq00 : G.dst z₁ ∈ Finset.univ \ (S₁ ∪ S₂) :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
      (Finset.mem_union.mp h).elim hu1_S1.2 hu1_S2.2⟩
  -- Nonzero edges coincide in direction for `D₁` and `D₂`!
  set D₁ := flipOrientation G (fourFlowFlip f zFlip₁)
  set D₂ := flipOrientation G (fourFlowFlip f zFlip₂)
  have hD12_nz : ∀ e : E, e ∉ Z → D₂.src e = D₁.src e ∧ D₂.dst e = D₁.dst e := by
    intro e he
    have he' : e ∉ zeroEdges f := he
    simp [D₁, D₂, flipOrientation, fourFlowFlip, he']
  -- Prove `Δ(S₁) = 0` and `Δ(S₂) = 0` on `fPos e = |f e|`, hence no nonzero edge crosses `Q₁₀ ↔ Q₀₁`!
  let fPos : E → ℤ := fun e => |f e|
  have hfPos_circ : IsCirculation D₁ fPos := by
    rw [signed_circulation_iff_flipped]
    have heq : (fun e => if fourFlowFlip f zFlip₁ e then -fPos e else fPos e) = f := by
      ext e; dsimp [fourFlowFlip, fPos]
      by_cases heZ : e ∈ zeroEdges f
      · simp [heZ, (Finset.mem_filter.mp heZ).2]
      · simp only [heZ, ↓reduceIte]
        by_cases hn : f e < 0
        · simp [hn, abs_of_neg hn]
        · simp [hn, abs_of_nonneg (not_lt.mp hn)]
    rw [heq]; exact hf.1
  have hfPos_nz : ∀ e : E, e ∉ Z → 1 ≤ fPos e ∧ fPos e ≤ 3 := by
    intro e he
    have hnz : f e ≠ 0 := fun h0 => he (Finset.mem_filter.mpr ⟨Finset.mem_univ e, h0⟩)
    have hlt := hf.2 e; rw [abs_lt] at hlt
    refine ⟨abs_pos.mpr hnz, ?_⟩; dsimp [fPos]; rw [abs_le]; omega
  have hfPos_zero : ∀ e ∈ Z, fPos e = 0 := fun e he => by
    simp [fPos, (Finset.mem_filter.mp he).2]
  -- Non-negative slack function `Δ(U) = ∑_{in \ Z} (3 - fPos) + ∑_{out \ Z} (fPos - 1) = 3*|in \ Z| - |out \ Z|`
  have hDelta_eq : ∀ U : Finset V,
      ∑ e ∈ inCutEdges D₁ U \ Z, (3 - fPos e) + ∑ e ∈ outCutEdges D₁ U \ Z, (fPos e - 1) =
        3 * ((inCutEdges D₁ U \ Z).card : ℤ) - ((outCutEdges D₁ U \ Z).card : ℤ) := by
    intro U
    have hbal := circulation_cut_eq hfPos_circ U
    have hin_eq : ∑ e ∈ inCutEdges D₁ U, fPos e = ∑ e ∈ inCutEdges D₁ U \ Z, fPos e := by
      have hu := Finset.sdiff_union_inter (inCutEdges D₁ U) Z
      conv_lhs => rw [← hu]
      rw [Finset.sum_union (Finset.disjoint_sdiff_inter _ _),
        Finset.sum_eq_zero (fun e he => hfPos_zero e (Finset.mem_inter.mp he).2), add_zero]
    have hout_eq : ∑ e ∈ outCutEdges D₁ U, fPos e = ∑ e ∈ outCutEdges D₁ U \ Z, fPos e := by
      have hu := Finset.sdiff_union_inter (outCutEdges D₁ U) Z
      conv_lhs => rw [← hu]
      rw [Finset.sum_union (Finset.disjoint_sdiff_inter _ _),
        Finset.sum_eq_zero (fun e he => hfPos_zero e (Finset.mem_inter.mp he).2), add_zero]
    have h1 : ∑ e ∈ inCutEdges D₁ U \ Z, (3 - fPos e) =
        3 * ((inCutEdges D₁ U \ Z).card : ℤ) - ∑ e ∈ inCutEdges D₁ U \ Z, fPos e := by
      rw [Finset.sum_sub_distrib]; simp [mul_comm]
    have h2 : ∑ e ∈ outCutEdges D₁ U \ Z, (fPos e - 1) =
        (∑ e ∈ outCutEdges D₁ U \ Z, fPos e) - ((outCutEdges D₁ U \ Z).card : ℤ) := by
      rw [Finset.sum_sub_distrib]; simp
    linarith
  have hout2_eq : outCutEdges D₂ S₂ \ Z = outCutEdges D₁ S₂ \ Z := by
    ext e; simp only [Finset.mem_sdiff, outCutEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨⟨hs, hd⟩, heZ⟩
    · rcases hD12_nz e heZ with ⟨h1, h2⟩; exact ⟨⟨h1 ▸ hs, h2 ▸ hd⟩, heZ⟩
    · rcases hD12_nz e heZ with ⟨h1, h2⟩; exact ⟨⟨h1.symm ▸ hs, h2.symm ▸ hd⟩, heZ⟩
  have hin2_eq : inCutEdges D₂ S₂ \ Z = inCutEdges D₁ S₂ \ Z := by
    ext e; simp only [Finset.mem_sdiff, inCutEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨⟨hs, hd⟩, heZ⟩
    · rcases hD12_nz e heZ with ⟨h1, h2⟩; exact ⟨⟨h1 ▸ hs, h2 ▸ hd⟩, heZ⟩
    · rcases hD12_nz e heZ with ⟨h1, h2⟩; exact ⟨⟨h1.symm ▸ hs, h2.symm ▸ hd⟩, heZ⟩
  have hDelta1_zero :
      ∑ e ∈ inCutEdges D₁ S₁ \ Z, (3 - fPos e) + ∑ e ∈ outCutEdges D₁ S₁ \ Z, (fPos e - 1) = 0 := by
    rw [hDelta_eq S₁, hA1, hB1]; norm_num
  have hDelta2_zero :
      ∑ e ∈ inCutEdges D₁ S₂ \ Z, (3 - fPos e) + ∑ e ∈ outCutEdges D₁ S₂ \ Z, (fPos e - 1) = 0 := by
    rw [hDelta_eq S₂, ← hout2_eq, ← hin2_eq, hA2, hB2]; norm_num
  -- Every nonzero edge `e ∉ Z` therefore cannot connect `S₁ \ S₂` and `S₂ \ S₁`!
  have hno_diag_nz : ∀ e : E, e ∉ Z →
      ¬ ((G.src e ∈ S₁ \ S₂ ∧ G.dst e ∈ S₂ \ S₁) ∨ (G.src e ∈ S₂ \ S₁ ∧ G.dst e ∈ S₁ \ S₂)) := by
    intro e heZ hdiag
    have hD1_diag :
        (D₁.src e ∈ S₁ \ S₂ ∧ D₁.dst e ∈ S₂ \ S₁) ∨
        (D₁.src e ∈ S₂ \ S₁ ∧ D₁.dst e ∈ S₁ \ S₂) := by
      dsimp [D₁, flipOrientation]
      by_cases hfl : fourFlowFlip f zFlip₁ e = true <;> simp only [hfl, ↓reduceIte]
      · rcases hdiag with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h2, h1⟩
        · exact Or.inl ⟨h2, h1⟩
      · exact hdiag
    have hbnd := hfPos_nz e heZ
    have hnonneg_in : ∀ U : Finset V, ∀ e' ∈ inCutEdges D₁ U \ Z, 0 ≤ 3 - fPos e' :=
      fun _ e' he' => by have := (hfPos_nz e' (Finset.mem_sdiff.mp he').2).2; omega
    have hnonneg_out : ∀ U : Finset V, ∀ e' ∈ outCutEdges D₁ U \ Z, 0 ≤ fPos e' - 1 :=
      fun _ e' he' => by have := (hfPos_nz e' (Finset.mem_sdiff.mp he').2).1; omega
    rcases hD1_diag with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · rcases Finset.mem_sdiff.mp hs with ⟨hs1, hs2⟩
      rcases Finset.mem_sdiff.mp hd with ⟨hd2, hd1⟩
      have he_out1 : e ∈ outCutEdges D₁ S₁ \ Z :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ e, hs1, hd1⟩, heZ⟩
      have he_in2 : e ∈ inCutEdges D₁ S₂ \ Z :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ e, hs2, hd2⟩, heZ⟩
      have hle1 := Finset.single_le_sum (hnonneg_out S₁) he_out1
      have hle2 := Finset.single_le_sum (hnonneg_in S₂) he_in2
      have hpos1 : 0 ≤ ∑ e' ∈ inCutEdges D₁ S₁ \ Z, (3 - fPos e') :=
        Finset.sum_nonneg (hnonneg_in S₁)
      have hpos2 : 0 ≤ ∑ e' ∈ outCutEdges D₁ S₂ \ Z, (fPos e' - 1) :=
        Finset.sum_nonneg (hnonneg_out S₂)
      linarith
    · rcases Finset.mem_sdiff.mp hs with ⟨hs2, hs1⟩
      rcases Finset.mem_sdiff.mp hd with ⟨hd1, hd2⟩
      have he_in1 : e ∈ inCutEdges D₁ S₁ \ Z :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ e, hs1, hd1⟩, heZ⟩
      have he_out2 : e ∈ outCutEdges D₁ S₂ \ Z :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ e, hs2, hd2⟩, heZ⟩
      have hle1 := Finset.single_le_sum (hnonneg_in S₁) he_in1
      have hle2 := Finset.single_le_sum (hnonneg_out S₂) he_out2
      have hpos1 : 0 ≤ ∑ e' ∈ outCutEdges D₁ S₁ \ Z, (fPos e' - 1) :=
        Finset.sum_nonneg (hnonneg_out S₁)
      have hpos2 : 0 ≤ ∑ e' ∈ inCutEdges D₁ S₂ \ Z, (3 - fPos e') :=
        Finset.sum_nonneg (hnonneg_in S₂)
      linarith
  -- Pointwise indicator counting across the 4 quadrants!
  let cInd (U : Finset V) (e : E) : ℕ := if e ∈ cutEdges G U then 1 else 0
  have hcard_cInd : ∀ U : Finset V, (cutEdges G U).card = ∑ e : E, cInd U e := by
    intro U; simp [cInd]
  have hcInd_le1 : ∀ (U : Finset V) (e : E), cInd U e ≤ 1 := by
    intro U e; dsimp [cInd]; split_ifs <;> omega
  have hnc10_z1 : ¬ CrossesCut G (S₁ \ S₂) z₁ := by
    dsimp [CrossesCut]
    have h1 : G.src z₁ ∉ S₁ \ S₂ := fun h => (Finset.mem_sdiff.mp h).2 hu1_S2.1
    have h2 : G.dst z₁ ∉ S₁ \ S₂ := fun h => hu1_S1.2 (Finset.mem_sdiff.mp h).1
    tauto
  have hnc01_z1 : ¬ CrossesCut G (S₂ \ S₁) z₁ := by
    dsimp [CrossesCut]
    have h1 : G.src z₁ ∉ S₂ \ S₁ := fun h => (Finset.mem_sdiff.mp h).2 hu1_S1.1
    have h2 : G.dst z₁ ∉ S₂ \ S₁ := fun h => hu1_S2.2 (Finset.mem_sdiff.mp h).1
    tauto
  have hnc11_z2 : ¬ CrossesCut G (S₁ ∩ S₂) z₂ := by
    dsimp [CrossesCut]
    have h1 : G.src z₂ ∉ S₁ ∩ S₂ := fun h => hv2_S2.2 (Finset.mem_inter.mp h).2
    have h2 : G.dst z₂ ∉ S₁ ∩ S₂ := fun h => hu2_S1.2 (Finset.mem_inter.mp h).1
    tauto
  have hnc00_z2 : ¬ CrossesCut G (Finset.univ \ (S₁ ∪ S₂)) z₂ := by
    dsimp [CrossesCut]
    have h1 : G.src z₂ ∉ Finset.univ \ (S₁ ∪ S₂) :=
      fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ hu2_S1.1)
    have h2 : G.dst z₂ ∉ Finset.univ \ (S₁ ∪ S₂) :=
      fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ hv2_S2.1)
    tauto
  have hc1_z1 : cInd S₁ z₁ = 1 := by
    simp [cInd, mem_cutEdges_iff, show CrossesCut G S₁ z₁ from Or.inl hu1_S1]
  have hc2_z1 : cInd S₂ z₁ = 1 := by
    simp [cInd, mem_cutEdges_iff, show CrossesCut G S₂ z₁ from Or.inl hu1_S2]
  have hc1_z2 : cInd S₁ z₂ = 1 := by
    simp [cInd, mem_cutEdges_iff, show CrossesCut G S₁ z₂ from Or.inl hu2_S1]
  have hc2_z2 : cInd S₂ z₂ = 1 := by
    simp [cInd, mem_cutEdges_iff, show CrossesCut G S₂ z₂ from Or.inr ⟨hv2_S2.2, hv2_S2.1⟩]
  have hpt_10_01 : ∀ e : E,
      (cInd (S₁ \ S₂) e + cInd (S₂ \ S₁) e) + (if e = z₁ then 2 else 0) ≤
        cInd S₁ e + cInd S₂ e := by
    intro e
    by_cases he1 : e = z₁
    · subst e
      have h0a : cInd (S₁ \ S₂) z₁ = 0 := by simp [cInd, mem_cutEdges_iff, hnc10_z1]
      have h0b : cInd (S₂ \ S₁) z₁ = 0 := by simp [cInd, mem_cutEdges_iff, hnc01_z1]
      simp only [↓reduceIte, h0a, h0b, hc1_z1, hc2_z1]; omega
    · by_cases he2 : e = z₂
      · subst e
        have hle1 := hcInd_le1 (S₁ \ S₂) z₂
        have hle2 := hcInd_le1 (S₂ \ S₁) z₂
        simp only [he1, ↓reduceIte, hc1_z2, hc2_z2]; omega
      · simp only [he1, ↓reduceIte, add_zero]
        have heZ : e ∉ Z := by
          rw [show Z = {z₁, z₂} from hZ, Finset.mem_insert, Finset.mem_singleton]
          tauto
        have hnd := hno_diag_nz e heZ
        dsimp [cInd]
        by_cases hs1 : G.src e ∈ S₁ <;> by_cases hs2 : G.src e ∈ S₂ <;>
          by_cases hd1 : G.dst e ∈ S₁ <;> by_cases hd2 : G.dst e ∈ S₂ <;>
          simp only [mem_cutEdges_iff, CrossesCut, Finset.mem_sdiff,
            hs1, hs2, hd1, hd2, not_true_eq_false, not_false_eq_true, and_self, and_false,
            false_and, or_self, or_true, true_or, ↓reduceIte] at hnd ⊢ <;>
          omega
  have hpt_sharp : ∀ e : E,
      (cInd (S₁ ∩ S₂) e + cInd (S₁ \ S₂) e + cInd (S₂ \ S₁) e +
        cInd (Finset.univ \ (S₁ ∪ S₂)) e) +
        (if e = z₁ then 2 else if e = z₂ then 2 else 0) ≤
      2 * (cInd S₁ e + cInd S₂ e) := by
    intro e
    by_cases h1 : e = z₁
    · subst e
      have hb1 := hcInd_le1 (S₁ ∩ S₂) z₁
      have hb4 := hcInd_le1 (Finset.univ \ (S₁ ∪ S₂)) z₁
      have hb2 : cInd (S₁ \ S₂) z₁ = 0 := by simp [cInd, mem_cutEdges_iff, hnc10_z1]
      have hb3 : cInd (S₂ \ S₁) z₁ = 0 := by simp [cInd, mem_cutEdges_iff, hnc01_z1]
      simp only [↓reduceIte, hb2, hb3, hc1_z1, hc2_z1]; omega
    · by_cases h2 : e = z₂
      · subst e
        have hb1 : cInd (S₁ ∩ S₂) z₂ = 0 := by simp [cInd, mem_cutEdges_iff, hnc11_z2]
        have hb4 : cInd (Finset.univ \ (S₁ ∪ S₂)) z₂ = 0 := by simp [cInd, mem_cutEdges_iff, hnc00_z2]
        have hb2 := hcInd_le1 (S₁ \ S₂) z₂
        have hb3 := hcInd_le1 (S₂ \ S₁) z₂
        simp only [h1, ↓reduceIte, hb1, hb4, hc1_z2, hc2_z2]; omega
      · simp only [h1, h2, ↓reduceIte, add_zero]
        have heZ : e ∉ Z := by
          rw [show Z = {z₁, z₂} from hZ, Finset.mem_insert, Finset.mem_singleton]
          tauto
        have hnd := hno_diag_nz e heZ
        dsimp [cInd]
        by_cases hs1 : G.src e ∈ S₁ <;> by_cases hs2 : G.src e ∈ S₂ <;>
          by_cases hd1 : G.dst e ∈ S₁ <;> by_cases hd2 : G.dst e ∈ S₂ <;>
          simp only [mem_cutEdges_iff, CrossesCut, Finset.mem_inter, Finset.mem_sdiff,
            Finset.mem_union, Finset.mem_univ, hs1, hs2, hd1, hd2,
            not_true_eq_false, not_false_eq_true, and_self, and_false,
            false_and, or_self, or_true, or_false, ↓reduceIte] at hnd ⊢ <;>
          omega
  have hsum_10 : (cutEdges G (S₁ \ S₂)).card + (cutEdges G (S₂ \ S₁)).card ≤ 10 := by
    have hle_sum := Finset.sum_le_sum (fun e (_ : e ∈ Finset.univ) => hpt_10_01 e)
    have hlhs : ∑ e : E, ((cInd (S₁ \ S₂) e + cInd (S₂ \ S₁) e) + (if e = z₁ then 2 else 0)) =
        (cutEdges G (S₁ \ S₂)).card + (cutEdges G (S₂ \ S₁)).card + 2 := by
      simp only [Finset.sum_add_distrib, ← hcard_cInd]
      simp
    have hrhs : ∑ e : E, (cInd S₁ e + cInd S₂ e) =
        (cutEdges G S₁).card + (cutEdges G S₂).card := by
      rw [Finset.sum_add_distrib, ← hcard_cInd S₁, ← hcard_cInd S₂]
    omega
  have hsum_20 :
      (cutEdges G (S₁ ∩ S₂)).card + (cutEdges G (S₁ \ S₂)).card +
        (cutEdges G (S₂ \ S₁)).card + (cutEdges G (Finset.univ \ (S₁ ∪ S₂))).card ≤ 20 := by
    have hle_sum := Finset.sum_le_sum (fun e (_ : e ∈ Finset.univ) => hpt_sharp e)
    have hfour : ∑ e : E, (if e = z₁ then (2 : ℕ) else if e = z₂ then 2 else 0) = 4 := by
      have hsplit : ∀ e : E,
          (if e = z₁ then (2 : ℕ) else if e = z₂ then 2 else 0) =
            (if e = z₁ then 2 else 0) + (if e = z₂ then 2 else 0) := by
        intro e; by_cases h1 : e = z₁
        · subst e; simp [hne]
        · simp [h1]
      simp_rw [hsplit, Finset.sum_add_distrib]
      simp
    have hrhs : ∑ e : E, 2 * (cInd S₁ e + cInd S₂ e) =
        2 * ((cutEdges G S₁).card + (cutEdges G S₂).card) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← hcard_cInd S₁, ← hcard_cInd S₂]
    have hlhs :
        (∑ e : E, ((cInd (S₁ ∩ S₂) e + cInd (S₁ \ S₂) e + cInd (S₂ \ S₁) e +
          cInd (Finset.univ \ (S₁ ∪ S₂)) e) +
          (if e = z₁ then 2 else if e = z₂ then 2 else 0))) =
        (cutEdges G (S₁ ∩ S₂)).card + (cutEdges G (S₁ \ S₂)).card +
          (cutEdges G (S₂ \ S₁)).card + (cutEdges G (Finset.univ \ (S₁ ∪ S₂))).card + 4 := by
      simp only [Finset.sum_add_distrib, hfour, ← hcard_cInd]
    omega
  exact ⟨z₁, z₂, S₁, S₂, hne, hZ, hcut1, hcut2, hq11, hq10, hq01, hq00, hsum_10, hsum_20⟩

/-- **Unconditional `r_f(G) ≤ 2` Nowhere-Zero `5`-Flow Theorem Under Nontrivial Cut `≥ 6`**:
if every vertex subset `Q ⊆ V` with `1 ≤ Q.card` and `3 ≤ (Finset.univ \ Q).card` satisfies
`6 ≤ (cutEdges G Q).card`, then `flowResistance G ≤ 2` implies `HasNowhereZeroIntFlow G 5`. -/
theorem hasNowhereZeroIntFlow_five_of_isBridgeless_of_flowResistance_le_two_of_nontrivial_cut_ge_six
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G)
    (hcut6 : ∀ Q : Finset V, 1 ≤ Q.card → 3 ≤ (Finset.univ \ Q).card → 6 ≤ (cutEdges G Q).card)
    (hrf : flowResistance G ≤ 2) :
    HasNowhereZeroIntFlow G 5 := by
  by_contra hnot
  rcases (flowResistance_le_iff G 2).mp hrf with ⟨f, hf, hle⟩
  rcases exists_quadrant_cuts_le_ten_of_not_fiveFlow_of_intFourFlow_le_two hbr hf hle hnot with
    ⟨z₁, z₂, S₁, S₂, _, _, _, _, hq11, hq10, hq01, hq00, hsum10, _⟩
  have h10_card : 1 ≤ (S₁ \ S₂).card := Finset.card_pos.mpr ⟨G.src z₂, hq10⟩
  have h01_card : 1 ≤ (S₂ \ S₁).card := Finset.card_pos.mpr ⟨G.dst z₂, hq01⟩
  have hcomp_10 : 3 ≤ (Finset.univ \ (S₁ \ S₂)).card := by
    have hsub : ({G.src z₁, G.dst z₂, G.dst z₁} : Finset V) ⊆ Finset.univ \ (S₁ \ S₂) := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hmem => ?_⟩
      rcases Finset.mem_sdiff.mp hmem with ⟨hv1, hv2⟩
      rcases hv with rfl | rfl | rfl
      · exact hv2 (Finset.mem_inter.mp hq11).2
      · exact (Finset.mem_sdiff.mp hq01).2 hv1
      · exact (Finset.mem_sdiff.mp hq00).2 (Finset.mem_union_left _ hv1)
    have hne12 : G.src z₁ ≠ G.dst z₂ := fun h =>
      (Finset.mem_sdiff.mp hq01).2 (h ▸ (Finset.mem_inter.mp hq11).1)
    have hne13 : G.src z₁ ≠ G.dst z₁ := fun h =>
      (Finset.mem_sdiff.mp hq00).2 (Finset.mem_union_left _ (h ▸ (Finset.mem_inter.mp hq11).1))
    have hne23 : G.dst z₂ ≠ G.dst z₁ := fun h =>
      (Finset.mem_sdiff.mp hq00).2 (Finset.mem_union_right _ (h ▸ (Finset.mem_sdiff.mp hq01).1))
    have hc3 : ({G.src z₁, G.dst z₂, G.dst z₁} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]),
        Finset.card_pair hne23]
    exact hc3 ▸ Finset.card_le_card hsub
  have hcomp_01 : 3 ≤ (Finset.univ \ (S₂ \ S₁)).card := by
    have hsub : ({G.src z₁, G.src z₂, G.dst z₁} : Finset V) ⊆ Finset.univ \ (S₂ \ S₁) := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hmem => ?_⟩
      rcases Finset.mem_sdiff.mp hmem with ⟨hv2, hv1⟩
      rcases hv with rfl | rfl | rfl
      · exact hv1 (Finset.mem_inter.mp hq11).1
      · exact (Finset.mem_sdiff.mp hq10).2 hv2
      · exact (Finset.mem_sdiff.mp hq00).2 (Finset.mem_union_right _ hv2)
    have hne12 : G.src z₁ ≠ G.src z₂ := fun h =>
      (Finset.mem_sdiff.mp hq10).2 (h ▸ (Finset.mem_inter.mp hq11).2)
    have hne13 : G.src z₁ ≠ G.dst z₁ := fun h =>
      (Finset.mem_sdiff.mp hq00).2 (Finset.mem_union_left _ (h ▸ (Finset.mem_inter.mp hq11).1))
    have hne23 : G.src z₂ ≠ G.dst z₁ := fun h =>
      (Finset.mem_sdiff.mp hq00).2 (Finset.mem_union_left _ (h ▸ (Finset.mem_sdiff.mp hq10).1))
    have hc3 : ({G.src z₁, G.src z₂, G.dst z₁} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]),
        Finset.card_pair hne23]
    exact hc3 ▸ Finset.card_le_card hsub
  have h6_10 := hcut6 (S₁ \ S₂) h10_card hcomp_10
  have h6_01 := hcut6 (S₂ \ S₁) h01_card hcomp_01
  omega

end TruthMines.TutteFiveFlowConjecture
