import TruthMines.TutteFiveFlowConjecture.CycleCoverAugmentation
import TruthMines.TutteFiveFlowConjecture.BalancedValuation
import TruthMines.TutteFiveFlowConjecture.FlowResistanceBounds

/-!
# Directional Zero-Set Cut-Margin `5`-Flow Theorem and `r_f(G) ≤ 1` Nowhere-Zero `5`-Flows

Combines integer `4`-flows with Hoffman–Bondy–Jaeger balanced orientations to prove
`hasNowhereZeroIntFlow_five_of_intFourFlow_signed_cut_margin`, `hasNowhereZeroIntFlow_five_of_intFourFlow_cut_bound`,
and `hasNowhereZeroIntFlow_five_of_isBridgeless_of_flowResistance_le_one`.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-! ### Directional Zero-Set Cut-Margin `5`-Flow Theorem & `r_f(G) ≤ 2` Cut Theorems -/

def fourFlowFlip {E : Type} [Fintype E] [DecidableEq E]
    (f : E → ℤ) (zFlip : E → Bool) (e : E) : Bool :=
  if e ∈ zeroEdges f then zFlip e else decide (f e < 0)

lemma fourFlow_cut_pos_bounds
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {f : E → ℤ} (hf : IsIntFourFlow G f)
    (zFlip : E → Bool) (S : Finset V) :
    (outCutEdges (flipOrientation G (fourFlowFlip f zFlip)) S \ zeroEdges f).card ≤
      3 * (inCutEdges (flipOrientation G (fourFlowFlip f zFlip)) S \ zeroEdges f).card ∧
    (inCutEdges (flipOrientation G (fourFlowFlip f zFlip)) S \ zeroEdges f).card ≤
      3 * (outCutEdges (flipOrientation G (fourFlowFlip f zFlip)) S \ zeroEdges f).card ∧
    outCutEdges (flipOrientation G (fourFlowFlip f zFlip)) S ∩ zeroEdges f =
      outCutEdges (flipOrientation G zFlip) S ∩ zeroEdges f ∧
    inCutEdges (flipOrientation G (fourFlowFlip f zFlip)) S ∩ zeroEdges f =
      inCutEdges (flipOrientation G zFlip) S ∩ zeroEdges f := by
  rcases hf with ⟨hf_circ, hf_bnd⟩
  set Z := zeroEdges f
  set D := flipOrientation G (fourFlowFlip f zFlip)
  let fPos : E → ℤ := fun e => |f e|
  have hfPos_circ : IsCirculation D fPos := by
    rw [signed_circulation_iff_flipped]
    have heq : (fun e => if fourFlowFlip f zFlip e then -fPos e else fPos e) = f := by
      ext e
      dsimp [fourFlowFlip, fPos]
      by_cases heZ : e ∈ zeroEdges f
      · have h0 : f e = 0 := (Finset.mem_filter.mp heZ).2
        simp [heZ, h0]
      · simp only [heZ, ↓reduceIte]
        by_cases hneg : f e < 0
        · simp [hneg, abs_of_neg hneg]
        · simp [hneg, abs_of_nonneg (not_lt.mp hneg)]
    rwa [heq]
  have hfPos_zero : ∀ e ∈ Z, fPos e = 0 := by
    intro e he
    have h0 : f e = 0 := (Finset.mem_filter.mp he).2
    simp [fPos, h0]
  have hfPos_nz : ∀ e : E, e ∉ Z → 1 ≤ fPos e ∧ fPos e ≤ 3 := by
    intro e he
    have hnz : f e ≠ 0 := fun h0 => he (Finset.mem_filter.mpr ⟨Finset.mem_univ e, h0⟩)
    have hlt := hf_bnd e
    rw [abs_lt] at hlt
    refine ⟨abs_pos.mpr hnz, ?_⟩
    dsimp [fPos]
    rw [abs_le]
    omega
  set A := outCutEdges D S \ Z
  set B := inCutEdges D S \ Z
  set Zout := outCutEdges D S ∩ Z
  set Zin := inCutEdges D S ∩ Z
  have hout_union : A ∪ Zout = outCutEdges D S := Finset.sdiff_union_inter _ _
  have hin_union : B ∪ Zin = inCutEdges D S := Finset.sdiff_union_inter _ _
  have hbal_f := circulation_cut_eq hfPos_circ S
  have hsum_out : ∑ e ∈ outCutEdges D S, fPos e = ∑ e ∈ A, fPos e := by
    rw [← hout_union, Finset.sum_union (Finset.disjoint_sdiff_inter _ _)]
    have hz0 : ∑ e ∈ Zout, fPos e = 0 :=
      Finset.sum_eq_zero fun e he => hfPos_zero e (Finset.mem_inter.mp he).2
    rw [hz0, add_zero]
  have hsum_in : ∑ e ∈ inCutEdges D S, fPos e = ∑ e ∈ B, fPos e := by
    rw [← hin_union, Finset.sum_union (Finset.disjoint_sdiff_inter _ _)]
    have hz0 : ∑ e ∈ Zin, fPos e = 0 :=
      Finset.sum_eq_zero fun e he => hfPos_zero e (Finset.mem_inter.mp he).2
    rw [hz0, add_zero]
  have hA_lo : (A.card : ℤ) ≤ ∑ e ∈ A, fPos e := by
    calc
      (A.card : ℤ) = ∑ _e ∈ A, (1 : ℤ) := by simp
      _ ≤ ∑ e ∈ A, fPos e :=
        Finset.sum_le_sum fun e he => (hfPos_nz e (Finset.mem_sdiff.mp he).2).1
  have hA_hi : ∑ e ∈ A, fPos e ≤ 3 * (A.card : ℤ) := by
    calc
      ∑ e ∈ A, fPos e ≤ ∑ _e ∈ A, (3 : ℤ) :=
        Finset.sum_le_sum fun e he => (hfPos_nz e (Finset.mem_sdiff.mp he).2).2
      _ = 3 * (A.card : ℤ) := by simp [mul_comm]
  have hB_lo : (B.card : ℤ) ≤ ∑ e ∈ B, fPos e := by
    calc
      (B.card : ℤ) = ∑ _e ∈ B, (1 : ℤ) := by simp
      _ ≤ ∑ e ∈ B, fPos e :=
        Finset.sum_le_sum fun e he => (hfPos_nz e (Finset.mem_sdiff.mp he).2).1
  have hB_hi : ∑ e ∈ B, fPos e ≤ 3 * (B.card : ℤ) := by
    calc
      ∑ e ∈ B, fPos e ≤ ∑ _e ∈ B, (3 : ℤ) :=
        Finset.sum_le_sum fun e he => (hfPos_nz e (Finset.mem_sdiff.mp he).2).2
      _ = 3 * (B.card : ℤ) := by simp [mul_comm]
  have hAB : A.card ≤ 3 * B.card := by
    have : (A.card : ℤ) ≤ 3 * (B.card : ℤ) := by linarith
    exact_mod_cast this
  have hBA : B.card ≤ 3 * A.card := by
    have : (B.card : ℤ) ≤ 3 * (A.card : ℤ) := by linarith
    exact_mod_cast this
  refine ⟨hAB, hBA, ?_, ?_⟩
  · ext e
    dsimp only [Zout, Z, D, outCutEdges, flipOrientation, fourFlowFlip]
    by_cases heZ : e ∈ zeroEdges f <;> simp [heZ]
  · ext e
    dsimp only [Zin, Z, D, inCutEdges, flipOrientation, fourFlowFlip]
    by_cases heZ : e ∈ zeroEdges f <;> simp [heZ]

/-- **Directional Zero-Set Cut-Margin `5`-Flow Theorem (`r_f(G)` Arbitrary)**:
let `f : E → ℤ` be an integer `4`-flow on `G` and let `zFlip : E → Bool` orient `Z = zeroEdges f`
via `D_z = flipOrientation G zFlip`. If every vertex cut `S ⊆ V` satisfies
- `z⁺(S) ≤ 4 * z⁻(S) ∧ z⁻(S) ≤ 4 * z⁺(S)` whenever `∂(S) ⊆ Z`, and
- `5 * z⁺(S) ≤ |∂(S)| + 15 * z⁻(S) + 3` and `5 * z⁻(S) ≤ |∂(S)| + 15 * z⁺(S) + 3` whenever
  `∂(S) \ Z` is nonempty,
where `z⁺(S) = |outCutEdges D_z S ∩ Z|` and `z⁻(S) = |inCutEdges D_z S ∩ Z|`, then `G` admits a
nowhere-zero integer `5`-flow. -/
theorem hasNowhereZeroIntFlow_five_of_intFourFlow_signed_cut_margin
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {f : E → ℤ} (hf : IsIntFourFlow G f)
    (zFlip : E → Bool)
    (hpure : ∀ S : Finset V, (cutEdges G S \ zeroEdges f).card = 0 →
      (outCutEdges (flipOrientation G zFlip) S ∩ zeroEdges f).card ≤
        4 * (inCutEdges (flipOrientation G zFlip) S ∩ zeroEdges f).card ∧
      (inCutEdges (flipOrientation G zFlip) S ∩ zeroEdges f).card ≤
        4 * (outCutEdges (flipOrientation G zFlip) S ∩ zeroEdges f).card)
    (hmargin : ∀ S : Finset V, 1 ≤ (cutEdges G S \ zeroEdges f).card →
      5 * (outCutEdges (flipOrientation G zFlip) S ∩ zeroEdges f).card ≤
        (cutEdges G S).card +
        15 * (inCutEdges (flipOrientation G zFlip) S ∩ zeroEdges f).card + 3 ∧
      5 * (inCutEdges (flipOrientation G zFlip) S ∩ zeroEdges f).card ≤
        (cutEdges G S).card +
        15 * (outCutEdges (flipOrientation G zFlip) S ∩ zeroEdges f).card + 3) :
    HasNowhereZeroIntFlow G 5 := by
  rw [hasNowhereZeroIntFlow_iff_balancedOrientation G (by norm_num : 2 ≤ 5)]
  refine ⟨fourFlowFlip f zFlip, fun S => ?_⟩
  rcases fourFlow_cut_pos_bounds hf zFlip S with ⟨hAB, hBA, hZout_eq, hZin_eq⟩
  set D := flipOrientation G (fourFlowFlip f zFlip)
  set Z := zeroEdges f
  set A := outCutEdges D S \ Z
  set B := inCutEdges D S \ Z
  set Zout := outCutEdges D S ∩ Z
  set Zin := inCutEdges D S ∩ Z
  have hout_card : (outCutEdges D S).card = A.card + Zout.card := by
    rw [← Finset.sdiff_union_inter (outCutEdges D S) Z,
      Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter _ _)]
  have hin_card : (inCutEdges D S).card = B.card + Zin.card := by
    rw [← Finset.sdiff_union_inter (inCutEdges D S) Z,
      Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter _ _)]
  have hcut_eq_D : cutEdges D S = cutEdges G S := cutEdges_flipOrientation G (fourFlowFlip f zFlip) S
  have hdiff_card : (cutEdges G S \ Z).card = A.card + B.card := by
    have hdeq : cutEdges D S \ Z = A ∪ B := by
      dsimp [cutEdges, A, B]
      exact Finset.union_sdiff_distrib _ _ _
    have hdisj : Disjoint A B :=
      (disjoint_outCutEdges_inCutEdges D S).mono Finset.sdiff_subset Finset.sdiff_subset
    rw [← hcut_eq_D, hdeq, Finset.card_union_of_disjoint hdisj]
  have htot_card : (cutEdges G S).card = A.card + B.card + Zout.card + Zin.card := by
    rw [← hcut_eq_D, card_cutEdges, hout_card, hin_card]
    omega
  have hp4q : (outCutEdges D S).card ≤ 4 * (inCutEdges D S).card ∧
      (inCutEdges D S).card ≤ 4 * (outCutEdges D S).card := by
    rw [hout_card, hin_card]
    by_cases h0 : (cutEdges G S \ Z).card = 0
    · have hp := hpure S h0
      rw [← hZout_eq, ← hZin_eq] at hp
      omega
    · have h1 : 1 ≤ (cutEdges G S \ Z).card := Nat.pos_of_ne_zero h0
      have hm := hmargin S h1
      rw [← hZout_eq, ← hZin_eq, htot_card] at hm
      omega
  change (5 : ℤ) * |((outCutEdges D S).card : ℤ) - ((inCutEdges D S).card : ℤ)| ≤
    ((5 : ℤ) - 2) * ((cutEdges G S).card : ℤ)
  have hcard_sum : (cutEdges G S).card = (outCutEdges D S).card + (inCutEdges D S).card := by
    rw [← hcut_eq_D, card_cutEdges]
  rw [hcard_sum]
  rcases le_or_gt 0 (((outCutEdges D S).card : ℤ) - ((inCutEdges D S).card : ℤ)) with h0 | h0
  · rw [abs_of_nonneg h0]; omega
  · rw [abs_of_neg h0]; omega

/-- **Unsigned Zero-Set Cut-Separation `5`-Flow Corollary (`5 |∂(S) ∩ Z(f)| ≤ |∂(S)| + 3`)**:
if every vertex cut `∂(S)` meeting `zeroEdges f` satisfies
`5 * (cutEdges G S ∩ zeroEdges f).card ≤ (cutEdges G S).card + 3`, then `G` admits a nowhere-zero
integer `5`-flow. -/
theorem hasNowhereZeroIntFlow_five_of_intFourFlow_cut_bound
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {f : E → ℤ} (hf : IsIntFourFlow G f)
    (hcut : ∀ S : Finset V,
      1 ≤ (cutEdges G S ∩ zeroEdges f).card →
      5 * (cutEdges G S ∩ zeroEdges f).card ≤ (cutEdges G S).card + 3) :
    HasNowhereZeroIntFlow G 5 := by
  have hZsplit : ∀ S : Finset V,
      (cutEdges G S ∩ zeroEdges f).card =
        (outCutEdges (flipOrientation G (fun _ => false)) S ∩ zeroEdges f).card +
        (inCutEdges (flipOrientation G (fun _ => false)) S ∩ zeroEdges f).card := by
    intro S
    set D₀ := flipOrientation G (fun _ => false)
    have hc : cutEdges D₀ S = cutEdges G S := cutEdges_flipOrientation G _ S
    have hzeq : cutEdges D₀ S ∩ zeroEdges f =
        (outCutEdges D₀ S ∩ zeroEdges f) ∪ (inCutEdges D₀ S ∩ zeroEdges f) := by
      dsimp [cutEdges]
      exact Finset.union_inter_distrib_right _ _ _
    have hdisj : Disjoint (outCutEdges D₀ S ∩ zeroEdges f) (inCutEdges D₀ S ∩ zeroEdges f) :=
      (disjoint_outCutEdges_inCutEdges D₀ S).mono Finset.inter_subset_left Finset.inter_subset_left
    rw [← hc, hzeq, Finset.card_union_of_disjoint hdisj]
  refine hasNowhereZeroIntFlow_five_of_intFourFlow_signed_cut_margin hf (fun _ => false)
    (fun S h0 => ?_) (fun S _ => ?_)
  · have hu := Finset.card_sdiff_add_card_inter (cutEdges G S) (zeroEdges f)
    have htot : (cutEdges G S).card = (cutEdges G S ∩ zeroEdges f).card := by omega
    have hs := hZsplit S
    by_cases hz : (cutEdges G S ∩ zeroEdges f).card = 0
    · omega
    · have hsep := hcut S (Nat.pos_of_ne_zero hz)
      omega
  · have hs := hZsplit S
    by_cases hz : (cutEdges G S ∩ zeroEdges f).card = 0
    · omega
    · have hsep := hcut S (Nat.pos_of_ne_zero hz)
      omega

/-- **Unconditional `r_f(G) ≤ 1` Nowhere-Zero `5`-Flow Theorem**:
every finite bridgeless oriented multigraph `G` (`IsBridgeless G`, with arbitrary vertex degrees)
satisfying `flowResistance G ≤ 1` admits a nowhere-zero integer `5`-flow. -/
theorem hasNowhereZeroIntFlow_five_of_isBridgeless_of_flowResistance_le_one
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G) (hrf : flowResistance G ≤ 1) :
    HasNowhereZeroIntFlow G 5 := by
  rw [flowResistance_le_iff] at hrf
  rcases hrf with ⟨f, hf, hcard⟩
  refine hasNowhereZeroIntFlow_five_of_intFourFlow_cut_bound hf fun S hz1 => ?_
  have hle1 : (cutEdges G S ∩ zeroEdges f).card ≤ 1 :=
    (Finset.card_le_card Finset.inter_subset_right).trans hcard
  rcases Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hz1) with ⟨e₀, he₀⟩
  have he₀_cut : e₀ ∈ cutEdges G S := (Finset.mem_inter.mp he₀).1
  rcases hbr S e₀ ((mem_cutEdges_iff G S e₀).mp he₀_cut) with ⟨e', hne, hcross'⟩
  have he'_cut : e' ∈ cutEdges G S := (mem_cutEdges_iff G S e').mpr hcross'
  have hcut_ge2 : 2 ≤ (cutEdges G S).card :=
    Finset.one_lt_card.mpr ⟨e', he'_cut, e₀, he₀_cut, hne⟩
  omega


end TruthMines.TutteFiveFlowConjecture
