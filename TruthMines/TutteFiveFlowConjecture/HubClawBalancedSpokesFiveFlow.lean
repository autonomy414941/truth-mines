import TruthMines.TutteFiveFlowConjecture.SignedTwoDoubleAugmentation
import TruthMines.TutteFiveFlowConjecture.CubicCutParity
import TruthMines.TutteFiveFlowConjecture.FlowResistanceThreeSharpness

/-!
# Eulerian-Balanced `(2 out, 1 in)` Hub-Spoke Double Augmentation & Girth-`≥ 5` Hub-Claw `5`-Flows

Resolves the `4`-edge `{h, u}` spoke-leaf cut obstruction for `K_{1,3}` hub-claw `{0, ±1, ±2}`
circulations (`zeroEdges f = incidentEdges G h`) by exploiting the asymmetric `(2 out, 1 in)`
hub-spoke orientation `hubBalancedSpokeFlip G h e₃`:

- Orienting one chosen spoke `e₃` **into** hub `h` and the remaining two spokes `e₁, e₂` **out of**
  `h` makes **both** `4`-edge spoke-leaf cuts `{h, u₁}` and `{h, u₂}` satisfy `z⁺ = 1 ≤ 2 = 2 * z⁻`
  **unconditionally** (requiring zero nonzero-edge margin, even if `u₁, u₂` carry `|f| = 2` wires!),
  while every `0`-zero, `1`-zero, and `3`-zero cut also holds unconditionally on any bridgeless
  loopless cubic multigraph.
- Consequently (`hasNowhereZeroIntFlow_five_of_hubClaw_intTwoFlow_balancedSpoke`), the **only**
  cuts requiring nonzero-edge margin are `2`-zero cuts `S` with `h ∈ S` and `e₃ ∉ cutEdges G S`
  (`cutEdges G S ∩ incidentEdges G h = incidentEdges G h \ {e₃}`), where a single unit wire
  `1 ≤ (cutAbsFiber (cutEdges G S) f 1).card` or cut size `5 ≤ (cutEdges G S).card` suffices.
- On any `3`-edge-connected, cyclically `5`-edge-connected, girth-`≥ 5` loopless cubic graph `G`
  (`hasNowhereZeroIntFlow_five_of_cycFive_girthFive_hubClaw_intTwoFlow`), `CubicCutParity` forces
  every `< 5`-edge cut separating `{h, u₃}` from `{u₁, u₂}` to be `S = {h, u₃}` itself, yielding a
  **cut-hypothesis-free** `5`-flow theorem whenever *at least one* of the three hub leaves carries
  an incident `|f| = 1` wire — certified non-vacuous on `petersenGraph`
  (`petersenGraph_witnesses_cycFive_girthFive_hubClaw_intTwoFlow`).
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-- `(2 out, 1 in)` hub-spoke orientation mask on `zeroEdges f = incidentEdges G h`:
orients spoke `e₃` into `h` (`D.dst e₃ = h`) and every other spoke `e ≠ e₃` out of `h`
(`D.src e = h`). -/
def hubBalancedSpokeFlip {V E : Type} [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (h : V) (e₃ : E) (e : E) : Bool :=
  if e = e₃ then decide (G.src e = h) else decide (G.dst e = h)

private lemma hubBalanced_endpoints
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e)
    (f : E → ℤ) {h : V} (hZ : zeroEdges f = incidentEdges G h) (e₃ : E) :
    let D := flipOrientation G (fourFlowFlip f (hubBalancedSpokeFlip G h e₃))
    (e₃ ∈ incidentEdges G h → D.dst e₃ = h ∧ D.src e₃ ≠ h) ∧
    (∀ e ∈ incidentEdges G h, e ≠ e₃ → D.src e = h ∧ D.dst e ≠ h) := by
  intro D
  have hmemZ : ∀ e ∈ incidentEdges G h, e ∈ zeroEdges f := fun e he => hZ ▸ he
  refine ⟨fun he₃ => ?_, fun e he hne => ?_⟩
  · have hZ3 := hmemZ e₃ he₃
    rcases (Finset.mem_filter.mp he₃).2 with hdst | hsrc
    · have hsrc_ne : G.src e₃ ≠ h := hdst ▸ hloop e₃
      simp [D, flipOrientation, fourFlowFlip, hZ3, hubBalancedSpokeFlip, hsrc_ne, hdst]
    · have hdst_ne : G.dst e₃ ≠ h := hsrc ▸ (hloop e₃).symm
      simp [D, flipOrientation, fourFlowFlip, hZ3, hubBalancedSpokeFlip, hsrc, hdst_ne]
  · have hZe := hmemZ e he
    rcases (Finset.mem_filter.mp he).2 with hdst | hsrc
    · have hsrc_ne : G.src e ≠ h := hdst ▸ hloop e
      simp [D, flipOrientation, fourFlowFlip, hZe, hubBalancedSpokeFlip, hne, hdst, hsrc_ne]
    · have hdst_ne : G.dst e ≠ h := hsrc ▸ (hloop e).symm
      simp [D, flipOrientation, fourFlowFlip, hZe, hubBalancedSpokeFlip, hne, hdst_ne, hsrc]

private lemma cut_nonzero_card_eq_intTwoFlow
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) {f : E → ℤ} (hbnd2 : ∀ e : E, |f e| ≤ 2)
    (zFlip : E → Bool) (S : Finset V) :
    let D := flipOrientation G (fourFlowFlip f zFlip)
    (cutAbsFiber (outCutEdges D S) f 3).card = 0 ∧
    (cutAbsFiber (inCutEdges D S) f 3).card = 0 ∧
    (cutAbsFiber (cutEdges G S) f 1).card =
      (cutAbsFiber (outCutEdges D S) f 1).card + (cutAbsFiber (inCutEdges D S) f 1).card ∧
    (cutEdges G S).card =
      (cutEdges G S ∩ zeroEdges f).card +
      (cutAbsFiber (outCutEdges D S) f 1).card + (cutAbsFiber (outCutEdges D S) f 2).card +
      (cutAbsFiber (inCutEdges D S) f 1).card + (cutAbsFiber (inCutEdges D S) f 2).card := by
  intro D
  have ha3 : (cutAbsFiber (outCutEdges D S) f 3).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he; have := (Finset.mem_filter.mp he).2; have := hbnd2 e; omega
  have hb3 : (cutAbsFiber (inCutEdges D S) f 3).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he; have := (Finset.mem_filter.mp he).2; have := hbnd2 e; omega
  have hcutD : cutEdges D S = cutEdges G S := cutEdges_flipOrientation G _ S
  have hdisj_oi : Disjoint (outCutEdges D S) (inCutEdges D S) := disjoint_outCutEdges_inCutEdges D S
  have hc1_split : (cutAbsFiber (cutEdges G S) f 1).card =
      (cutAbsFiber (outCutEdges D S) f 1).card + (cutAbsFiber (inCutEdges D S) f 1).card := by
    rw [← hcutD]
    have hd1 : Disjoint (cutAbsFiber (outCutEdges D S) f 1) (cutAbsFiber (inCutEdges D S) f 1) :=
      Finset.disjoint_filter_filter hdisj_oi
    have hu1 : cutAbsFiber (outCutEdges D S) f 1 ∪ cutAbsFiber (inCutEdges D S) f 1 =
        cutAbsFiber (cutEdges D S) f 1 := by
      ext e; simp [cutAbsFiber, cutEdges]; tauto
    rw [← Finset.card_union_of_disjoint hd1, hu1]
  have hpart_side : ∀ C : Finset E,
      C.card = (C ∩ zeroEdges f).card + (cutAbsFiber C f 1).card + (cutAbsFiber C f 2).card := by
    intro C
    have h01 : Disjoint (cutAbsFiber C f 0) (cutAbsFiber C f 1) := by
      rw [Finset.disjoint_left]; intro e a b
      have := (Finset.mem_filter.mp a).2; have := (Finset.mem_filter.mp b).2; omega
    have h012 : Disjoint (cutAbsFiber C f 0 ∪ cutAbsFiber C f 1) (cutAbsFiber C f 2) := by
      rw [Finset.disjoint_left]; intro e a b
      have hb := (Finset.mem_filter.mp b).2
      rcases Finset.mem_union.mp a with ha | ha <;> (have := (Finset.mem_filter.mp ha).2; omega)
    have hun : (cutAbsFiber C f 0 ∪ cutAbsFiber C f 1) ∪ cutAbsFiber C f 2 = C := by
      ext e; simp only [cutAbsFiber, Finset.mem_union, Finset.mem_filter]
      refine ⟨by rintro ((⟨he, _⟩ | ⟨he, _⟩) | ⟨he, _⟩) <;> exact he, fun he => ?_⟩
      have := abs_nonneg (f e); have := hbnd2 e
      have hc : |f e| = 0 ∨ |f e| = 1 ∨ |f e| = 2 := by omega
      rcases hc with h0 | h1 | h2
      · exact Or.inl (Or.inl ⟨he, h0⟩)
      · exact Or.inl (Or.inr ⟨he, h1⟩)
      · exact Or.inr ⟨he, h2⟩
    have hc := congrArg Finset.card hun
    rw [Finset.card_union_of_disjoint h012, Finset.card_union_of_disjoint h01,
      cutAbsFiber_zero_eq_inter_zeroEdges] at hc
    exact hc.symm
  have hcardD : (cutEdges G S).card = (outCutEdges D S).card + (inCutEdges D S).card := by
    rw [← hcutD]; exact Finset.card_union_of_disjoint hdisj_oi
  have hZ_split : (cutEdges G S ∩ zeroEdges f).card =
      (outCutEdges D S ∩ zeroEdges f).card + (inCutEdges D S ∩ zeroEdges f).card := by
    rw [← hcutD]
    have hdZ : Disjoint (outCutEdges D S ∩ zeroEdges f) (inCutEdges D S ∩ zeroEdges f) :=
      hdisj_oi.mono Finset.inter_subset_left Finset.inter_subset_left
    have huZ : (outCutEdges D S ∩ zeroEdges f) ∪ (inCutEdges D S ∩ zeroEdges f) =
        cutEdges D S ∩ zeroEdges f := by
      ext e; simp [cutEdges, Finset.mem_union, Finset.mem_inter]
      tauto
    rw [← Finset.card_union_of_disjoint hdZ, huZ]
  refine ⟨ha3, hb3, hc1_split, ?_⟩
  have ho := hpart_side (outCutEdges D S)
  have hi := hpart_side (inCutEdges D S)
  omega
/-- **Eulerian-Balanced `(2 out, 1 in)` Hub-Spoke `{0, ±1, ±2}` `5`-Flow Theorem**:
on any bridgeless loopless cubic multigraph `G`, let `f` be any `{0, ±1, ±2}` circulation vanishing
on a `K_{1,3}` hub-claw `zeroEdges f = incidentEdges G h`, and fix any chosen spoke
`e₃ ∈ incidentEdges G h`. Under `hubBalancedSpokeFlip G h e₃`, every `0`-, `1`-, and `3`-zero cut
as well as every `2`-zero cut touching `e₃` (including the `4`-edge spoke-leaf cuts `{h, u₁}` and
`{h, u₂}`) satisfies the Hoffman double-augmentation cut margin unconditionally; hence `G` admits a
nowhere-zero integer `5`-flow whenever every `2`-zero cut `S` with `h ∈ S` and
`e₃ ∉ cutEdges G S` satisfies `1 ≤ (cutAbsFiber (cutEdges G S) f 1).card ∨ 5 ≤ (cutEdges G S).card`. -/
theorem hasNowhereZeroIntFlow_five_of_hubClaw_intTwoFlow_balancedSpoke
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G) (hbr : IsBridgeless G)
    {f : E → ℤ} (hcirc : IsCirculation G f) (hbnd2 : ∀ e : E, |f e| ≤ 2)
    {h : V} (hZ : zeroEdges f = incidentEdges G h)
    {e₃ : E} (he₃ : e₃ ∈ incidentEdges G h)
    (h2_rem : ∀ S : Finset V,
      h ∈ S → e₃ ∉ cutEdges G S → (cutEdges G S ∩ incidentEdges G h).card = 2 →
      1 ≤ (cutAbsFiber (cutEdges G S) f 1).card ∨ 5 ≤ (cutEdges G S).card) :
    HasNowhereZeroIntFlow G 5 := by
  have hf : IsIntFourFlow G f := ⟨hcirc, fun e => lt_of_le_of_lt (hbnd2 e) (by norm_num)⟩
  let zFlip := hubBalancedSpokeFlip G h e₃
  apply hasNowhereZeroIntFlow_five_of_intFourFlow_doubleAug_margin hf zFlip
  intro S
  dsimp only
  let D := flipOrientation G (fourFlowFlip f zFlip)
  have hend := hubBalanced_endpoints hcubic.1 f hZ e₃
  have he3_end : D.dst e₃ = h ∧ D.src e₃ ≠ h := hend.1 he₃
  have hother_end : ∀ e ∈ incidentEdges G h, e ≠ e₃ → D.src e = h ∧ D.dst e ≠ h := hend.2
  have hfib := cut_nonzero_card_eq_intTwoFlow G hbnd2 zFlip S
  have hcons := fourFlow_fiber_cut_eq hf zFlip S
  change (cutAbsFiber (outCutEdges D S) f 3).card = 0 ∧
    (cutAbsFiber (inCutEdges D S) f 3).card = 0 ∧
    (cutAbsFiber (cutEdges G S) f 1).card =
      (cutAbsFiber (outCutEdges D S) f 1).card + (cutAbsFiber (inCutEdges D S) f 1).card ∧
    (cutEdges G S).card =
      (cutEdges G S ∩ zeroEdges f).card +
      (cutAbsFiber (outCutEdges D S) f 1).card + (cutAbsFiber (outCutEdges D S) f 2).card +
      (cutAbsFiber (inCutEdges D S) f 1).card + (cutAbsFiber (inCutEdges D S) f 2).card at hfib
  change (cutAbsFiber (outCutEdges D S) f 1).card +
      2 * (cutAbsFiber (outCutEdges D S) f 2).card +
      3 * (cutAbsFiber (outCutEdges D S) f 3).card =
    (cutAbsFiber (inCutEdges D S) f 1).card +
      2 * (cutAbsFiber (inCutEdges D S) f 2).card +
      3 * (cutAbsFiber (inCutEdges D S) f 3).card at hcons
  change (outCutEdges D S ∩ zeroEdges f).card ≤
    2 * (inCutEdges D S ∩ zeroEdges f).card +
    2 * (cutAbsFiber (outCutEdges D S) f 1).card +
    3 * (cutAbsFiber (outCutEdges D S) f 3).card +
    (cutAbsFiber (inCutEdges D S) f 1).card +
    (cutAbsFiber (inCutEdges D S) f 2).card
  rw [hfib.1, hfib.2.1] at hcons
  rw [hfib.1]
  have hcut_ge2 : ∀ e₀ ∈ cutEdges G S, 2 ≤ (cutEdges G S).card := by
    intro e₀ he₀
    rcases hbr S e₀ ((mem_cutEdges_iff G S e₀).mp he₀) with ⟨e', hne, hcr'⟩
    have he'_mem : e' ∈ cutEdges G S := (mem_cutEdges_iff G S e').mpr hcr'
    have hsub : ({e₀, e'} : Finset E) ⊆ cutEdges G S := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact he₀
      · rw [Finset.mem_singleton.mp hx']; exact he'_mem
    exact (Finset.card_pair hne.symm).symm.trans_le (Finset.card_le_card hsub)
  have hcutD : cutEdges D S = cutEdges G S := cutEdges_flipOrientation G _ S
  have hZ_split : (cutEdges G S ∩ zeroEdges f).card =
      (outCutEdges D S ∩ zeroEdges f).card + (inCutEdges D S ∩ zeroEdges f).card := by
    rw [← hcutD]
    have hdZ : Disjoint (outCutEdges D S ∩ zeroEdges f) (inCutEdges D S ∩ zeroEdges f) :=
      (disjoint_outCutEdges_inCutEdges D S).mono Finset.inter_subset_left Finset.inter_subset_left
    have huZ : (outCutEdges D S ∩ zeroEdges f) ∪ (inCutEdges D S ∩ zeroEdges f) =
        cutEdges D S ∩ zeroEdges f := by
      ext e; simp [cutEdges, Finset.mem_union, Finset.mem_inter]; tauto
    rw [← Finset.card_union_of_disjoint hdZ, huZ]
  by_cases hhS : h ∈ S
  · -- `h ∈ S`: `e₃` cannot exit `S`, so `outCutEdges D S ∩ Z ⊆ incidentEdges G h \ {e₃}` (`≤ 2`).
    have hout_sub : outCutEdges D S ∩ zeroEdges f ⊆ incidentEdges G h \ {e₃} := by
      intro e he
      rcases Finset.mem_inter.mp he with ⟨hout, heZ⟩
      have he_inc : e ∈ incidentEdges G h := hZ ▸ heZ
      refine Finset.mem_sdiff.mpr ⟨he_inc, ?_⟩
      rw [Finset.mem_singleton]
      intro hee3; subst hee3
      have hdst_not : D.dst e ∉ S := (Finset.mem_filter.mp hout).2.2
      exact hdst_not (he3_end.1 ▸ hhS)
    have hinc3_card : (incidentEdges G h \ {e₃}).card = 2 := by
      have hsub3 : ({e₃} : Finset E) ⊆ incidentEdges G h := Finset.singleton_subset_iff.mpr he₃
      have hsd := Finset.card_sdiff_add_card_eq_card hsub3
      rw [Finset.card_singleton, card_incidentEdges_of_isLooplessCubic hcubic h] at hsd
      omega
    have hzout_le2 : (outCutEdges D S ∩ zeroEdges f).card ≤ 2 :=
      (Finset.card_le_card hout_sub).trans hinc3_card.le
    by_cases he₃_cut : e₃ ∈ cutEdges G S
    · -- `e₃ ∈ cutEdges G S` and `D.dst e₃ = h ∈ S` implies `e₃ ∈ inCutEdges D S ∩ Z`, so `z⁻ ≥ 1`!
      have he₃_cutD : e₃ ∈ cutEdges D S := hcutD.symm ▸ he₃_cut
      have he₃_in : e₃ ∈ inCutEdges D S ∩ zeroEdges f := by
        refine Finset.mem_inter.mpr ⟨?_, hZ ▸ he₃⟩
        rcases Finset.mem_union.mp he₃_cutD with hout | hin
        · exfalso; exact (Finset.mem_filter.mp hout).2.2 (he3_end.1 ▸ hhS)
        · exact hin
      have hzin_pos : 1 ≤ (inCutEdges D S ∩ zeroEdges f).card :=
        Finset.card_pos.mpr ⟨e₃, he₃_in⟩
      omega
    · -- `e₃ ∉ cutEdges G S`: then `inCutEdges D S ∩ Z = ∅` (`z⁻ = 0`) and `z = z⁺ ≤ 2`.
      have hzin_zero : (inCutEdges D S ∩ zeroEdges f).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro e he
        rcases Finset.mem_inter.mp he with ⟨hin, heZ⟩
        have he_inc : e ∈ incidentEdges G h := hZ ▸ heZ
        by_cases hee3 : e = e₃
        · subst hee3
          exact he₃_cut (hcutD ▸ Finset.mem_union_right _ hin)
        · exact (Finset.mem_filter.mp hin).2.1 ((hother_end e he_inc hee3).1 ▸ hhS)
      by_cases hzout0 : (outCutEdges D S ∩ zeroEdges f).card = 0
      · omega
      · by_cases hzout1 : (outCutEdges D S ∩ zeroEdges f).card = 1
        · rcases Finset.card_pos.mp (by omega : 0 < (outCutEdges D S ∩ zeroEdges f).card) with ⟨e₀, he₀⟩
          have he₀_cut : e₀ ∈ cutEdges G S :=
            hcutD ▸ Finset.mem_union_left _ (Finset.mem_inter.mp he₀).1
          have hge2 := hcut_ge2 e₀ he₀_cut
          have hcard_eq := hfib.2.2.2
          omega
        · have hzout2 : (outCutEdges D S ∩ zeroEdges f).card = 2 := by omega
          have hz2_inc : (cutEdges G S ∩ incidentEdges G h).card = 2 := by
            rw [← hZ]; omega
          rcases h2_rem S hhS he₃_cut hz2_inc with hc1 | hge5
          · have hc1_eq := hfib.2.2.1; omega
          · have hcard_eq := hfib.2.2.2; omega
  · -- `h ∉ S`: only `e₃` can exit `S`, so `outCutEdges D S ∩ Z ⊆ {e₃}` (`z⁺ ≤ 1`).
    have hout_sub : outCutEdges D S ∩ zeroEdges f ⊆ {e₃} := by
      intro e he
      rcases Finset.mem_inter.mp he with ⟨hout, heZ⟩
      have he_inc : e ∈ incidentEdges G h := hZ ▸ heZ
      rw [Finset.mem_singleton]
      by_contra hne
      exact hhS ((hother_end e he_inc hne).1 ▸ (Finset.mem_filter.mp hout).2.1)
    have hzout_le1 : (outCutEdges D S ∩ zeroEdges f).card ≤ 1 :=
      (Finset.card_le_card hout_sub).trans (by simp)
    by_cases hzout0 : (outCutEdges D S ∩ zeroEdges f).card = 0
    · omega
    · by_cases hzin_pos : 1 ≤ (inCutEdges D S ∩ zeroEdges f).card
      · omega
      · have hzout1 : (outCutEdges D S ∩ zeroEdges f).card = 1 := by omega
        rcases Finset.card_pos.mp (by omega : 0 < (outCutEdges D S ∩ zeroEdges f).card) with ⟨e₀, he₀⟩
        have he₀_cut : e₀ ∈ cutEdges G S :=
          hcutD ▸ Finset.mem_union_left _ (Finset.mem_inter.mp he₀).1
        have hge2 := hcut_ge2 e₀ he₀_cut
        have hcard_eq := hfib.2.2.2
        omega
private lemma cutEdges_compl_eq
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (S : Finset V) :
    cutEdges G (Finset.univ \ S) = cutEdges G S := by
  ext e
  simp only [mem_cutEdges_iff, CrossesCut, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
  tauto

private lemma two_edge_closedTrail
    {V E : Type} {G : OrientedGraph V E}
    {x y : V} {e₁ e₂ : E} (hne : e₁ ≠ e₂)
    (he₁ : (G.src e₁ = x ∧ G.dst e₁ = y) ∨ (G.src e₁ = y ∧ G.dst e₁ = x))
    (he₂ : (G.src e₂ = x ∧ G.dst e₂ = y) ∨ (G.src e₂ = y ∧ G.dst e₂ = x)) :
    HasClosedTrailOfLength G 2 := by
  have hz2 : ∀ k : ZMod 2, k = 0 ∨ k = 1 := by decide
  let v : ZMod 2 → V := fun j => if j = 0 then x else y
  let cEdge : ZMod 2 → E := fun j => if j = 0 then e₁ else e₂
  refine ⟨inferInstance, v, cEdge, ?_, ?_⟩
  · intro i j hij
    rcases hz2 i with rfl | rfl <;> rcases hz2 j with rfl | rfl
    · rfl
    · exfalso; exact hne hij
    · exfalso; exact hne hij.symm
    · rfl
  · intro j
    rcases hz2 j with rfl | rfl
    · exact he₁
    · have h11 : ((1 : ZMod 2) + 1) = 0 := by decide
      change (G.src e₂ = y ∧ G.dst e₂ = v (1 + 1)) ∨ (G.src e₂ = v (1 + 1) ∧ G.dst e₂ = y)
      rw [h11]
      rcases he₂ with ⟨hs, hd⟩ | ⟨hs, hd⟩
      · exact Or.inr ⟨hs, hd⟩
      · exact Or.inl ⟨hs, hd⟩

private lemma three_edge_closedTrail
    {V E : Type} {G : OrientedGraph V E}
    {x y z : V} {e₁ e₂ e₃ : E}
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    (he₁ : (G.src e₁ = x ∧ G.dst e₁ = y) ∨ (G.src e₁ = y ∧ G.dst e₁ = x))
    (he₂ : (G.src e₂ = y ∧ G.dst e₂ = z) ∨ (G.src e₂ = z ∧ G.dst e₂ = y))
    (he₃ : (G.src e₃ = z ∧ G.dst e₃ = x) ∨ (G.src e₃ = x ∧ G.dst e₃ = z)) :
    HasClosedTrailOfLength G 3 := by
  have hz3 : ∀ k : ZMod 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  let v : ZMod 3 → V := fun j => if j = 0 then x else if j = 1 then y else z
  let cEdge : ZMod 3 → E := fun j => if j = 0 then e₁ else if j = 1 then e₂ else e₃
  refine ⟨inferInstance, v, cEdge, ?_, ?_⟩
  · intro i j hij
    rcases hz3 i with rfl | rfl | rfl <;> rcases hz3 j with rfl | rfl | rfl
    · rfl
    · exfalso; exact h12 hij
    · exfalso; exact h13 hij
    · exfalso; exact h12 hij.symm
    · rfl
    · exfalso; exact h23 hij
    · exfalso; exact h13 hij.symm
    · exfalso; exact h23 hij.symm
    · rfl
  · intro j
    rcases hz3 j with rfl | rfl | rfl
    · exact he₁
    · exact he₂
    · have h20' : ((2 : ZMod 3) + 1) = 0 := by decide
      change (G.src e₃ = z ∧ G.dst e₃ = v (2 + 1)) ∨ (G.src e₃ = v (2 + 1) ∧ G.dst e₃ = z)
      rw [h20']; exact he₃

/-- **Unconditional Girth-`≥ 5` Cyclically `5`-Edge-Connected Hub-Claw `{0, ±1, ±2}` `5`-Flow Theorem**:
on any `3`-edge-connected, cyclically `5`-edge-connected loopless cubic graph `G` of girth `≥ 5`,
if a `{0, ±1, ±2}` circulation `f` vanishes on a `K_{1,3}` hub-claw `zeroEdges f = incidentEdges G h`
and **at least one** hub spoke `e₃ ∈ incidentEdges G h` has an opposite leaf `u₃ ≠ h` incident to a
unit wire `w₀ ∈ incidentEdges G u₃` (`|f w₀| = 1`), then `G` **unconditionally** admits a
nowhere-zero integer `5`-flow (with zero remaining cut hypotheses). -/
theorem hasNowhereZeroIntFlow_five_of_cycFive_girthFive_hubClaw_intTwoFlow
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    (h3conn : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 3 ≤ (cutEdges G S).card)
    (hcyc5 : IsCyclicallyKEdgeConnected G 5) (hgirth5 : HasGirthAtLeast G 5)
    {f : E → ℤ} (hcirc : IsCirculation G f) (hbnd2 : ∀ e : E, |f e| ≤ 2)
    {h u₃ : V} (hZ : zeroEdges f = incidentEdges G h)
    {e₃ w₀ : E} (he₃_h : e₃ ∈ incidentEdges G h) (he₃_u : e₃ ∈ incidentEdges G u₃)
    (hu₃_ne : u₃ ≠ h) (hw₀ : w₀ ∈ incidentEdges G u₃) (hw₀_unit : |f w₀| = 1) :
    HasNowhereZeroIntFlow G 5 := by
  have hbr : IsBridgeless G := by
    intro S e₀ hcr
    have he₀ : e₀ ∈ cutEdges G S := (mem_cutEdges_iff G S e₀).mpr hcr
    have hS_ne : S.Nonempty := by
      rcases hcr with ⟨hs, _⟩ | ⟨_, hd⟩
      · exact ⟨G.src e₀, hs⟩
      · exact ⟨G.dst e₀, hd⟩
    have hS_nu : S ≠ Finset.univ := by
      intro hu; subst hu
      rcases hcr with ⟨_, hd⟩ | ⟨hs, _⟩
      · exact hd (Finset.mem_univ _)
      · exact hs (Finset.mem_univ _)
    have h3 := h3conn S hS_ne hS_nu
    have hcard_sd : 1 ≤ (cutEdges G S \ {e₀}).card := by
      have hsd := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr he₀)
      rw [Finset.card_singleton] at hsd; omega
    rcases Finset.card_pos.mp (by omega : 0 < (cutEdges G S \ {e₀}).card) with ⟨e', he'⟩
    exact ⟨e', by simpa using (Finset.mem_sdiff.mp he').2,
      (mem_cutEdges_iff G S e').mp (Finset.mem_sdiff.mp he').1⟩
  apply hasNowhereZeroIntFlow_five_of_hubClaw_intTwoFlow_balancedSpoke hcubic hbr hcirc hbnd2 hZ he₃_h
  intro S hhS he₃_not hz2
  by_cases hge5 : 5 ≤ (cutEdges G S).card
  · exact Or.inr hge5
  · left
    have hcut_ne : (cutEdges G S).Nonempty := by
      rcases Finset.card_pos.mp (by omega : 0 < (cutEdges G S ∩ incidentEdges G h).card) with ⟨e, he⟩
      exact ⟨e, (Finset.mem_inter.mp he).1⟩
    have hS_ne : S.Nonempty := ⟨h, hhS⟩
    have hS_nu : S ≠ Finset.univ := by
      intro hu; subst hu
      rcases hcut_ne with ⟨e, he⟩
      rcases (mem_cutEdges_iff G Finset.univ e).mp he with ⟨_, hd⟩ | ⟨hs, _⟩
      · exact hd (Finset.mem_univ _)
      · exact hs (Finset.mem_univ _)
    have hge3 := h3conn S hS_ne hS_nu
    have hf : IsIntFourFlow G f := ⟨hcirc, fun e => lt_of_le_of_lt (hbnd2 e) (by norm_num)⟩
    let z₀ : E → Bool := fun _ => false
    have hfib := cut_nonzero_card_eq_intTwoFlow G hbnd2 z₀ S
    have hcons := fourFlow_fiber_cut_eq hf z₀ S
    dsimp only at hfib hcons
    rw [hfib.1, hfib.2.1] at hcons
    have hcard_eq := hfib.2.2.2
    have hz2_f : (cutEdges G S ∩ zeroEdges f).card = 2 := by rwa [hZ]
    rw [hz2_f] at hcard_eq
    have hcut4 : (cutEdges G S).card = 4 := by
      by_cases hb2_0 :
          (cutAbsFiber (inCutEdges (flipOrientation G (fourFlowFlip f z₀)) S) f 2).card = 0 <;>
        omega
    -- Show `u₃ ∈ S`.
    have he₃_ends : (G.src e₃ = h ∧ G.dst e₃ = u₃) ∨ (G.src e₃ = u₃ ∧ G.dst e₃ = h) := by
      rcases (Finset.mem_filter.mp he₃_h).2 with hdh | hsh <;>
      rcases (Finset.mem_filter.mp he₃_u).2 with hdu | hsu
      · exact False.elim (hu₃_ne (hdu.symm.trans hdh))
      · exact Or.inr ⟨hsu, hdh⟩
      · exact Or.inl ⟨hsh, hdu⟩
      · exact False.elim (hu₃_ne (hsu.symm.trans hsh))
    have hu₃_S : u₃ ∈ S := by
      by_contra hu₃_not
      apply he₃_not
      rw [mem_cutEdges_iff, CrossesCut]
      rcases he₃_ends with ⟨hs, hd⟩ | ⟨hs, hd⟩
      · exact Or.inl ⟨hs ▸ hhS, hd ▸ hu₃_not⟩
      · exact Or.inr ⟨hs ▸ hu₃_not, hd ▸ hhS⟩
    -- Show `ContainsCycleIn G (Finset.univ \ S)` (else `|(Finset.univ \ S)| = 2` yields a 2- or 3-cycle).
    set T := Finset.univ \ S
    have hcutT4 : (cutEdges G T).card = 4 := by rw [cutEdges_compl_eq, hcut4]
    have hcycT : ContainsCycleIn G T := by
      by_contra hncycT
      have hT2 : T.card = 2 :=
        (containsCycleIn_iff_three_le_card_of_cutEdges_eq_four hcubic hgirth5 hcutT4).2.2 hncycT
      have hhandT := three_mul_card_eq_two_mul_internalEdges_add_cutEdges hcubic T
      rw [hT2, hcutT4] at hhandT
      have hintT1 : (internalEdges G T).card = 1 := by omega
      rcases Finset.card_eq_one.mp hintT1 with ⟨g₁₂, hg₁₂_eq⟩
      have hg₁₂_mem : g₁₂ ∈ internalEdges G T := by rw [hg₁₂_eq]; simp
      have hg_srcT : G.src g₁₂ ∈ T := (Finset.mem_filter.mp hg₁₂_mem).2.1
      have hg_dstT : G.dst g₁₂ ∈ T := (Finset.mem_filter.mp hg₁₂_mem).2.2
      have hT_pair : T = {G.src g₁₂, G.dst g₁₂} := by
        apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hg_srcT
          · rw [Finset.mem_singleton.mp hx']; exact hg_dstT
        · rw [hT2, Finset.card_pair (hcubic.1 g₁₂)]
      rcases Finset.card_eq_two.mp hz2 with ⟨e₁, e₂, he12_ne, he12_eq⟩
      have he₁_mem : e₁ ∈ cutEdges G S ∩ incidentEdges G h := by rw [he12_eq]; simp
      have he₂_mem : e₂ ∈ cutEdges G S ∩ incidentEdges G h := by rw [he12_eq]; simp
      have hleaf_in_T : ∀ e : E, e ∈ cutEdges G S ∩ incidentEdges G h →
          ∃ x ∈ T, (G.src e = h ∧ G.dst e = x) ∨ (G.src e = x ∧ G.dst e = h) := by
        intro e he
        rcases Finset.mem_inter.mp he with ⟨hcut, hinc⟩
        rw [mem_cutEdges_iff, CrossesCut] at hcut
        rcases (Finset.mem_filter.mp hinc).2 with hdh | hsh
        · rcases hcut with ⟨hs, hd⟩ | ⟨hs, _⟩
          · exact False.elim (hd (hdh ▸ hhS))
          · exact ⟨G.src e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hs⟩, Or.inr ⟨rfl, hdh⟩⟩
        · rcases hcut with ⟨_, hd⟩ | ⟨hs, _⟩
          · exact ⟨G.dst e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hd⟩, Or.inl ⟨hsh, rfl⟩⟩
          · exact False.elim (hs (hsh ▸ hhS))
      rcases hleaf_in_T e₁ he₁_mem with ⟨x₁, hx₁T, he₁_ep⟩
      rcases hleaf_in_T e₂ he₂_mem with ⟨x₂, hx₂T, he₂_ep⟩
      by_cases hx12 : x₁ = x₂
      · subst hx12
        exact hgirth5 2 (by decide) (by decide) (two_edge_closedTrail he12_ne he₁_ep he₂_ep)
      · have hg_ne : ∀ e ∈ incidentEdges G h, g₁₂ ≠ e := by
          intro e he hge; subst hge
          rcases (Finset.mem_filter.mp he).2 with hdh | hsh
          · exact (Finset.mem_sdiff.mp (hdh ▸ hg_dstT)).2 hhS
          · exact (Finset.mem_sdiff.mp (hsh ▸ hg_srcT)).2 hhS
        have hg_ep : (G.src g₁₂ = x₁ ∧ G.dst g₁₂ = x₂) ∨ (G.src g₁₂ = x₂ ∧ G.dst g₁₂ = x₁) := by
          rw [hT_pair] at hx₁T hx₂T
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁T hx₂T
          rcases hx₁T with hx1 | hx1 <;> rcases hx₂T with hx2 | hx2
          · exact False.elim (hx12 (hx1.trans hx2.symm))
          · exact Or.inl ⟨hx1.symm, hx2.symm⟩
          · exact Or.inr ⟨hx2.symm, hx1.symm⟩
          · exact False.elim (hx12 (hx1.trans hx2.symm))
        have he₂_rev : (G.src e₂ = x₂ ∧ G.dst e₂ = h) ∨ (G.src e₂ = h ∧ G.dst e₂ = x₂) :=
          he₂_ep.symm
        exact hgirth5 3 (by decide) (by decide)
          (three_edge_closedTrail (hg_ne e₁ (Finset.mem_inter.mp he₁_mem).2).symm he12_ne
            (hg_ne e₂ (Finset.mem_inter.mp he₂_mem).2) he₁_ep hg_ep he₂_rev)
    -- Therefore `¬ ContainsCycleIn G S`, forcing `S.card = 2`, hence `S = {h, u₃}`.
    have hncycS : ¬ ContainsCycleIn G S := fun hcycS => by
      have := hcyc5 S hcycS hcycT; omega
    have hS2 : S.card = 2 :=
      (containsCycleIn_iff_three_le_card_of_cutEdges_eq_four hcubic hgirth5 hcut4).2.2 hncycS
    have hS_eq : S = {h, u₃} := by
      apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hhS
        · rw [Finset.mem_singleton.mp hx']; exact hu₃_S
      · rw [hS2, Finset.card_pair hu₃_ne.symm]
    -- `w₀ ∈ incidentEdges G u₃` with `|f w₀| = 1` cannot touch `h`, so `w₀ ∈ cutEdges G S`!
    have hw₀_not_h : w₀ ∉ incidentEdges G h := by
      intro hwh
      have hwZ : w₀ ∈ zeroEdges f := hZ ▸ hwh
      have hfw0 : f w₀ = 0 := (Finset.mem_filter.mp hwZ).2
      rw [hfw0] at hw₀_unit; norm_num at hw₀_unit
    have hw₀_cut : w₀ ∈ cutEdges G S := by
      rw [hS_eq, mem_cutEdges_iff, CrossesCut]
      rcases (Finset.mem_filter.mp hw₀).2 with hdu | hsu
      · right
        refine ⟨?_, by simp [hdu]⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨fun hsh => hw₀_not_h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hsh⟩),
          fun hsu' => hcubic.1 w₀ (hsu'.trans hdu.symm)⟩
      · left
        refine ⟨by simp [hsu], ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨fun hdh => hw₀_not_h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hdh⟩),
          fun hdu' => hcubic.1 w₀ (hsu.trans hdu'.symm)⟩
    exact Finset.card_pos.mpr ⟨w₀, Finset.mem_filter.mpr ⟨hw₀_cut, hw₀_unit⟩⟩
/-! ### Concrete Non-Vacuity Witness on `petersenGraph` -/

/-- Explicit `{0, ±1, ±2}` circulation on `petersenGraph` vanishing exclusively on the `K_{1,3}`
hub-claw `incidentEdges petersenGraph 0 = {0, 4, 10}` with `|f| = 1` on all six leaf wires. -/
def petersenHubClawTwoFlow : Fin 15 → ℤ
  | 0 => 0 | 1 => -1 | 2 => -2 | 3 => -1 | 4 => 0
  | 5 => 1 | 6 => 2 | 7 => 1 | 8 => 2 | 9 => 1
  | 10 => 0 | 11 => 1 | 12 => 1 | 13 => -1 | 14 => -1

private def petersenAdj (x y : Fin 10) : Bool :=
  decide (∃ e : Fin 15,
    (petersenSrc e = x ∧ petersenDst e = y) ∨ (petersenSrc e = y ∧ petersenDst e = x))

private lemma petersenAdj_of_step {e : Fin 15} {x y : Fin 10}
    (h : (petersenGraph.src e = x ∧ petersenGraph.dst e = y) ∨
         (petersenGraph.src e = y ∧ petersenGraph.dst e = x)) :
    petersenAdj x y = true := by
  dsimp [petersenAdj]
  rw [decide_eq_true_eq]
  exact ⟨e, by simpa [petersenGraph] using h⟩

private lemma petersen_no_parallel :
    ∀ e₁ e₂ : Fin 15, e₁ ≠ e₂ →
      ¬ (((petersenSrc e₁ = petersenSrc e₂ ∧ petersenDst e₁ = petersenDst e₂) ∨
          (petersenSrc e₁ = petersenDst e₂ ∧ petersenDst e₁ = petersenSrc e₂))) := by
  decide

private lemma petersen_no_three_cycle :
    ∀ x y z : Fin 10,
      ¬ (petersenAdj x y = true ∧ petersenAdj y z = true ∧ petersenAdj z x = true) := by
  decide

private lemma petersen_no_four_cycle :
    ∀ x y z w : Fin 10, x ≠ z → y ≠ w →
      ¬ (petersenAdj x y = true ∧ petersenAdj y z = true ∧
         petersenAdj z w = true ∧ petersenAdj w x = true) := by
  decide

lemma hasGirthAtLeast_five_petersenGraph : HasGirthAtLeast petersenGraph 5 := by
  intro m hm1 hm5 ⟨_, v, cEdge, hinj, hstep⟩
  have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
  rcases hm_cases with rfl | rfl | rfl | rfl
  · have hs0 := hstep 0
    have h01 : ((0 : ZMod 1) + 1) = 0 := by decide
    rw [h01] at hs0
    rcases hs0 with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> exact isLoopless_petersenGraph (cEdge 0) (hs.trans hd.symm)
  · have hs0 := hstep 0; have hs1 := hstep 1
    have h01 : ((0 : ZMod 2) + 1) = 1 := rfl
    have h10 : ((1 : ZMod 2) + 1) = 0 := by decide
    rw [h01] at hs0; rw [h10] at hs1
    have hne : cEdge 0 ≠ cEdge 1 := fun h => absurd (hinj h) (by decide)
    apply petersen_no_parallel (cEdge 0) (cEdge 1) hne
    dsimp [petersenGraph] at hs0 hs1
    rcases hs0 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hs1 with ⟨c, d⟩ | ⟨c, d⟩
    · exact Or.inr ⟨a.trans d.symm, b.trans c.symm⟩
    · exact Or.inl ⟨a.trans c.symm, b.trans d.symm⟩
    · exact Or.inl ⟨a.trans c.symm, b.trans d.symm⟩
    · exact Or.inr ⟨a.trans d.symm, b.trans c.symm⟩
  · have h0 := petersenAdj_of_step (hstep 0)
    have h1 := petersenAdj_of_step (hstep 1)
    have h2 := petersenAdj_of_step (hstep 2)
    have e01 : ((0 : ZMod 3) + 1) = 1 := rfl
    have e12 : ((1 : ZMod 3) + 1) = 2 := rfl
    have e20 : ((2 : ZMod 3) + 1) = 0 := by decide
    rw [e01] at h0; rw [e12] at h1; rw [e20] at h2
    exact petersen_no_three_cycle (v 0) (v 1) (v 2) ⟨h0, h1, h2⟩
  · have e01 : ((0 : ZMod 4) + 1) = 1 := rfl
    have e12 : ((1 : ZMod 4) + 1) = 2 := rfl
    have e23 : ((2 : ZMod 4) + 1) = 3 := rfl
    have e30 : ((3 : ZMod 4) + 1) = 0 := by decide
    have hs0 := hstep 0; have hs1 := hstep 1; have hs2 := hstep 2; have hs3 := hstep 3
    rw [e01] at hs0; rw [e12] at hs1; rw [e23] at hs2; rw [e30] at hs3
    have h02_ne : v 0 ≠ v 2 := by
      intro hv; rw [← hv] at hs1
      apply petersen_no_parallel (cEdge 0) (cEdge 1) (fun h => absurd (hinj h) (by decide))
      dsimp [petersenGraph] at hs0 hs1
      rcases hs0 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hs1 with ⟨c, d⟩ | ⟨c, d⟩
      · exact Or.inr ⟨a.trans d.symm, b.trans c.symm⟩
      · exact Or.inl ⟨a.trans c.symm, b.trans d.symm⟩
      · exact Or.inl ⟨a.trans c.symm, b.trans d.symm⟩
      · exact Or.inr ⟨a.trans d.symm, b.trans c.symm⟩
    have h13_ne : v 1 ≠ v 3 := by
      intro hv; rw [← hv] at hs2
      apply petersen_no_parallel (cEdge 1) (cEdge 2) (fun h => absurd (hinj h) (by decide))
      dsimp [petersenGraph] at hs1 hs2
      rcases hs1 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hs2 with ⟨c, d⟩ | ⟨c, d⟩
      · exact Or.inr ⟨a.trans d.symm, b.trans c.symm⟩
      · exact Or.inl ⟨a.trans c.symm, b.trans d.symm⟩
      · exact Or.inl ⟨a.trans c.symm, b.trans d.symm⟩
      · exact Or.inr ⟨a.trans d.symm, b.trans c.symm⟩
    exact petersen_no_four_cycle (v 0) (v 1) (v 2) (v 3) h02_ne h13_ne
      ⟨petersenAdj_of_step hs0, petersenAdj_of_step hs1,
       petersenAdj_of_step hs2, petersenAdj_of_step hs3⟩

private lemma petersen_five_card_cut_ge_five (S : Finset (Fin 10)) (hS5 : S.card = 5) :
    5 ≤ (cutEdges petersenGraph S).card := by
  have hhand := three_mul_card_eq_two_mul_internalEdges_add_cutEdges isLooplessCubic_petersenGraph S
  rw [hS5] at hhand
  by_contra hlt5
  have hcut_ge2 : ∀ e₀ ∈ cutEdges petersenGraph S, 2 ≤ (cutEdges petersenGraph S).card := by
    intro e₀ he₀
    rcases isBridgeless_petersenGraph S e₀ ((mem_cutEdges_iff petersenGraph S e₀).mp he₀) with
      ⟨e', hne, hcr'⟩
    have he'_mem : e' ∈ cutEdges petersenGraph S := (mem_cutEdges_iff petersenGraph S e').mpr hcr'
    have hsub : ({e₀, e'} : Finset (Fin 15)) ⊆ cutEdges petersenGraph S := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact he₀
      · rw [Finset.mem_singleton.mp hx']; exact he'_mem
    exact (Finset.card_pair hne.symm).symm.trans_le (Finset.card_le_card hsub)
  have hcut_pos : 0 < (cutEdges petersenGraph S).card := by omega
  rcases Finset.card_pos.mp hcut_pos with ⟨e₀, he₀⟩
  have hge2 := hcut_ge2 e₀ he₀
  have hcut3 : (cutEdges petersenGraph S).card = 3 := by omega
  have hint6 : (internalEdges petersenGraph S).card = 6 := by omega
  rcases (mem_cutEdges_iff petersenGraph S e₀).mp he₀ with ⟨hxS, hx_not⟩ | ⟨hx_not, hxS⟩
  · set x := petersenGraph.src e₀
    have hsub : internalEdges petersenGraph S \ (incidentEdges petersenGraph x \ {e₀}) ⊆
        internalEdges petersenGraph (S \ {x}) := by
      intro e he
      rcases Finset.mem_sdiff.mp he with ⟨hint, hnot_inc⟩
      rcases (Finset.mem_filter.mp hint).2 with ⟨hs, hd⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hs, ?_⟩,
        Finset.mem_sdiff.mpr ⟨hd, ?_⟩⟩
      · rw [Finset.mem_singleton]; intro hsx
        apply hnot_inc
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hsx⟩, ?_⟩
        rw [Finset.mem_singleton]; rintro rfl; exact hx_not hd
      · rw [Finset.mem_singleton]; intro hdx
        apply hnot_inc
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hdx⟩, ?_⟩
        rw [Finset.mem_singleton]; rintro rfl; exact hx_not hd
    have he₀_inc : e₀ ∈ incidentEdges petersenGraph x :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩
    have hinc_le2 : (incidentEdges petersenGraph x \ {e₀}).card = 2 := by
      have hsd := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr he₀_inc)
      rw [Finset.card_singleton,
        card_incidentEdges_of_isLooplessCubic isLooplessCubic_petersenGraph x] at hsd
      omega
    have hint_ge4 : 4 ≤ (internalEdges petersenGraph (S \ {x})).card := by
      have hle := Finset.card_le_card hsub
      have hsd := Finset.le_card_sdiff (incidentEdges petersenGraph x \ {e₀})
        (internalEdges petersenGraph S)
      omega
    have hcard4 : (S \ {x}).card = 4 := by
      have hsd := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hxS)
      rw [Finset.card_singleton, hS5] at hsd; omega
    have hlt4 := internalEdges_lt_card_of_hasGirthAtLeast isLoopless_petersenGraph
      hasGirthAtLeast_five_petersenGraph (Finset.card_pos.mp (by omega)) (by omega : (S \ {x}).card < 5)
    omega
  · set x := petersenGraph.dst e₀
    have hsub : internalEdges petersenGraph S \ (incidentEdges petersenGraph x \ {e₀}) ⊆
        internalEdges petersenGraph (S \ {x}) := by
      intro e he
      rcases Finset.mem_sdiff.mp he with ⟨hint, hnot_inc⟩
      rcases (Finset.mem_filter.mp hint).2 with ⟨hs, hd⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hs, ?_⟩,
        Finset.mem_sdiff.mpr ⟨hd, ?_⟩⟩
      · rw [Finset.mem_singleton]; intro hsx
        apply hnot_inc
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hsx⟩, ?_⟩
        rw [Finset.mem_singleton]; rintro rfl; exact hx_not hs
      · rw [Finset.mem_singleton]; intro hdx
        apply hnot_inc
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hdx⟩, ?_⟩
        rw [Finset.mem_singleton]; rintro rfl; exact hx_not hs
    have he₀_inc : e₀ ∈ incidentEdges petersenGraph x :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
    have hinc_le2 : (incidentEdges petersenGraph x \ {e₀}).card = 2 := by
      have hsd := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr he₀_inc)
      rw [Finset.card_singleton,
        card_incidentEdges_of_isLooplessCubic isLooplessCubic_petersenGraph x] at hsd
      omega
    have hint_ge4 : 4 ≤ (internalEdges petersenGraph (S \ {x})).card := by
      have hle := Finset.card_le_card hsub
      have hsd := Finset.le_card_sdiff (incidentEdges petersenGraph x \ {e₀})
        (internalEdges petersenGraph S)
      omega
    have hcard4 : (S \ {x}).card = 4 := by
      have hsd := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hxS)
      rw [Finset.card_singleton, hS5] at hsd; omega
    have hlt4 := internalEdges_lt_card_of_hasGirthAtLeast isLoopless_petersenGraph
      hasGirthAtLeast_five_petersenGraph (Finset.card_pos.mp (by omega)) (by omega : (S \ {x}).card < 5)
    omega

lemma three_le_cutEdges_petersenGraph :
    ∀ S : Finset (Fin 10), S.Nonempty → S ≠ Finset.univ → 3 ≤ (cutEdges petersenGraph S).card := by
  intro S hne hnu
  have hcompl_card : S.card + (Finset.univ \ S).card = 10 := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    have hu : (Finset.univ : Finset (Fin 10)).card = 10 := by decide
    omega
  have hSc_pos : 0 < (Finset.univ \ S).card := by
    rw [Finset.card_pos, Finset.sdiff_nonempty]
    intro hu; exact hnu (Finset.eq_univ_of_forall fun x => hu (Finset.mem_univ x))
  have hS_pos : 0 < S.card := Finset.card_pos.mpr hne
  by_cases hle4 : S.card < 5
  · have hhand := three_mul_card_eq_two_mul_internalEdges_add_cutEdges isLooplessCubic_petersenGraph S
    have hlt := internalEdges_lt_card_of_hasGirthAtLeast isLoopless_petersenGraph
      hasGirthAtLeast_five_petersenGraph hne hle4
    omega
  · by_cases hS5 : S.card = 5
    · exact le_trans (by decide : 3 ≤ 5) (petersen_five_card_cut_ge_five S hS5)
    · have hSc_lt5 : (Finset.univ \ S).card < 5 := by omega
      have hhand := three_mul_card_eq_two_mul_internalEdges_add_cutEdges
        isLooplessCubic_petersenGraph (Finset.univ \ S)
      have hlt := internalEdges_lt_card_of_hasGirthAtLeast isLoopless_petersenGraph
        hasGirthAtLeast_five_petersenGraph (Finset.card_pos.mp hSc_pos) hSc_lt5
      rw [cutEdges_compl_eq] at hhand
      omega

lemma isCyclicallyFiveEdgeConnected_petersenGraph :
    IsCyclicallyKEdgeConnected petersenGraph 5 := by
  intro S hcycS hcycSc
  have hintS := girth_le_internalEdges_of_containsCycleIn hasGirthAtLeast_five_petersenGraph hcycS
  have hintSc := girth_le_internalEdges_of_containsCycleIn hasGirthAtLeast_five_petersenGraph hcycSc
  have hS_ge5 : 5 ≤ S.card := by
    by_contra hlt
    have hne : S.Nonempty := by
      rcases hcycS with ⟨_, _, v, _, _, hv, _, _⟩
      exact ⟨v 0, hv 0⟩
    have := internalEdges_lt_card_of_hasGirthAtLeast isLoopless_petersenGraph
      hasGirthAtLeast_five_petersenGraph hne (by omega)
    omega
  have hSc_ge5 : 5 ≤ (Finset.univ \ S).card := by
    by_contra hlt
    have hne : (Finset.univ \ S).Nonempty := by
      rcases hcycSc with ⟨_, _, v, _, _, hv, _, _⟩
      exact ⟨v 0, hv 0⟩
    have := internalEdges_lt_card_of_hasGirthAtLeast isLoopless_petersenGraph
      hasGirthAtLeast_five_petersenGraph hne (by omega)
    omega
  have hcompl_card : S.card + (Finset.univ \ S).card = 10 := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    have hu : (Finset.univ : Finset (Fin 10)).card = 10 := by decide
    omega
  exact petersen_five_card_cut_ge_five S (by omega)

/-- **Joint Non-Vacuity Witness for `hasNowhereZeroIntFlow_five_of_cycFive_girthFive_hubClaw_intTwoFlow`**:
`petersenGraph` and `petersenHubClawTwoFlow` simultaneously satisfy every hypothesis of
`hasNowhereZeroIntFlow_five_of_cycFive_girthFive_hubClaw_intTwoFlow`, directly producing a
nowhere-zero integer `5`-flow via the `(2 out, 1 in)` balanced hub-spoke double augmentation. -/
theorem petersenGraph_witnesses_cycFive_girthFive_hubClaw_intTwoFlow :
    IsLooplessCubic petersenGraph ∧
    (∀ S : Finset (Fin 10), S.Nonempty → S ≠ Finset.univ → 3 ≤ (cutEdges petersenGraph S).card) ∧
    IsCyclicallyKEdgeConnected petersenGraph 5 ∧
    HasGirthAtLeast petersenGraph 5 ∧
    IsCirculation petersenGraph petersenHubClawTwoFlow ∧
    (∀ e : Fin 15, |petersenHubClawTwoFlow e| ≤ 2) ∧
    zeroEdges petersenHubClawTwoFlow = incidentEdges petersenGraph 0 ∧
    ((10 : Fin 15) ∈ incidentEdges petersenGraph 0 ∧
     (10 : Fin 15) ∈ incidentEdges petersenGraph 5 ∧
     (5 : Fin 10) ≠ 0 ∧
     (5 : Fin 15) ∈ incidentEdges petersenGraph 5 ∧
     |petersenHubClawTwoFlow 5| = 1) ∧
    HasNowhereZeroIntFlow petersenGraph 5 := by
  have hcirc : IsCirculation petersenGraph petersenHubClawTwoFlow :=
    fun v => by fin_cases v <;> decide
  have hbnd2 : ∀ e : Fin 15, |petersenHubClawTwoFlow e| ≤ 2 :=
    fun e => by revert e; decide
  have hZ : zeroEdges petersenHubClawTwoFlow = incidentEdges petersenGraph 0 := by decide
  have h10_0 : (10 : Fin 15) ∈ incidentEdges petersenGraph 0 := by decide
  have h10_5 : (10 : Fin 15) ∈ incidentEdges petersenGraph 5 := by decide
  have h5_ne : (5 : Fin 10) ≠ 0 := by decide
  have h5_inc : (5 : Fin 15) ∈ incidentEdges petersenGraph 5 := by decide
  have h5_unit : |petersenHubClawTwoFlow 5| = 1 := by decide
  refine ⟨isLooplessCubic_petersenGraph, three_le_cutEdges_petersenGraph,
    isCyclicallyFiveEdgeConnected_petersenGraph, hasGirthAtLeast_five_petersenGraph,
    hcirc, hbnd2, hZ, ⟨h10_0, h10_5, h5_ne, h5_inc, h5_unit⟩, ?_⟩
  exact hasNowhereZeroIntFlow_five_of_cycFive_girthFive_hubClaw_intTwoFlow
    isLooplessCubic_petersenGraph three_le_cutEdges_petersenGraph
    isCyclicallyFiveEdgeConnected_petersenGraph hasGirthAtLeast_five_petersenGraph
    hcirc hbnd2 hZ h10_0 h10_5 h5_ne h5_inc h5_unit

end TruthMines.TutteFiveFlowConjecture
