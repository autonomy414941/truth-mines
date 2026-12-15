import TruthMines.TutteFiveFlowConjecture.SignedTwoDoubleAugmentation
import TruthMines.TutteFiveFlowConjecture.ThreeMatchingCanonicalArms

/-!
# Enriched `r_f(G) = 3` Canonical Classification and Direct `3`-Zero `5`-Flow Construction Criteria

Unifies the Wave 13 canonical `(1, 1, 4)` four-arm narrowing of Branch 4 with explicit oddness /
weak-oddness bounds in every branch of `flowResistance G = 3`, and establishes direct `F = f + 2 * h`
double-augmentation `5`-flow construction criteria tailored to `3`-zero integer `4`-flows (`K_{1,3}`
hub-claws in Branch 1 and `3 K_2` matchings in Branches 2–4):

1. `cyclicallySixConnected_flowResistance_three_canonical_classification`:
   on every cyclically `6`-edge-connected bridgeless loopless cubic multigraph `G` with
   `flowResistance G = 3` and every minimal `4`-flow `f` (`(zeroEdges f).card = 3`), either:
   - `HasNowhereZeroIntFlow G 5`;
   - `Z(f) = incidentEdges G h` is a `K_{1,3}` hub-claw with `weakOddness G = 4 ∧ 6 ≤ oddness G`
     and `3` pairwise disjoint `≥ 7`-cut monochromatic `(1, 1)`-boundary Kempe arms;
   - `Z(f)` is a `3 K_2` matching with `(weakOddness G = 4 ∨ weakOddness G = 6) ∧ oddness G = 6`
     (`oddness G ≤ 6`) and `6` pairwise disjoint `≥ 7`-cut monochromatic `a`-boundary Kempe arms;
   - `Z(f)` is a `3 K_2` matching with `weakOddness G = 4 ∧ 6 ≤ oddness G` lifting to a canonical
     `(1, 1, 4)` minimal Klein-four circulation `φ` (`partnerVerts (1, 0) = {u₁}`,
     `partnerVerts (0, 1) = {u₂}`, `partnerVerts (1, 1) = {v₁, v₂, u₃, v₃}`) with unique
     `((1, 0), (0, 1))`-cross-join `{u₁, u₂}` and dual pairs of disjoint `≥ 7`-cut monochromatic
     `(0, 1)`- and `(1, 0)`-boundary Kempe arms.
2. `hubClaw_threeZeroCut_mZ_le_one` & `hasNowhereZeroIntFlow_five_of_hubClaw_one_two_zeroCut_margin`:
   on any loopless cubic multigraph `G` with a `K_{1,3}` hub-claw `4`-flow `f`
   (`zeroEdges f = incidentEdges G h`), every `0`-zero cut and every `3`-zero cut satisfies the
   balanced double-augmentation margin automatically (`m_Z(S) ≤ 1` when `z(S) = 3`), reducing
   `HasNowhereZeroIntFlow G 5` exclusively to `1`-zero and `2`-zero cuts.
3. `hasNowhereZeroIntFlow_five_of_hubClaw_intTwoFlow_twoZeroCut_unit_or_six`:
   for any `{0, ±1, ±2}` hub-claw circulation on a `3`-edge-connected loopless cubic multigraph `G`,
   every `0`-, `1`-, and `3`-zero cut holds automatically (`m_Z(S) ≤ 1` when `z(S) = 3`), so
   `HasNowhereZeroIntFlow G 5` holds whenever every `2`-zero cut satisfies either
   `2 ≤ (cutAbsFiber (cutEdges G S) f 1).card` (covering `4`-edge `{h, u}` spoke-leaf cuts whose
   two nonzero leaf wires have `|f| = 1`) or `6 ≤ (cutEdges G S).card` (covering cyclic `2`-zero
   cuts under cyclic `6`-edge-connectivity). (See `HubClawBalancedSpokesFiveFlow.lean` for the
   stronger `(2 out, 1 in)` balanced hub-spoke orientation theorem requiring `|f| = 1` on only a
   *single* leaf `u₃` and yielding a cut-hypothesis-free `5`-flow theorem on cyclically
   `5`-edge-connected girth-`≥ 5` cubic graphs.)
4. `hasNowhereZeroIntFlow_five_of_threeMatching_cut_margin` &
   `hasNowhereZeroIntFlow_five_of_threeEdgeConnected_threeMatching_intTwoFlow`:
   direct double-augmentation `5`-flow construction criteria for `3 K_2`-matching `4`-flows
   (applicable to Branches 2, 3, and 4 on `3`-edge-connected / cyclically `6`-edge-connected cubic
   graphs).
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-! ### Enriched Canonical `r_f(G) = 3` Classification with Explicit Oddness Bounds in All Branches -/

private lemma avoid_color_of_sevenCut_kempeArm
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {φ' : E → ZMod 2 × ZMod 2} (hφ' : IsCirculation G φ')
    (hmatch : ∀ w : V, (incidentEdges G w ∩ zeroEdges φ').card ≤ 1)
    {a b cStar : ZMod 2 × ZMod 2}
    (ha : a ≠ 0) (hb : b ≠ 0) (hcs : cStar ≠ 0) (ha_eq : a = b + cStar)
    {u : V} (hu : u ∈ edgeEndpoints G (zeroEdges φ'))
    (h7 : 7 ≤ (cutEdges G (compOf G (kempeEdges φ' b cStar) u)).card) :
    (incidentEdges G u ∩ colorEdges φ' a).card = 0 := by
  have hba : b ≠ a := by
    intro h; apply hcs
    have hadd : b + (b + cStar) = cStar := by
      have : ∀ x y : ZMod 2 × ZMod 2, x + (x + y) = y := by
        intro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩; fin_cases x₁ <;> fin_cases x₂ <;> fin_cases y₁ <;> fin_cases y₂ <;> rfl
      exact this b cStar
    have hz : b + b = (0 : ZMod 2 × ZMod 2) := by
      rcases b with ⟨b₁, b₂⟩; fin_cases b₁ <;> fin_cases b₂ <;> rfl
    rw [← ha_eq, ← h, hz] at hadd; exact hadd.symm
  have hcsa : cStar ≠ a := by
    intro h; apply hb
    have hadd : (b + cStar) + cStar = b := by
      have : ∀ x y : ZMod 2 × ZMod 2, (x + y) + y = x := by
        intro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩; fin_cases x₁ <;> fin_cases x₂ <;> fin_cases y₁ <;> fin_cases y₂ <;> rfl
      exact this b cStar
    have hz : cStar + cStar = (0 : ZMod 2 × ZMod 2) := by
      rcases cStar with ⟨x₁, x₂⟩; fin_cases x₁ <;> fin_cases x₂ <;> rfl
    rw [← ha_eq, ← h, hz] at hadd; exact hadd.symm
  rcases exists_hasPartnerColor_of_zeroDeg_eq_one hcubic hφ'
      (zeroDeg_eq_one_of_mem_matching hmatch hu) with ⟨cu, hcu, hcu_zero⟩
  by_cases hcua : cu = a
  · exfalso
    have hua : u ∈ partnerVerts G φ' a := (mem_partnerVerts_iff ha u).mpr ⟨hu, hcua ▸ hcu⟩
    have hsingle := compOf_kempeEdges_eq_singleton_of_mem_third_partnerVerts
      hcubic hφ' hmatch hb hcs ha hba hcsa hua
    rw [hsingle] at h7
    have hsub : cutEdges G ({u} : Finset V) ⊆ incidentEdges G u := by
      intro e he
      rw [mem_cutEdges_iff, CrossesCut, Finset.mem_singleton, Finset.mem_singleton] at he
      rw [incidentEdges, Finset.mem_filter]
      rcases he with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact ⟨Finset.mem_univ _, Or.inr rfl⟩
      · exact ⟨Finset.mem_univ _, Or.inl rfl⟩
    have hle3 := (Finset.card_le_card hsub).trans (card_incidentEdges_of_isLooplessCubic hcubic u).le
    omega
  · exact hcu_zero a ha (Ne.symm hcua)

/-- **Enriched Canonical `r_f(G) = 3` Classification Theorem (`ω`, `ω'`, and Canonical `(1, 1, 4)` Arms)**:
for every cyclically `6`-edge-connected bridgeless loopless cubic multigraph `G` with
`flowResistance G = 3` and every minimal integer `4`-flow `f` (`(zeroEdges f).card = 3`), either
`HasNowhereZeroIntFlow G 5`, or one of three exact invariant-pinned configurations holds:
1. **Hub-Claw (`K_{1,3}`)**: `weakOddness G = 4 ∧ 6 ≤ oddness G` with `3` pairwise disjoint
   `≥ 7`-cut monochromatic `(1, 1)`-boundary Kempe arms around `h`;
2. **Six-Arm `3 K_2` Matching**: `(weakOddness G = 4 ∨ weakOddness G = 6) ∧ oddness G = 6`
   (`oddness G ≤ 6`) with `6` pairwise disjoint `≥ 7`-cut monochromatic `a`-boundary Kempe arms;
3. **Canonical `(1, 1, 4)` Cross-Joined `3 K_2` Matching**: `weakOddness G = 4 ∧ 6 ≤ oddness G`
   with `partnerVerts G φ (1, 0) = {u₁}`, `partnerVerts G φ (0, 1) = {u₂}`,
   `partnerVerts G φ (1, 1) = {v₁, v₂, u₃, v₃}`, unique `((1, 0), (0, 1))`-cross-join `{u₁, u₂}`,
   two disjoint `≥ 7`-cut `(0, 1)`-monochromatic `((1, 0), (1, 1))`-arms, and two disjoint
   `≥ 7`-cut `(1, 0)`-monochromatic `((0, 1), (1, 1))`-arms. -/
theorem cyclicallySixConnected_flowResistance_three_canonical_classification
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G) (hcubic : IsLooplessCubic G)
    (hcyc6 : IsCyclicallyKEdgeConnected G 6) (hrf3 : flowResistance G = 3)
    {f : E → ℤ} (hf : IsIntFourFlow G f) (hZ3 : (zeroEdges f).card = 3) :
    HasNowhereZeroIntFlow G 5 ∨
    (weakOddness G = 4 ∧ 6 ≤ oddness G ∧
      ∃ (h : V) (φ' : E → ZMod 2 × ZMod 2) (e₁ e₂ e₃ : E) (u₁ u₂ u₃ : V),
        let a : ZMod 2 × ZMod 2 := (1, 0)
        let cStar : ZMod 2 × ZMod 2 := (0, 1)
        let b : ZMod 2 × ZMod 2 := (1, 1)
        let K₁ := compOf G (kempeEdges φ' a cStar) u₁
        let K₂ := compOf G (kempeEdges φ' a cStar) u₂
        let K₃ := compOf G (kempeEdges φ' a cStar) u₃
        zeroEdges f = incidentEdges G h ∧
        IsCirculation G φ' ∧
        zeroEdges φ' = incidentEdges G h ∧
        IsHubClawZero G φ' h e₁ e₂ e₃ u₁ u₂ u₃ ∧
        Disjoint K₁ K₂ ∧ Disjoint K₁ K₃ ∧ Disjoint K₂ K₃ ∧
        IsMonochromaticHubArm G φ' a cStar b h e₁ u₁ ∧
        IsMonochromaticHubArm G φ' a cStar b h e₂ u₂ ∧
        IsMonochromaticHubArm G φ' a cStar b h e₃ u₃ ∧
        7 ≤ (cutEdges G K₁).card ∧ 6 ≤ (cutEdges G K₁ ∩ colorEdges φ' b).card ∧
        7 ≤ (cutEdges G K₂).card ∧ 6 ≤ (cutEdges G K₂ ∩ colorEdges φ' b).card ∧
        7 ≤ (cutEdges G K₃).card ∧ 6 ≤ (cutEdges G K₃ ∩ colorEdges φ' b).card) ∨
    ((weakOddness G = 4 ∨ weakOddness G = 6) ∧ oddness G = 6 ∧ oddness G ≤ 6 ∧
      (∀ w : V, (incidentEdges G w ∩ zeroEdges f).card ≤ 1) ∧
      (edgeEndpoints G (zeroEdges f)).card = 6 ∧
      ∃ (φ' : E → ZMod 2 × ZMod 2) (a b cStar : ZMod 2 × ZMod 2),
        IsCirculation G φ' ∧
        zeroEdges φ' = zeroEdges f ∧
        a ≠ 0 ∧ b ≠ 0 ∧ cStar ≠ 0 ∧ b ≠ cStar ∧ a = b + cStar ∧
        (∀ u ∈ edgeEndpoints G (zeroEdges f),
          ∀ v ∈ edgeEndpoints G (zeroEdges f),
            u ≠ v → Disjoint (compOf G (kempeEdges φ' b cStar) u)
                             (compOf G (kempeEdges φ' b cStar) v)) ∧
        (∀ u ∈ edgeEndpoints G (zeroEdges f),
          let K := compOf G (kempeEdges φ' b cStar) u
          ContainsCycleIn G K ∧
          Odd K.card ∧
          Odd (cutEdges G K).card ∧
          7 ≤ (cutEdges G K).card ∧
          6 ≤ (cutEdges G K ∩ colorEdges φ' a).card ∧
          ∃ e₀ ∈ zeroEdges f,
            e₀ ∈ cutEdges G K ∧ cutEdges G K \ {e₀} ⊆ colorEdges φ' a)) ∨
    (weakOddness G = 4 ∧ 6 ≤ oddness G ∧ weakOddness G ≤ 4 ∧
      (∀ w : V, (incidentEdges G w ∩ zeroEdges f).card ≤ 1) ∧
      (edgeEndpoints G (zeroEdges f)).card = 6 ∧
      ∃ (φ : E → ZMod 2 × ZMod 2) (e₁ e₂ e₃ : E) (u₁ v₁ u₂ v₂ u₃ v₃ : V),
        IsCirculation G φ ∧
        zeroEdges φ = zeroEdges f ∧
        zeroEdges f = {e₁, e₂, e₃} ∧
        e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ ∧
        ({G.src e₁, G.dst e₁} : Finset V) = {u₁, v₁} ∧
        ({G.src e₂, G.dst e₂} : Finset V) = {u₂, v₂} ∧
        ({G.src e₃, G.dst e₃} : Finset V) = {u₃, v₃} ∧
        partnerVerts G φ (1, 0) = {u₁} ∧
        partnerVerts G φ (0, 1) = {u₂} ∧
        partnerVerts G φ (1, 1) = {v₁, v₂, u₃, v₃} ∧
        compOf G (kempeEdges φ (1, 0) (0, 1)) u₁ ∩ edgeEndpoints G (zeroEdges f) = {u₁, u₂} ∧
        (∃ w₃ ∈ ({u₃, v₃} : Finset V),
          let K₁ := compOf G (kempeEdges φ (1, 0) (1, 1)) v₁
          let K₃ := compOf G (kempeEdges φ (1, 0) (1, 1)) w₃
          Disjoint K₁ K₃ ∧
          K₁ ∩ edgeEndpoints G (zeroEdges f) = {v₁} ∧
          K₃ ∩ edgeEndpoints G (zeroEdges f) = {w₃} ∧
          ContainsCycleIn G K₁ ∧ Odd K₁.card ∧ Odd (cutEdges G K₁).card ∧
          7 ≤ (cutEdges G K₁).card ∧ 6 ≤ (cutEdges G K₁ ∩ colorEdges φ (0, 1)).card ∧
          e₁ ∈ cutEdges G K₁ ∧ cutEdges G K₁ \ {e₁} ⊆ colorEdges φ (0, 1) ∧
          ContainsCycleIn G K₃ ∧ Odd K₃.card ∧ Odd (cutEdges G K₃).card ∧
          7 ≤ (cutEdges G K₃).card ∧ 6 ≤ (cutEdges G K₃ ∩ colorEdges φ (0, 1)).card ∧
          e₃ ∈ cutEdges G K₃ ∧ cutEdges G K₃ \ {e₃} ⊆ colorEdges φ (0, 1)) ∧
        (∃ w₃' ∈ ({u₃, v₃} : Finset V),
          let K₂' := compOf G (kempeEdges φ (0, 1) (1, 1)) v₂
          let K₃' := compOf G (kempeEdges φ (0, 1) (1, 1)) w₃'
          Disjoint K₂' K₃' ∧
          K₂' ∩ edgeEndpoints G (zeroEdges f) = {v₂} ∧
          K₃' ∩ edgeEndpoints G (zeroEdges f) = {w₃'} ∧
          ContainsCycleIn G K₂' ∧ Odd K₂'.card ∧ Odd (cutEdges G K₂').card ∧
          7 ≤ (cutEdges G K₂').card ∧ 6 ≤ (cutEdges G K₂' ∩ colorEdges φ (1, 0)).card ∧
          e₂ ∈ cutEdges G K₂' ∧ cutEdges G K₂' \ {e₂} ⊆ colorEdges φ (1, 0) ∧
          ContainsCycleIn G K₃' ∧ Odd K₃'.card ∧ Odd (cutEdges G K₃').card ∧
          7 ≤ (cutEdges G K₃').card ∧ 6 ≤ (cutEdges G K₃' ∩ colorEdges φ (1, 0)).card ∧
          e₃ ∈ cutEdges G K₃' ∧ cutEdges G K₃' \ {e₃} ⊆ colorEdges φ (1, 0))) := by
  by_cases h5 : HasNowhereZeroIntFlow G 5
  · exact Or.inl h5
  · have hwo_ge4 : 4 ≤ weakOddness G := four_le_weakOddness_of_not_fiveFlow hbr hcubic h5
    have hodd_gt4 : ¬ oddness G ≤ 4 := fun hle4 =>
      h5 (hasNowhereZeroIntFlow_five_of_cyclicallySixConnected_oddness_le_four hbr hcubic hcyc6 hle4)
    rcases even_oddness_of_isLooplessCubic hcubic with ⟨ko, hko⟩
    have hodd_ge6 : 6 ≤ oddness G := by omega
    rcases cyclicallySixConnected_flowResistance_three_master_classification
        hbr hcubic hcyc6 hrf3 hf hZ3 with
      ⟨_, h5'⟩ | ⟨hwo_le4, hclaw_rest⟩ | ⟨hmatch, hD6, h6arms⟩ | ⟨hmatch, hD6, hex_lift, hall⟩
    · exact Or.inl h5'
    · exact Or.inr (Or.inl ⟨le_antisymm hwo_le4 hwo_ge4, hodd_ge6, hclaw_rest⟩)
    · rcases h6arms with ⟨φ', a, b, cs, hφ', hZφ', ha, hb, hcs, hbcs, ha_eq, hdisj, harms⟩
      have hm_φ' : ∀ w : V, (incidentEdges G w ∩ zeroEdges φ').card ≤ 1 := by rwa [hZφ']
      have hD_φ' : (edgeEndpoints G (zeroEdges φ')).card ≤ 6 := by rw [hZφ', hD6]
      have havoid_a : ∀ u ∈ edgeEndpoints G (zeroEdges φ'),
          (incidentEdges G u ∩ colorEdges φ' a).card = 0 := by
        intro u hu
        have hu_f : u ∈ edgeEndpoints G (zeroEdges f) := by rwa [← hZφ']
        exact avoid_color_of_sevenCut_kempeArm hcubic hφ' hm_φ' ha hb hcs ha_eq hu
          (harms u hu_f).2.2.2.1
      have hodd_le6 : oddness G ≤ 6 :=
        oddness_le_six_of_threeMatching_avoiding_color hcubic hφ' hm_φ' hD_φ' ha havoid_a
      have hodd_eq6 : oddness G = 6 := le_antisymm hodd_le6 hodd_ge6
      have hwo_le6 : weakOddness G ≤ 6 :=
        (weakOddness_le_oddness_of_isBridgeless_of_isLooplessCubic hbr hcubic).trans hodd_le6
      rcases even_weakOddness_of_isLooplessCubic hcubic with ⟨kw, hkw⟩
      have hwo_46 : weakOddness G = 4 ∨ weakOddness G = 6 := by omega
      exact Or.inr (Or.inr (Or.inl
        ⟨hwo_46, hodd_eq6, hodd_le6, hmatch, hD6, φ', a, b, cs, hφ', hZφ',
         ha, hb, hcs, hbcs, ha_eq, hdisj, harms⟩))
    · rcases exists_canonical_four_one_one_arms_of_allPairsCrossJoin
          hbr hcubic hcyc6 hrf3 hZ3 hmatch hD6 hex_lift hall with
        h5' | ⟨hwo4, hodd6, hcanon⟩
      · exact Or.inl h5'
      · exact Or.inr (Or.inr (Or.inr ⟨hwo4, hodd6, hwo4.le, hmatch, hD6, hcanon⟩))

/-! ### Direct `r_f(G) = 3` Nowhere-Zero `5`-Flow Construction Conditions Across Branches 1–4 -/

/-- On any loopless cubic multigraph `G` with a `K_{1,3}` hub-claw zero set
`zeroEdges f = incidentEdges G h`, every `3`-zero cut `S` (`|∂(S) ∩ Z(f)| = 3`) separates the hub
`h` from all three spoke leaves and therefore has `m_Z(S) ≤ 1` automatically. -/
theorem hubClaw_threeZeroCut_mZ_le_one
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {f : E → ℤ} {h : V} (hZ : zeroEdges f = incidentEdges G h)
    {S : Finset V} (hz3 : (cutEdges G S ∩ zeroEdges f).card = 3) :
    min (cutEdges G S ∩ zeroEdges f).card
      (min (S ∩ oddZeroVerts G f).card ((Finset.univ \ S) ∩ oddZeroVerts G f).card) ≤ 1 := by
  have hinc_sub_cut : incidentEdges G h ⊆ cutEdges G S := by
    have heq : cutEdges G S ∩ incidentEdges G h = incidentEdges G h := by
      apply Finset.eq_of_subset_of_card_le Finset.inter_subset_right
      rw [card_incidentEdges_of_isLooplessCubic hcubic h, ← hZ, hz3]
    exact fun e he => Finset.mem_of_mem_inter_left (heq.symm ▸ he)
  have hO_sub : oddZeroVerts G f ⊆ edgeEndpoints G (incidentEdges G h) := by
    intro w hw
    rcases Odd.pos (Finset.mem_filter.mp hw).2 with hpos
    rcases Finset.card_pos.mp hpos with ⟨e, he⟩
    rw [hZ] at he
    exact (mem_edgeEndpoints_iff G (incidentEdges G h) w).mpr ⟨e, he⟩
  by_cases hhS : h ∈ S
  · have hS_sub : S ∩ oddZeroVerts G f ⊆ {h} := by
      intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hwS, hwO⟩
      rw [Finset.mem_singleton]
      by_contra hwh
      rcases (mem_edgeEndpoints_iff G (incidentEdges G h) w).mp (hO_sub hwO) with ⟨e, he⟩
      rcases Finset.mem_inter.mp he with ⟨hw_inc, hh_inc⟩
      have he_cut := hinc_sub_cut hh_inc
      rw [mem_cutEdges_iff, CrossesCut] at he_cut
      rcases (Finset.mem_filter.mp hw_inc).2 with hdst_w | hsrc_w <;>
      rcases (Finset.mem_filter.mp hh_inc).2 with hdst_h | hsrc_h
      · exact False.elim (hwh (hdst_w.symm.trans hdst_h))
      · rw [hsrc_h, hdst_w] at he_cut
        rcases he_cut with ⟨_, hn⟩ | ⟨hn, _⟩
        · exact hn hwS
        · exact hn hhS
      · rw [hsrc_w, hdst_h] at he_cut
        rcases he_cut with ⟨_, hn⟩ | ⟨hn, _⟩
        · exact hn hhS
        · exact hn hwS
      · exact False.elim (hwh (hsrc_w.symm.trans hsrc_h))
    have hle1 : (S ∩ oddZeroVerts G f).card ≤ 1 :=
      (Finset.card_le_card hS_sub).trans (by simp)
    exact (Nat.min_le_right _ _).trans ((Nat.min_le_left _ _).trans hle1)
  · have hSc_sub : (Finset.univ \ S) ∩ oddZeroVerts G f ⊆ {h} := by
      intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hwSc, hwO⟩
      have hw_notS : w ∉ S := (Finset.mem_sdiff.mp hwSc).2
      rw [Finset.mem_singleton]
      by_contra hwh
      rcases (mem_edgeEndpoints_iff G (incidentEdges G h) w).mp (hO_sub hwO) with ⟨e, he⟩
      rcases Finset.mem_inter.mp he with ⟨hw_inc, hh_inc⟩
      have he_cut := hinc_sub_cut hh_inc
      rw [mem_cutEdges_iff, CrossesCut] at he_cut
      rcases (Finset.mem_filter.mp hw_inc).2 with hdst_w | hsrc_w <;>
      rcases (Finset.mem_filter.mp hh_inc).2 with hdst_h | hsrc_h
      · exact False.elim (hwh (hdst_w.symm.trans hdst_h))
      · rw [hsrc_h, hdst_w] at he_cut
        rcases he_cut with ⟨hh', _⟩ | ⟨_, hw'⟩
        · exact hhS hh'
        · exact hw_notS hw'
      · rw [hsrc_w, hdst_h] at he_cut
        rcases he_cut with ⟨hw', _⟩ | ⟨_, hh'⟩
        · exact hw_notS hw'
        · exact hhS hh'
      · exact False.elim (hwh (hsrc_w.symm.trans hsrc_h))
    have hle1 : ((Finset.univ \ S) ∩ oddZeroVerts G f).card ≤ 1 :=
      (Finset.card_le_card hSc_sub).trans (by simp)
    exact (Nat.min_le_right _ _).trans ((Nat.min_le_right _ _).trans hle1)

/-- **Branch 1 (`K_{1,3}` Hub-Claw) Reduced `1`- and `2`-Zero Cut-Margin `5`-Flow Theorem**:
on any loopless cubic multigraph `G` with a `K_{1,3}` hub-claw integer `4`-flow `f`
(`zeroEdges f = incidentEdges G h`), both `0`-zero cuts and `3`-zero cuts hold automatically
(requiring zero nonzero-edge margin), so `G` admits a nowhere-zero integer `5`-flow `F = f + 2 * h'`
whenever every `1`-zero and `2`-zero cut `S` (`(cutEdges G S ∩ zeroEdges f).card ∈ {1, 2}`)
satisfies directional conservation-enhanced odd-zero dominance. -/
theorem hasNowhereZeroIntFlow_five_of_hubClaw_one_two_zeroCut_margin
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {f : E → ℤ} (hf : IsIntFourFlow G f) {h : V}
    (hZ : zeroEdges f = incidentEdges G h)
    (h12 : ∀ S : Finset V,
      let D₀ := flipOrientation G (fourFlowFlip f (fun _ => false))
      let z := (cutEdges G S ∩ zeroEdges f).card
      let mZ := min z (min (S ∩ oddZeroVerts G f).card ((Finset.univ \ S) ∩ oddZeroVerts G f).card)
      let c₁ := (cutAbsFiber (cutEdges G S) f 1).card
      let c₂ := (cutAbsFiber (cutEdges G S) f 2).card
      let a₃ := (cutAbsFiber (outCutEdges D₀ S) f 3).card
      let b₃ := (cutAbsFiber (inCutEdges D₀ S) f 3).card
      (z = 1 ∨ z = 2) →
      (3 * mZ ≤ z + 2 * c₁ ∨ 6 * mZ + 3 * b₃ ≤ 2 * z + 3 * c₁ + 2 * c₂ + 15 * a₃)) :
    HasNowhereZeroIntFlow G 5 := by
  apply hasNowhereZeroIntFlow_five_of_intFourFlow_directional_oddZero_dominance hcubic.1 hf
  intro S
  set z := (cutEdges G S ∩ zeroEdges f).card
  have hz_le3 : z ≤ 3 :=
    (Finset.card_le_card Finset.inter_subset_right).trans
      (by rw [hZ, card_incidentEdges_of_isLooplessCubic hcubic h])
  by_cases hz0 : z = 0
  · left
    have hm0 : min z (min (S ∩ oddZeroVerts G f).card ((Finset.univ \ S) ∩ oddZeroVerts G f).card) = 0 := by
      have := Nat.min_le_left z
        (min (S ∩ oddZeroVerts G f).card ((Finset.univ \ S) ∩ oddZeroVerts G f).card)
      omega
    omega
  · by_cases hz3 : z = 3
    · left
      have hm1 := hubClaw_threeZeroCut_mZ_le_one hcubic hZ hz3
      omega
    · exact h12 S (by omega)

/-- **Branch 1 (`K_{1,3}` Hub-Claw) `{0, ±1, ±2}`-Flow `5`-Flow Theorem on `3`-Edge-Connected Graphs**:
on any `3`-edge-connected loopless cubic multigraph `G`, if a `{0, ±1, ±2}` circulation `f`
(`∀ e, |f e| ≤ 2`) vanishes on a `K_{1,3}` hub-claw `zeroEdges f = incidentEdges G h` and every
`2`-zero cut `S` satisfies either `2 ≤ (cutAbsFiber (cutEdges G S) f 1).card` (which holds on the
`4`-edge spoke-leaf cuts `{h, u}` whenever leaf `u`'s two nonzero wires carry `±1`) or
`6 ≤ (cutEdges G S).card` (which holds automatically on every cyclic `2`-zero cut of a cyclically
`6`-edge-connected graph), then `G` unconditionally admits a nowhere-zero integer `5`-flow. -/
theorem hasNowhereZeroIntFlow_five_of_hubClaw_intTwoFlow_twoZeroCut_unit_or_six
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    (h3conn : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 3 ≤ (cutEdges G S).card)
    {f : E → ℤ} (hcirc : IsCirculation G f) (hbnd2 : ∀ e : E, |f e| ≤ 2)
    {h : V} (hZ : zeroEdges f = incidentEdges G h)
    (h2cut : ∀ S : Finset V, (cutEdges G S ∩ zeroEdges f).card = 2 →
      2 ≤ (cutAbsFiber (cutEdges G S) f 1).card ∨ 6 ≤ (cutEdges G S).card) :
    HasNowhereZeroIntFlow G 5 := by
  have hf : IsIntFourFlow G f := ⟨hcirc, fun e => lt_of_le_of_lt (hbnd2 e) (by norm_num)⟩
  apply hasNowhereZeroIntFlow_five_of_intFourFlow_conservation_oddZero_dominance hcubic.1 hf
  intro S
  set z := (cutEdges G S ∩ zeroEdges f).card
  set mZ := min z (min (S ∩ oddZeroVerts G f).card ((Finset.univ \ S) ∩ oddZeroVerts G f).card)
  have hmZ_le_z : mZ ≤ z := Nat.min_le_left _ _
  have hz_le3 : z ≤ 3 :=
    (Finset.card_le_card Finset.inter_subset_right).trans
      (by rw [hZ, card_incidentEdges_of_isLooplessCubic hcubic h])
  have hc3_zero : (cutAbsFiber (cutEdges G S) f 3).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he; have h3 := (Finset.mem_filter.mp he).2; have h2 := hbnd2 e; omega
  have hpart : (cutEdges G S).card =
      z + (cutAbsFiber (cutEdges G S) f 1).card + (cutAbsFiber (cutEdges G S) f 2).card := by
    have h01 : Disjoint (cutAbsFiber (cutEdges G S) f 0) (cutAbsFiber (cutEdges G S) f 1) := by
      rw [Finset.disjoint_left]; intro e a b
      have := (Finset.mem_filter.mp a).2; have := (Finset.mem_filter.mp b).2; omega
    have h012 : Disjoint (cutAbsFiber (cutEdges G S) f 0 ∪ cutAbsFiber (cutEdges G S) f 1)
        (cutAbsFiber (cutEdges G S) f 2) := by
      rw [Finset.disjoint_left]; intro e a b
      have hb := (Finset.mem_filter.mp b).2
      rcases Finset.mem_union.mp a with ha | ha <;>
        (have := (Finset.mem_filter.mp ha).2; omega)
    have hun : (cutAbsFiber (cutEdges G S) f 0 ∪ cutAbsFiber (cutEdges G S) f 1) ∪
        cutAbsFiber (cutEdges G S) f 2 = cutEdges G S := by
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
  by_cases hz0 : z = 0
  · left; omega
  · have hcut_nonempty : (cutEdges G S).Nonempty := by
      rcases Finset.card_pos.mp (by omega : 0 < z) with ⟨e, he⟩
      exact ⟨e, (Finset.mem_inter.mp he).1⟩
    have hS_ne_empty : S.Nonempty := by
      rcases hcut_nonempty with ⟨e, he⟩
      rcases (mem_cutEdges_iff G S e).mp he with ⟨hs, _⟩ | ⟨_, hd⟩
      · exact ⟨G.src e, hs⟩
      · exact ⟨G.dst e, hd⟩
    have hS_ne_univ : S ≠ Finset.univ := by
      intro hu; subst hu
      rcases hcut_nonempty with ⟨e, he⟩
      rcases (mem_cutEdges_iff G Finset.univ e).mp he with ⟨_, hd⟩ | ⟨hs, _⟩
      · exact hd (Finset.mem_univ _)
      · exact hs (Finset.mem_univ _)
    have hge3 := h3conn S hS_ne_empty hS_ne_univ
    by_cases hz1 : z = 1
    · right; omega
    · by_cases hz2 : z = 2
      · rcases h2cut S hz2 with hc1 | hge6
        · left; omega
        · right; omega
      · have hz3 : z = 3 := by omega
        have hm1 : mZ ≤ 1 := hubClaw_threeZeroCut_mZ_le_one hcubic hZ hz3
        right; omega

/-- **Branches 2–4 (`3 K_2` Matching / General `3`-Zero `4`-Flow) Reduced Cut-Margin `5`-Flow Theorem**:
for any loopless multigraph `G` and any `3`-zero integer `4`-flow `f` (`(zeroEdges f).card ≤ 3`,
including all `3 K_2`-matching flows in Branches 2, 3, and 4), `0`-zero cuts hold automatically and
`G` admits a nowhere-zero integer `5`-flow `F = f + 2 * h'` whenever every cut `S` crossing `1`, `2`,
or `3` zero edges satisfies either `z(S) ≤ c₁(S)` (`1`, `2`, or `3` unit `|f| = 1` edges in the cut)
or the directional `|f| = 3` conservation inequality
`6 * m_Z(S) + 3 * b₃(S) ≤ 2 * z(S) + 3 * c₁(S) + 2 * c₂(S) + 15 * a₃(S)`. -/
theorem hasNowhereZeroIntFlow_five_of_threeMatching_cut_margin
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e)
    {f : E → ℤ} (hf : IsIntFourFlow G f) (hZ_le3 : (zeroEdges f).card ≤ 3)
    (hmarg : ∀ S : Finset V,
      let D₀ := flipOrientation G (fourFlowFlip f (fun _ => false))
      let z := (cutEdges G S ∩ zeroEdges f).card
      let mZ := min z (min (S ∩ oddZeroVerts G f).card ((Finset.univ \ S) ∩ oddZeroVerts G f).card)
      let c₁ := (cutAbsFiber (cutEdges G S) f 1).card
      let c₂ := (cutAbsFiber (cutEdges G S) f 2).card
      let a₃ := (cutAbsFiber (outCutEdges D₀ S) f 3).card
      let b₃ := (cutAbsFiber (inCutEdges D₀ S) f 3).card
      1 ≤ z → z ≤ 3 →
      (z ≤ c₁ ∨ 6 * mZ + 3 * b₃ ≤ 2 * z + 3 * c₁ + 2 * c₂ + 15 * a₃)) :
    HasNowhereZeroIntFlow G 5 := by
  apply hasNowhereZeroIntFlow_five_of_intFourFlow_directional_oddZero_dominance hloop hf
  intro S
  set z := (cutEdges G S ∩ zeroEdges f).card
  set mZ := min z (min (S ∩ oddZeroVerts G f).card ((Finset.univ \ S) ∩ oddZeroVerts G f).card)
  have hmZ_le_z : mZ ≤ z := Nat.min_le_left _ _
  have hz_le3 : z ≤ 3 :=
    (Finset.card_le_card Finset.inter_subset_right).trans hZ_le3
  by_cases hz0 : z = 0
  · left; omega
  · rcases hmarg S (by omega) hz_le3 with hc1 | hcons
    · left; omega
    · right; exact hcons

/-- **Branches 2–4 (`3 K_2` Matching `{0, ±1, ±2}`-Flow) `5`-Flow Theorem on `3`-Edge-Connected
Cyclically `6`-Edge-Connected Graphs**:
for any `3`-edge-connected, cyclically `6`-edge-connected loopless multigraph `G` and any `≤ 3`-zero
`{0, ±1, ±2}` circulation `f` (`∀ e, |f e| ≤ 2`, `(zeroEdges f).card ≤ 3`), every `0`-zero cut,
every `1`-zero cut, and every cyclic `2`-zero cut (`IsCyclicCut`, hence `|∂(S)| ≥ 6`) holds
automatically, so `G` admits a nowhere-zero integer `5`-flow whenever non-cyclic `2`-zero cuts have
size `≥ 6` (or `c₁(S) ≥ 2`) and `3`-zero cuts satisfy `9 ≤ |∂(S)| ∨ 3 ≤ c₁(S)`. -/
theorem hasNowhereZeroIntFlow_five_of_threeEdgeConnected_threeMatching_intTwoFlow
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e)
    (h3conn : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 3 ≤ (cutEdges G S).card)
    (hcyc6 : IsCyclicallyKEdgeConnected G 6)
    {f : E → ℤ} (hcirc : IsCirculation G f) (hbnd2 : ∀ e : E, |f e| ≤ 2)
    (hZ_le3 : (zeroEdges f).card ≤ 3)
    (h2_acyc : ∀ S : Finset V,
      (cutEdges G S ∩ zeroEdges f).card = 2 →
      ¬ (ContainsCycleIn G S ∧ ContainsCycleIn G (Finset.univ \ S)) →
      2 ≤ (cutAbsFiber (cutEdges G S) f 1).card ∨ 6 ≤ (cutEdges G S).card)
    (h3_cut : ∀ S : Finset V,
      (cutEdges G S ∩ zeroEdges f).card = 3 →
      3 ≤ (cutAbsFiber (cutEdges G S) f 1).card ∨ 9 ≤ (cutEdges G S).card) :
    HasNowhereZeroIntFlow G 5 := by
  have hf : IsIntFourFlow G f := ⟨hcirc, fun e => lt_of_le_of_lt (hbnd2 e) (by norm_num)⟩
  apply hasNowhereZeroIntFlow_five_of_intFourFlow_conservation_oddZero_dominance hloop hf
  intro S
  set z := (cutEdges G S ∩ zeroEdges f).card
  set mZ := min z (min (S ∩ oddZeroVerts G f).card ((Finset.univ \ S) ∩ oddZeroVerts G f).card)
  have hmZ_le_z : mZ ≤ z := Nat.min_le_left _ _
  have hz_le3 : z ≤ 3 := (Finset.card_le_card Finset.inter_subset_right).trans hZ_le3
  have hc3_zero : (cutAbsFiber (cutEdges G S) f 3).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he; have h3 := (Finset.mem_filter.mp he).2; have h2 := hbnd2 e; omega
  have hpart : (cutEdges G S).card =
      z + (cutAbsFiber (cutEdges G S) f 1).card + (cutAbsFiber (cutEdges G S) f 2).card := by
    have h01 : Disjoint (cutAbsFiber (cutEdges G S) f 0) (cutAbsFiber (cutEdges G S) f 1) := by
      rw [Finset.disjoint_left]; intro e a b
      have := (Finset.mem_filter.mp a).2; have := (Finset.mem_filter.mp b).2; omega
    have h012 : Disjoint (cutAbsFiber (cutEdges G S) f 0 ∪ cutAbsFiber (cutEdges G S) f 1)
        (cutAbsFiber (cutEdges G S) f 2) := by
      rw [Finset.disjoint_left]; intro e a b
      have hb := (Finset.mem_filter.mp b).2
      rcases Finset.mem_union.mp a with ha | ha <;>
        (have := (Finset.mem_filter.mp ha).2; omega)
    have hun : (cutAbsFiber (cutEdges G S) f 0 ∪ cutAbsFiber (cutEdges G S) f 1) ∪
        cutAbsFiber (cutEdges G S) f 2 = cutEdges G S := by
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
  by_cases hz0 : z = 0
  · left; omega
  · have hcut_ne : (cutEdges G S).Nonempty := by
      rcases Finset.card_pos.mp (by omega : 0 < z) with ⟨e, he⟩
      exact ⟨e, (Finset.mem_inter.mp he).1⟩
    have hS_ne : S.Nonempty := by
      rcases hcut_ne with ⟨e, he⟩
      rcases (mem_cutEdges_iff G S e).mp he with ⟨hs, _⟩ | ⟨_, hd⟩
      · exact ⟨G.src e, hs⟩
      · exact ⟨G.dst e, hd⟩
    have hS_nu : S ≠ Finset.univ := by
      intro hu; subst hu
      rcases hcut_ne with ⟨e, he⟩
      rcases (mem_cutEdges_iff G Finset.univ e).mp he with ⟨_, hd⟩ | ⟨hs, _⟩
      · exact hd (Finset.mem_univ _)
      · exact hs (Finset.mem_univ _)
    have hge3 := h3conn S hS_ne hS_nu
    by_cases hz1 : z = 1
    · right; omega
    · by_cases hz2 : z = 2
      · by_cases hcyc : ContainsCycleIn G S ∧ ContainsCycleIn G (Finset.univ \ S)
        · have hge6 := hcyc6 S hcyc.1 hcyc.2
          right; omega
        · rcases h2_acyc S hz2 hcyc with hc1 | hge6
          · left; omega
          · right; omega
      · have hz3 : z = 3 := by omega
        rcases h3_cut S hz3 with hc1 | hge9
        · left; omega
        · right; omega

end TruthMines.TutteFiveFlowConjecture
