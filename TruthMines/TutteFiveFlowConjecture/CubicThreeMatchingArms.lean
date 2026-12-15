import TruthMines.TutteFiveFlowConjecture.CubicHubClawThreeArms
import TruthMines.TutteFiveFlowConjecture.MinimalZeroKempeSep

/-!
# Cubic `r_f(G) = 3` `3 K_2`-Matching Kempe Color Elimination, Six-Arm `≥ 7`-Cut Structure, and Master Classification

Completes the structural analysis of the `3 K_2` matching branch (`|Z(f)| = 3`, `|V(Z(f))| = 6`) of
`cubic_flowResistance_three_zeroEdges_dichotomy` and unifies both branches at `flowResistance G = 3`:

1. `exists_matching_avoiding_color_of_no_kempeJoin`:
   for any matching-zero Klein-four circulation `φ` on a loopless cubic graph `G` and any distinct
   nonzero colors `a, cStar`, if no `(a, cStar)`-Kempe component joins two distinct zero-endpoints
   in `edgeEndpoints G (zeroEdges φ)`, iterative Kempe-component swapping produces a Klein-four
   circulation `φ'` with `zeroEdges φ' = zeroEdges φ` that completely omits color `a` on all
   zero-endpoints (`∀ v ∈ edgeEndpoints G (zeroEdges φ'), (incidentEdges G v ∩ colorEdges φ' a).card = 0`).
2. `threeMatching_fiveFlow_or_sixSevenCutArms_or_allPairsCrossJoin`:
   on every cyclically `6`-edge-connected bridgeless loopless cubic graph `G` with
   `flowResistance G = 3` and every `3 K_2`-matching minimal `4`-flow `f` (`|Z(f)| = 3`,
   `|V(Z(f))| = 6`), one of three mutually sharpening conclusions holds:
   - `oddness G ≤ 4` and `HasNowhereZeroIntFlow G 5`;
   - `G` decomposes around `V(Z(f))` into `6` pairwise disjoint cycle-bearing Kempe arms of odd cut
     size `≥ 7`, each cutting `1` zero edge plus an even number `≥ 6` of monochromatic color-`a`
     wires;
   - `f` lifts to a minimal Klein-four circulation `φ` (`zeroEdges φ = zeroEdges f`) with universal
     intra-zero-edge Kempe separation (`G.dst e ∉ compOf G (kempeEdges φ c₁ c₂) (G.src e)`) in
     which *every* pair of distinct nonzero colors `c₁ ≠ c₂` joins endpoints belonging to two
     distinct zero edges `e₁ ≠ e₂` of `zeroEdges f`.
3. `cyclicallySixConnected_flowResistance_three_master_classification`:
   combines the hub-claw theorem (`CubicHubClawFiveFlow.lean`) and the `3 K_2`-matching theorem into
   a single classification for *every* minimal `4`-flow (`|Z(f)| = 3`) on *every* cyclically
   `6`-edge-connected bridgeless loopless cubic graph of flow resistance `3`.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

private lemma kleinSwap_self_left_match :
    ∀ p q : ZMod 2 × ZMod 2, kleinSwap p q p = q := by
  decide

private lemma klein_fourth_eq :
    ∀ a cStar x : ZMod 2 × ZMod 2,
      a ≠ 0 → cStar ≠ 0 → a ≠ cStar →
      x ≠ 0 → x ≠ a → x ≠ cStar → x = a + cStar := by
  decide

private lemma klein_other_two_colors
    (a cStar x : ZMod 2 × ZMod 2)
    (ha : a ≠ 0) (hcs : cStar ≠ 0) (hacs : a ≠ cStar)
    (hx0 : x ≠ 0) (hxa : x ≠ a) :
    x = a + cStar ∨ x = cStar := by
  by_cases hxcs : x = cStar
  · exact Or.inr hxcs
  · exact Or.inl (klein_fourth_eq a cStar x ha hcs hacs hx0 hxa hxcs)

private lemma klein_compl_color_zero_iff
    (a cStar x : ZMod 2 × ZMod 2)
    (ha : a ≠ 0) (hcs : cStar ≠ 0) (hacs : a ≠ cStar) :
    ¬ (x = a ∨ x = 0) ↔ (x = a + cStar ∨ x = cStar) := by
  rcases klein_third_nonzero a cStar ha hcs hacs with ⟨hb0, hba, _⟩
  constructor
  · intro hnot
    exact klein_other_two_colors a cStar x ha hcs hacs
      (fun h0 => hnot (Or.inr h0)) (fun ha' => hnot (Or.inl ha'))
  · rintro (rfl | rfl)
    · rintro (hab | hb0')
      · exact hba hab
      · exact hb0 hb0'
    · rintro (hca | hcs0)
      · exact hacs hca.symm
      · exact hcs hcs0

private lemma klein_swap_stays_in_set :
    ∀ a b x : ZMod 2 × ZMod 2,
      (x = a ∨ x = b) → (kleinSwap a b x = a ∨ kleinSwap a b x = b) := by
  decide

/-- Swapping `a ↔ b` on any `(a, b)`-Kempe component leaves the edge set `kempeEdges _ a b`
invariant. -/
lemma kempeEdges_kempeSwapComponent
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (φ : E → ZMod 2 × ZMod 2)
    (a b : ZMod 2 × ZMod 2) (y : V) :
    kempeEdges (kempeSwapComponent G φ a b y) a b = kempeEdges φ a b := by
  ext e
  simp only [kempeEdges, Finset.mem_filter, Finset.mem_univ, true_and, kempeSwapComponent]
  split_ifs with h
  · exact ⟨fun _ => h.1, fun hab => klein_swap_stays_in_set a b (φ e) hab⟩
  · rfl

/-- **Iterative Kempe-Arm Color Elimination on Matching Zero Sets**:
if `φ` is a matching-zero Klein-four circulation on a loopless cubic graph `G` and `a ≠ cStar` are
distinct nonzero colors such that no `(a, cStar)`-Kempe component joins two distinct vertices of
`edgeEndpoints G (zeroEdges φ)`, then there exists a Klein-four circulation `φ'` with
`zeroEdges φ' = zeroEdges φ` omitting color `a` at every zero-endpoint. -/
theorem exists_matching_avoiding_color_of_no_kempeJoin
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    (hmatch : ∀ w : V, (incidentEdges G w ∩ zeroEdges φ).card ≤ 1)
    {a cStar : ZMod 2 × ZMod 2} (ha : a ≠ 0) (hcs : cStar ≠ 0) (hacs : a ≠ cStar)
    (hno_join : ∀ u ∈ edgeEndpoints G (zeroEdges φ),
      ∀ w ∈ edgeEndpoints G (zeroEdges φ),
        u ≠ w → w ∉ compOf G (kempeEdges φ a cStar) u) :
    ∃ φ' : E → ZMod 2 × ZMod 2,
      IsCirculation G φ' ∧
      zeroEdges φ' = zeroEdges φ ∧
      ∀ v ∈ edgeEndpoints G (zeroEdges φ'), (incidentEdges G v ∩ colorEdges φ' a).card = 0 := by
  let D := edgeEndpoints G (zeroEdges φ)
  have hind : ∀ S : Finset V, S ⊆ D →
      ∃ φ₁ : E → ZMod 2 × ZMod 2,
        IsCirculation G φ₁ ∧
        zeroEdges φ₁ = zeroEdges φ ∧
        kempeEdges φ₁ a cStar = kempeEdges φ a cStar ∧
        ∀ v ∈ S, (incidentEdges G v ∩ colorEdges φ₁ a).card = 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨φ, hφ, rfl, rfl, fun v hv => False.elim (Finset.notMem_empty v hv)⟩
    | @insert u S hu_notS ih =>
      intro hsub
      have hu_D : u ∈ D := hsub (Finset.mem_insert_self u S)
      have hS_sub : S ⊆ D := fun w hw => hsub (Finset.mem_insert_of_mem hw)
      rcases ih hS_sub with ⟨φ₁, hφ₁, hZ₁, hK₁, hS_avoid⟩
      have hdeg1 : ∀ w ∈ D, (incidentEdges G w ∩ zeroEdges φ₁).card = 1 := by
        intro w hwD
        rw [hZ₁]
        have hpos : 0 < (incidentEdges G w ∩ zeroEdges φ).card :=
          Finset.card_pos.mpr ((mem_edgeEndpoints_iff G (zeroEdges φ) w).mp hwD)
        have hle := hmatch w
        omega
      rcases exists_hasPartnerColor_of_zeroDeg_eq_one hcubic hφ₁ (hdeg1 u hu_D) with
        ⟨cu, hcu, hcu_zero⟩
      by_cases hcua : cu = a
      · have hu_a : HasPartnerColor G φ₁ u a := hcua ▸ hcu
        let φ₂ := kempeSwapComponent G φ₁ a cStar u
        have hφ₂ : IsCirculation G φ₂ := isCirculation_kempeSwapComponent hφ₁ ha hcs u
        have hZ₂ : zeroEdges φ₂ = zeroEdges φ :=
          (zeroEdges_kempeSwapComponent G φ₁ ha hcs u).trans hZ₁
        have hK₂ : kempeEdges φ₂ a cStar = kempeEdges φ a cStar :=
          (kempeEdges_kempeSwapComponent G φ₁ a cStar u).trans hK₁
        refine ⟨φ₂, hφ₂, hZ₂, hK₂, ?_⟩
        intro v hv
        rcases Finset.mem_insert.mp hv with hvu | hvS
        · rw [hvu]
          have hu_cs : HasPartnerColor G φ₂ u cStar := by
            have hm := hasPartnerColor_kempeSwapComponent_mem ha hcs
              (mem_compOf_self G (kempeEdges φ₁ a cStar) u) hu_a
            rwa [kleinSwap_self_left_match a cStar] at hm
          have hu1_₂ : (incidentEdges G u ∩ zeroEdges φ₂).card = 1 := by
            rw [zeroEdges_kempeSwapComponent G φ₁ ha hcs u]; exact hdeg1 u hu_D
          exact card_colorEdges_zero_of_zeroDeg_one_hasPartnerColor_ne
            hcubic hφ₂ hu1_₂ hu_cs ha hacs
        · have hv_D : v ∈ D := hS_sub hvS
          have huv_ne : u ≠ v := fun h => hu_notS (h ▸ hvS)
          have hv_notK : v ∉ compOf G (kempeEdges φ₁ a cStar) u := by
            rw [hK₁]; exact hno_join u hu_D v hv_D huv_ne
          rcases exists_hasPartnerColor_of_zeroDeg_eq_one hcubic hφ₁ (hdeg1 v hv_D) with
            ⟨cv, hcv, _⟩
          have hcva : a ≠ cv := by
            rintro rfl
            have h0 := hS_avoid v hvS
            have h2 := hcv.2
            omega
          have hcv₂ : HasPartnerColor G φ₂ v cv :=
            hasPartnerColor_kempeSwapComponent_notMem a cStar hv_notK hcv
          have hv1_₂ : (incidentEdges G v ∩ zeroEdges φ₂).card = 1 := by
            rw [zeroEdges_kempeSwapComponent G φ₁ ha hcs u]; exact hdeg1 v hv_D
          exact card_colorEdges_zero_of_zeroDeg_one_hasPartnerColor_ne
            hcubic hφ₂ hv1_₂ hcv₂ ha hcva
      · refine ⟨φ₁, hφ₁, hZ₁, hK₁, ?_⟩
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hvS
        · exact hcu_zero a ha (Ne.symm hcua)
        · exact hS_avoid v hvS
  rcases hind D (Finset.Subset.refl D) with ⟨φ', hφ', hZ', _, havoid⟩
  exact ⟨φ', hφ', hZ', by rwa [hZ']⟩

/-- Helper extracting the unique incident zero edge and distinct partner endpoint at any
zero-endpoint `u ∈ edgeEndpoints G (zeroEdges φ)` of a matching-zero circulation on a loopless
graph. -/
private lemma exists_unique_zeroEdge_of_matching
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e)
    {φ : E → ZMod 2 × ZMod 2}
    (hmatch : ∀ w : V, (incidentEdges G w ∩ zeroEdges φ).card ≤ 1)
    {u : V} (hu : u ∈ edgeEndpoints G (zeroEdges φ)) :
    ∃ (e₀ : E) (v : V),
      e₀ ∈ zeroEdges φ ∧
      incidentEdges G u ∩ zeroEdges φ = {e₀} ∧
      ({G.src e₀, G.dst e₀} : Finset V) = {u, v} ∧
      u ≠ v := by
  rcases (mem_edgeEndpoints_iff G (zeroEdges φ) u).mp hu with ⟨e₀, he₀_mem⟩
  have hsub : ({e₀} : Finset E) ⊆ incidentEdges G u ∩ zeroEdges φ :=
    Finset.singleton_subset_iff.mpr he₀_mem
  have heq : incidentEdges G u ∩ zeroEdges φ = {e₀} :=
    (Finset.eq_of_subset_of_card_le hsub (by simpa using hmatch u)).symm
  rcases Finset.mem_inter.mp he₀_mem with ⟨hu_inc, he₀_Z⟩
  rcases (Finset.mem_filter.mp hu_inc).2 with hdst | hsrc
  · refine ⟨e₀, G.src e₀, he₀_Z, heq, ?_, ?_⟩
    · rw [hdst, Finset.pair_comm]
    · exact fun h => hloop e₀ (h.symm.trans hdst.symm)
  · refine ⟨e₀, G.dst e₀, he₀_Z, heq, ?_, ?_⟩
    · rw [hsrc]
    · exact fun h => hloop e₀ (hsrc.trans h)

/-- **Color-Omitting Matching Dichotomy (`ω ≤ 4` vs. Pairwise Disjoint Monochromatic Cyclic Arms)**:
if `φ'` is a `≤ 3`-matching Klein-four circulation on a loopless cubic graph `G` omitting color
`a ≠ 0` on `D = edgeEndpoints G (zeroEdges φ')`, then either `oddness G ≤ 4`, or there exist
distinct nonzero colors `b, cStar` (`a = b + cStar`) such that the components
`K u = compOf G (kempeEdges φ' b cStar) u` (`u ∈ D`) are pairwise disjoint, cycle-bearing,
odd-vertex, odd-cut arms each cutting `1` zero edge plus monochromatic color-`a` wires. -/
theorem avoiding_color_matching_oddness_le_four_or_disjoint_cyclicArms
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {φ' : E → ZMod 2 × ZMod 2} (hφ' : IsCirculation G φ')
    (hmatch : ∀ w : V, (incidentEdges G w ∩ zeroEdges φ').card ≤ 1)
    (hD_le6 : (edgeEndpoints G (zeroEdges φ')).card ≤ 6)
    {a : ZMod 2 × ZMod 2} (ha : a ≠ 0)
    (havoid : ∀ v ∈ edgeEndpoints G (zeroEdges φ'), (incidentEdges G v ∩ colorEdges φ' a).card = 0) :
    oddness G ≤ 4 ∨
    ∃ b cStar : ZMod 2 × ZMod 2,
      b ≠ 0 ∧ cStar ≠ 0 ∧ b ≠ cStar ∧ a = b + cStar ∧
      (∀ u ∈ edgeEndpoints G (zeroEdges φ'),
        ∀ v ∈ edgeEndpoints G (zeroEdges φ'),
          u ≠ v → Disjoint (compOf G (kempeEdges φ' b cStar) u)
                           (compOf G (kempeEdges φ' b cStar) v)) ∧
      (∀ u ∈ edgeEndpoints G (zeroEdges φ'),
        let K := compOf G (kempeEdges φ' b cStar) u
        ContainsCycleIn G K ∧
        Odd K.card ∧
        Odd (cutEdges G K).card ∧
        ∃ e₀ ∈ zeroEdges φ',
          e₀ ∈ cutEdges G K ∧ cutEdges G K \ {e₀} ⊆ colorEdges φ' a) := by
  let D := edgeEndpoints G (zeroEdges φ')
  rcases klein_exists_second_nonzero a ha with ⟨cStar, hcs0, hcs_ne_a⟩
  have hacs : a ≠ cStar := hcs_ne_a.symm
  let b := a + cStar
  rcases klein_third_nonzero a cStar ha hcs0 hacs with ⟨hb0, hba, hbcs⟩
  have ha_eq : a = b + cStar := by
    dsimp [b]
    have hcancel : ∀ x y : ZMod 2 × ZMod 2, (x + y) + y = x := by decide
    exact (hcancel a cStar).symm
  have hcompl_eq : Finset.univ \ (colorEdges φ' a ∪ zeroEdges φ') = kempeEdges φ' b cStar := by
    ext e
    simp only [Finset.mem_sdiff, Finset.mem_union, colorEdges, zeroEdges, kempeEdges,
      Finset.mem_filter, Finset.mem_univ, true_and, b]
    exact klein_compl_color_zero_iff a cStar (φ' e) ha hcs0 hacs
  by_cases hex_join : ∃ x ∈ D, ∃ y ∈ D, x ≠ y ∧ y ∈ compOf G (kempeEdges φ' b cStar) x
  · rcases hex_join with ⟨x, hxD, y, hyD, hxy, hjoin⟩
    rw [← hcompl_eq] at hjoin
    exact Or.inl (oddness_le_four_of_threeMatching_avoiding_color_kempeJoin
      hcubic hφ' hmatch hD_le6 ha havoid hxD hyD hxy hjoin)
  · right
    have hno_join : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → y ∉ compOf G (kempeEdges φ' b cStar) x := by
      intro x hx y hy hxy hy_in
      exact hex_join ⟨x, hx, y, hy, hxy, hy_in⟩
    refine ⟨b, cStar, hb0, hcs0, hbcs, ha_eq, ?_, ?_⟩
    · intro u hu v hv huv
      rw [Finset.disjoint_left]
      intro z hzu hzv
      have heq_u := compOf_eq_of_mem G (kempeEdges φ' b cStar) hzu
      have heq_v := compOf_eq_of_mem G (kempeEdges φ' b cStar) hzv
      apply hno_join u hu v hv huv
      rw [← heq_u, heq_v]
      exact mem_compOf_self G _ v
    · intro u hu
      dsimp only
      rcases exists_unique_zeroEdge_of_matching hcubic.1 hmatch hu with
        ⟨e₀, v₀, he₀_Z, hu_Z_eq, hep, _⟩
      have hu1_card : (incidentEdges G u ∩ zeroEdges φ').card = 1 := by rw [hu_Z_eq]; simp
      rcases exists_hasPartnerColor_of_zeroDeg_eq_one hcubic hφ' hu1_card with ⟨cu, hcu, _⟩
      have hcu_ne_a : cu ≠ a := by
        rintro rfl
        have h0 := havoid u hu
        have h2 := hcu.2
        omega
      have hcu_bc : cu = b ∨ cu = cStar :=
        klein_other_two_colors a cStar cu ha hcs0 hacs hcu.1 hcu_ne_a
      rcases hcu_bc with hcub | hcucs
      · have hcu_b : HasPartnerColor G φ' u b := hcub ▸ hcu
        have hiso : ∀ w ∈ D, w ≠ u → w ∉ compOf G (kempeEdges φ' b cStar) u :=
          fun w hwD hwu => hno_join u hu w hwD hwu.symm
        rcases isolated_matchingZero_arm_properties hcubic hφ' hmatch he₀_Z hep
            hb0 hcs0 hbcs hcu_b hiso with
          ⟨_, hcyc, hoddK, hoddCut, he₀_cut, hmono⟩
        rw [← ha_eq] at hmono
        exact ⟨hcyc, hoddK, hoddCut, e₀, he₀_Z, he₀_cut, hmono⟩
      · have hcu_cs : HasPartnerColor G φ' u cStar := hcucs ▸ hcu
        have hkempe_symm : kempeEdges φ' cStar b = kempeEdges φ' b cStar := by
          ext e; simp [kempeEdges, or_comm]
        have hiso : ∀ w ∈ D, w ≠ u → w ∉ compOf G (kempeEdges φ' cStar b) u := by
          rw [hkempe_symm]; exact fun w hwD hwu => hno_join u hu w hwD hwu.symm
        rcases isolated_matchingZero_arm_properties hcubic hφ' hmatch he₀_Z hep
            hcs0 hb0 hbcs.symm hcu_cs hiso with
          ⟨_, hcyc, hoddK, hoddCut, he₀_cut, hmono⟩
        have hcs_b_eq : cStar + b = a := by rw [add_comm, ← ha_eq]
        rw [hkempe_symm] at hcyc hoddK hoddCut he₀_cut hmono
        rw [hcs_b_eq] at hmono
        exact ⟨hcyc, hoddK, hoddCut, e₀, he₀_Z, he₀_cut, hmono⟩

/-- **Cyclically `6`-Edge-Connected Cubic `r_f(G) = 3` `3 K_2`-Matching Trichotomy**:
for every cyclically `6`-edge-connected bridgeless loopless cubic multigraph `G` with
`flowResistance G = 3` and every `3 K_2`-matching minimal `4`-flow `f` (`(zeroEdges f).card = 3`,
`∀ w, (incidentEdges G w ∩ zeroEdges f).card ≤ 1`, `(edgeEndpoints G (zeroEdges f)).card = 6`),
one of three cases holds:
1. `oddness G ≤ 4` and `HasNowhereZeroIntFlow G 5`;
2. `G` decomposes around `edgeEndpoints G (zeroEdges f)` into `6` pairwise disjoint cycle-bearing
   Kempe arms of odd cut size `≥ 7`, each cutting `1` zero edge plus an even number `≥ 6` of
   monochromatic color-`a` edges;
3. `f` lifts to a minimal Klein-four circulation `φ` (`zeroEdges φ = zeroEdges f`) with universal
   intra-zero-edge Kempe separation in which *every* pair of distinct nonzero colors `c₁ ≠ c₂`
   joins endpoints belonging to two distinct zero edges `e₁ ≠ e₂` in `zeroEdges f`. -/
theorem threeMatching_fiveFlow_or_sixSevenCutArms_or_allPairsCrossJoin
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G) (hcubic : IsLooplessCubic G)
    (hcyc6 : IsCyclicallyKEdgeConnected G 6) (hrf3 : flowResistance G = 3)
    {f : E → ℤ} (hf : IsIntFourFlow G f) (hZ3 : (zeroEdges f).card = 3)
    (hmatch : ∀ w : V, (incidentEdges G w ∩ zeroEdges f).card ≤ 1)
    (hD6 : (edgeEndpoints G (zeroEdges f)).card = 6) :
    (oddness G ≤ 4 ∧ HasNowhereZeroIntFlow G 5) ∨
    (∃ (φ' : E → ZMod 2 × ZMod 2) (a b cStar : ZMod 2 × ZMod 2),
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
    ((∃ φ₀ : E → ZMod 2 × ZMod 2, IsCirculation G φ₀ ∧ zeroEdges φ₀ = zeroEdges f) ∧
      ∀ φ : E → ZMod 2 × ZMod 2,
        IsCirculation G φ →
        zeroEdges φ = zeroEdges f →
        (∀ e ∈ zeroEdges f, ∀ c₁ c₂ : ZMod 2 × ZMod 2,
          c₁ ≠ 0 → c₂ ≠ 0 → c₁ ≠ c₂ → G.dst e ∉ compOf G (kempeEdges φ c₁ c₂) (G.src e)) ∧
        (∀ c₁ c₂ : ZMod 2 × ZMod 2,
          c₁ ≠ 0 → c₂ ≠ 0 → c₁ ≠ c₂ →
          ∃ e₁ ∈ zeroEdges f, ∃ e₂ ∈ zeroEdges f,
            e₁ ≠ e₂ ∧
            ∃ u ∈ ({G.src e₁, G.dst e₁} : Finset V),
              ∃ v ∈ ({G.src e₂, G.dst e₂} : Finset V),
                u ≠ v ∧ v ∈ compOf G (kempeEdges φ c₁ c₂) u)) := by
  -- Lift `f` to a minimal Klein-four circulation `φ₀` with `zeroEdges φ₀ = zeroEdges f`.
  rcases (exists_intFourFlow_zeroSubset_iff_kleinFour G (zeroEdges f)).mp
      ⟨f, hf, Finset.Subset.refl _⟩ with ⟨φ₀, hφ₀, hZφ₀_sub⟩
  have hZφ₀_eq : zeroEdges φ₀ = zeroEdges f := by
    apply Finset.eq_of_subset_of_card_le hZφ₀_sub
    have hge3 : 3 ≤ (zeroEdges φ₀).card := by
      rw [← hrf3]
      by_contra hlt
      have hrf_le : flowResistance G ≤ (zeroEdges φ₀).card :=
        (flowResistance_le_iff G _).mpr
          ((hasFlowResistanceLe_iff_kleinFourZerosLe G _).mpr ⟨φ₀, hφ₀, le_rfl⟩)
      omega
    omega
  -- Check whether ANY Klein-four lift `φ` (`zeroEdges φ = zeroEdges f`, including any Kempe-switched
  -- circulation) has SOME pair of distinct nonzero colors `(a, cStar)` with NO Kempe join on `D`.
  by_cases hex_no_join : ∃ (φ : E → ZMod 2 × ZMod 2) (a cStar : ZMod 2 × ZMod 2),
      IsCirculation G φ ∧
      zeroEdges φ = zeroEdges f ∧
      a ≠ 0 ∧ cStar ≠ 0 ∧ a ≠ cStar ∧
      ∀ u ∈ edgeEndpoints G (zeroEdges φ),
        ∀ w ∈ edgeEndpoints G (zeroEdges φ),
          u ≠ w → w ∉ compOf G (kempeEdges φ a cStar) u
  · rcases hex_no_join with ⟨φ, a, cStar, hφ, hZφ_eq, ha, hcs, hacs, hno_join⟩
    have hmatch_φ : ∀ w : V, (incidentEdges G w ∩ zeroEdges φ).card ≤ 1 := by
      rwa [hZφ_eq]
    have hD6_φ : (edgeEndpoints G (zeroEdges φ)).card = 6 := by
      rwa [hZφ_eq]
    rcases exists_matching_avoiding_color_of_no_kempeJoin hcubic hφ hmatch_φ ha hcs hacs hno_join with
      ⟨φ', hφ', hZφ', havoid'⟩
    have hZφ'_f : zeroEdges φ' = zeroEdges f := hZφ'.trans hZφ_eq
    have hmatch_φ' : ∀ w : V, (incidentEdges G w ∩ zeroEdges φ').card ≤ 1 := by
      rwa [hZφ'_f]
    have hD_le6_φ' : (edgeEndpoints G (zeroEdges φ')).card ≤ 6 := by
      rw [hZφ'_f, hD6]
    rcases avoiding_color_matching_oddness_le_four_or_disjoint_cyclicArms
        hcubic hφ' hmatch_φ' hD_le6_φ' ha havoid' with
      hodd4 | ⟨b, cs, hb0, hcs0, hbcs, ha_eq, hdisj, harms⟩
    · exact Or.inl ⟨hodd4,
        hasNowhereZeroIntFlow_five_of_cyclicallySixConnected_oddness_le_four hbr hcubic hcyc6 hodd4⟩
    · right; left
      rw [hZφ'_f] at hdisj harms
      refine ⟨φ', a, b, cs, hφ', hZφ'_f, ha, hb0, hcs0, hbcs, ha_eq, hdisj, ?_⟩
      intro u hu
      dsimp only
      rcases harms u hu with ⟨hcyc_u, hoddK_u, hoddCut_u, e₀, he₀_Z, he₀_cut, hmono_u⟩
      -- Pick a distinct `v ∈ edgeEndpoints G (zeroEdges f)` (`card = 6 ≥ 2`).
      have hex_v : ∃ v ∈ edgeEndpoints G (zeroEdges f), v ≠ u := by
        have hcard_er : ((edgeEndpoints G (zeroEdges f)).erase u).card = 5 := by
          have := Finset.card_erase_add_one hu; omega
        rcases Finset.card_pos.mp (by omega : 0 < ((edgeEndpoints G (zeroEdges f)).erase u).card) with
          ⟨v, hv_er⟩
        exact ⟨v, (Finset.mem_erase.mp hv_er).2, (Finset.mem_erase.mp hv_er).1⟩
      rcases hex_v with ⟨v, hv, hvu⟩
      rcases harms v hv with ⟨hcyc_v, _, _, _⟩
      have hKv_sub : compOf G (kempeEdges φ' b cs) v ⊆
          Finset.univ \ compOf G (kempeEdges φ' b cs) u := by
        intro z hzv
        exact Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ z, Finset.disjoint_right.mp (hdisj u hu v hv hvu.symm) hzv⟩
      have h6_u : 6 ≤ (cutEdges G (compOf G (kempeEdges φ' b cs) u)).card :=
        hcyc6 _ hcyc_u (containsCycleIn_mono hKv_sub hcyc_v)
      have h7_u : 7 ≤ (cutEdges G (compOf G (kempeEdges φ' b cs) u)).card := by
        rcases hoddCut_u with ⟨k, hk⟩; omega
      have ha6_u :
          6 ≤ (cutEdges G (compOf G (kempeEdges φ' b cs) u) ∩ colorEdges φ' a).card := by
        have hsub : cutEdges G (compOf G (kempeEdges φ' b cs) u) \ {e₀} ⊆
            cutEdges G (compOf G (kempeEdges φ' b cs) u) ∩ colorEdges φ' a :=
          Finset.subset_inter Finset.sdiff_subset hmono_u
        have hle := Finset.card_le_card hsub
        have hsdiff :
            (cutEdges G (compOf G (kempeEdges φ' b cs) u) \ {e₀}).card + 1 =
            (cutEdges G (compOf G (kempeEdges φ' b cs) u)).card := by
          rw [← Finset.erase_eq, Finset.card_erase_add_one he₀_cut]
        omega
      exact ⟨hcyc_u, hoddK_u, hoddCut_u, h7_u, ha6_u, e₀, he₀_Z, he₀_cut, hmono_u⟩
  · right; right
    refine ⟨⟨φ₀, hφ₀, hZφ₀_eq⟩, fun φ hφ hZφ_eq => ?_⟩
    have hmin_φ : (zeroEdges φ).card = flowResistance G := by rw [hZφ_eq, hZ3, hrf3]
    refine ⟨?_, ?_⟩
    · intro e he c₁ c₂ hc₁ hc₂ h12
      have he_φ : e ∈ zeroEdges φ := hZφ_eq.symm ▸ he
      exact not_mem_kempeComp_of_mem_zeroEdges_of_minimal hφ hmin_φ he_φ rfl hc₁ hc₂ h12
    · intro c₁ c₂ hc₁ hc₂ h12
      have hhas_join : ∃ u ∈ edgeEndpoints G (zeroEdges φ),
          ∃ v ∈ edgeEndpoints G (zeroEdges φ),
            u ≠ v ∧ v ∈ compOf G (kempeEdges φ c₁ c₂) u := by
        by_contra hnone
        apply hex_no_join
        refine ⟨φ, c₁, c₂, hφ, hZφ_eq, hc₁, hc₂, h12,
          fun u hu v hv huv hv_in => hnone ⟨u, hu, v, hv, huv, hv_in⟩⟩
      rcases hhas_join with ⟨u, huD, v, hvD, huv_ne, hv_in⟩
      rcases (mem_edgeEndpoints_iff G (zeroEdges φ) u).mp huD with ⟨e₁, he₁_inter⟩
      rcases (mem_edgeEndpoints_iff G (zeroEdges φ) v).mp hvD with ⟨e₂, he₂_inter⟩
      rcases Finset.mem_inter.mp he₁_inter with ⟨hu_inc1, he₁_Z⟩
      rcases Finset.mem_inter.mp he₂_inter with ⟨hv_inc2, he₂_Z⟩
      have hu_ep1 : u ∈ ({G.src e₁, G.dst e₁} : Finset V) := by
        rcases (Finset.mem_filter.mp hu_inc1).2 with hd | hs
        · simp [hd]
        · simp [hs]
      have hv_ep2 : v ∈ ({G.src e₂, G.dst e₂} : Finset V) := by
        rcases (Finset.mem_filter.mp hv_inc2).2 with hd | hs
        · simp [hd]
        · simp [hs]
      have he12_ne : e₁ ≠ e₂ := by
        rintro rfl
        have hsub_uv : ({u, v} : Finset V) ⊆ {G.src e₁, G.dst e₁} :=
          Finset.insert_subset_iff.mpr ⟨hu_ep1, Finset.singleton_subset_iff.mpr hv_ep2⟩
        have hep_eq : ({G.src e₁, G.dst e₁} : Finset V) = {u, v} :=
          (Finset.eq_of_subset_of_card_le hsub_uv
            (by rw [Finset.card_pair (hcubic.1 e₁), Finset.card_pair huv_ne])).symm
        exact not_mem_kempeComp_of_mem_zeroEdges_of_minimal hφ hmin_φ he₁_Z hep_eq hc₁ hc₂ h12 hv_in
      exact ⟨e₁, hZφ_eq ▸ he₁_Z, e₂, hZφ_eq ▸ he₂_Z, he12_ne, u, hu_ep1, v, hv_ep2, huv_ne, hv_in⟩

/-- **Unified Cyclically `6`-Edge-Connected Cubic `r_f(G) = 3` Minimal `4`-Flow Master Theorem**:
for every cyclically `6`-edge-connected bridgeless loopless cubic multigraph `G` with
`flowResistance G = 3` and every minimal integer `4`-flow `f` (`(zeroEdges f).card = 3`), at least
one of four structural conclusions holds:
1. `oddness G ≤ 4` and `HasNowhereZeroIntFlow G 5`;
2. `Z(f) = incidentEdges G h` is a `K_{1,3}` hub-claw (`weakOddness G ≤ 4`) decomposing around `h`
   into **three** pairwise disjoint cycle-bearing Kempe arms `K₁, K₂, K₃` along all three spokes,
   each satisfying `IsMonochromaticHubArm` with odd cut size `≥ 7` (`1` zero spoke + `≥ 6`
   monochromatic color-`(1, 1)` wires);
3. `Z(f)` is a `3 K_2` matching (`|V(Z(f))| = 6`) decomposing into `6` pairwise disjoint
   cycle-bearing Kempe arms of odd cut size `≥ 7` (`1` zero edge + `≥ 6` monochromatic color-`a`
   wires each);
4. `Z(f)` is a `3 K_2` matching (`|V(Z(f))| = 6`) lifting to a minimal Klein-four circulation `φ`
   (`zeroEdges φ = zeroEdges f`) with universal intra-zero-edge Kempe separation in which *every*
   pair of distinct nonzero colors joins endpoints of two distinct zero edges of `Z(f)`. -/
theorem cyclicallySixConnected_flowResistance_three_master_classification
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G) (hcubic : IsLooplessCubic G)
    (hcyc6 : IsCyclicallyKEdgeConnected G 6) (hrf3 : flowResistance G = 3)
    {f : E → ℤ} (hf : IsIntFourFlow G f) (hZ3 : (zeroEdges f).card = 3) :
    (oddness G ≤ 4 ∧ HasNowhereZeroIntFlow G 5) ∨
    (weakOddness G ≤ 4 ∧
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
    ((∀ w : V, (incidentEdges G w ∩ zeroEdges f).card ≤ 1) ∧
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
    ((∀ w : V, (incidentEdges G w ∩ zeroEdges f).card ≤ 1) ∧
      (edgeEndpoints G (zeroEdges f)).card = 6 ∧
      (∃ φ₀ : E → ZMod 2 × ZMod 2, IsCirculation G φ₀ ∧ zeroEdges φ₀ = zeroEdges f) ∧
      ∀ φ : E → ZMod 2 × ZMod 2,
        IsCirculation G φ →
        zeroEdges φ = zeroEdges f →
        (∀ e ∈ zeroEdges f, ∀ c₁ c₂ : ZMod 2 × ZMod 2,
          c₁ ≠ 0 → c₂ ≠ 0 → c₁ ≠ c₂ → G.dst e ∉ compOf G (kempeEdges φ c₁ c₂) (G.src e)) ∧
        (∀ c₁ c₂ : ZMod 2 × ZMod 2,
          c₁ ≠ 0 → c₂ ≠ 0 → c₁ ≠ c₂ →
          ∃ e₁ ∈ zeroEdges f, ∃ e₂ ∈ zeroEdges f,
            e₁ ≠ e₂ ∧
            ∃ u ∈ ({G.src e₁, G.dst e₁} : Finset V),
              ∃ v ∈ ({G.src e₂, G.dst e₂} : Finset V),
                u ≠ v ∧ v ∈ compOf G (kempeEdges φ c₁ c₂) u)) := by
  rcases flowResistance_three_cubic_threeSevenCutArms_or_threeMatching
      hcubic hcyc6 hrf3 hf hZ3 with
    hclaw | ⟨hmatch, hD6, _⟩
  · exact Or.inr (Or.inl hclaw)
  · rcases threeMatching_fiveFlow_or_sixSevenCutArms_or_allPairsCrossJoin
        hbr hcubic hcyc6 hrf3 hf hZ3 hmatch hD6 with
      h5 | h6arms | hallJoin
    · exact Or.inl h5
    · exact Or.inr (Or.inr (Or.inl ⟨hmatch, hD6, h6arms⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hmatch, hD6, hallJoin⟩))

end TruthMines.TutteFiveFlowConjecture
