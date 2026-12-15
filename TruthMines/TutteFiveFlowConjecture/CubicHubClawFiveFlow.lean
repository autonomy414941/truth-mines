import TruthMines.TutteFiveFlowConjecture.CubicHubClawTrail

/-!
# Hub-Claw `r_f(G) = 3` `ω ≤ 2` `5`-Flows vs. Disjoint Monochromatic `≥ 7`-Cut Cyclic Arms

Completes the analysis of the `K_{1,3}` hub-claw branch (`zeroEdges f = incidentEdges G h`,
`|V(Z)| = 4`) of `cubic_flowResistance_three_zeroEdges_dichotomy`:

1. `hubClaw_hasOddnessLe_two_or_monochromatic_cyclicArms`:
   for any loopless cubic multigraph `G` admitting a `4`-vertex hub-claw Klein-four circulation `φ`
   centered at `h`, either `HasOddnessLe G 2` (so `oddness G ≤ 2`), or—after at most one
   `(c₁, c₃)`-Kempe component swap—there exists a hub-claw Klein-four circulation `φ'`
   (`zeroEdges φ' = incidentEdges G h`), distinct nonzero colors `a, b, c*`, and two distinct hub
   spokes `(ex, x), (ey, y)` whose `(a, c*)`-Kempe arm components `Kx, Ky` are disjoint, avoid `h`,
   both contain cycles (`ContainsCycleIn`), have odd vertex and cut cardinalities, and satisfy
   `ex ∈ cutEdges G Kx`, `cutEdges G Kx \ {ex} ⊆ colorEdges φ' b`,
   `ey ∈ cutEdges G Ky`, `cutEdges G Ky \ {ey} ⊆ colorEdges φ' b`.
2. `hubClaw_fiveFlow_or_sevenCut_arms_of_cyclicallySixConnected` &
   `flowResistance_three_cubic_fiveFlow_or_sevenCut_arms_or_threeMatching`:
   on every cyclically `6`-edge-connected bridgeless loopless cubic graph with `flowResistance G = 3`,
   every minimal `4`-flow (`|Z(f)| = 3`) either yields an unconditional nowhere-zero `5`-flow with
   `oddness G ≤ 2`, forces two disjoint cycle-bearing Kempe arms of odd cut size `≥ 7` (`1` zero
   spoke + an even number `≥ 6` of monochromatic color-`b` wires each, ruling out the `5`-cut /
   `4`-wire arm structure of `flowSnark b`), or has a `3 K_2` matching zero set (`|V(Z)| = 6`).
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

private lemma kleinSwap_self_left :
    ∀ p q : ZMod 2 × ZMod 2, kleinSwap p q p = q := by decide

private lemma klein_fourth_color :
    ∀ a cStar x : ZMod 2 × ZMod 2,
      a ≠ 0 → cStar ≠ 0 → a ≠ cStar →
      x ≠ 0 → x ≠ a → x ≠ cStar → x = a + cStar := by decide

/-- Analyzes a single isolated `(a, c*)`-Kempe arm `K = compOf G (kempeEdges φ a c*) x`
at a hub leaf `x` (partner color `a`, spoke `ex` to `h`) that avoids the other two hub leaves
`y, z`. -/
lemma isolated_hubClaw_arm_properties
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    {h : V} {ex ey ez : E} {x y z : V}
    (hc : IsHubClawZero G φ h ex ey ez x y z)
    {a cStar : ZMod 2 × ZMod 2} (ha : a ≠ 0) (hcs : cStar ≠ 0) (hacs : a ≠ cStar)
    (hx_col : HasPartnerColor G φ x a)
    (hy_not : y ∉ compOf G (kempeEdges φ a cStar) x)
    (hz_not : z ∉ compOf G (kempeEdges φ a cStar) x) :
    let H := kempeEdges φ a cStar
    let K := compOf G H x
    let b := a + cStar
    h ∉ K ∧
    ContainsCycleIn G K ∧
    Odd K.card ∧
    Odd (cutEdges G K).card ∧
    ex ∈ cutEdges G K ∧
    cutEdges G K \ {ex} ⊆ colorEdges φ b := by
  dsimp only
  set H := kempeEdges φ a cStar
  set K := compOf G H x
  set b := a + cStar
  rcases hc.hub_ne_leaves hcubic.1 with ⟨hhx, _, _⟩
  rcases hc.inter_zeroEdges_leaves hcubic.1 with ⟨hzx, _, _⟩
  have hx1_card : (incidentEdges G x ∩ zeroEdges φ).card = 1 := by rw [hzx]; simp
  have hx_in_K : x ∈ K := mem_compOf_self G H x
  -- `h` has degree `0` in `H`, so `h ∉ K` since `h ≠ x`.
  have hh_not : h ∉ K := by
    intro hhK
    rw [mem_compOf_iff] at hhK
    rcases Relation.ReflTransGen.cases_tail hhK with rfl | ⟨_, _, hadj⟩
    · exact hhx.symm rfl
    · rcases hadj with ⟨e, heH, hdir⟩
      have hinc_h : e ∈ incidentEdges G h := by
        rw [incidentEdges, Finset.mem_filter]
        rcases hdir with ⟨_, hd⟩ | ⟨hs, _⟩
        · exact ⟨Finset.mem_univ e, Or.inl hd⟩
        · exact ⟨Finset.mem_univ e, Or.inr hs⟩
      rw [← hc.zero_eq] at hinc_h
      have he0 : φ e = 0 := (Finset.mem_filter.mp hinc_h).2
      rcases (Finset.mem_filter.mp heH).2 with hca | hcb
      · exact ha (hca.symm.trans he0)
      · exact hcs (hcb.symm.trans he0)
  -- Every vertex `v ∈ K \ {x}` lies outside `{h, x, y, z} = edgeEndpoints G (zeroEdges φ)`.
  have hv_not_D : ∀ v ∈ K, v ≠ x → v ∉ edgeEndpoints G (zeroEdges φ) := by
    intro v hvK hvx
    rw [hc.edgeEndpoints_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl | rfl)
    · exact hh_not hvK
    · exact hvx rfl
    · exact hy_not hvK
    · exact hz_not hvK
  -- Every vertex `v ∈ K` has `(incidentEdges G v ∩ H).card = 2`.
  have hdegH_two : ∀ v ∈ K, (incidentEdges G v ∩ H).card = 2 := by
    intro v hvK
    by_cases hvx : v = x
    · subst hvx
      have hc0 : (incidentEdges G v ∩ colorEdges φ cStar).card = 0 :=
        card_colorEdges_zero_of_zeroDeg_one_hasPartnerColor_ne hcubic hφ hx1_card hx_col hcs hacs.symm
      have heq : incidentEdges G v ∩ H =
          (incidentEdges G v ∩ colorEdges φ a) ∪ (incidentEdges G v ∩ colorEdges φ cStar) := by
        ext e; simp [H, kempeEdges, colorEdges, and_or_left]
      have hdisj : Disjoint (incidentEdges G v ∩ colorEdges φ a)
          (incidentEdges G v ∩ colorEdges φ cStar) := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        exact hacs ((Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2.symm.trans
          (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2)
      rw [heq, Finset.card_union_of_disjoint hdisj, hx_col.2, hc0]
    · have hnotD := hv_not_D v hvK hvx
      have ha1 := card_incident_colorEdges_of_notMem_zero hcubic hφ ha hnotD
      have hcs1 := card_incident_colorEdges_of_notMem_zero hcubic hφ hcs hnotD
      have heq : incidentEdges G v ∩ H =
          (incidentEdges G v ∩ colorEdges φ a) ∪ (incidentEdges G v ∩ colorEdges φ cStar) := by
        ext e; simp [H, kempeEdges, colorEdges, and_or_left]
      have hdisj : Disjoint (incidentEdges G v ∩ colorEdges φ a)
          (incidentEdges G v ∩ colorEdges φ cStar) := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        exact hacs ((Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2.symm.trans
          (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2)
      rw [heq, Finset.card_union_of_disjoint hdisj, ha1, hcs1]
  -- `K` is closed under `H`-edges, so `cutEdges G K ∩ H = ∅`.
  have hK_mem_fc : K ∈ factorComponents G H :=
    Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
  have hcutH_empty : cutEdges G K ∩ H = ∅ :=
    cutEdges_inter_factor_eq_empty_of_mem_factorComponents G H hK_mem_fc
  -- Handshaking on `H` inside `K` gives `ContainsCycleIn G K`.
  have hcycK : ContainsCycleIn G K := by
    have hdeg := subgraph_degree_sum_eq_two_mul_internal_add_cut hcubic.1 H K
    rw [hcutH_empty, Finset.card_empty, add_zero,
      Finset.sum_congr rfl hdegH_two, Finset.sum_const, smul_eq_mul, mul_comm] at hdeg
    have hle : K.card ≤ (internalEdges G K).card := by
      have hint_eq : (internalEdges G K ∩ H).card = K.card := by omega
      rw [← hint_eq]
      exact Finset.card_le_card Finset.inter_subset_left
    exact (exists_short_closedTrailIn_of_card_le_internalEdges hcubic.1 ⟨x, hx_in_K⟩ hle).choose_spec.2.2.2
  -- Handshaking on `colorEdges φ cStar ⊆ H` inside `K` gives `Odd K.card` and `Odd (cutEdges G K).card`.
  have hoddK : Odd K.card := by
    let Ccs := colorEdges φ cStar
    have hsub_cs : Ccs ⊆ H := by
      intro e he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inr (Finset.mem_filter.mp he).2⟩
    have hcut_cs : (cutEdges G K ∩ Ccs).card = 0 := by
      rw [Finset.card_eq_zero, ← Finset.subset_empty, ← hcutH_empty]
      exact Finset.inter_subset_inter_left hsub_cs
    have hdeg_cs := subgraph_degree_sum_eq_two_mul_internal_add_cut hcubic.1 Ccs K
    rw [hcut_cs, add_zero] at hdeg_cs
    have hx_cs0 : (incidentEdges G x ∩ Ccs).card = 0 :=
      card_colorEdges_zero_of_zeroDeg_one_hasPartnerColor_ne hcubic hφ hx1_card hx_col hcs hacs.symm
    have hother_cs1 : ∀ v ∈ K.erase x, (incidentEdges G v ∩ Ccs).card = 1 := by
      intro v hv
      rcases Finset.mem_erase.mp hv with ⟨hvx, hvK⟩
      exact card_incident_colorEdges_of_notMem_zero hcubic hφ hcs (hv_not_D v hvK hvx)
    have hsum_cs : ∑ v ∈ K, (incidentEdges G v ∩ Ccs).card = (K.erase x).card := by
      rw [← Finset.add_sum_erase K _ hx_in_K, hx_cs0, zero_add,
        Finset.sum_congr rfl hother_cs1, Finset.sum_const, smul_eq_mul, mul_one]
    have her : (K.erase x).card + 1 = K.card := Finset.card_erase_add_one hx_in_K
    refine ⟨(internalEdges G K ∩ Ccs).card, ?_⟩
    omega
  have hoddCut : Odd (cutEdges G K).card :=
    (odd_cutEdges_iff_odd_card_of_isLooplessCubic hcubic K).mpr hoddK
  -- `ex ∈ cutEdges G K` because `{G.src ex, G.dst ex} = {h, x}`, `x ∈ K`, `h ∉ K`.
  have hex_cut : ex ∈ cutEdges G K := by
    rw [mem_cutEdges_iff]
    dsimp [CrossesCut]
    have hmx : x ∈ ({G.src ex, G.dst ex} : Finset V) := by rw [hc.ep1]; simp
    have hmh : h ∈ ({G.src ex, G.dst ex} : Finset V) := by rw [hc.ep1]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmx hmh
    rcases hmx with rfl | rfl <;> rcases hmh with h1 | h2
    · exact False.elim (hhx h1)
    · exact Or.inl ⟨hx_in_K, h2.symm ▸ hh_not⟩
    · exact Or.inr ⟨h1.symm ▸ hh_not, hx_in_K⟩
    · exact False.elim (hhx h2)
  -- Every other cut edge in `cutEdges G K \ {ex}` has color `b = a + cStar`!
  have hmono_b : cutEdges G K \ {ex} ⊆ colorEdges φ b := by
    intro e he
    rcases Finset.mem_sdiff.mp he with ⟨he_cut, he_ne_ex⟩
    rw [Finset.mem_singleton] at he_ne_ex
    have he_notH : e ∉ H := fun hm =>
      Finset.notMem_empty e (hcutH_empty ▸ Finset.mem_inter.mpr ⟨he_cut, hm⟩)
    -- Pick the endpoint `v ∈ K` of `e`.
    have hex_v : ∃ v ∈ K, e ∈ incidentEdges G v := by
      rcases (mem_cutEdges_iff G K e).mp he_cut with ⟨hs, _⟩ | ⟨_, hd⟩
      · exact ⟨G.src e, hs, Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inr rfl⟩⟩
      · exact ⟨G.dst e, hd, Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl rfl⟩⟩
    rcases hex_v with ⟨v, hvK, hinc_v⟩
    have hnot_a : φ e ≠ a := fun hcol =>
      he_notH (Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl hcol⟩)
    have hnot_cs : φ e ≠ cStar := fun hcol =>
      he_notH (Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inr hcol⟩)
    have hnot_zero : φ e ≠ 0 := by
      intro hz0
      have heZ : e ∈ incidentEdges G v ∩ zeroEdges φ :=
        Finset.mem_inter.mpr ⟨hinc_v, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hz0⟩⟩
      by_cases hvx : v = x
      · subst hvx
        rw [hzx, Finset.mem_singleton] at heZ
        exact he_ne_ex heZ
      · exact hv_not_D v hvK hvx ((mem_edgeEndpoints_iff G (zeroEdges φ) v).mpr ⟨e, heZ⟩)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ e, klein_fourth_color a cStar (φ e) ha hcs hacs hnot_zero hnot_a hnot_cs⟩
  exact ⟨hh_not, hcycK, hoddK, hoddCut, hex_cut, hmono_b⟩

/-- Helper handling a hub-claw Klein-four circulation once two leaves `x, y` share the same
partner color `a`. -/
private lemma sameColor_hubClaw_dichotomy
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    {h : V} {ex ey ez : E} {x y z : V}
    (hc : IsHubClawZero G φ h ex ey ez x y z)
    {a cz : ZMod 2 × ZMod 2} (hx_a : HasPartnerColor G φ x a)
    (hy_a : HasPartnerColor G φ y a) (hz_c : HasPartnerColor G φ z cz) :
    HasOddnessLe G 2 ∨
    ∃ (a' b' cStar : ZMod 2 × ZMod 2) (e₁' e₂' : E) (x' y' : V),
      a' ≠ 0 ∧ b' ≠ 0 ∧ cStar ≠ 0 ∧
      a' ≠ b' ∧ a' ≠ cStar ∧ b' ≠ cStar ∧ b' = a' + cStar ∧
      e₁' ∈ incidentEdges G h ∧ e₂' ∈ incidentEdges G h ∧ e₁' ≠ e₂' ∧
      ({G.src e₁', G.dst e₁'} : Finset V) = {h, x'} ∧
      ({G.src e₂', G.dst e₂'} : Finset V) = {h, y'} ∧
      Disjoint (compOf G (kempeEdges φ a' cStar) x') (compOf G (kempeEdges φ a' cStar) y') ∧
      h ∉ compOf G (kempeEdges φ a' cStar) x' ∧
      h ∉ compOf G (kempeEdges φ a' cStar) y' ∧
      ContainsCycleIn G (compOf G (kempeEdges φ a' cStar) x') ∧
      ContainsCycleIn G (compOf G (kempeEdges φ a' cStar) y') ∧
      Odd (compOf G (kempeEdges φ a' cStar) x').card ∧
      Odd (compOf G (kempeEdges φ a' cStar) y').card ∧
      Odd (cutEdges G (compOf G (kempeEdges φ a' cStar) x')).card ∧
      Odd (cutEdges G (compOf G (kempeEdges φ a' cStar) y')).card ∧
      e₁' ∈ cutEdges G (compOf G (kempeEdges φ a' cStar) x') ∧
      e₂' ∈ cutEdges G (compOf G (kempeEdges φ a' cStar) y') ∧
      cutEdges G (compOf G (kempeEdges φ a' cStar) x') \ {e₁'} ⊆ colorEdges φ b' ∧
      cutEdges G (compOf G (kempeEdges φ a' cStar) y') \ {e₂'} ⊆ colorEdges φ b' := by
  rcases exists_nonzero_ne_pair a cz with ⟨cStar, hcs0, hcs_ne_a, hcs_ne_cz⟩
  have ha0 : a ≠ 0 := hx_a.1
  have hacs : a ≠ cStar := hcs_ne_a.symm
  let H := kempeEdges φ a cStar
  by_cases hy_join : y ∈ compOf G H x
  · exact Or.inl (hasOddnessLe_two_of_hubClaw_kempeJoin hcubic hφ hc
      ha0 hcs0 hacs hx_a hy_a hz_c (Or.inl rfl) hcs_ne_cz.symm hy_join)
  · -- Check if `z ∈ compOf G H x` or `z ∈ compOf G H y`: if so, `z` touches an `H`-edge (`z ≠ x, y`),
    -- which forces `cz = a` (since `cz ≠ cStar`), yielding `HasOddnessLe G 2`!
    rcases hc.inter_zeroEdges_leaves hcubic.1 with ⟨_, _, hzz⟩
    have hz1_card : (incidentEdges G z ∩ zeroEdges φ).card = 1 := by rw [hzz]; simp
    have hcz_eq_a_of_mem : ∀ r : V, z ≠ r → z ∈ compOf G H r → cz = a := by
      intro r hzr hmem
      rw [mem_compOf_iff] at hmem
      rcases Relation.ReflTransGen.cases_tail hmem with rfl | ⟨_, _, hadj⟩
      · exact False.elim (hzr rfl)
      · rcases hadj with ⟨e, heH, hdir⟩
        have hinc_z : e ∈ incidentEdges G z := by
          rw [incidentEdges, Finset.mem_filter]
          rcases hdir with ⟨_, hd⟩ | ⟨hs, _⟩
          · exact ⟨Finset.mem_univ e, Or.inl hd⟩
          · exact ⟨Finset.mem_univ e, Or.inr hs⟩
        by_contra hne_a
        rcases (Finset.mem_filter.mp heH).2 with hca | hcb
        · have h0 := Finset.card_eq_zero.mp
            (card_colorEdges_zero_of_zeroDeg_one_hasPartnerColor_ne hcubic hφ hz1_card hz_c ha0 (Ne.symm hne_a))
          exact Finset.notMem_empty e
            (h0 ▸ Finset.mem_inter.mpr ⟨hinc_z, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hca⟩⟩)
        · have h0 := Finset.card_eq_zero.mp
            (card_colorEdges_zero_of_zeroDeg_one_hasPartnerColor_ne hcubic hφ hz1_card hz_c hcs0 hcs_ne_cz)
          exact Finset.notMem_empty e
            (h0 ▸ Finset.mem_inter.mpr ⟨hinc_z, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hcb⟩⟩)
    by_cases hz_in_Kx : z ∈ compOf G H x
    · have hcz_a := hcz_eq_a_of_mem x hc.ne13_u.symm hz_in_Kx
      exact Or.inl (hasOddnessLe_two_of_hubClaw_kempeJoin hcubic hφ hc.swap23
        ha0 hcs0 hacs hx_a (hcz_a ▸ hz_c) hy_a (Or.inl rfl) hacs hz_in_Kx)
    · by_cases hz_in_Ky : z ∈ compOf G H y
      · have hcz_a := hcz_eq_a_of_mem y hc.ne23_u.symm hz_in_Ky
        exact Or.inl (hasOddnessLe_two_of_hubClaw_kempeJoin hcubic hφ hc.swap12.swap23
          ha0 hcs0 hacs hy_a (hcz_a ▸ hz_c) hx_a (Or.inl rfl) hacs hz_in_Ky)
      · right
        have hx_not_Ky : x ∉ compOf G H y := by
          intro hxy
          have heq := compOf_eq_of_mem G H hxy
          apply hy_join
          rw [heq]; exact mem_compOf_self G H y
        have hdisj : Disjoint (compOf G H x) (compOf G H y) := by
          rw [Finset.disjoint_left]
          intro v hvx hvy
          have heq1 := compOf_eq_of_mem G H hvx
          have heq2 := compOf_eq_of_mem G H hvy
          apply hy_join
          rw [← heq1, heq2]; exact mem_compOf_self G H y
        rcases isolated_hubClaw_arm_properties hcubic hφ hc ha0 hcs0 hacs hx_a hy_join hz_in_Kx with
          ⟨hh_Kx, hcyc_Kx, hodd_Kx, hoddCut_Kx, hex_Kx, hmono_Kx⟩
        rcases isolated_hubClaw_arm_properties hcubic hφ hc.swap12 ha0 hcs0 hacs hy_a hx_not_Ky hz_in_Ky with
          ⟨hh_Ky, hcyc_Ky, hodd_Ky, hoddCut_Ky, hey_Ky, hmono_Ky⟩
        have hb_prop := klein_third_nonzero a cStar ha0 hcs0 hacs
        refine ⟨a, a + cStar, cStar, ex, ey, x, y,
          ha0, hb_prop.1, hcs0, hb_prop.2.1.symm, hacs, hb_prop.2.2, rfl,
          by rw [hc.inc_h]; simp, by rw [hc.inc_h]; simp, hc.ne12_e, hc.ep1, hc.ep2,
          hdisj, hh_Kx, hh_Ky, hcyc_Kx, hcyc_Ky, hodd_Kx, hodd_Ky, hoddCut_Kx, hoddCut_Ky,
          hex_Kx, hey_Ky, hmono_Kx, hmono_Ky⟩

/-- **Complete Hub-Claw `HasOddnessLe G 2` vs. Disjoint Monochromatic Cyclic-Arm Theorem**:
every loopless cubic graph `G` admitting a `4`-vertex hub-claw Klein-four circulation `φ` centered
at `h` (`zeroEdges φ = incidentEdges G h`, `(edgeEndpoints G (zeroEdges φ)).card = 4`) either
satisfies `HasOddnessLe G 2` (`oddness G ≤ 2`), or admits a hub-claw Klein-four circulation `φ'`
(`zeroEdges φ' = incidentEdges G h`) with two disjoint cycle-bearing Kempe arms `Kx, Ky` avoiding
`h` whose odd-size cuts `∂_G(Kx), ∂_G(Ky)` each consist of `1` zero spoke plus monochromatic
color-`b` edges. -/
theorem hubClaw_hasOddnessLe_two_or_monochromatic_cyclicArms
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ) {h : V}
    (hZ : zeroEdges φ = incidentEdges G h)
    (hD4 : (edgeEndpoints G (zeroEdges φ)).card = 4) :
    HasOddnessLe G 2 ∨
    ∃ (φ' : E → ZMod 2 × ZMod 2) (a b cStar : ZMod 2 × ZMod 2) (ex ey : E) (x y : V),
      IsCirculation G φ' ∧
      zeroEdges φ' = incidentEdges G h ∧
      a ≠ 0 ∧ b ≠ 0 ∧ cStar ≠ 0 ∧
      a ≠ b ∧ a ≠ cStar ∧ b ≠ cStar ∧ b = a + cStar ∧
      ex ∈ incidentEdges G h ∧ ey ∈ incidentEdges G h ∧ ex ≠ ey ∧
      ({G.src ex, G.dst ex} : Finset V) = {h, x} ∧
      ({G.src ey, G.dst ey} : Finset V) = {h, y} ∧
      Disjoint (compOf G (kempeEdges φ' a cStar) x) (compOf G (kempeEdges φ' a cStar) y) ∧
      h ∉ compOf G (kempeEdges φ' a cStar) x ∧
      h ∉ compOf G (kempeEdges φ' a cStar) y ∧
      ContainsCycleIn G (compOf G (kempeEdges φ' a cStar) x) ∧
      ContainsCycleIn G (compOf G (kempeEdges φ' a cStar) y) ∧
      Odd (compOf G (kempeEdges φ' a cStar) x).card ∧
      Odd (compOf G (kempeEdges φ' a cStar) y).card ∧
      Odd (cutEdges G (compOf G (kempeEdges φ' a cStar) x)).card ∧
      Odd (cutEdges G (compOf G (kempeEdges φ' a cStar) y)).card ∧
      ex ∈ cutEdges G (compOf G (kempeEdges φ' a cStar) x) ∧
      ey ∈ cutEdges G (compOf G (kempeEdges φ' a cStar) y) ∧
      cutEdges G (compOf G (kempeEdges φ' a cStar) x) \ {ex} ⊆ colorEdges φ' b ∧
      cutEdges G (compOf G (kempeEdges φ' a cStar) y) \ {ey} ⊆ colorEdges φ' b := by
  rcases exists_isHubClawZero_of_zeroEdges_eq_incidentEdges hcubic hZ hD4 with
    ⟨e₁, e₂, e₃, u₁, u₂, u₃, hc⟩
  rcases hc.inter_zeroEdges_leaves hcubic.1 with ⟨hz1, hz2, hz3⟩
  rcases exists_hasPartnerColor_of_zeroDeg_eq_one hcubic hφ (by rw [hz1]; simp) with ⟨c₁, hu₁, _⟩
  rcases exists_hasPartnerColor_of_zeroDeg_eq_one hcubic hφ (by rw [hz2]; simp) with ⟨c₂, hu₂, _⟩
  rcases exists_hasPartnerColor_of_zeroDeg_eq_one hcubic hφ (by rw [hz3]; simp) with ⟨c₃, hu₃, _⟩
  by_cases h12 : c₁ = c₂
  · rcases sameColor_hubClaw_dichotomy hcubic hφ hc hu₁ (h12 ▸ hu₂) hu₃ with hodd | ⟨a, b, cs, rest⟩
    · exact Or.inl hodd
    · rcases rest with ⟨ex, ey, x, y, hp⟩
      exact Or.inr ⟨φ, a, b, cs, ex, ey, x, y, hφ, hZ, hp⟩
  · by_cases h13 : c₁ = c₃
    · rcases sameColor_hubClaw_dichotomy hcubic hφ hc.swap23 hu₁ (h13 ▸ hu₃) hu₂ with hodd | ⟨a, b, cs, rest⟩
      · exact Or.inl hodd
      · rcases rest with ⟨ex, ey, x, y, hp⟩
        exact Or.inr ⟨φ, a, b, cs, ex, ey, x, y, hφ, hZ, hp⟩
    · by_cases h23 : c₂ = c₃
      · rcases sameColor_hubClaw_dichotomy hcubic hφ hc.swap12.swap23 hu₂ (h23 ▸ hu₃) hu₁ with hodd | ⟨a, b, cs, rest⟩
        · exact Or.inl hodd
        · rcases rest with ⟨ex, ey, x, y, hp⟩
          exact Or.inr ⟨φ, a, b, cs, ex, ey, x, y, hφ, hZ, hp⟩
      · -- `c₁, c₂, c₃` are pairwise distinct nonzero colors!
        by_cases hjoin13 : u₃ ∈ compOf G (kempeEdges φ c₁ c₃) u₁
        · exact Or.inl (hasOddnessLe_two_of_hubClaw_kempeJoin hcubic hφ hc.swap23
            hu₁.1 hu₃.1 h13 hu₁ hu₃ hu₂ (Or.inr rfl) h23 hjoin13)
        · -- Swap `(c₁, c₃)` on `compOf G (kempeEdges φ c₁ c₃) u₁`: `u₁` and `u₃` now both have color `c₃`!
          let φ' := kempeSwapComponent G φ c₁ c₃ u₁
          have hφ' : IsCirculation G φ' := isCirculation_kempeSwapComponent hφ hu₁.1 hu₃.1 u₁
          have hZ_eq : zeroEdges φ' = zeroEdges φ :=
            zeroEdges_kempeSwapComponent G φ hu₁.1 hu₃.1 u₁
          have hc' : IsHubClawZero G φ' h e₁ e₃ e₂ u₁ u₃ u₂ :=
            { hc.swap23 with zero_eq := hZ_eq.trans hZ }
          have hu₁' : HasPartnerColor G φ' u₁ c₃ := by
            have hm := hasPartnerColor_kempeSwapComponent_mem hu₁.1 hu₃.1
              (mem_compOf_self G (kempeEdges φ c₁ c₃) u₁) hu₁
            rwa [kleinSwap_self_left c₁ c₃] at hm
          have hu₃' : HasPartnerColor G φ' u₃ c₃ :=
            hasPartnerColor_kempeSwapComponent_notMem c₁ c₃ hjoin13 hu₃
          rcases hc'.inter_zeroEdges_leaves hcubic.1 with ⟨_, _, hz2'⟩
          rcases exists_hasPartnerColor_of_zeroDeg_eq_one hcubic hφ' (by rw [hz2']; simp) with
            ⟨c₂', hu₂', _⟩
          rcases sameColor_hubClaw_dichotomy hcubic hφ' hc' hu₁' hu₃' hu₂' with hodd | ⟨a, b, cs, rest⟩
          · exact Or.inl hodd
          · rcases rest with ⟨ex, ey, x, y, hp⟩
            exact Or.inr ⟨φ', a, b, cs, ex, ey, x, y, hφ', hZ_eq.trans hZ, hp⟩

/-- **Cyclically `6`-Edge-Connected Cubic `r_f(G) = 3` Minimal `4`-Flow Trichotomy**:
for every cyclically `6`-edge-connected bridgeless loopless cubic multigraph `G` with
`flowResistance G = 3` and every minimal `4`-flow `f` (`(zeroEdges f).card = 3`), one of three
mutually sharpening cases holds:
1. `oddness G ≤ 2` and `HasNowhereZeroIntFlow G 5`;
2. `Z(f) = incidentEdges G h` is a `K_{1,3}` hub-claw (`weakOddness G ≤ 4`) decomposing around `h`
   into two disjoint cycle-bearing Kempe arms `Kx, Ky` of odd cut size `≥ 7`, each having `1` zero
   spoke plus an even number `≥ 6` of monochromatic color-`b` edges;
3. `Z(f)` is a `3 K_2` matching (`|V(Z(f))| = |oddZeroVerts G f| = 6`). -/
theorem flowResistance_three_cubic_fiveFlow_or_sevenCut_arms_or_threeMatching
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G) (hcubic : IsLooplessCubic G)
    (hcyc6 : IsCyclicallyKEdgeConnected G 6) (hrf3 : flowResistance G = 3)
    {f : E → ℤ} (hf : IsIntFourFlow G f) (hZ3 : (zeroEdges f).card = 3) :
    (oddness G ≤ 2 ∧ HasNowhereZeroIntFlow G 5) ∨
    (weakOddness G ≤ 4 ∧
      ∃ (h : V) (φ' : E → ZMod 2 × ZMod 2) (a b cStar : ZMod 2 × ZMod 2) (ex ey : E) (x y : V),
        zeroEdges f = incidentEdges G h ∧
        IsCirculation G φ' ∧
        zeroEdges φ' = incidentEdges G h ∧
        ex ∈ incidentEdges G h ∧ ey ∈ incidentEdges G h ∧ ex ≠ ey ∧
        ({G.src ex, G.dst ex} : Finset V) = {h, x} ∧
        ({G.src ey, G.dst ey} : Finset V) = {h, y} ∧
        a ≠ 0 ∧ b ≠ 0 ∧ cStar ≠ 0 ∧ a ≠ cStar ∧ b = a + cStar ∧
        Disjoint (compOf G (kempeEdges φ' a cStar) x) (compOf G (kempeEdges φ' a cStar) y) ∧
        h ∉ compOf G (kempeEdges φ' a cStar) x ∧
        h ∉ compOf G (kempeEdges φ' a cStar) y ∧
        ContainsCycleIn G (compOf G (kempeEdges φ' a cStar) x) ∧
        ContainsCycleIn G (compOf G (kempeEdges φ' a cStar) y) ∧
        Odd (compOf G (kempeEdges φ' a cStar) x).card ∧
        Odd (compOf G (kempeEdges φ' a cStar) y).card ∧
        Odd (cutEdges G (compOf G (kempeEdges φ' a cStar) x)).card ∧
        Odd (cutEdges G (compOf G (kempeEdges φ' a cStar) y)).card ∧
        ex ∈ cutEdges G (compOf G (kempeEdges φ' a cStar) x) ∧
        ey ∈ cutEdges G (compOf G (kempeEdges φ' a cStar) y) ∧
        cutEdges G (compOf G (kempeEdges φ' a cStar) x) \ {ex} ⊆ colorEdges φ' b ∧
        cutEdges G (compOf G (kempeEdges φ' a cStar) y) \ {ey} ⊆ colorEdges φ' b ∧
        7 ≤ (cutEdges G (compOf G (kempeEdges φ' a cStar) x)).card ∧
        7 ≤ (cutEdges G (compOf G (kempeEdges φ' a cStar) y)).card ∧
        6 ≤ (cutEdges G (compOf G (kempeEdges φ' a cStar) x) ∩ colorEdges φ' b).card ∧
        6 ≤ (cutEdges G (compOf G (kempeEdges φ' a cStar) y) ∩ colorEdges φ' b).card) ∨
    ((∀ v : V, (incidentEdges G v ∩ zeroEdges f).card ≤ 1) ∧
      (edgeEndpoints G (zeroEdges f)).card = 6 ∧
      (oddZeroVerts G f).card = 6) := by
  rcases cubic_flowResistance_three_zeroEdges_dichotomy hcubic hrf3 hf hZ3 with
    ⟨h, hZf_eq, hD4, _, hwo4⟩ | hmatch
  · -- Lift `f` to a Klein-four circulation `φ` with `zeroEdges φ = incidentEdges G h` (`r_f = 3` forces equality!).
    rcases (exists_intFourFlow_zeroSubset_iff_kleinFour G (zeroEdges f)).mp
        ⟨f, hf, Finset.Subset.refl _⟩ with ⟨φ, hφ, hZφ_sub⟩
    have hZφ_eq : zeroEdges φ = incidentEdges G h := by
      rw [← hZf_eq]
      apply Finset.eq_of_subset_of_card_le hZφ_sub
      have hge3 : 3 ≤ (zeroEdges φ).card := by
        rw [← hrf3]
        by_contra hlt
        have hrf_le : flowResistance G ≤ (zeroEdges φ).card :=
          (flowResistance_le_iff G _).mpr
            ((hasFlowResistanceLe_iff_kleinFourZerosLe G _).mpr ⟨φ, hφ, le_rfl⟩)
        omega
      omega
    have hD4_φ : (edgeEndpoints G (zeroEdges φ)).card = 4 := by
      rwa [hZφ_eq, ← hZf_eq]
    rcases hubClaw_hasOddnessLe_two_or_monochromatic_cyclicArms hcubic hφ hZφ_eq hD4_φ with
      hodd2 | ⟨φ', a, b, cStar, ex, ey, x, y, hφ', hZφ', ha0, hb0, hcs0, _, hacs, _, hb_eq,
        hex_h, hey_h, hne_xy, hepx, hepy, hdisj, hh_Kx, hh_Ky, hcyc_Kx, hcyc_Ky,
        hodd_Kx, hodd_Ky, hoddCut_x, hoddCut_y, hex_cut, hey_cut, hmono_x, hmono_y⟩
    · exact Or.inl ⟨oddness_le_of_hasOddnessLe hodd2,
        hasNowhereZeroIntFlow_five_of_isBridgeless_of_hasOddnessLe_two hbr hcubic hodd2⟩
    · right; left
      set Kx := compOf G (kempeEdges φ' a cStar) x
      set Ky := compOf G (kempeEdges φ' a cStar) y
      have hKy_sub_compl : Ky ⊆ Finset.univ \ Kx := by
        intro v hvy
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, Finset.disjoint_right.mp hdisj hvy⟩
      have hKx_sub_compl : Kx ⊆ Finset.univ \ Ky := by
        intro v hvx
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, Finset.disjoint_left.mp hdisj hvx⟩
      have h6_x : 6 ≤ (cutEdges G Kx).card :=
        hcyc6 Kx hcyc_Kx (containsCycleIn_mono hKy_sub_compl hcyc_Ky)
      have h6_y : 6 ≤ (cutEdges G Ky).card :=
        hcyc6 Ky hcyc_Ky (containsCycleIn_mono hKx_sub_compl hcyc_Kx)
      have h7_x : 7 ≤ (cutEdges G Kx).card := by
        rcases hoddCut_x with ⟨m, hm⟩; omega
      have h7_y : 7 ≤ (cutEdges G Ky).card := by
        rcases hoddCut_y with ⟨m, hm⟩; omega
      have hb_x : 6 ≤ (cutEdges G Kx ∩ colorEdges φ' b).card := by
        have hsub : cutEdges G Kx \ {ex} ⊆ cutEdges G Kx ∩ colorEdges φ' b :=
          Finset.subset_inter Finset.sdiff_subset hmono_x
        have hle := Finset.card_le_card hsub
        have hsdiff : (cutEdges G Kx \ {ex}).card + 1 = (cutEdges G Kx).card := by
          rw [← Finset.erase_eq, Finset.card_erase_add_one hex_cut]
        omega
      have hb_y : 6 ≤ (cutEdges G Ky ∩ colorEdges φ' b).card := by
        have hsub : cutEdges G Ky \ {ey} ⊆ cutEdges G Ky ∩ colorEdges φ' b :=
          Finset.subset_inter Finset.sdiff_subset hmono_y
        have hle := Finset.card_le_card hsub
        have hsdiff : (cutEdges G Ky \ {ey}).card + 1 = (cutEdges G Ky).card := by
          rw [← Finset.erase_eq, Finset.card_erase_add_one hey_cut]
        omega
      exact ⟨hwo4, h, φ', a, b, cStar, ex, ey, x, y, hZf_eq, hφ', hZφ',
        hex_h, hey_h, hne_xy, hepx, hepy, ha0, hb0, hcs0, hacs, hb_eq,
        hdisj, hh_Kx, hh_Ky, hcyc_Kx, hcyc_Ky, hodd_Kx, hodd_Ky, hoddCut_x, hoddCut_y,
        hex_cut, hey_cut, hmono_x, hmono_y, h7_x, h7_y, hb_x, hb_y⟩
  · exact Or.inr (Or.inr hmatch)

end TruthMines.TutteFiveFlowConjecture
