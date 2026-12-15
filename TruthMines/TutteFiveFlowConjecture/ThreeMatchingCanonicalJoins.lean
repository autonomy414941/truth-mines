import TruthMines.TutteFiveFlowConjecture.ThreeMatchingCanonicalNarrowing

/-!
# Active Kempe-Join `2`-vs.-`3` Dichotomy and Full Double-Augmentation Compatibility in `(1, 1, 4)` Branch 4

Completes the structural and `5`-flow double-augmentation analysis of all three active Kempe join
components (`K₀`, `K₁`, `K₂`) alongside the isolated `≥ 7`-cut arms in the canonical `(1, 1, 4)`
all-pairs cross-joined `3 K_2`-matching branch (`Branch 4`) at `flowResistance G = 3`:

1. `active_matching_kempeComp_properties`:
   for any minimal matching-zero Klein-four circulation `φ` (`(zeroEdges φ).card = flowResistance G`)
   on a loopless cubic multigraph `G` and any `u ∈ partnerVerts G φ c₁`, the `(c₁, c₂)`-Kempe
   component `K = compOf G (kempeEdges φ c₁ c₂) u` satisfies `ContainsCycleIn G K`,
   `cutEdges G K \ zeroEdges φ ⊆ colorEdges φ (c₁ + c₂)`,
   `(cutEdges G K ∩ zeroEdges φ).card = (K ∩ edgeEndpoints G (zeroEdges φ)).card`, and
   `Odd (cutEdges G K).card ↔ Odd K.card ↔ Odd (K ∩ edgeEndpoints G (zeroEdges φ)).card`.
2. `lateral_active_join_dichotomy`:
   in `(1, 1, 4)` Branch 4, each lateral active Kempe join `K_a = compOf G (kempeEdges φ a (1, 1)) u_a`
   (`a ∈ {(1, 0), (0, 1)}`, `b = a + (1, 1)`) is cycle-bearing with `6 ≤ (cutEdges G K_a).card` and
   satisfies an exact **`2`-vs.-`3` endpoint dichotomy**:
   - either `(K_a ∩ D).card = 2` (`Even K_a.card`, `(cutEdges G K_a ∩ Z).card = 2`), upgrading the
     isolated `b`-monochromatic `≥ 7`-cut arms from `2` to **`3` pairwise disjoint arms**;
   - or `(K_a ∩ D).card = 3` (`Odd K_a.card`, `7 ≤ (cutEdges G K_a).card`,
     `cutEdges G K_a ∩ Z = Z`).
3. `canonical_four_one_one_kempe_and_doubleAug_narrowing`:
   combines `exists_canonical_four_one_one_arms_of_allPairsCrossJoin` and
   `exists_intFourFlow_colorFibers_of_kleinFour` with `K₀`, `K₁`, `K₂` to prove that under the
   canonical integer `4`-flow lift `f₀ = ψ₁ + 2 * ψ₂`, **every** isolated `≥ 7`-cut arm, the
   central `2`-zero `≥ 6`-cut cross-join `K₀`, the active join `K₂` (whether `(K₂ ∩ D).card = 2` or
   `3`), and the active join `K₁` (for every `zFlip` when `(K₁ ∩ D).card = 2` or `9 ≤ |∂K₁|`, and
   for every non-monodirectional `zFlip` when `(K₁ ∩ D).card = 3` and `|∂K₁| = 7`) satisfy the
   Hoffman `F = f₀ + 2 * h` `5`-flow double-augmentation inequality on both `S` and `Finset.univ \ S`.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

private lemma k_third_ne_left {c₁ c₂ : ZMod 2 × ZMod 2} (hc₂ : c₂ ≠ 0) :
    c₁ + c₂ ≠ c₁ := by
  intro h
  have h2 : (c₁ + c₁) + c₂ = c₁ + c₁ := by
    calc
      (c₁ + c₁) + c₂ = c₁ + (c₁ + c₂) := add_assoc _ _ _
      _ = c₁ + c₁ := by rw [h]
  have hself : ∀ x : ZMod 2 × ZMod 2, x + x = 0 := by decide
  rw [hself, zero_add] at h2
  exact hc₂ h2

private lemma k_four_cover {c₁ c₂ : ZMod 2 × ZMod 2}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (h12 : c₁ ≠ c₂)
    {x : ZMod 2 × ZMod 2} (hx0 : x ≠ 0) (hx1 : x ≠ c₁) (hx2 : x ≠ c₂) :
    x = c₁ + c₂ := by
  rcases klein_third_nonzero c₁ c₂ hc₁ hc₂ h12 with ⟨hb0, hb1, hb2⟩
  have h0 : (0 : ZMod 2 × ZMod 2) ∉ ({c₁, c₂, c₁ + c₂} : Finset (ZMod 2 × ZMod 2)) := by
    simp [hc₁.symm, hc₂.symm, hb0.symm]
  have h1' : c₁ ∉ ({c₂, c₁ + c₂} : Finset (ZMod 2 × ZMod 2)) := by simp [h12, hb1.symm]
  have h2' : c₂ ∉ ({c₁ + c₂} : Finset (ZMod 2 × ZMod 2)) := by simp [hb2.symm]
  have hc4 : ({0, c₁, c₂, c₁ + c₂} : Finset (ZMod 2 × ZMod 2)).card =
      Fintype.card (ZMod 2 × ZMod 2) := by
    rw [Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem h1',
      Finset.card_insert_of_notMem h2', Finset.card_singleton]; decide
  have hmem : x ∈ ({0, c₁, c₂, c₁ + c₂} : Finset (ZMod 2 × ZMod 2)) := by
    rw [Finset.eq_univ_of_card _ hc4]; exact Finset.mem_univ x
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact False.elim (hx0 rfl)
  · exact False.elim (hx1 rfl)
  · exact False.elim (hx2 rfl)
  · rfl

/-- **Cycle, Monochromatic Boundary, Zero-Cut Bijection, & Parity of Active Matching Kempe Joins**:
for any minimal matching-zero Klein-four circulation `φ` (`(zeroEdges φ).card = flowResistance G`)
on a loopless cubic multigraph `G`, any distinct nonzero colors `c₁, c₂`, and any
`u ∈ partnerVerts G φ c₁`, the `(c₁, c₂)`-Kempe component `K = compOf G (kempeEdges φ c₁ c₂) u`
contains a cycle, cuts only zero edges and `(c₁ + c₂)`-colored edges, satisfies
`(cutEdges G K ∩ zeroEdges φ).card = (K ∩ edgeEndpoints G (zeroEdges φ)).card`, and has vertex and
cut parities equal to the parity of `(K ∩ edgeEndpoints G (zeroEdges φ)).card`. -/
theorem active_matching_kempeComp_properties
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    (hmin : (zeroEdges φ).card = flowResistance G)
    (hmatch : ∀ w : V, (incidentEdges G w ∩ zeroEdges φ).card ≤ 1)
    {c₁ c₂ : ZMod 2 × ZMod 2} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (h12 : c₁ ≠ c₂)
    {u : V} (hu : u ∈ partnerVerts G φ c₁) :
    let K := compOf G (kempeEdges φ c₁ c₂) u
    let D := edgeEndpoints G (zeroEdges φ)
    ContainsCycleIn G K ∧
    cutEdges G K \ zeroEdges φ ⊆ colorEdges φ (c₁ + c₂) ∧
    (cutEdges G K ∩ zeroEdges φ).card = (K ∩ D).card ∧
    (Odd K.card ↔ Odd (K ∩ D).card) ∧
    (Odd (cutEdges G K).card ↔ Odd K.card) := by
  intro K D
  set H := kempeEdges φ c₁ c₂
  set b := c₁ + c₂
  rcases klein_third_nonzero c₁ c₂ hc₁ hc₂ h12 with ⟨hb0, hb1, hb2⟩
  rcases (mem_partnerVerts_iff hc₁ u).mp hu with ⟨huD, hu_pc1⟩
  have huK : u ∈ K := mem_compOf_self G H u
  -- Every `v ∈ K` has `(incidentEdges G v ∩ H).card = 2`.
  have hdegH_two : ∀ v ∈ K, (incidentEdges G v ∩ H).card = 2 := by
    intro v hvK
    have hsplit : incidentEdges G v ∩ H =
        (incidentEdges G v ∩ colorEdges φ c₁) ∪ (incidentEdges G v ∩ colorEdges φ c₂) := by
      ext e; simp [H, kempeEdges, colorEdges, and_or_left]
    have hdisj : Disjoint (incidentEdges G v ∩ colorEdges φ c₁)
        (incidentEdges G v ∩ colorEdges φ c₂) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact h12 ((Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2.symm.trans
        (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2)
    by_cases hvD : v ∈ D
    · have hv1 := zeroDeg_eq_one_of_mem_matching hmatch hvD
      rcases exists_hasPartnerColor_of_zeroDeg_eq_one hcubic hφ hv1 with ⟨cv, hcv, hcv_zero⟩
      rcases k_four_cover hc₁ hc₂ h12 hcv.1 |> fun hf =>
        (by
          by_cases h1 : cv = c₁
          · exact Or.inl h1
          · by_cases h2 : cv = c₂
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (hf h1 h2)) : cv = c₁ ∨ cv = c₂ ∨ cv = b) with rfl | rfl | rfl
      · rw [hsplit, Finset.card_union_of_disjoint hdisj, hcv.2, hcv_zero c₂ hc₂ h12.symm]
      · rw [hsplit, Finset.card_union_of_disjoint hdisj, hcv_zero c₁ hc₁ h12, hcv.2]
      · exfalso
        have hvb : v ∈ partnerVerts G φ b := (mem_partnerVerts_iff hb0 v).mpr ⟨hvD, hcv⟩
        have hsing := compOf_kempeEdges_eq_singleton_of_mem_third_partnerVerts
          hcubic hφ hmatch hc₁ hc₂ hb0 hb1.symm hb2.symm hvb
        have hK_eq : compOf G H v = K := compOf_eq_of_mem G H hvK
        rw [hK_eq] at hsing
        have huv : u = v := Finset.mem_singleton.mp (hsing ▸ huK)
        subst huv
        have h0_c1 := hcv_zero c₁ hc₁ hb1.symm
        have h2_c1 := hu_pc1.2
        omega
    · have ha1 := card_incident_colorEdges_of_notMem_zero hcubic hφ hc₁ hvD
      have ha2 := card_incident_colorEdges_of_notMem_zero hcubic hφ hc₂ hvD
      rw [hsplit, Finset.card_union_of_disjoint hdisj, ha1, ha2]
  have hK_fc : K ∈ factorComponents G H := Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩
  have hcutH_empty : cutEdges G K ∩ H = ∅ :=
    cutEdges_inter_factor_eq_empty_of_mem_factorComponents G H hK_fc
  have hcycK : ContainsCycleIn G K := by
    have hdeg := subgraph_degree_sum_eq_two_mul_internal_add_cut hcubic.1 H K
    rw [hcutH_empty, Finset.card_empty, add_zero,
      Finset.sum_congr rfl hdegH_two, Finset.sum_const, smul_eq_mul, mul_comm] at hdeg
    have hle : K.card ≤ (internalEdges G K).card := by
      have hint_eq : (internalEdges G K ∩ H).card = K.card := by omega
      rw [← hint_eq]; exact Finset.card_le_card Finset.inter_subset_left
    exact (exists_short_closedTrailIn_of_card_le_internalEdges hcubic.1 ⟨u, huK⟩ hle).choose_spec.2.2.2
  have hmono : cutEdges G K \ zeroEdges φ ⊆ colorEdges φ b := by
    intro e he
    rcases Finset.mem_sdiff.mp he with ⟨he_cut, he_notZ⟩
    have he0 : φ e ≠ 0 := fun h0 =>
      he_notZ (Finset.mem_filter.mpr ⟨Finset.mem_univ e, h0⟩)
    have he_notH : e ∉ H := fun hH =>
      Finset.notMem_empty e (hcutH_empty ▸ Finset.mem_inter.mpr ⟨he_cut, hH⟩)
    have h1 : φ e ≠ c₁ := fun h => he_notH (Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl h⟩)
    have h2 : φ e ≠ c₂ := fun h => he_notH (Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inr h⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, k_four_cover hc₁ hc₂ h12 he0 h1 h2⟩
  -- `(cutEdges G K ∩ zeroEdges φ).card = (K ∩ D).card` via zero-subgraph degree sum on `K`.
  have hZ_cut_eq : (cutEdges G K ∩ zeroEdges φ).card = (K ∩ D).card := by
    have hdegZ := subgraph_degree_sum_eq_two_mul_internal_add_cut hcubic.1 (zeroEdges φ) K
    have hintZ0 : (internalEdges G K ∩ zeroEdges φ).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      rcases Finset.mem_inter.mp he with ⟨hint, heZ⟩
      rcases (Finset.mem_filter.mp hint).2 with ⟨hsK, hdK⟩
      have hcomp_src : compOf G H (G.src e) = K := compOf_eq_of_mem G H hsK
      have hdst_in : G.dst e ∈ compOf G H (G.src e) := hcomp_src.symm ▸ hdK
      exact not_mem_kempeComp_of_mem_zeroEdges_of_minimal hφ hmin heZ rfl hc₁ hc₂ h12 hdst_in
    have hsumZ : (∑ v ∈ K, (incidentEdges G v ∩ zeroEdges φ).card) = (K ∩ D).card := by
      have hterm : ∀ v ∈ K, (incidentEdges G v ∩ zeroEdges φ).card = if v ∈ D then 1 else 0 := by
        intro v _
        by_cases hvD : v ∈ D
        · simp [hvD, zeroDeg_eq_one_of_mem_matching hmatch hvD]
        · simp only [hvD, ↓reduceIte, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro e he
          exact hvD ((mem_edgeEndpoints_iff G (zeroEdges φ) v).mpr ⟨e, he⟩)
      rw [Finset.sum_congr rfl hterm, Finset.sum_boole, Nat.cast_id]
      have hfil : K.filter (fun x => x ∈ D) = K ∩ D := by ext v; simp [Finset.mem_inter]
      rw [hfil]
    omega
  have hodd_KD : Odd K.card ↔ Odd (K ∩ D).card :=
    odd_card_kempeComp_iff_odd_inter_zeroEndpoints hcubic hφ hmatch hc₁ c₂ u
  have hodd_cut : Odd (cutEdges G K).card ↔ Odd K.card := by
    have hhand := three_mul_card_eq_two_mul_internalEdges_add_cutEdges hcubic K
    simp only [Nat.odd_iff]
    omega
  exact ⟨hcycK, hmono, hZ_cut_eq, hodd_KD, hodd_cut⟩

/-- **Polymorphic `2`-vs.-`3` Endpoint & `3`-Arm Upgrade Dichotomy for Lateral Active Kempe Joins**:
in a canonical `(1, 1, 4)` minimal `3 K_2`-matching Klein-four circulation `φ` on a cyclically
`6`-edge-connected bridgeless loopless cubic multigraph `G` with `flowResistance G = 3` and
`¬ HasNowhereZeroIntFlow G 5`, for `a ∈ {(1, 0), (0, 1)}` (`b = a + (1, 1)`), the active
`(a, (1, 1))`-Kempe join `K = compOf G (kempeEdges φ a (1, 1)) u_a` is cycle-bearing with
`6 ≤ (cutEdges G K).card`, `cutEdges G K \ zeroEdges φ ⊆ colorEdges φ b`, and satisfies either:
- `(K ∩ D).card = 2`: `Even K.card`, `(cutEdges G K ∩ zeroEdges φ).card = 2`,
  `4 ≤ (cutEdges G K \ zeroEdges φ).card`, and `S_iso = partnerVerts G φ (1, 1) \ K` has size `3`
  yielding **three** pairwise disjoint (and `K`-disjoint) odd cycle-bearing `≥ 7`-cut
  `b`-monochromatic arms; or
- `(K ∩ D).card = 3`: `Odd K.card`, `7 ≤ (cutEdges G K).card`,
  `cutEdges G K ∩ zeroEdges φ = zeroEdges φ`, and `4 ≤ (cutEdges G K \ zeroEdges φ).card`. -/
theorem lateral_active_join_dichotomy
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G) (hcubic : IsLooplessCubic G)
    (hcyc6 : IsCyclicallyKEdgeConnected G 6) (hno5 : ¬ HasNowhereZeroIntFlow G 5)
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    (hmin : (zeroEdges φ).card = flowResistance G)
    (hZ3 : (zeroEdges φ).card = 3)
    (hmatch : ∀ w : V, (incidentEdges G w ∩ zeroEdges φ).card ≤ 1)
    (hD6 : (edgeEndpoints G (zeroEdges φ)).card = 6)
    {a b : ZMod 2 × ZMod 2} (ha : a ≠ 0) (hb : b ≠ 0)
    (ha11 : a ≠ (1, 1)) (hb11 : b ≠ (1, 1)) (hab_eq : a + (1, 1) = b)
    {u_a v_a u_b : V} {e_a : E}
    (he_a : e_a ∈ zeroEdges φ) (hep_a : ({G.src e_a, G.dst e_a} : Finset V) = {u_a, v_a})
    (hpa : partnerVerts G φ a = {u_a})
    (hpb : partnerVerts G φ b = {u_b})
    (hp11_card : (partnerVerts G φ (1, 1)).card = 4)
    (hva_11 : v_a ∈ partnerVerts G φ (1, 1))
    (hpos_a : ∀ ψ : E → ZMod 2 × ZMod 2,
      IsCirculation G ψ → zeroEdges ψ = zeroEdges φ → 1 ≤ (partnerVerts G ψ a).card) :
    let K := compOf G (kempeEdges φ a (1, 1)) u_a
    let D := edgeEndpoints G (zeroEdges φ)
    ContainsCycleIn G K ∧
    cutEdges G K \ zeroEdges φ ⊆ colorEdges φ b ∧
    6 ≤ (cutEdges G K).card ∧
    (cutEdges G K ∩ zeroEdges φ).card = (K ∩ D).card ∧
    (((K ∩ D).card = 2 ∧
      Even K.card ∧
      Even (cutEdges G K).card ∧
      4 ≤ (cutEdges G K \ zeroEdges φ).card ∧
      ∃ S_iso ⊆ partnerVerts G φ (1, 1),
        S_iso.card = 3 ∧
        (∀ x ∈ S_iso, Disjoint (compOf G (kempeEdges φ a (1, 1)) x) K) ∧
        (∀ x ∈ S_iso, ∀ y ∈ S_iso, x ≠ y →
          Disjoint (compOf G (kempeEdges φ a (1, 1)) x) (compOf G (kempeEdges φ a (1, 1)) y)) ∧
        (∀ x ∈ S_iso,
          let Kx := compOf G (kempeEdges φ a (1, 1)) x
          Kx ∩ D = {x} ∧
          ContainsCycleIn G Kx ∧
          Odd Kx.card ∧
          Odd (cutEdges G Kx).card ∧
          7 ≤ (cutEdges G Kx).card ∧
          (cutEdges G Kx ∩ zeroEdges φ).card = 1 ∧
          cutEdges G Kx \ zeroEdges φ ⊆ colorEdges φ b)) ∨
     ((K ∩ D).card = 3 ∧
      Odd K.card ∧
      Odd (cutEdges G K).card ∧
      7 ≤ (cutEdges G K).card ∧
      cutEdges G K ∩ zeroEdges φ = zeroEdges φ ∧
      4 ≤ (cutEdges G K \ zeroEdges φ).card)) := by
  intro K D
  have hc11 : ((1, 1) : ZMod 2 × ZMod 2) ≠ 0 := by decide
  have hua_pa : u_a ∈ partnerVerts G φ a := by rw [hpa]; simp
  have hub_pb : u_b ∈ partnerVerts G φ b := by rw [hpb]; simp
  have hksym : kempeEdges φ (1, 1) a = kempeEdges φ a (1, 1) := by
    ext e; simp [kempeEdges, or_comm]
  have h11_add_a : (1, 1) + a = b := by rw [add_comm, hab_eq]
  rcases active_matching_kempeComp_properties hcubic hφ hmin hmatch ha hc11 ha11 hua_pa with
    ⟨hcycK, hmonoK, hZcutK, hoddKD, hoddCutK⟩
  change ContainsCycleIn G K at hcycK
  change cutEdges G K \ zeroEdges φ ⊆ colorEdges φ (a + (1, 1)) at hmonoK
  change (cutEdges G K ∩ zeroEdges φ).card = (K ∩ D).card at hZcutK
  change Odd K.card ↔ Odd (K ∩ D).card at hoddKD
  change Odd (cutEdges G K).card ↔ Odd K.card at hoddCutK
  rw [hab_eq] at hmonoK
  -- `v_a ∉ K`, and `compOf v_a` contains a cycle disjoint from `K`, so `6 ≤ (cutEdges G K).card`.
  have hva_notK : v_a ∉ K :=
    not_mem_kempeComp_of_mem_zeroEdges_of_minimal hφ hmin he_a hep_a ha hc11 ha11
  have hva_cyc : ContainsCycleIn G (compOf G (kempeEdges φ a (1, 1)) v_a) := by
    have hc := (active_matching_kempeComp_properties hcubic hφ hmin hmatch hc11 ha ha11.symm hva_11).1
    rwa [hksym] at hc
  have hdisj_K_va : Disjoint K (compOf G (kempeEdges φ a (1, 1)) v_a) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have heq : K = compOf G (kempeEdges φ a (1, 1)) v_a :=
      (compOf_eq_of_mem G _ hw1).symm.trans (compOf_eq_of_mem G _ hw2)
    have hva_in : v_a ∈ K := by rw [heq]; exact mem_compOf_self G _ v_a
    exact hva_notK hva_in
  have hsub_complK : compOf G (kempeEdges φ a (1, 1)) v_a ⊆ Finset.univ \ K :=
    fun w hw => Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, Finset.disjoint_right.mp hdisj_K_va hw⟩
  have hcutK_ge6 : 6 ≤ (cutEdges G K).card :=
    hcyc6 K hcycK (containsCycleIn_mono hsub_complK hva_cyc)
  have hab : a ≠ b := by
    rw [← hab_eq]; exact (k_third_ne_left hc11).symm
  have hd_a_11 := partnerVerts_disjoint_of_ne hcubic hφ hmatch ha hc11 ha11
  have hd_b_11 := partnerVerts_disjoint_of_ne hcubic hφ hmatch hb hc11 hb11
  have hd_a_b := partnerVerts_disjoint_of_ne hcubic hφ hmatch ha hb hab
  -- `2 ≤ (K ∩ D).card` (else swapping `(1, 1) ↔ a` on `K` empties `partnerVerts _ a`).
  have hua_KD : u_a ∈ K ∩ D :=
    Finset.mem_inter.mpr ⟨mem_compOf_self G _ u_a, ((mem_partnerVerts_iff ha u_a).mp hua_pa).1⟩
  have hKD_ge2 : 2 ≤ (K ∩ D).card := by
    by_contra hlt2
    have hKD1 : (K ∩ D).card = 1 := by
      have hpos : 1 ≤ (K ∩ D).card := Finset.card_pos.mpr ⟨u_a, hua_KD⟩
      omega
    have hKD_eq : K ∩ D = {u_a} :=
      (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hua_KD) (by simp [hKD1])).symm
    let ψ := kempeSwapComponent G φ (1, 1) a u_a
    have hψ_circ : IsCirculation G ψ := isCirculation_kempeSwapComponent hφ hc11 ha u_a
    have hψ_Z : zeroEdges ψ = zeroEdges φ := zeroEdges_kempeSwapComponent G φ hc11 ha u_a
    have hpψ := partnerVerts_kempeSwapComponent_right hcubic hφ hmatch hc11 ha u_a
    dsimp only at hpψ
    rw [hksym] at hpψ
    have hemp_ψ : partnerVerts G ψ a = ∅ := by
      rw [hpψ, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rcases Finset.mem_union.mp hw with h1 | h2
      · rcases Finset.mem_sdiff.mp h1 with ⟨hwa, hw_notK⟩
        rw [hpa, Finset.mem_singleton] at hwa
        rw [hwa] at hw_notK
        exact hw_notK (mem_compOf_self G (kempeEdges φ a (1, 1)) u_a)
      · rcases Finset.mem_inter.mp h2 with ⟨hw11, hwK⟩
        have hwD : w ∈ D := ((mem_partnerVerts_iff hc11 w).mp hw11).1
        have hwu : w = u_a := Finset.mem_singleton.mp (hKD_eq ▸ Finset.mem_inter.mpr ⟨hwK, hwD⟩)
        exact Finset.disjoint_left.mp hd_a_11 (hwu ▸ hua_pa) hw11
    have h1 := hpos_a ψ hψ_circ hψ_Z
    rw [hemp_ψ, Finset.card_empty] at h1
    omega
  have hKD_le3 : (K ∩ D).card ≤ 3 := by
    have hle := card_kempeComp_inter_zeroEndpoints_le_of_minimal hcubic.1 hφ hmin ha hc11 ha11 u_a
    rwa [hZ3] at hle
  refine ⟨hcycK, hmonoK, hcutK_ge6, hZcutK, ?_⟩
  have hcases : (K ∩ D).card = 2 ∨ (K ∩ D).card = 3 := by omega
  rcases hcases with hKD2 | hKD3
  · left
    have hnot_odd_KD : ¬ Odd (K ∩ D).card := by rw [hKD2]; decide
    have hevenK : Even K.card := Nat.not_odd_iff_even.mp (mt hoddKD.mp hnot_odd_KD)
    have hevenCut : Even (cutEdges G K).card :=
      Nat.not_odd_iff_even.mp (mt (hoddCutK.trans hoddKD).mp hnot_odd_KD)
    have hnz_ge4 : 4 ≤ (cutEdges G K \ zeroEdges φ).card := by
      have hsd := Finset.card_sdiff_add_card_inter (cutEdges G K) (zeroEdges φ)
      omega
    -- `S_iso = partnerVerts G φ (1, 1) \ K` has size `3`.
    let S_iso := partnerVerts G φ (1, 1) \ K
    have hub_notK : u_b ∉ K := by
      intro hubK
      have hsing := compOf_kempeEdges_eq_singleton_of_mem_third_partnerVerts
        hcubic hφ hmatch ha hc11 hb hab hb11.symm hub_pb
      have heqK : compOf G (kempeEdges φ a (1, 1)) u_b = K := compOf_eq_of_mem G _ hubK
      rw [heqK] at hsing
      have huab : u_a = u_b := Finset.mem_singleton.mp (hsing ▸ mem_compOf_self G _ u_a)
      exact Finset.disjoint_left.mp hd_a_b (huab ▸ hua_pa) hub_pb
    have hD_union : D = partnerVerts G φ a ∪ partnerVerts G φ b ∪ partnerVerts G φ (1, 1) := by
      apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro w hw
        simp only [Finset.mem_union] at hw
        rcases hw with (hwa | hwb) | hw11
        · exact ((mem_partnerVerts_iff ha w).mp hwa).1
        · exact ((mem_partnerVerts_iff hb w).mp hwb).1
        · exact ((mem_partnerVerts_iff hc11 w).mp hw11).1
      · have hd_ab_11 : Disjoint (partnerVerts G φ a ∪ partnerVerts G φ b) (partnerVerts G φ (1, 1)) :=
          Finset.disjoint_union_left.mpr ⟨hd_a_11, hd_b_11⟩
        rw [hD6, Finset.card_union_of_disjoint hd_ab_11, Finset.card_union_of_disjoint hd_a_b,
          hpa, hpb, hp11_card, Finset.card_singleton, Finset.card_singleton]
    have h11_interK : (partnerVerts G φ (1, 1) ∩ K).card = 1 := by
      have hKD_split : K ∩ D = {u_a} ∪ (partnerVerts G φ (1, 1) ∩ K) := by
        ext w
        rw [hD_union, hpa, hpb]
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro ⟨hwK, (hw1 | hw2) | hw11⟩
          · exact Or.inl hw1
          · exact False.elim (hub_notK (hw2 ▸ hwK))
          · exact Or.inr ⟨hw11, hwK⟩
        · rintro (hw1 | ⟨hw11, hwK⟩)
          · exact ⟨hw1 ▸ mem_compOf_self G _ u_a, Or.inl (Or.inl hw1)⟩
          · exact ⟨hwK, Or.inr hw11⟩
      have hua_not_11K : u_a ∉ partnerVerts G φ (1, 1) ∩ K := fun h =>
        Finset.disjoint_left.mp hd_a_11 hua_pa (Finset.mem_inter.mp h).1
      have hc := congrArg Finset.card hKD_split
      rw [hKD2, Finset.card_union_of_disjoint (Finset.disjoint_singleton_left.mpr hua_not_11K),
        Finset.card_singleton] at hc
      omega
    have hS_iso_card : S_iso.card = 3 := by
      have hsd := Finset.card_sdiff_add_card_inter (partnerVerts G φ (1, 1)) K
      rw [hp11_card, h11_interK] at hsd
      dsimp [S_iso]; omega
    have hKx_disj_K : ∀ x ∈ S_iso, Disjoint (compOf G (kempeEdges φ a (1, 1)) x) K := by
      intro x hx
      have hx_notK : x ∉ K := (Finset.mem_sdiff.mp hx).2
      rw [Finset.disjoint_left]
      intro w hwx hwK
      have heq : compOf G (kempeEdges φ a (1, 1)) x = K :=
        (compOf_eq_of_mem G _ hwx).symm.trans (compOf_eq_of_mem G _ hwK)
      have hx_in : x ∈ K := by rw [← heq]; exact mem_compOf_self G _ x
      exact hx_notK hx_in
    have hKx_iso : ∀ x ∈ S_iso, compOf G (kempeEdges φ a (1, 1)) x ∩ D = {x} := by
      intro x hx
      have hx11 : x ∈ partnerVerts G φ (1, 1) := (Finset.mem_sdiff.mp hx).1
      have hxD : x ∈ D := ((mem_partnerVerts_iff hc11 x).mp hx11).1
      have hx_in : x ∈ compOf G (kempeEdges φ a (1, 1)) x ∩ D :=
        Finset.mem_inter.mpr ⟨mem_compOf_self G _ x, hxD⟩
      by_contra hne_sing
      have hge2 : 2 ≤ (compOf G (kempeEdges φ a (1, 1)) x ∩ D).card := by
        have hpos : 1 ≤ (compOf G (kempeEdges φ a (1, 1)) x ∩ D).card :=
          Finset.card_pos.mpr ⟨x, hx_in⟩
        by_contra hlt2'
        have hc1 : (compOf G (kempeEdges φ a (1, 1)) x ∩ D).card = 1 := by omega
        exact hne_sing (Finset.eq_of_subset_of_card_le
          (Finset.singleton_subset_iff.mpr hx_in) (by simp [hc1])).symm
      have hK_ne : K ≠ compOf G (kempeEdges φ a (1, 1)) x := by
        intro heq
        exact Finset.disjoint_left.mp (hKx_disj_K x hx) (mem_compOf_self G _ x)
          (heq.symm ▸ mem_compOf_self G _ x)
      exact hno5 (weakOddness_le_two_and_fiveFlow_of_two_kempeJoins
        hbr hcubic hφ hmatch hD6.le ha hc11 ha11 hK_ne (by omega) hge2).2
    refine ⟨hKD2, hevenK, hevenCut, hnz_ge4, S_iso, Finset.sdiff_subset, hS_iso_card, hKx_disj_K, ?_, ?_⟩
    · intro x hx y hy hxy
      rw [Finset.disjoint_left]
      intro w hwx hwy
      have heq := (compOf_eq_of_mem G _ hwx).symm.trans (compOf_eq_of_mem G _ hwy)
      have hy11 : y ∈ partnerVerts G φ (1, 1) := (Finset.mem_sdiff.mp hy).1
      have hyD : y ∈ D := ((mem_partnerVerts_iff hc11 y).mp hy11).1
      have hy_in : y ∈ compOf G (kempeEdges φ a (1, 1)) x ∩ D := by
        rw [heq]; exact Finset.mem_inter.mpr ⟨mem_compOf_self G _ y, hyD⟩
      rw [hKx_iso x hx, Finset.mem_singleton] at hy_in
      exact hxy hy_in.symm
    · intro x hx
      have hx11 : x ∈ partnerVerts G φ (1, 1) := (Finset.mem_sdiff.mp hx).1
      rcases active_matching_kempeComp_properties hcubic hφ hmin hmatch hc11 ha ha11.symm hx11 with
        ⟨hcyc_x, hmono_x, hZ_x, hoddKD_x, hoddCut_x⟩
      rw [hksym] at hcyc_x hmono_x hZ_x hoddKD_x hoddCut_x
      rw [h11_add_a] at hmono_x
      have hiso_x := hKx_iso x hx
      have hcard_x1 : (compOf G (kempeEdges φ a (1, 1)) x ∩ D).card = 1 := by
        rw [hiso_x, Finset.card_singleton]
      have hoddK_x : Odd (compOf G (kempeEdges φ a (1, 1)) x).card :=
        hoddKD_x.mpr (by rw [hcard_x1]; exact ⟨0, rfl⟩)
      have hoddC_x : Odd (cutEdges G (compOf G (kempeEdges φ a (1, 1)) x)).card :=
        hoddCut_x.mpr hoddK_x
      have hsub_compl_x : K ⊆ Finset.univ \ compOf G (kempeEdges φ a (1, 1)) x :=
        fun w hw => Finset.mem_sdiff.mpr ⟨Finset.mem_univ w,
          Finset.disjoint_right.mp (hKx_disj_K x hx) hw⟩
      have hge6_x := hcyc6 _ hcyc_x (containsCycleIn_mono hsub_compl_x hcycK)
      have hge7_x : 7 ≤ (cutEdges G (compOf G (kempeEdges φ a (1, 1)) x)).card := by
        rcases hoddC_x with ⟨k, hk⟩; omega
      exact ⟨hiso_x, hcyc_x, hoddK_x, hoddC_x, hge7_x, hZ_x.trans hcard_x1, hmono_x⟩
  · right
    have hodd_3 : Odd (K ∩ D).card := by rw [hKD3]; exact ⟨1, rfl⟩
    have hoddK : Odd K.card := hoddKD.mpr hodd_3
    have hoddCut : Odd (cutEdges G K).card := hoddCutK.mpr hoddK
    have hge7 : 7 ≤ (cutEdges G K).card := by rcases hoddCut with ⟨k, hk⟩; omega
    have hZ_all : cutEdges G K ∩ zeroEdges φ = zeroEdges φ :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    have hnz_ge4 : 4 ≤ (cutEdges G K \ zeroEdges φ).card := by
      have hsd := Finset.card_sdiff_add_card_inter (cutEdges G K) (zeroEdges φ)
      omega
    exact ⟨hKD3, hoddK, hoddCut, hge7, hZ_all, hnz_ge4⟩
/-- `satisfiesDoubleAugCut G f₀ zFlip S` holds when `S` satisfies the exact Hoffman
`F = f₀ + 2 * h` `5`-flow double-augmentation cut inequality under `zFlip`. -/
def satisfiesDoubleAugCut
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (f₀ : E → ℤ) (zFlip : E → Bool) (S : Finset V) : Prop :=
  let D := flipOrientation G (fourFlowFlip f₀ zFlip)
  (outCutEdges D S ∩ zeroEdges f₀).card ≤
    2 * (inCutEdges D S ∩ zeroEdges f₀).card +
    2 * (cutAbsFiber (outCutEdges D S) f₀ 1).card +
    3 * (cutAbsFiber (outCutEdges D S) f₀ 3).card +
    (cutAbsFiber (inCutEdges D S) f₀ 1).card +
    (cutAbsFiber (inCutEdges D S) f₀ 2).card

/-- `satisfiesDoubleAugBothSides G f₀ zFlip S` holds when both `S` and `Finset.univ \ S` satisfy
the exact Hoffman `F = f₀ + 2 * h` `5`-flow double-augmentation cut inequality under `zFlip`. -/
def satisfiesDoubleAugBothSides
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (f₀ : E → ℤ) (zFlip : E → Bool) (S : Finset V) : Prop :=
  satisfiesDoubleAugCut G f₀ zFlip S ∧ satisfiesDoubleAugCut G f₀ zFlip (Finset.univ \ S)

private lemma bothSides_of_c10
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {φ : E → ZMod 2 × ZMod 2} {f₀ : E → ℤ}
    (hf₀ : IsIntFourFlow G f₀) (hc10 : ∀ e ∈ colorEdges φ (1, 0), |f₀ e| = 1)
    {S : Finset V}
    (hmono : cutEdges G S \ zeroEdges f₀ ⊆ colorEdges φ (1, 0))
    (hle : (cutEdges G S ∩ zeroEdges f₀).card ≤ (cutEdges G S \ zeroEdges f₀).card)
    (zFlip : E → Bool) :
    satisfiesDoubleAugBothSides G f₀ zFlip S := by
  have hmono' : cutEdges G (Finset.univ \ S) \ zeroEdges f₀ ⊆ colorEdges φ (1, 0) := by
    rwa [cutEdges_univ_sdiff_eq]
  have hle' : (cutEdges G (Finset.univ \ S) ∩ zeroEdges f₀).card ≤
      (cutEdges G (Finset.univ \ S) \ zeroEdges f₀).card := by
    rwa [cutEdges_univ_sdiff_eq]
  exact ⟨doubleAug_margin_of_monochromatic_c10_cut hf₀ hc10 hmono hle zFlip,
    doubleAug_margin_of_monochromatic_c10_cut hf₀ hc10 hmono' hle' zFlip⟩

private lemma bothSides_of_c01
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {φ : E → ZMod 2 × ZMod 2} {f₀ : E → ℤ}
    (hf₀ : IsIntFourFlow G f₀) (hc01 : ∀ e ∈ colorEdges φ (0, 1), |f₀ e| = 2)
    {S : Finset V}
    (hmono : cutEdges G S \ zeroEdges f₀ ⊆ colorEdges φ (0, 1))
    (hle : 2 * (cutEdges G S ∩ zeroEdges f₀).card ≤ (cutEdges G S \ zeroEdges f₀).card)
    (zFlip : E → Bool) :
    satisfiesDoubleAugBothSides G f₀ zFlip S := by
  have hmono' : cutEdges G (Finset.univ \ S) \ zeroEdges f₀ ⊆ colorEdges φ (0, 1) := by
    rwa [cutEdges_univ_sdiff_eq]
  have hle' : 2 * (cutEdges G (Finset.univ \ S) ∩ zeroEdges f₀).card ≤
      (cutEdges G (Finset.univ \ S) \ zeroEdges f₀).card := by
    rwa [cutEdges_univ_sdiff_eq]
  exact ⟨(doubleAug_margin_of_monochromatic_c01_cut hf₀ hc01 hmono zFlip).1 hle,
    (doubleAug_margin_of_monochromatic_c01_cut hf₀ hc01 hmono' zFlip).1 hle'⟩

private lemma bothSides_of_c11
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {φ : E → ZMod 2 × ZMod 2} {f₀ : E → ℤ}
    (hf₀ : IsIntFourFlow G f₀) (hc11 : ∀ e ∈ colorEdges φ (1, 1), |f₀ e| = 1 ∨ |f₀ e| = 3)
    {S : Finset V}
    (hmono : cutEdges G S \ zeroEdges f₀ ⊆ colorEdges φ (1, 1))
    (hz2 : (cutEdges G S ∩ zeroEdges f₀).card ≤ 2)
    (hnz1 : 1 ≤ (cutEdges G S \ zeroEdges f₀).card)
    (zFlip : E → Bool) :
    satisfiesDoubleAugBothSides G f₀ zFlip S := by
  have hmono' : cutEdges G (Finset.univ \ S) \ zeroEdges f₀ ⊆ colorEdges φ (1, 1) := by
    rwa [cutEdges_univ_sdiff_eq]
  have hz2' : (cutEdges G (Finset.univ \ S) ∩ zeroEdges f₀).card ≤ 2 := by
    rwa [cutEdges_univ_sdiff_eq]
  have hnz1' : 1 ≤ (cutEdges G (Finset.univ \ S) \ zeroEdges f₀).card := by
    rwa [cutEdges_univ_sdiff_eq]
  exact ⟨doubleAug_margin_of_monochromatic_c11_twoZero_cut hf₀ hc11 hmono hz2 hnz1 zFlip,
    doubleAug_margin_of_monochromatic_c11_twoZero_cut hf₀ hc11 hmono' hz2' hnz1' zFlip⟩

/-- **Full Kempe-Join `2`-vs.-`3` Narrowing & Hoffman `5`-Flow Double-Augmentation Compatibility
Theorem in Canonical `(1, 1, 4)` Branch 4 (`r_f(G) = 3`)**:
on any cyclically `6`-edge-connected bridgeless loopless cubic multigraph `G` with
`flowResistance G = 3`, in the all-pairs Kempe-cross-joined `3 K_2`-matching regime, either
`HasNowhereZeroIntFlow G 5`, or `weakOddness G = 4 ∧ 6 ≤ oddness G` and `f` admits a canonical
`(1, 1, 4)` minimal Klein-four lift `φ` and color-fiber integer `4`-flow `f₀ = ψ₁ + 2 * ψ₂`
(`zeroEdges f₀ = zeroEdges φ = zeroEdges f = {e₁, e₂, e₃}`) such that:
- the central cross-join `K₀ = compOf G (kempeEdges φ (1, 0) (0, 1)) u₁` is even-vertex,
  cycle-bearing, of size `6 ≤ (cutEdges G K₀).card` cutting `{e₁, e₂}` plus `≥ 4` color-`(1, 1)`
  wires, and satisfies `satisfiesDoubleAugBothSides G f₀ zFlip K₀` for **every** `zFlip`;
- the lateral active joins `K₁ = compOf G (kempeEdges φ (1, 0) (1, 1)) u₁` and
  `K₂ = compOf G (kempeEdges φ (0, 1) (1, 1)) u₂` satisfy the `2`-vs.-`3` endpoint / `3`-arm
  upgrade dichotomy, with `K₂` satisfying `satisfiesDoubleAugBothSides G f₀ zFlip K₂` for **every**
  `zFlip`, and `K₁` satisfying `satisfiesDoubleAugBothSides G f₀ zFlip K₁` for **every** `zFlip`
  whenever `(K₁ ∩ D).card = 2` or `9 ≤ (cutEdges G K₁).card` (and for every non-monodirectional
  `zFlip` when `(K₁ ∩ D).card = 3`);
- all four isolated `≥ 7`-cut arms satisfy `satisfiesDoubleAugBothSides G f₀ zFlip _` for **every**
  `zFlip`. -/
theorem canonical_four_one_one_kempe_and_doubleAug_narrowing
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G) (hcubic : IsLooplessCubic G)
    (hcyc6 : IsCyclicallyKEdgeConnected G 6) (hrf3 : flowResistance G = 3)
    {f : E → ℤ} (hZ3 : (zeroEdges f).card = 3)
    (hmatch : ∀ w : V, (incidentEdges G w ∩ zeroEdges f).card ≤ 1)
    (hD6 : (edgeEndpoints G (zeroEdges f)).card = 6)
    (hex_lift : ∃ φ₀ : E → ZMod 2 × ZMod 2, IsCirculation G φ₀ ∧ zeroEdges φ₀ = zeroEdges f)
    (hall_join : ∀ φ : E → ZMod 2 × ZMod 2,
      IsCirculation G φ → zeroEdges φ = zeroEdges f →
      (∀ e ∈ zeroEdges f, ∀ c₁ c₂ : ZMod 2 × ZMod 2,
        c₁ ≠ 0 → c₂ ≠ 0 → c₁ ≠ c₂ → G.dst e ∉ compOf G (kempeEdges φ c₁ c₂) (G.src e)) ∧
      (∀ c₁ c₂ : ZMod 2 × ZMod 2,
        c₁ ≠ 0 → c₂ ≠ 0 → c₁ ≠ c₂ →
        ∃ e₁ ∈ zeroEdges f, ∃ e₂ ∈ zeroEdges f,
          e₁ ≠ e₂ ∧
          ∃ u ∈ ({G.src e₁, G.dst e₁} : Finset V),
            ∃ v ∈ ({G.src e₂, G.dst e₂} : Finset V),
              u ≠ v ∧ v ∈ compOf G (kempeEdges φ c₁ c₂) u)) :
    HasNowhereZeroIntFlow G 5 ∨
    (weakOddness G = 4 ∧ 6 ≤ oddness G ∧
      ∃ (φ : E → ZMod 2 × ZMod 2) (f₀ : E → ℤ) (e₁ e₂ e₃ : E) (u₁ v₁ u₂ v₂ u₃ v₃ : V),
        IsCirculation G φ ∧
        IsIntFourFlow G f₀ ∧
        zeroEdges f₀ = zeroEdges φ ∧
        zeroEdges φ = zeroEdges f ∧
        zeroEdges f = {e₁, e₂, e₃} ∧
        e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ ∧
        ({G.src e₁, G.dst e₁} : Finset V) = {u₁, v₁} ∧
        ({G.src e₂, G.dst e₂} : Finset V) = {u₂, v₂} ∧
        ({G.src e₃, G.dst e₃} : Finset V) = {u₃, v₃} ∧
        partnerVerts G φ (1, 0) = {u₁} ∧
        partnerVerts G φ (0, 1) = {u₂} ∧
        partnerVerts G φ (1, 1) = {v₁, v₂, u₃, v₃} ∧
        (let K₀ := compOf G (kempeEdges φ (1, 0) (0, 1)) u₁
         ContainsCycleIn G K₀ ∧ Even K₀.card ∧ 6 ≤ (cutEdges G K₀).card ∧
         cutEdges G K₀ ∩ zeroEdges f₀ = {e₁, e₂} ∧
         cutEdges G K₀ \ zeroEdges f₀ ⊆ colorEdges φ (1, 1) ∧
         ∀ zFlip : E → Bool, satisfiesDoubleAugBothSides G f₀ zFlip K₀) ∧
        (let K₂ := compOf G (kempeEdges φ (0, 1) (1, 1)) u₂
         let D := edgeEndpoints G (zeroEdges φ)
         ContainsCycleIn G K₂ ∧ 6 ≤ (cutEdges G K₂).card ∧
         cutEdges G K₂ \ zeroEdges f₀ ⊆ colorEdges φ (1, 0) ∧
         (∀ zFlip : E → Bool, satisfiesDoubleAugBothSides G f₀ zFlip K₂) ∧
         (((K₂ ∩ D).card = 2 ∧ Even K₂.card ∧ (cutEdges G K₂ ∩ zeroEdges f₀).card = 2 ∧
           ∃ S_iso ⊆ partnerVerts G φ (1, 1), S_iso.card = 3 ∧
             (∀ x ∈ S_iso, ∀ y ∈ S_iso, x ≠ y →
               Disjoint (compOf G (kempeEdges φ (0, 1) (1, 1)) x)
                        (compOf G (kempeEdges φ (0, 1) (1, 1)) y)) ∧
             (∀ x ∈ S_iso, 7 ≤ (cutEdges G (compOf G (kempeEdges φ (0, 1) (1, 1)) x)).card ∧
               ∀ zFlip : E → Bool,
                 satisfiesDoubleAugBothSides G f₀ zFlip (compOf G (kempeEdges φ (0, 1) (1, 1)) x))) ∨
          ((K₂ ∩ D).card = 3 ∧ Odd K₂.card ∧ 7 ≤ (cutEdges G K₂).card ∧
           cutEdges G K₂ ∩ zeroEdges f₀ = zeroEdges f₀))) ∧
        (let K₁ := compOf G (kempeEdges φ (1, 0) (1, 1)) u₁
         let D := edgeEndpoints G (zeroEdges φ)
         ContainsCycleIn G K₁ ∧ 6 ≤ (cutEdges G K₁).card ∧
         cutEdges G K₁ \ zeroEdges f₀ ⊆ colorEdges φ (0, 1) ∧
         (((K₁ ∩ D).card = 2 ∧ Even K₁.card ∧ (cutEdges G K₁ ∩ zeroEdges f₀).card = 2 ∧
           (∀ zFlip : E → Bool, satisfiesDoubleAugBothSides G f₀ zFlip K₁) ∧
           ∃ S_iso ⊆ partnerVerts G φ (1, 1), S_iso.card = 3 ∧
             (∀ x ∈ S_iso, ∀ y ∈ S_iso, x ≠ y →
               Disjoint (compOf G (kempeEdges φ (1, 0) (1, 1)) x)
                        (compOf G (kempeEdges φ (1, 0) (1, 1)) y)) ∧
             (∀ x ∈ S_iso, 7 ≤ (cutEdges G (compOf G (kempeEdges φ (1, 0) (1, 1)) x)).card ∧
               ∀ zFlip : E → Bool,
                 satisfiesDoubleAugBothSides G f₀ zFlip (compOf G (kempeEdges φ (1, 0) (1, 1)) x))) ∨
          ((K₁ ∩ D).card = 3 ∧ Odd K₁.card ∧ 7 ≤ (cutEdges G K₁).card ∧
           cutEdges G K₁ ∩ zeroEdges f₀ = zeroEdges f₀ ∧
           (9 ≤ (cutEdges G K₁).card →
             ∀ zFlip : E → Bool, satisfiesDoubleAugBothSides G f₀ zFlip K₁) ∧
           (∀ zFlip : E → Bool,
             let Dg := flipOrientation G (fourFlowFlip f₀ zFlip)
             1 ≤ (outCutEdges Dg K₁ ∩ zeroEdges f₀).card →
             1 ≤ (inCutEdges Dg K₁ ∩ zeroEdges f₀).card →
             satisfiesDoubleAugBothSides G f₀ zFlip K₁)))) ∧
        (∀ zFlip : E → Bool,
          satisfiesDoubleAugBothSides G f₀ zFlip (compOf G (kempeEdges φ (1, 0) (1, 1)) v₁) ∧
          satisfiesDoubleAugBothSides G f₀ zFlip (compOf G (kempeEdges φ (0, 1) (1, 1)) v₂))) := by
  by_cases h5 : HasNowhereZeroIntFlow G 5
  · exact Or.inl h5
  · rcases exists_canonical_four_one_one_arms_of_allPairsCrossJoin hbr hcubic hcyc6 hrf3
        hZ3 hmatch hD6 hex_lift hall_join with h5' | hcan
    · exact Or.inl h5'
    · right
      rcases hcan with ⟨hwo4, hodd6, φ, e₁, e₂, e₃, u₁, v₁, u₂, v₂, u₃, v₃,
        hφ, hZφ, hZf_eq, he12, he13, he23, hep₁, hep₂, hep₃,
        hp10, hp01, hp11, hK0_inter, harms10, harms01⟩
      rcases exists_intFourFlow_colorFibers_of_kleinFour hφ with
        ⟨f₀, hf₀, hZf₀, hc10_f, hc01_f, hc11_f⟩
      have hmin_φ : (zeroEdges φ).card = flowResistance G := by rw [hZφ, hZ3, hrf3]
      have hZ3_φ : (zeroEdges φ).card = 3 := by rw [hZφ, hZ3]
      have hmatch_φ : ∀ w : V, (incidentEdges G w ∩ zeroEdges φ).card ≤ 1 := by rwa [hZφ]
      have hD6_φ : (edgeEndpoints G (zeroEdges φ)).card = 6 := by rwa [hZφ]
      set D := edgeEndpoints G (zeroEdges φ)
      have hc10 : ((1, 0) : ZMod 2 × ZMod 2) ≠ 0 := by decide
      have hc01 : ((0, 1) : ZMod 2 × ZMod 2) ≠ 0 := by decide
      have hc11 : ((1, 1) : ZMod 2 × ZMod 2) ≠ 0 := by decide
      have h10_01 : ((1, 0) : ZMod 2 × ZMod 2) ≠ (0, 1) := by decide
      have h10_11 : ((1, 0) : ZMod 2 × ZMod 2) ≠ (1, 1) := by decide
      have h01_11 : ((0, 1) : ZMod 2 × ZMod 2) ≠ (1, 1) := by decide
      have hsum_10_01 : ((1, 0) : ZMod 2 × ZMod 2) + (0, 1) = (1, 1) := by decide
      have hsum_10_11 : ((1, 0) : ZMod 2 × ZMod 2) + (1, 1) = (0, 1) := by decide
      have hsum_01_11 : ((0, 1) : ZMod 2 × ZMod 2) + (1, 1) = (1, 0) := by decide
      have hp11_card : (partnerVerts G φ (1, 1)).card = 4 := by
        have hsum := partnerVerts_card_sum_eq hcubic hφ hmatch_φ
          hc10 hc01 hc11 h10_01 h10_11 h01_11
        rw [hp10, hp01, Finset.card_singleton, Finset.card_singleton, hD6_φ] at hsum
        omega
      have hu1_10 : u₁ ∈ partnerVerts G φ (1, 0) := by rw [hp10]; simp
      have hu2_01 : u₂ ∈ partnerVerts G φ (0, 1) := by rw [hp01]; simp
      have hv1_11 : v₁ ∈ partnerVerts G φ (1, 1) := by rw [hp11]; simp
      have hv2_11 : v₂ ∈ partnerVerts G φ (1, 1) := by rw [hp11]; simp
      have he₁_Z : e₁ ∈ zeroEdges φ := by rw [hZφ, hZf_eq]; simp
      have he₂_Z : e₂ ∈ zeroEdges φ := by rw [hZφ, hZf_eq]; simp
      -- Helper for `1 ≤ (partnerVerts G ψ c).card` across swaps.
      have hpos_all : ∀ ψ : E → ZMod 2 × ZMod 2,
          IsCirculation G ψ → zeroEdges ψ = zeroEdges φ →
          ∀ c : ZMod 2 × ZMod 2, c ≠ 0 → 1 ≤ (partnerVerts G ψ c).card := by
        intro ψ hψ hZψ c hc
        have hZψ_f : zeroEdges ψ = zeroEdges f := hZψ.trans hZφ
        have hmψ : ∀ w : V, (incidentEdges G w ∩ zeroEdges ψ).card ≤ 1 := by rwa [hZψ_f]
        have hDψ : (edgeEndpoints G (zeroEdges ψ)).card = 6 := by rwa [hZψ_f]
        by_contra hlt1
        have hemp : partnerVerts G ψ c = ∅ :=
          Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (by omega))
        have havoid : ∀ v ∈ edgeEndpoints G (zeroEdges ψ),
            (incidentEdges G v ∩ colorEdges ψ c).card = 0 := by
          intro v hvD
          rcases exists_hasPartnerColor_of_zeroDeg_eq_one hcubic hψ
              (zeroDeg_eq_one_of_mem_matching hmψ hvD) with ⟨cv, hcv, hcv_zero⟩
          by_cases hcvc : cv = c
          · exfalso; exact Finset.notMem_empty v (hemp ▸ (mem_partnerVerts_iff hc v).mpr ⟨hvD, hcvc ▸ hcv⟩)
          · exact hcv_zero c hc (Ne.symm hcvc)
        rcases klein_exists_second_nonzero c hc with ⟨cs, hcs0, hcs_ne⟩
        have hccs : c ≠ cs := hcs_ne.symm
        let b := c + cs
        rcases klein_third_nonzero c cs hc hcs0 hccs with ⟨hb0, hbc, hbcs⟩
        rcases (hall_join ψ hψ hZψ_f).2 b cs hb0 hcs0 hbcs with
          ⟨ea, hea, eb, heb, _, x, hx, y, hy, hxy, hy_in⟩
        have hinD : ∀ {e₀ : E} {w : V}, e₀ ∈ zeroEdges ψ → w ∈ ({G.src e₀, G.dst e₀} : Finset V) →
            w ∈ edgeEndpoints G (zeroEdges ψ) := by
          intro e₀ w he₀ hw
          rw [mem_edgeEndpoints_iff]
          refine ⟨e₀, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, he₀⟩⟩
          rcases Finset.mem_insert.mp hw with rfl | h
          · exact Or.inr rfl
          · exact Or.inl (Finset.mem_singleton.mp h).symm
        have hxD := hinD (hZψ_f.symm ▸ hea) hx
        have hyD := hinD (hZψ_f.symm ▸ heb) hy
        have hcompl_eq : Finset.univ \ (colorEdges ψ c ∪ zeroEdges ψ) = kempeEdges ψ b cs := by
          ext e
          simp only [Finset.mem_sdiff, Finset.mem_union, colorEdges, zeroEdges, kempeEdges,
            Finset.mem_filter, Finset.mem_univ, true_and, not_or]
          constructor
          · rintro ⟨hnc, hn0⟩
            by_cases h1 : ψ e = b
            · exact Or.inl h1
            · by_cases h2 : ψ e = cs
              · exact Or.inr h2
              · exfalso
                have heq := k_four_cover hb0 hcs0 hbcs hn0 h1 h2
                have hb_add : b + cs = c := by
                  dsimp [b]; have : ∀ p q : ZMod 2 × ZMod 2, (p + q) + q = p := by decide
                  exact this c cs
                exact hnc (heq.trans hb_add)
          · rintro (hb' | hcs')
            · exact ⟨hb' ▸ hbc, hb' ▸ hb0⟩
            · exact ⟨hcs' ▸ hccs.symm, hcs' ▸ hcs0⟩
        rw [← hcompl_eq] at hy_in
        have hodd4 := oddness_le_four_of_threeMatching_avoiding_color_kempeJoin
          hcubic hψ hmψ hDψ.le hc havoid hxD hyD hxy hy_in
        exact h5 (hasNowhereZeroIntFlow_five_of_cyclicallySixConnected_oddness_le_four
          hbr hcubic hcyc6 hodd4)
      have hd_10_01 := partnerVerts_disjoint_of_ne hcubic hφ hmatch_φ hc10 hc01 h10_01
      have hd_10_11 := partnerVerts_disjoint_of_ne hcubic hφ hmatch_φ hc10 hc11 h10_11
      have hd_01_11 := partnerVerts_disjoint_of_ne hcubic hφ hmatch_φ hc01 hc11 h01_11
      -- 1. Central cross-join `K₀ = compOf G (kempeEdges φ (1, 0) (0, 1)) u₁`.
      set K₀ := compOf G (kempeEdges φ (1, 0) (0, 1)) u₁
      rcases active_matching_kempeComp_properties hcubic hφ hmin_φ hmatch_φ
          hc10 hc01 h10_01 hu1_10 with
        ⟨hcyc_K0, hmono_K0, hZ_K0, hoddKD_K0, _⟩
      rw [hsum_10_01] at hmono_K0
      have hK0_inter_D : K₀ ∩ D = {u₁, u₂} := by simpa [D, hZφ] using hK0_inter
      have hu1_ne_u2 : u₁ ≠ u₂ := fun h =>
        Finset.disjoint_left.mp hd_10_01 hu1_10 (h.symm ▸ hu2_01)
      have hK0_D2 : (K₀ ∩ D).card = 2 := by rw [hK0_inter_D, Finset.card_pair hu1_ne_u2]
      have heven_K0 : Even K₀.card :=
        Nat.not_odd_iff_even.mp (mt hoddKD_K0.mp (by rw [hK0_D2]; decide))
      have hnot_K0_of_11 : ∀ {w : V}, w ∈ partnerVerts G φ (1, 1) → w ∉ K₀ := by
        intro w hw11 hwK0
        have hwD : w ∈ D := ((mem_partnerVerts_iff hc11 w).mp hw11).1
        have hw_u12 : w ∈ ({u₁, u₂} : Finset V) := hK0_inter_D ▸ Finset.mem_inter.mpr ⟨hwK0, hwD⟩
        rcases Finset.mem_insert.mp hw_u12 with rfl | hwu2
        · exact Finset.disjoint_left.mp hd_10_11 hu1_10 hw11
        · rw [Finset.mem_singleton] at hwu2
          exact Finset.disjoint_left.mp hd_01_11 hu2_01 (hwu2 ▸ hw11)
      have hcutK0_ge6 : 6 ≤ (cutEdges G K₀).card := by
        by_cases hcyc_compl0 : ContainsCycleIn G (Finset.univ \ K₀)
        · exact hcyc6 K₀ hcyc_K0 hcyc_compl0
        · have hp11_sub : partnerVerts G φ (1, 1) ⊆ Finset.univ \ K₀ :=
            fun w hw11 => Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hnot_K0_of_11 hw11⟩
          have hcompl_ge4 : 4 ≤ (Finset.univ \ K₀).card :=
            hp11_card ▸ Finset.card_le_card hp11_sub
          have hint_lt : (internalEdges G (Finset.univ \ K₀)).card < (Finset.univ \ K₀).card := by
            by_contra hnot_lt
            have hne0 : (Finset.univ \ K₀).Nonempty := Finset.card_pos.mp (by omega)
            exact hcyc_compl0 (exists_short_closedTrailIn_of_card_le_internalEdges
              hcubic.1 hne0 (by omega)).choose_spec.2.2.2
          have hhand0 := three_mul_card_eq_two_mul_internalEdges_add_cutEdges
            hcubic (Finset.univ \ K₀)
          rw [cutEdges_univ_sdiff_eq] at hhand0
          omega
      have hK0_Z_eq : cutEdges G K₀ ∩ zeroEdges f₀ = {e₁, e₂} := by
        rw [hZf₀]
        have hv1_notK0 : v₁ ∉ K₀ := hnot_K0_of_11 hv1_11
        have hv2_notK0 : v₂ ∉ K₀ := hnot_K0_of_11 hv2_11
        have hu1_K0 : u₁ ∈ K₀ := mem_compOf_self G _ u₁
        have hu2_K0 : u₂ ∈ K₀ := (Finset.mem_inter.mp (hK0_inter_D ▸ (by simp : u₂ ∈ ({u₁, u₂} : Finset V)))).1
        have hin_cut_of_ep : ∀ {e₀ : E} {x y : V},
            ({G.src e₀, G.dst e₀} : Finset V) = {x, y} → x ∈ K₀ → y ∉ K₀ → e₀ ∈ cutEdges G K₀ := by
          intro e₀ x y hep hxK hy_notK
          rw [mem_cutEdges_iff, CrossesCut]
          have hs : G.src e₀ ∈ ({x, y} : Finset V) := hep ▸ by simp
          have hd : G.dst e₀ ∈ ({x, y} : Finset V) := hep ▸ by simp
          rcases Finset.mem_insert.mp hs with hsx | hsy <;>
          rcases Finset.mem_insert.mp hd with hdx | hdy
          · exact False.elim (hcubic.1 e₀ (hsx.trans hdx.symm))
          · rw [Finset.mem_singleton] at hdy; exact Or.inl ⟨hsx ▸ hxK, hdy ▸ hy_notK⟩
          · rw [Finset.mem_singleton] at hsy; exact Or.inr ⟨hsy ▸ hy_notK, hdx ▸ hxK⟩
          · rw [Finset.mem_singleton] at hsy hdy
            exact False.elim (hcubic.1 e₀ (hsy.trans hdy.symm))
        have he1_in : e₁ ∈ cutEdges G K₀ ∩ zeroEdges φ :=
          Finset.mem_inter.mpr ⟨hin_cut_of_ep hep₁ hu1_K0 hv1_notK0, he₁_Z⟩
        have he2_in : e₂ ∈ cutEdges G K₀ ∩ zeroEdges φ :=
          Finset.mem_inter.mpr ⟨hin_cut_of_ep hep₂ hu2_K0 hv2_notK0, he₂_Z⟩
        apply (Finset.eq_of_subset_of_card_le
          (Finset.insert_subset_iff.mpr ⟨he1_in, Finset.singleton_subset_iff.mpr he2_in⟩) ?_).symm
        rw [hZ_K0, hK0_D2, Finset.card_pair he12]
      have hmono_K0_f0 : cutEdges G K₀ \ zeroEdges f₀ ⊆ colorEdges φ (1, 1) := by
        rwa [hZf₀]
      have hK0_aug : ∀ zFlip : E → Bool, satisfiesDoubleAugBothSides G f₀ zFlip K₀ := by
        intro zFlip
        have hz2 : (cutEdges G K₀ ∩ zeroEdges f₀).card ≤ 2 := by
          rw [hK0_Z_eq, Finset.card_pair he12]
        have hnz1 : 1 ≤ (cutEdges G K₀ \ zeroEdges f₀).card := by
          have hsd := Finset.card_sdiff_add_card_inter (cutEdges G K₀) (zeroEdges f₀)
          omega
        exact bothSides_of_c11 hf₀ hc11_f hmono_K0_f0 hz2 hnz1 zFlip
      -- 2. Lateral active joins `K₂` (`a = (0, 1), b = (1, 0)`) and `K₁` (`a = (1, 0), b = (0, 1)`).
      have hlat2 := lateral_active_join_dichotomy hbr hcubic hcyc6 h5 hφ hmin_φ hZ3_φ hmatch_φ hD6_φ
        hc01 hc10 h01_11 h10_11 hsum_01_11 he₂_Z hep₂ hp01 hp10 hp11_card hv2_11
        (fun ψ hψ hZψ => hpos_all ψ hψ hZψ (0, 1) hc01)
      have hlat1 := lateral_active_join_dichotomy hbr hcubic hcyc6 h5 hφ hmin_φ hZ3_φ hmatch_φ hD6_φ
        hc10 hc01 h10_11 h01_11 hsum_10_11 he₁_Z hep₁ hp10 hp01 hp11_card hv1_11
        (fun ψ hψ hZψ => hpos_all ψ hψ hZψ (1, 0) hc10)
      dsimp only at hlat2 hlat1
      rcases hlat2 with ⟨hcyc_K2, hmono_K2, hge6_K2, hZ_K2, hdich_K2⟩
      rcases hlat1 with ⟨hcyc_K1, hmono_K1, hge6_K1, hZ_K1, hdich_K1⟩
      have hmono_K2_f0 : cutEdges G (compOf G (kempeEdges φ (0, 1) (1, 1)) u₂) \ zeroEdges f₀ ⊆
          colorEdges φ (1, 0) := by rwa [hZf₀]
      have hmono_K1_f0 : cutEdges G (compOf G (kempeEdges φ (1, 0) (1, 1)) u₁) \ zeroEdges f₀ ⊆
          colorEdges φ (0, 1) := by rwa [hZf₀]
      have hK2_aug : ∀ zFlip : E → Bool,
          satisfiesDoubleAugBothSides G f₀ zFlip (compOf G (kempeEdges φ (0, 1) (1, 1)) u₂) := by
        intro zFlip
        have hz_le3 : (cutEdges G (compOf G (kempeEdges φ (0, 1) (1, 1)) u₂) ∩ zeroEdges f₀).card ≤ 3 :=
          (Finset.card_le_card Finset.inter_subset_right).trans (by rw [hZf₀, hZ3_φ])
        have hle : (cutEdges G (compOf G (kempeEdges φ (0, 1) (1, 1)) u₂) ∩ zeroEdges f₀).card ≤
            (cutEdges G (compOf G (kempeEdges φ (0, 1) (1, 1)) u₂) \ zeroEdges f₀).card := by
          have hsd := Finset.card_sdiff_add_card_inter
            (cutEdges G (compOf G (kempeEdges φ (0, 1) (1, 1)) u₂)) (zeroEdges f₀)
          omega
        exact bothSides_of_c10 hf₀ hc10_f hmono_K2_f0 hle zFlip
      -- Assemble all components cleanly.
      refine ⟨hwo4, hodd6, φ, f₀, e₁, e₂, e₃, u₁, v₁, u₂, v₂, u₃, v₃,
        hφ, hf₀, hZf₀, hZφ, hZf_eq, he12, he13, he23, hep₁, hep₂, hep₃, hp10, hp01, hp11,
        ⟨hcyc_K0, heven_K0, hcutK0_ge6, hK0_Z_eq, hmono_K0_f0, hK0_aug⟩,
        ⟨hcyc_K2, hge6_K2, hmono_K2_f0, hK2_aug, ?_⟩,
        ⟨hcyc_K1, hge6_K1, hmono_K1_f0, ?_⟩,
        ?_⟩
      · -- `K₂` dichotomy
        rcases hdich_K2 with ⟨hd2, hev2, _, _, S_iso, hS_sub, hS3, _, hS_disj, hS_props⟩ |
          ⟨hd3, hod3, _, h7_2, hZall2, _⟩
        · left
          refine ⟨hd2, hev2, by rw [hZf₀, hZ_K2, hd2], S_iso, hS_sub, hS3, hS_disj, fun x hx => ?_⟩
          rcases hS_props x hx with ⟨_, _, _, _, h7x, hZx1, hmonox⟩
          have hmonox_f0 : cutEdges G (compOf G (kempeEdges φ (0, 1) (1, 1)) x) \ zeroEdges f₀ ⊆
              colorEdges φ (1, 0) := by rwa [hZf₀]
          have hlex : (cutEdges G (compOf G (kempeEdges φ (0, 1) (1, 1)) x) ∩ zeroEdges f₀).card ≤
              (cutEdges G (compOf G (kempeEdges φ (0, 1) (1, 1)) x) \ zeroEdges f₀).card := by
            have hsd := Finset.card_sdiff_add_card_inter
              (cutEdges G (compOf G (kempeEdges φ (0, 1) (1, 1)) x)) (zeroEdges f₀)
            rw [hZf₀, hZx1] at hsd ⊢; omega
          exact ⟨h7x, fun zFlip => bothSides_of_c10 hf₀ hc10_f hmonox_f0 hlex zFlip⟩
        · right
          exact ⟨hd3, hod3, h7_2, by rw [hZf₀, hZall2]⟩
      · -- `K₁` dichotomy
        rcases hdich_K1 with ⟨hd2, hev1, _, hnz4_1, S_iso, hS_sub, hS3, _, hS_disj, hS_props⟩ |
          ⟨hd3, hod1, _, h7_1, hZall1, hnz4_1⟩
        · left
          have hK1_aug2 : ∀ zFlip : E → Bool,
              satisfiesDoubleAugBothSides G f₀ zFlip (compOf G (kempeEdges φ (1, 0) (1, 1)) u₁) := by
            intro zFlip
            have hle2 : 2 * (cutEdges G (compOf G (kempeEdges φ (1, 0) (1, 1)) u₁) ∩ zeroEdges f₀).card ≤
                (cutEdges G (compOf G (kempeEdges φ (1, 0) (1, 1)) u₁) \ zeroEdges f₀).card := by
              have hnz4' : 4 ≤ (cutEdges G (compOf G (kempeEdges φ (1, 0) (1, 1)) u₁) \ zeroEdges f₀).card := by
                rwa [hZf₀]
              rw [hZf₀, hZ_K1, hd2]; omega
            exact bothSides_of_c01 hf₀ hc01_f hmono_K1_f0 hle2 zFlip
          refine ⟨hd2, hev1, by rw [hZf₀, hZ_K1, hd2], hK1_aug2, S_iso, hS_sub, hS3, hS_disj, fun x hx => ?_⟩
          rcases hS_props x hx with ⟨_, _, _, _, h7x, hZx1, hmonox⟩
          have hmonox_f0 : cutEdges G (compOf G (kempeEdges φ (1, 0) (1, 1)) x) \ zeroEdges f₀ ⊆
              colorEdges φ (0, 1) := by rwa [hZf₀]
          have hle2x : 2 * (cutEdges G (compOf G (kempeEdges φ (1, 0) (1, 1)) x) ∩ zeroEdges f₀).card ≤
              (cutEdges G (compOf G (kempeEdges φ (1, 0) (1, 1)) x) \ zeroEdges f₀).card := by
            have hsd := Finset.card_sdiff_add_card_inter
              (cutEdges G (compOf G (kempeEdges φ (1, 0) (1, 1)) x)) (zeroEdges f₀)
            rw [hZf₀, hZx1] at hsd ⊢; omega
          exact ⟨h7x, fun zFlip => bothSides_of_c01 hf₀ hc01_f hmonox_f0 hle2x zFlip⟩
        · right
          set K₁ := compOf G (kempeEdges φ (1, 0) (1, 1)) u₁
          have hz3_K1 : (cutEdges G K₁ ∩ zeroEdges f₀).card = 3 := by
            rw [hZf₀, hZall1, hZ3_φ]
          refine ⟨hd3, hod1, h7_1, by rw [hZf₀, hZall1], ?_, ?_⟩
          · intro h9 zFlip
            have hle6 : 2 * (cutEdges G K₁ ∩ zeroEdges f₀).card ≤ (cutEdges G K₁ \ zeroEdges f₀).card := by
              have hsd := Finset.card_sdiff_add_card_inter (cutEdges G K₁) (zeroEdges f₀)
              omega
            exact bothSides_of_c01 hf₀ hc01_f hmono_K1_f0 hle6 zFlip
          · intro zFlip Dg hout_pos hin_pos
            have hnz4_f0 : 4 ≤ (cutEdges G K₁ \ zeroEdges f₀).card := by rwa [hZf₀]
            have hfwd := (doubleAug_margin_of_monochromatic_c01_cut hf₀ hc01_f hmono_K1_f0 zFlip).2
              hnz4_f0 hz3_K1.le (Or.inr hin_pos)
            have hin_compl : inCutEdges Dg (Finset.univ \ K₁) = outCutEdges Dg K₁ := by
              ext e; simp [inCutEdges, outCutEdges]
            have hmono_compl : cutEdges G (Finset.univ \ K₁) \ zeroEdges f₀ ⊆ colorEdges φ (0, 1) := by
              rwa [cutEdges_univ_sdiff_eq]
            have hnz4_compl : 4 ≤ (cutEdges G (Finset.univ \ K₁) \ zeroEdges f₀).card := by
              rwa [cutEdges_univ_sdiff_eq]
            have hz3_compl : (cutEdges G (Finset.univ \ K₁) ∩ zeroEdges f₀).card ≤ 3 := by
              rw [cutEdges_univ_sdiff_eq]; exact hz3_K1.le
            have hin_compl_pos : 1 ≤ (inCutEdges Dg (Finset.univ \ K₁) ∩ zeroEdges f₀).card := by
              rwa [hin_compl]
            have hbwd := (doubleAug_margin_of_monochromatic_c01_cut hf₀ hc01_f hmono_compl zFlip).2
              hnz4_compl hz3_compl (Or.inr hin_compl_pos)
            exact ⟨hfwd, hbwd⟩
      · -- Isolated `v₁` and `v₂` `≥ 7`-cut arms satisfy double augmentation on both sides for every `zFlip`.
        intro zFlip
        rcases harms10 with ⟨_, _, _, hv1_iso, _, _, _, _, h7_v1, _, _, _, _, _, _, _, _, _, _⟩
        rcases harms01 with ⟨_, _, _, hv2_iso, _, _, _, _, h7_v2, _, _, _, _, _, _, _, _, _, _⟩
        set A₁ := compOf G (kempeEdges φ (1, 0) (1, 1)) v₁
        set A₂ := compOf G (kempeEdges φ (0, 1) (1, 1)) v₂
        have hks1 : kempeEdges φ (1, 1) (1, 0) = kempeEdges φ (1, 0) (1, 1) := by
          ext e; simp [kempeEdges, or_comm]
        have hks2 : kempeEdges φ (1, 1) (0, 1) = kempeEdges φ (0, 1) (1, 1) := by
          ext e; simp [kempeEdges, or_comm]
        have hZA1 : (cutEdges G A₁ ∩ zeroEdges f₀).card = 1 := by
          have hc := (active_matching_kempeComp_properties hcubic hφ hmin_φ hmatch_φ
            hc11 hc10 h10_11.symm hv1_11).2.2.1
          rw [hks1] at hc
          rw [hZf₀, hc, show A₁ ∩ D = {v₁} from by simpa [D, hZφ] using hv1_iso, Finset.card_singleton]
        have hZA2 : (cutEdges G A₂ ∩ zeroEdges f₀).card = 1 := by
          have hc := (active_matching_kempeComp_properties hcubic hφ hmin_φ hmatch_φ
            hc11 hc01 h01_11.symm hv2_11).2.2.1
          rw [hks2] at hc
          rw [hZf₀, hc, show A₂ ∩ D = {v₂} from by simpa [D, hZφ] using hv2_iso, Finset.card_singleton]
        have hmA1 : cutEdges G A₁ \ zeroEdges f₀ ⊆ colorEdges φ (0, 1) := by
          have hm := (active_matching_kempeComp_properties hcubic hφ hmin_φ hmatch_φ
            hc11 hc10 h10_11.symm hv1_11).2.1
          rw [hks1, show ((1, 1) : ZMod 2 × ZMod 2) + (1, 0) = (0, 1) from by decide, ← hZf₀] at hm
          exact hm
        have hmA2 : cutEdges G A₂ \ zeroEdges f₀ ⊆ colorEdges φ (1, 0) := by
          have hm := (active_matching_kempeComp_properties hcubic hφ hmin_φ hmatch_φ
            hc11 hc01 h01_11.symm hv2_11).2.1
          rw [hks2, show ((1, 1) : ZMod 2 × ZMod 2) + (0, 1) = (1, 0) from by decide, ← hZf₀] at hm
          exact hm
        have hleA1 : 2 * (cutEdges G A₁ ∩ zeroEdges f₀).card ≤ (cutEdges G A₁ \ zeroEdges f₀).card := by
          have hsd := Finset.card_sdiff_add_card_inter (cutEdges G A₁) (zeroEdges f₀)
          omega
        have hleA2 : (cutEdges G A₂ ∩ zeroEdges f₀).card ≤ (cutEdges G A₂ \ zeroEdges f₀).card := by
          have hsd := Finset.card_sdiff_add_card_inter (cutEdges G A₂) (zeroEdges f₀)
          omega
        exact ⟨bothSides_of_c01 hf₀ hc01_f hmA1 hleA1 zFlip,
          bothSides_of_c10 hf₀ hc10_f hmA2 hleA2 zFlip⟩

end TruthMines.TutteFiveFlowConjecture
