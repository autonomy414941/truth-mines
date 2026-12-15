import TruthMines.TutteFiveFlowConjecture.CubicThreeMatchingArms
import TruthMines.TutteFiveFlowConjecture.ThreeMatchingKempePartitions

/-!
# Canonical `(4, 1, 1)` Partner Signature and Dual Monochromatic `≥ 7`-Cut Arms in Branch 4 (`r_f = 3`)

Narrows the all-pairs Kempe-cross-joined `3 K_2`-matching branch (`Branch 4`) of
`cyclicallySixConnected_flowResistance_three_master_classification` and upgrades the `r_f(G) = 3`
classification with explicit oddness / weak-oddness bounds in every branch:

1. `exists_canonical_four_one_one_arms_of_allPairsCrossJoin`:
   on any cyclically `6`-edge-connected bridgeless loopless cubic multigraph `G` with
   `flowResistance G = 3`, if a `3 K_2`-matching minimal `4`-flow `f` (`|Z(f)| = 3`,
   `|V(Z(f))| = 6`) satisfies the all-pairs Kempe cross-join condition across all Klein-four lifts,
   then **either** `HasNowhereZeroIntFlow G 5`, **or** `weakOddness G = 4 ∧ 6 ≤ oddness G` and `f`
   lifts via Kempe switching and `Aut(ZMod 2 × ZMod 2)` color transpositions to a canonical minimal
   Klein-four circulation `φ` (`zeroEdges φ = zeroEdges f = {e₁, e₂, e₃}`) with:
   - exact `(1, 1, 4)` partner-color partition `partnerVerts G φ (1, 0) = {u₁}`,
     `partnerVerts G φ (0, 1) = {u₂}`, `partnerVerts G φ (1, 1) = {v₁, v₂, u₃, v₃}`;
   - unique `((1, 0), (0, 1))`-cross-join `compOf G (kempeEdges φ (1, 0) (0, 1)) u₁ ∩ D = {u₁, u₂}`
     linking `e₁` and `e₂`;
   - two disjoint isolated `((1, 0), (1, 1))`-Kempe arms at `v₁` (on `e₁`) and at an endpoint
     `w₃ ∈ {u₃, v₃}` (on `e₃`), each odd-vertex, cycle-bearing, and of odd cut size `≥ 7` cutting
     its unique zero edge plus `≥ 6` monochromatic color-`(0, 1)` wires;
   - two disjoint isolated `((0, 1), (1, 1))`-Kempe arms at `v₂` (on `e₂`) and at an endpoint
     `w₃' ∈ {u₃, v₃}` (on `e₃`), each odd-vertex, cycle-bearing, and of odd cut size `≥ 7` cutting
     its unique zero edge plus `≥ 6` monochromatic color-`(1, 0)` wires.
2. `cyclicallySixConnected_flowResistance_three_canonical_classification`:
   strengthened 4-way classification carrying `oddness G ≤ 6` directly in Branch 3 and
   `weakOddness G ≤ 4` plus the canonical `(1, 1, 4)` four-arm decomposition directly in Branch 4.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

private lemma c10_ne_0 : ((1, 0) : ZMod 2 × ZMod 2) ≠ 0 := by decide
private lemma c01_ne_0 : ((0, 1) : ZMod 2 × ZMod 2) ≠ 0 := by decide
private lemma c11_ne_0 : ((1, 1) : ZMod 2 × ZMod 2) ≠ 0 := by decide
private lemma c10_ne_c01 : ((1, 0) : ZMod 2 × ZMod 2) ≠ (0, 1) := by decide
private lemma c10_ne_c11 : ((1, 0) : ZMod 2 × ZMod 2) ≠ (1, 1) := by decide
private lemma c01_ne_c11 : ((0, 1) : ZMod 2 × ZMod 2) ≠ (1, 1) := by decide
private lemma c10_add_c11 : ((1, 0) : ZMod 2 × ZMod 2) + (1, 1) = (0, 1) := by decide
private lemma c01_add_c11 : ((0, 1) : ZMod 2 × ZMod 2) + (1, 1) = (1, 0) := by decide

private lemma kempeEdges_symm_local {E : Type} [Fintype E]
    (φ : E → ZMod 2 × ZMod 2) (a b : ZMod 2 × ZMod 2) :
    kempeEdges φ a b = kempeEdges φ b a := by
  ext e; simp [kempeEdges, or_comm]

/-- In the all-pairs Kempe-join regime on a cyclically `6`-edge-connected bridgeless loopless cubic
graph with `¬ HasNowhereZeroIntFlow G 5`, no nonzero color can have empty `partnerVerts`. -/
private lemma card_partnerVerts_pos_of_allPairsJoin
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G) (hcubic : IsLooplessCubic G)
    (hcyc6 : IsCyclicallyKEdgeConnected G 6) (hno5 : ¬ HasNowhereZeroIntFlow G 5)
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    (hmatch : ∀ w : V, (incidentEdges G w ∩ zeroEdges φ).card ≤ 1)
    (hD6 : (edgeEndpoints G (zeroEdges φ)).card = 6)
    (hjoin_all : ∀ c₁ c₂ : ZMod 2 × ZMod 2,
      c₁ ≠ 0 → c₂ ≠ 0 → c₁ ≠ c₂ →
      ∃ x ∈ edgeEndpoints G (zeroEdges φ),
        ∃ y ∈ edgeEndpoints G (zeroEdges φ),
          x ≠ y ∧ y ∈ compOf G (kempeEdges φ c₁ c₂) x)
    {c : ZMod 2 × ZMod 2} (hc : c ≠ 0) :
    1 ≤ (partnerVerts G φ c).card := by
  by_contra hlt1
  have hemp : partnerVerts G φ c = ∅ :=
    Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (by omega))
  have havoid : ∀ v ∈ edgeEndpoints G (zeroEdges φ),
      (incidentEdges G v ∩ colorEdges φ c).card = 0 := by
    intro v hvD
    rcases exists_hasPartnerColor_of_zeroDeg_eq_one hcubic hφ
        (zeroDeg_eq_one_of_mem_matching hmatch hvD) with ⟨cv, hcv, hcv_zero⟩
    by_cases hcvc : cv = c
    · exfalso
      have hmem : v ∈ partnerVerts G φ c :=
        (mem_partnerVerts_iff hc v).mpr ⟨hvD, hcvc ▸ hcv⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty v hmem
    · exact hcv_zero c hc (Ne.symm hcvc)
  rcases klein_exists_second_nonzero c hc with ⟨cStar, hcs0, hcs_ne_c⟩
  have hccs : c ≠ cStar := hcs_ne_c.symm
  let b := c + cStar
  rcases klein_third_nonzero c cStar hc hcs0 hccs with ⟨hb0, hbc, hbcs⟩
  have hcompl_eq : Finset.univ \ (colorEdges φ c ∪ zeroEdges φ) = kempeEdges φ b cStar := by
    ext e
    simp only [Finset.mem_sdiff, Finset.mem_union, colorEdges, zeroEdges, kempeEdges,
      Finset.mem_filter, Finset.mem_univ, true_and, b]
    by_cases hec : φ e = c
    · simp [hec, hbc.symm, hccs]
    · by_cases he0 : φ e = 0
      · simp [he0, hb0.symm, hcs0.symm]
      · simp only [hec, he0, or_self, not_false_eq_true, true_iff]
        rcases klein_third_nonzero b cStar hb0 hcs0 hbcs with ⟨_, _, _⟩
        have hcov : ∀ p q r x : ZMod 2 × ZMod 2,
            p ≠ 0 → q ≠ 0 → r ≠ 0 → p ≠ q → p ≠ r → q ≠ r → x ≠ 0 → x ≠ p → (x = q ∨ x = r) := by
          intro p q r x hp hq hr hpq hpr hqr hx0 hxp
          have h0 : (0 : ZMod 2 × ZMod 2) ∉ ({p, q, r} : Finset (ZMod 2 × ZMod 2)) := by
            simp [hp.symm, hq.symm, hr.symm]
          have hp' : p ∉ ({q, r} : Finset (ZMod 2 × ZMod 2)) := by simp [hpq, hpr]
          have hq' : q ∉ ({r} : Finset (ZMod 2 × ZMod 2)) := by simp [hqr]
          have hc4 : ({0, p, q, r} : Finset (ZMod 2 × ZMod 2)).card =
              Fintype.card (ZMod 2 × ZMod 2) := by
            rw [Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem hp',
              Finset.card_insert_of_notMem hq', Finset.card_singleton]; decide
          have hx_in : x ∈ ({0, p, q, r} : Finset (ZMod 2 × ZMod 2)) := by
            rw [Finset.eq_univ_of_card _ hc4]; exact Finset.mem_univ x
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in
          rcases hx_in with rfl | rfl | rfl | rfl
          · exact False.elim (hx0 rfl)
          · exact False.elim (hxp rfl)
          · exact Or.inl rfl
          · exact Or.inr rfl
        exact hcov c b cStar (φ e) hc hb0 hcs0 hbc.symm hccs hbcs he0 hec
  rcases hjoin_all b cStar hb0 hcs0 hbcs with ⟨x, hxD, y, hyD, hxy, hy_in⟩
  rw [← hcompl_eq] at hy_in
  have hodd4 : oddness G ≤ 4 :=
    oddness_le_four_of_threeMatching_avoiding_color_kempeJoin
      hcubic hφ hmatch hD6.le hc havoid hxD hyD hxy hy_in
  exact hno5 (hasNowhereZeroIntFlow_five_of_cyclicallySixConnected_oddness_le_four
    hbr hcubic hcyc6 hodd4)
/-- Reaches `(partnerVerts G φ (1, 1)).card = 4` (hence `(1, 1, 4)` across `((1, 0), (0, 1), (1, 1))`)
in at most two local Kempe swaps and one global color transposition. -/
private lemma exists_lift_card_c11_eq_four
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G) (hcubic : IsLooplessCubic G)
    (hcyc6 : IsCyclicallyKEdgeConnected G 6) (hrf3 : flowResistance G = 3)
    (hno5 : ¬ HasNowhereZeroIntFlow G 5)
    {f : E → ℤ} (hZ3 : (zeroEdges f).card = 3)
    (hmatch : ∀ w : V, (incidentEdges G w ∩ zeroEdges f).card ≤ 1)
    (hD6 : (edgeEndpoints G (zeroEdges f)).card = 6)
    (φ₀ : E → ZMod 2 × ZMod 2) (hφ₀ : IsCirculation G φ₀) (hZφ₀ : zeroEdges φ₀ = zeroEdges f)
    (hall : ∀ φ : E → ZMod 2 × ZMod 2,
      IsCirculation G φ → zeroEdges φ = zeroEdges f →
      ∀ c₁ c₂ : ZMod 2 × ZMod 2, c₁ ≠ 0 → c₂ ≠ 0 → c₁ ≠ c₂ →
        ∃ x ∈ edgeEndpoints G (zeroEdges f),
          ∃ y ∈ edgeEndpoints G (zeroEdges f),
            x ≠ y ∧ y ∈ compOf G (kempeEdges φ c₁ c₂) x) :
    ∃ φ : E → ZMod 2 × ZMod 2,
      IsCirculation G φ ∧
      zeroEdges φ = zeroEdges f ∧
      (partnerVerts G φ (1, 0)).card = 1 ∧
      (partnerVerts G φ (0, 1)).card = 1 ∧
      (partnerVerts G φ (1, 1)).card = 4 := by
  have hpos_of : ∀ (ψ : E → ZMod 2 × ZMod 2),
      IsCirculation G ψ → zeroEdges ψ = zeroEdges f →
      ∀ c : ZMod 2 × ZMod 2, c ≠ 0 → 1 ≤ (partnerVerts G ψ c).card := by
    intro ψ hψ hZψ c hc
    have hmψ : ∀ w : V, (incidentEdges G w ∩ zeroEdges ψ).card ≤ 1 := by rwa [hZψ]
    have hDψ : (edgeEndpoints G (zeroEdges ψ)).card = 6 := by rwa [hZψ]
    exact card_partnerVerts_pos_of_allPairsJoin hbr hcubic hcyc6 hno5 hψ hmψ hDψ
      (fun c₁ c₂ h1 h2 h12 => by rw [hZψ]; exact hall ψ hψ hZψ c₁ c₂ h1 h2 h12) hc
  have hsum_of : ∀ (ψ : E → ZMod 2 × ZMod 2),
      IsCirculation G ψ → zeroEdges ψ = zeroEdges f →
      (partnerVerts G ψ (1, 0)).card + (partnerVerts G ψ (0, 1)).card +
        (partnerVerts G ψ (1, 1)).card = 6 := by
    intro ψ hψ hZψ
    have hmψ : ∀ w : V, (incidentEdges G w ∩ zeroEdges ψ).card ≤ 1 := by rwa [hZψ]
    have hs := partnerVerts_card_sum_eq hcubic hψ hmψ
      c10_ne_0 c01_ne_0 c11_ne_0 c10_ne_c01 c10_ne_c11 c01_ne_c11
    rwa [hZψ, hD6] at hs
  -- Step 1: reach some lift `φ₁` having a color `c` with `3 ≤ (partnerVerts G φ₁ c).card`.
  have hstep1 : ∃ (φ₁ : E → ZMod 2 × ZMod 2) (c : ZMod 2 × ZMod 2),
      IsCirculation G φ₁ ∧ zeroEdges φ₁ = zeroEdges f ∧ c ≠ 0 ∧
      3 ≤ (partnerVerts G φ₁ c).card := by
    by_cases h10 : 3 ≤ (partnerVerts G φ₀ (1, 0)).card
    · exact ⟨φ₀, (1, 0), hφ₀, hZφ₀, c10_ne_0, h10⟩
    · by_cases h01 : 3 ≤ (partnerVerts G φ₀ (0, 1)).card
      · exact ⟨φ₀, (0, 1), hφ₀, hZφ₀, c01_ne_0, h01⟩
      · by_cases h11 : 3 ≤ (partnerVerts G φ₀ (1, 1)).card
        · exact ⟨φ₀, (1, 1), hφ₀, hZφ₀, c11_ne_0, h11⟩
        · have hp1 := hpos_of φ₀ hφ₀ hZφ₀ (1, 0) c10_ne_0
          have hp2 := hpos_of φ₀ hφ₀ hZφ₀ (0, 1) c01_ne_0
          have hp3 := hpos_of φ₀ hφ₀ hZφ₀ (1, 1) c11_ne_0
          have hs0 := hsum_of φ₀ hφ₀ hZφ₀
          have hc10_2 : (partnerVerts G φ₀ (1, 0)).card = 2 := by omega
          have hc11_2 : (partnerVerts G φ₀ (1, 1)).card = 2 := by omega
          have hm₀ : ∀ w : V, (incidentEdges G w ∩ zeroEdges φ₀).card ≤ 1 := by rwa [hZφ₀]
          have hD₀ : (edgeEndpoints G (zeroEdges φ₀)).card = 6 := by rwa [hZφ₀]
          have hmin₀ : (zeroEdges φ₀).card = flowResistance G := by rw [hZφ₀, hZ3, hrf3]
          have hZ3₀ : (zeroEdges φ₀).card = 3 := by rw [hZφ₀, hZ3]
          have hj₀ := hall φ₀ hφ₀ hZφ₀ (1, 0) (1, 1) c10_ne_0 c11_ne_0 c10_ne_c11
          rw [← hZφ₀] at hj₀
          rcases exists_kempeSwap_increase_partnerVerts_of_card_two
              hbr hcubic hno5 hφ₀ hmin₀ hZ3₀ hm₀ hD₀ c10_ne_0 c11_ne_0 c10_ne_c11 hc10_2 hj₀ with
            ⟨u, hu⟩
          refine ⟨kempeSwapComponent G φ₀ (1, 0) (1, 1) u, (1, 1),
            isCirculation_kempeSwapComponent hφ₀ c10_ne_0 c11_ne_0 u,
            (zeroEdges_kempeSwapComponent G φ₀ c10_ne_0 c11_ne_0 u).trans hZφ₀,
            c11_ne_0, by omega⟩
  rcases hstep1 with ⟨φ₁, c, hφ₁, hZφ₁, hc0, hc_ge3⟩
  -- Step 2: transpose `c ↔ (1, 1)` globally so `3 ≤ (partnerVerts G φ₂ (1, 1)).card`.
  let φ₂ := globalKleinSwap c (1, 1) φ₁
  have hφ₂ : IsCirculation G φ₂ := isCirculation_globalKleinSwap hφ₁ hc0 c11_ne_0
  have hZφ₂ : zeroEdges φ₂ = zeroEdges f :=
    (zeroEdges_globalKleinSwap φ₁ hc0 c11_ne_0).trans hZφ₁
  have hc11_ge3 : 3 ≤ (partnerVerts G φ₂ (1, 1)).card := by
    rw [partnerVerts_globalKleinSwap G φ₁ hc0 c11_ne_0 (1, 1)]
    have hsw : kleinSwap c (1, 1) (1, 1) = c := by
      dsimp [kleinSwap]; by_cases h : (1, 1) = c <;> simp [h]
    rwa [hsw]
  -- Step 3: either `(partnerVerts G φ₂ (1, 1)).card = 4` already, or `= 3` and one more swap reaches `4`.
  have hp2_10 := hpos_of φ₂ hφ₂ hZφ₂ (1, 0) c10_ne_0
  have hp2_01 := hpos_of φ₂ hφ₂ hZφ₂ (0, 1) c01_ne_0
  have hs2 := hsum_of φ₂ hφ₂ hZφ₂
  by_cases h4 : (partnerVerts G φ₂ (1, 1)).card = 4
  · exact ⟨φ₂, hφ₂, hZφ₂, by omega, by omega, h4⟩
  · have hc11_3 : (partnerVerts G φ₂ (1, 1)).card = 3 := by omega
    have hm₂ : ∀ w : V, (incidentEdges G w ∩ zeroEdges φ₂).card ≤ 1 := by rwa [hZφ₂]
    have hD₂ : (edgeEndpoints G (zeroEdges φ₂)).card = 6 := by rwa [hZφ₂]
    have hmin₂ : (zeroEdges φ₂).card = flowResistance G := by rw [hZφ₂, hZ3, hrf3]
    have hZ3₂ : (zeroEdges φ₂).card = 3 := by rw [hZφ₂, hZ3]
    by_cases h10_2 : (partnerVerts G φ₂ (1, 0)).card = 2
    · have hj₂ := hall φ₂ hφ₂ hZφ₂ (1, 0) (1, 1) c10_ne_0 c11_ne_0 c10_ne_c11
      rw [← hZφ₂] at hj₂
      rcases exists_kempeSwap_increase_partnerVerts_of_card_two
          hbr hcubic hno5 hφ₂ hmin₂ hZ3₂ hm₂ hD₂ c10_ne_0 c11_ne_0 c10_ne_c11 h10_2 hj₂ with
        ⟨u, hu⟩
      let φ₃ := kempeSwapComponent G φ₂ (1, 0) (1, 1) u
      have hu' : (partnerVerts G φ₂ (1, 1)).card + 1 ≤ (partnerVerts G φ₃ (1, 1)).card := hu
      have hφ₃ : IsCirculation G φ₃ := isCirculation_kempeSwapComponent hφ₂ c10_ne_0 c11_ne_0 u
      have hZφ₃ : zeroEdges φ₃ = zeroEdges f :=
        (zeroEdges_kempeSwapComponent G φ₂ c10_ne_0 c11_ne_0 u).trans hZφ₂
      have hp3_10 := hpos_of φ₃ hφ₃ hZφ₃ (1, 0) c10_ne_0
      have hp3_01 := hpos_of φ₃ hφ₃ hZφ₃ (0, 1) c01_ne_0
      have hs3 := hsum_of φ₃ hφ₃ hZφ₃
      exact ⟨φ₃, hφ₃, hZφ₃, by omega, by omega, by omega⟩
    · have h01_2 : (partnerVerts G φ₂ (0, 1)).card = 2 := by omega
      have hj₂ := hall φ₂ hφ₂ hZφ₂ (0, 1) (1, 1) c01_ne_0 c11_ne_0 c01_ne_c11
      rw [← hZφ₂] at hj₂
      rcases exists_kempeSwap_increase_partnerVerts_of_card_two
          hbr hcubic hno5 hφ₂ hmin₂ hZ3₂ hm₂ hD₂ c01_ne_0 c11_ne_0 c01_ne_c11 h01_2 hj₂ with
        ⟨u, hu⟩
      let φ₃ := kempeSwapComponent G φ₂ (0, 1) (1, 1) u
      have hu' : (partnerVerts G φ₂ (1, 1)).card + 1 ≤ (partnerVerts G φ₃ (1, 1)).card := hu
      have hφ₃ : IsCirculation G φ₃ := isCirculation_kempeSwapComponent hφ₂ c01_ne_0 c11_ne_0 u
      have hZφ₃ : zeroEdges φ₃ = zeroEdges f :=
        (zeroEdges_kempeSwapComponent G φ₂ c01_ne_0 c11_ne_0 u).trans hZφ₂
      have hp3_10 := hpos_of φ₃ hφ₃ hZφ₃ (1, 0) c10_ne_0
      have hp3_01 := hpos_of φ₃ hφ₃ hZφ₃ (0, 1) c01_ne_0
      have hs3 := hsum_of φ₃ hφ₃ hZφ₃
      exact ⟨φ₃, hφ₃, hZφ₃, by omega, by omega, by omega⟩
/-- Extracts two disjoint isolated `≥ 7`-cut monochromatic `b`-colored `(a, c)`-Kempe arms at `v_a`
(the partner endpoint of `e_a = {u_a, v_a}` opposite `partnerVerts G φ a = {u_a}`) and at one
endpoint `w₃ ∈ {u₃, v₃}` of the third zero edge `e₃ = {u₃, v₃}`. -/
private lemma isolated_pair_arms_of_singleton_partner
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G) (hcubic : IsLooplessCubic G)
    (hcyc6 : IsCyclicallyKEdgeConnected G 6) (hno5 : ¬ HasNowhereZeroIntFlow G 5)
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    (hmin : (zeroEdges φ).card = flowResistance G)
    (hmatch : ∀ w : V, (incidentEdges G w ∩ zeroEdges φ).card ≤ 1)
    (hD6 : (edgeEndpoints G (zeroEdges φ)).card = 6)
    (hpos_after_swap : ∀ ψ : E → ZMod 2 × ZMod 2,
      IsCirculation G ψ → zeroEdges ψ = zeroEdges φ →
      ∀ col : ZMod 2 × ZMod 2, col ≠ 0 → 1 ≤ (partnerVerts G ψ col).card)
    {a b c : ZMod 2 × ZMod 2}
    (ha : a ≠ 0) (hc : c ≠ 0) (hac : a ≠ c)
    (hca_b : c + a = b)
    {e_a e₃ : E} {u_a v_a u₃ v₃ : V}
    (hea_Z : e_a ∈ zeroEdges φ) (he3_Z : e₃ ∈ zeroEdges φ) (hea_ne_e3 : e_a ≠ e₃)
    (hep_a : ({G.src e_a, G.dst e_a} : Finset V) = {u_a, v_a})
    (hep_3 : ({G.src e₃, G.dst e₃} : Finset V) = {u₃, v₃})
    (hpa_eq : partnerVerts G φ a = {u_a})
    (hva_c : v_a ∈ partnerVerts G φ c)
    (hu3_c : u₃ ∈ partnerVerts G φ c) (hv3_c : v₃ ∈ partnerVerts G φ c) :
    ∃ w₃ ∈ ({u₃, v₃} : Finset V),
      let K_va := compOf G (kempeEdges φ a c) v_a
      let K_w3 := compOf G (kempeEdges φ a c) w₃
      Disjoint K_va K_w3 ∧
      K_va ∩ edgeEndpoints G (zeroEdges φ) = {v_a} ∧
      K_w3 ∩ edgeEndpoints G (zeroEdges φ) = {w₃} ∧
      ContainsCycleIn G K_va ∧ Odd K_va.card ∧ Odd (cutEdges G K_va).card ∧
      7 ≤ (cutEdges G K_va).card ∧ 6 ≤ (cutEdges G K_va ∩ colorEdges φ b).card ∧
      e_a ∈ cutEdges G K_va ∧ cutEdges G K_va \ {e_a} ⊆ colorEdges φ b ∧
      ContainsCycleIn G K_w3 ∧ Odd K_w3.card ∧ Odd (cutEdges G K_w3).card ∧
      7 ≤ (cutEdges G K_w3).card ∧ 6 ≤ (cutEdges G K_w3 ∩ colorEdges φ b).card ∧
      e₃ ∈ cutEdges G K_w3 ∧ cutEdges G K_w3 \ {e₃} ⊆ colorEdges φ b := by
  set D := edgeEndpoints G (zeroEdges φ)
  set K_ua := compOf G (kempeEdges φ a c) u_a
  have hua_a : u_a ∈ partnerVerts G φ a := by rw [hpa_eq]; exact Finset.mem_singleton_self u_a
  have hua_D : u_a ∈ D := (Finset.mem_filter.mp hua_a).1
  have hva_D : v_a ∈ D := (Finset.mem_filter.mp hva_c).1
  -- Step 1: `2 ≤ (K_ua ∩ D).card` (otherwise swapping `(c, a)` at `u_a` makes `partnerVerts _ a = ∅`).
  have hKua_ge2 : 2 ≤ (K_ua ∩ D).card := by
    by_contra hlt2
    have hKua_eq : K_ua ∩ D = {u_a} := by
      apply (Finset.eq_of_subset_of_card_le
        (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨mem_compOf_self G _ u_a, hua_D⟩))
        (by simpa using (by omega : (K_ua ∩ D).card ≤ 1))).symm
    let ψ := kempeSwapComponent G φ c a u_a
    have hψ : IsCirculation G ψ := isCirculation_kempeSwapComponent hφ hc ha u_a
    have hZψ : zeroEdges ψ = zeroEdges φ := zeroEdges_kempeSwapComponent G φ hc ha u_a
    have hK_symm : compOf G (kempeEdges φ c a) u_a = K_ua := by
      rw [kempeEdges_symm_local φ c a]
    have hpa_ψ := partnerVerts_kempeSwapComponent_right hcubic hφ hmatch hc ha u_a
    dsimp only at hpa_ψ
    rw [hK_symm, hpa_eq] at hpa_ψ
    have hsdiff0 : ({u_a} : Finset V) \ K_ua = ∅ := by
      rw [Finset.sdiff_eq_empty_iff_subset, Finset.singleton_subset_iff]
      exact mem_compOf_self G _ u_a
    have hinter0 : partnerVerts G φ c ∩ K_ua = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hw_c, hw_K⟩
      have hw_in : w ∈ K_ua ∩ D := Finset.mem_inter.mpr ⟨hw_K, (Finset.mem_filter.mp hw_c).1⟩
      rw [hKua_eq, Finset.mem_singleton] at hw_in
      subst hw_in
      exact Finset.disjoint_left.mp
        (partnerVerts_disjoint_of_ne hcubic hφ hmatch ha hc hac) hua_a hw_c
    rw [hsdiff0, hinter0, Finset.empty_union] at hpa_ψ
    have hpos := hpos_after_swap ψ hψ hZψ a ha
    rw [hpa_ψ, Finset.card_empty] at hpos
    omega
  -- Step 2: `v_a ∉ K_ua` and at least one `w₃ ∈ {u₃, v₃}` satisfies `w₃ ∉ K_ua`.
  have hva_not_Kua : v_a ∉ K_ua :=
    not_mem_kempeComp_of_mem_zeroEdges_of_minimal hφ hmin hea_Z hep_a ha hc hac
  have hex_w3 : ∃ w₃ ∈ ({u₃, v₃} : Finset V),
      ∃ z₃ : V, ({G.src e₃, G.dst e₃} : Finset V) = {w₃, z₃} ∧
        w₃ ∈ partnerVerts G φ c ∧ w₃ ∉ K_ua := by
    by_cases hu3_in : u₃ ∈ K_ua
    · have hv3_not : v₃ ∉ K_ua := by
        intro hv3_in
        have hv3_in_u3 : v₃ ∈ compOf G (kempeEdges φ a c) u₃ := by
          rw [compOf_eq_of_mem G (kempeEdges φ a c) hu3_in]; exact hv3_in
        exact not_mem_kempeComp_of_mem_zeroEdges_of_minimal hφ hmin he3_Z hep_3 ha hc hac hv3_in_u3
      refine ⟨v₃, by simp, u₃, ?_, hv3_c, hv3_not⟩
      rw [hep_3, Finset.pair_comm]
    · exact ⟨u₃, by simp, v₃, hep_3, hu3_c, hu3_in⟩
  rcases hex_w3 with ⟨w₃, hw3_mem, z₃, hep_w3, hw3_c, hw3_not_Kua⟩
  have hw3_D : w₃ ∈ D := (Finset.mem_filter.mp hw3_c).1
  -- Step 3: any `z ∈ D \ K_ua` has `compOf G (kempeEdges φ a c) z ∩ D = {z}`.
  have hiso_of_not_Kua : ∀ z ∈ D, z ∉ K_ua →
      compOf G (kempeEdges φ a c) z ∩ D = {z} := by
    intro z hzD hz_not
    set Kz := compOf G (kempeEdges φ a c) z
    have hKz_ne : K_ua ≠ Kz := fun heq => hz_not (heq ▸ mem_compOf_self G _ z)
    have hKz_le1 : (Kz ∩ D).card ≤ 1 := by
      by_contra hgt1
      have hge2 : 2 ≤ (Kz ∩ D).card := by omega
      exact hno5 (weakOddness_le_two_and_fiveFlow_of_two_kempeJoins
        hbr hcubic hφ hmatch hD6.le ha hc hac hKz_ne hKua_ge2 hge2).2
    exact (Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨mem_compOf_self G _ z, hzD⟩))
      (by simpa using hKz_le1)).symm
  have hKva_inter : compOf G (kempeEdges φ a c) v_a ∩ D = {v_a} :=
    hiso_of_not_Kua v_a hva_D hva_not_Kua
  have hKw3_inter : compOf G (kempeEdges φ a c) w₃ ∩ D = {w₃} :=
    hiso_of_not_Kua w₃ hw3_D hw3_not_Kua
  -- `v_a ≠ w₃` because `e_a ≠ e₃` and `zeroEdges φ` is a matching.
  have hva_ne_w3 : v_a ≠ w₃ := by
    intro heq
    have hv_ea : e_a ∈ incidentEdges G v_a ∩ zeroEdges φ := by
      refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hea_Z⟩
      have hm : v_a ∈ ({G.src e_a, G.dst e_a} : Finset V) := by rw [hep_a]; simp
      rcases Finset.mem_insert.mp hm with h | h
      · exact Or.inr h.symm
      · exact Or.inl (Finset.mem_singleton.mp h).symm
    have hw_e3 : e₃ ∈ incidentEdges G v_a ∩ zeroEdges φ := by
      rw [heq]
      refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, he3_Z⟩
      have hm : w₃ ∈ ({G.src e₃, G.dst e₃} : Finset V) := by rw [hep_w3]; simp
      rcases Finset.mem_insert.mp hm with h | h
      · exact Or.inr h.symm
      · exact Or.inl (Finset.mem_singleton.mp h).symm
    have hsub2 : ({e_a, e₃} : Finset E) ⊆ incidentEdges G v_a ∩ zeroEdges φ :=
      Finset.insert_subset_iff.mpr ⟨hv_ea, Finset.singleton_subset_iff.mpr hw_e3⟩
    have hle1 := hmatch v_a
    have h2 := (Finset.card_pair hea_ne_e3).symm.trans_le (Finset.card_le_card hsub2)
    omega
  have hdisj : Disjoint (compOf G (kempeEdges φ a c) v_a) (compOf G (kempeEdges φ a c) w₃) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hcomp_eq : compOf G (kempeEdges φ a c) v_a = compOf G (kempeEdges φ a c) w₃ :=
      (compOf_eq_of_mem G _ hx1).symm.trans (compOf_eq_of_mem G _ hx2)
    have hw_in : w₃ ∈ compOf G (kempeEdges φ a c) v_a ∩ D := by
      rw [hcomp_eq]; exact Finset.mem_inter.mpr ⟨mem_compOf_self G _ w₃, hw3_D⟩
    rw [hKva_inter, Finset.mem_singleton] at hw_in
    exact hva_ne_w3 hw_in.symm
  -- Extract cycle, parity, and monochromatic boundary via `isolated_matchingZero_arm_properties`.
  have hva_pc : HasPartnerColor G φ v_a c := ((mem_partnerVerts_iff hc v_a).mp hva_c).2
  have hw3_pc : HasPartnerColor G φ w₃ c := ((mem_partnerVerts_iff hc w₃).mp hw3_c).2
  have hep_a_symm : ({G.src e_a, G.dst e_a} : Finset V) = {v_a, u_a} := by
    rw [hep_a, Finset.pair_comm]
  have hiso_va : ∀ w ∈ D, w ≠ v_a → w ∉ compOf G (kempeEdges φ c a) v_a := by
    rw [kempeEdges_symm_local φ c a]
    intro w hwD hne hw_in
    exact hne (Finset.mem_singleton.mp (hKva_inter ▸ Finset.mem_inter.mpr ⟨hw_in, hwD⟩))
  have hiso_w3 : ∀ w ∈ D, w ≠ w₃ → w ∉ compOf G (kempeEdges φ c a) w₃ := by
    rw [kempeEdges_symm_local φ c a]
    intro w hwD hne hw_in
    exact hne (Finset.mem_singleton.mp (hKw3_inter ▸ Finset.mem_inter.mpr ⟨hw_in, hwD⟩))
  rcases isolated_matchingZero_arm_properties hcubic hφ hmatch hea_Z hep_a_symm
      hc ha hac.symm hva_pc hiso_va with
    ⟨_, hcyc_va, hoddK_va, hoddCut_va, hea_cut, hmono_va⟩
  rcases isolated_matchingZero_arm_properties hcubic hφ hmatch he3_Z hep_w3
      hc ha hac.symm hw3_pc hiso_w3 with
    ⟨_, hcyc_w3, hoddK_w3, hoddCut_w3, he3_cut, hmono_w3⟩
  rw [kempeEdges_symm_local φ c a] at hcyc_va hoddK_va hoddCut_va hea_cut hmono_va
  rw [kempeEdges_symm_local φ c a] at hcyc_w3 hoddK_w3 hoddCut_w3 he3_cut hmono_w3
  rw [hca_b] at hmono_va hmono_w3
  have hsub_compl_va : compOf G (kempeEdges φ a c) w₃ ⊆
      Finset.univ \ compOf G (kempeEdges φ a c) v_a := fun x hx =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_right.mp hdisj hx⟩
  have hsub_compl_w3 : compOf G (kempeEdges φ a c) v_a ⊆
      Finset.univ \ compOf G (kempeEdges φ a c) w₃ := fun x hx =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hdisj hx⟩
  have h6_va := hcyc6 _ hcyc_va (containsCycleIn_mono hsub_compl_va hcyc_w3)
  have h6_w3 := hcyc6 _ hcyc_w3 (containsCycleIn_mono hsub_compl_w3 hcyc_va)
  have h7_va : 7 ≤ (cutEdges G (compOf G (kempeEdges φ a c) v_a)).card := by
    rcases hoddCut_va with ⟨k, hk⟩; omega
  have h7_w3 : 7 ≤ (cutEdges G (compOf G (kempeEdges φ a c) w₃)).card := by
    rcases hoddCut_w3 with ⟨k, hk⟩; omega
  have hb6_va : 6 ≤ (cutEdges G (compOf G (kempeEdges φ a c) v_a) ∩ colorEdges φ b).card := by
    have hle := Finset.card_le_card (Finset.subset_inter Finset.sdiff_subset hmono_va)
    have hsd : (cutEdges G (compOf G (kempeEdges φ a c) v_a) \ {e_a}).card + 1 =
        (cutEdges G (compOf G (kempeEdges φ a c) v_a)).card := by
      rw [← Finset.erase_eq, Finset.card_erase_add_one hea_cut]
    omega
  have hb6_w3 : 6 ≤ (cutEdges G (compOf G (kempeEdges φ a c) w₃) ∩ colorEdges φ b).card := by
    have hle := Finset.card_le_card (Finset.subset_inter Finset.sdiff_subset hmono_w3)
    have hsd : (cutEdges G (compOf G (kempeEdges φ a c) w₃) \ {e₃}).card + 1 =
        (cutEdges G (compOf G (kempeEdges φ a c) w₃)).card := by
      rw [← Finset.erase_eq, Finset.card_erase_add_one he3_cut]
    omega
  exact ⟨w₃, hw3_mem, hdisj, hKva_inter, hKw3_inter,
    hcyc_va, hoddK_va, hoddCut_va, h7_va, hb6_va, hea_cut, hmono_va,
    hcyc_w3, hoddK_w3, hoddCut_w3, h7_w3, hb6_w3, he3_cut, hmono_w3⟩
/-- **Canonical `(1, 1, 4)` Partner Signature & Dual `≥ 7`-Cut Monochromatic Arm Pair Theorem**:
in the all-pairs Kempe-cross-join `3 K_2`-matching branch (`Branch 4`) on any cyclically
`6`-edge-connected bridgeless loopless cubic multigraph `G` with `flowResistance G = 3`, either
`HasNowhereZeroIntFlow G 5`, or `weakOddness G = 4 ∧ 6 ≤ oddness G` and `f` lifts to a canonical
minimal Klein-four circulation `φ` (`zeroEdges φ = zeroEdges f = {e₁, e₂, e₃}`) with exact
`(1, 1, 4)` partner-color signature, unique `((1, 0), (0, 1))`-cross-join `{u₁, u₂}` across
`e₁ ≠ e₂`, two disjoint `≥ 7`-cut `((1, 0), (1, 1))`-arms with `(0, 1)`-colored boundary, and two
disjoint `≥ 7`-cut `((0, 1), (1, 1))`-arms with `(1, 0)`-colored boundary. -/
theorem exists_canonical_four_one_one_arms_of_allPairsCrossJoin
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
  · right
    rcases hex_lift with ⟨φ₀, hφ₀, hZφ₀⟩
    have hall_D : ∀ ψ : E → ZMod 2 × ZMod 2,
        IsCirculation G ψ → zeroEdges ψ = zeroEdges f →
        ∀ c₁ c₂ : ZMod 2 × ZMod 2, c₁ ≠ 0 → c₂ ≠ 0 → c₁ ≠ c₂ →
          ∃ x ∈ edgeEndpoints G (zeroEdges f),
            ∃ y ∈ edgeEndpoints G (zeroEdges f),
              x ≠ y ∧ y ∈ compOf G (kempeEdges ψ c₁ c₂) x := by
      intro ψ hψ hZψ c₁ c₂ hc₁ hc₂ h12
      rcases (hall_join ψ hψ hZψ).2 c₁ c₂ hc₁ hc₂ h12 with
        ⟨ea, hea, eb, heb, _, x, hx, y, hy, hxy, hy_in⟩
      have hxD : x ∈ edgeEndpoints G (zeroEdges f) := by
        rw [mem_edgeEndpoints_iff]
        refine ⟨ea, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hea⟩⟩
        rcases Finset.mem_insert.mp hx with rfl | h
        · exact Or.inr rfl
        · exact Or.inl (Finset.mem_singleton.mp h).symm
      have hyD : y ∈ edgeEndpoints G (zeroEdges f) := by
        rw [mem_edgeEndpoints_iff]
        refine ⟨eb, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, heb⟩⟩
        rcases Finset.mem_insert.mp hy with rfl | h
        · exact Or.inr rfl
        · exact Or.inl (Finset.mem_singleton.mp h).symm
      exact ⟨x, hxD, y, hyD, hxy, hy_in⟩
    rcases exists_lift_card_c11_eq_four hbr hcubic hcyc6 hrf3 h5 hZ3 hmatch hD6
        φ₀ hφ₀ hZφ₀ hall_D with ⟨φ, hφ, hZφ, hc10_1, hc01_1, hc11_4⟩
    have hmatch_φ : ∀ w : V, (incidentEdges G w ∩ zeroEdges φ).card ≤ 1 := by rwa [hZφ]
    have hD6_φ : (edgeEndpoints G (zeroEdges φ)).card = 6 := by rwa [hZφ]
    have hmin_φ : (zeroEdges φ).card = flowResistance G := by rw [hZφ, hZ3, hrf3]
    -- Exact oddness invariants (`weakOddness G = 4` and `6 ≤ oddness G`).
    rcases hall_D φ hφ hZφ (1, 0) (0, 1) c10_ne_0 c01_ne_0 c10_ne_c01 with
      ⟨x₀, hx₀D, y₀, hy₀D, hxy₀, hy₀_in⟩
    have hx₀D' : x₀ ∈ edgeEndpoints G (zeroEdges φ) := by rwa [hZφ]
    have hy₀D' : y₀ ∈ edgeEndpoints G (zeroEdges φ) := by rwa [hZφ]
    have hwo_le4 : weakOddness G ≤ 4 :=
      weakOddness_le_four_of_threeMatching_kempeJoin hcubic hφ hD6_φ.le
        c10_ne_0 c01_ne_0 c10_ne_c01 hx₀D' hy₀D' hxy₀ hy₀_in
    have hwo_ge4 : 4 ≤ weakOddness G := four_le_weakOddness_of_not_fiveFlow hbr hcubic h5
    have hwo_eq4 : weakOddness G = 4 := le_antisymm hwo_le4 hwo_ge4
    have hodd_gt4 : ¬ (oddness G ≤ 4) := fun hle4 =>
      h5 (hasNowhereZeroIntFlow_five_of_cyclicallySixConnected_oddness_le_four hbr hcubic hcyc6 hle4)
    rcases even_oddness_of_isLooplessCubic hcubic with ⟨ko, hko⟩
    have hodd_ge6 : 6 ≤ oddness G := by omega
    -- Extract singleton partner vertices `u₁` and `u₂`.
    rcases Finset.card_eq_one.mp hc10_1 with ⟨u₁, hp10_eq⟩
    rcases Finset.card_eq_one.mp hc01_1 with ⟨u₂, hp01_eq⟩
    have hu₁_p10 : u₁ ∈ partnerVerts G φ (1, 0) := by rw [hp10_eq]; simp
    have hu₂_p01 : u₂ ∈ partnerVerts G φ (0, 1) := by rw [hp01_eq]; simp
    have hu₁_D : u₁ ∈ edgeEndpoints G (zeroEdges φ) := (Finset.mem_filter.mp hu₁_p10).1
    have hu₂_D : u₂ ∈ edgeEndpoints G (zeroEdges φ) := (Finset.mem_filter.mp hu₂_p01).1
    have hu12_ne : u₁ ≠ u₂ := fun heq =>
      Finset.disjoint_left.mp
        (partnerVerts_disjoint_of_ne hcubic hφ hmatch_φ c10_ne_0 c01_ne_0 c10_ne_c01)
        hu₁_p10 (heq ▸ hu₂_p01)
    -- Every `z ∈ D` lies in `{u₁} ∪ {u₂} ∪ partnerVerts G φ (1, 1)`.
    have hD_cover : ∀ z ∈ edgeEndpoints G (zeroEdges φ),
        z = u₁ ∨ z = u₂ ∨ z ∈ partnerVerts G φ (1, 1) := by
      intro z hzD
      rcases exists_hasPartnerColor_of_zeroDeg_eq_one hcubic hφ
          (zeroDeg_eq_one_of_mem_matching hmatch_φ hzD) with ⟨cz, hcz, _⟩
      have hcz_cases : cz = (1, 0) ∨ cz = (0, 1) ∨ cz = (1, 1) := by
        rcases cz with ⟨x, y⟩
        fin_cases x <;> fin_cases y
        · exact False.elim (hcz.1 rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
      rcases hcz_cases with rfl | rfl | rfl
      · have hm : z ∈ partnerVerts G φ (1, 0) := (mem_partnerVerts_iff c10_ne_0 z).mpr ⟨hzD, hcz⟩
        rw [hp10_eq, Finset.mem_singleton] at hm; exact Or.inl hm
      · have hm : z ∈ partnerVerts G φ (0, 1) := (mem_partnerVerts_iff c01_ne_0 z).mpr ⟨hzD, hcz⟩
        rw [hp01_eq, Finset.mem_singleton] at hm; exact Or.inr (Or.inl hm)
      · exact Or.inr (Or.inr ((mem_partnerVerts_iff c11_ne_0 z).mpr ⟨hzD, hcz⟩))
    -- Unique `((1, 0), (0, 1))`-cross-join `{u₁, u₂}`.
    have hu₂_in_u₁ : u₂ ∈ compOf G (kempeEdges φ (1, 0) (0, 1)) u₁ := by
      have hno_c11 : ∀ p q : V, p ∈ edgeEndpoints G (zeroEdges φ) →
          q ∈ edgeEndpoints G (zeroEdges φ) → p ≠ q →
          q ∈ compOf G (kempeEdges φ (1, 0) (0, 1)) p →
          p ∉ partnerVerts G φ (1, 1) ∧ q ∉ partnerVerts G φ (1, 1) := by
        intro p q _ _ hpq hqp
        refine ⟨fun hp11 => ?_, fun hq11 => ?_⟩
        · have hs := compOf_kempeEdges_eq_singleton_of_mem_third_partnerVerts
            hcubic hφ hmatch_φ c10_ne_0 c01_ne_0 c11_ne_0 c10_ne_c11 c01_ne_c11 hp11
          rw [hs, Finset.mem_singleton] at hqp; exact hpq hqp.symm
        · have hsymm : p ∈ compOf G (kempeEdges φ (1, 0) (0, 1)) q := by
            rw [compOf_eq_of_mem G _ hqp]; exact mem_compOf_self G _ p
          have hs := compOf_kempeEdges_eq_singleton_of_mem_third_partnerVerts
            hcubic hφ hmatch_φ c10_ne_0 c01_ne_0 c11_ne_0 c10_ne_c11 c01_ne_c11 hq11
          rw [hs, Finset.mem_singleton] at hsymm; exact hpq hsymm
      rcases hno_c11 x₀ y₀ hx₀D' hy₀D' hxy₀ hy₀_in with ⟨hx_not11, hy_not11⟩
      have hx_12 : x₀ = u₁ ∨ x₀ = u₂ := by
        rcases hD_cover x₀ hx₀D' with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact False.elim (hx_not11 h)
      have hy_12 : y₀ = u₁ ∨ y₀ = u₂ := by
        rcases hD_cover y₀ hy₀D' with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact False.elim (hy_not11 h)
      rcases hx_12 with hx | hx <;> rcases hy_12 with hy | hy
      · exact False.elim (hxy₀ (hx.trans hy.symm))
      · rw [← hx, ← hy]; exact hy₀_in
      · have hy' : x₀ ∈ compOf G (kempeEdges φ (1, 0) (0, 1)) y₀ := by
          rw [compOf_eq_of_mem G _ hy₀_in]; exact mem_compOf_self G _ x₀
        rwa [hx, hy] at hy'
      · exact False.elim (hxy₀ (hx.trans hy.symm))
    have hcross_eq :
        compOf G (kempeEdges φ (1, 0) (0, 1)) u₁ ∩ edgeEndpoints G (zeroEdges f) = {u₁, u₂} := by
      rw [← hZφ]
      ext z
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hz_in, hzD⟩
        rcases hD_cover z hzD with rfl | rfl | hz11
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exfalso
          have hu₁_in_z : u₁ ∈ compOf G (kempeEdges φ (1, 0) (0, 1)) z := by
            rw [compOf_eq_of_mem G _ hz_in]; exact mem_compOf_self G _ u₁
          have hs := compOf_kempeEdges_eq_singleton_of_mem_third_partnerVerts
            hcubic hφ hmatch_φ c10_ne_0 c01_ne_0 c11_ne_0 c10_ne_c11 c01_ne_c11 hz11
          rw [hs, Finset.mem_singleton] at hu₁_in_z
          exact Finset.disjoint_left.mp
            (partnerVerts_disjoint_of_ne hcubic hφ hmatch_φ c10_ne_0 c11_ne_0 c10_ne_c11)
            hu₁_p10 (hu₁_in_z ▸ hz11)
      · rintro (hz | hz)
        · rw [hz]; exact ⟨mem_compOf_self G _ u₁, hu₁_D⟩
        · rw [hz]; exact ⟨hu₂_in_u₁, hu₂_D⟩
    -- Extract the three distinct zero edges `e₁, e₂, e₃` and endpoints `(u₁, v₁), (u₂, v₂), (u₃, v₃)`.
    have hex_ep : ∀ u ∈ edgeEndpoints G (zeroEdges φ),
        ∃ (e₀ : E) (v : V),
          e₀ ∈ zeroEdges φ ∧ incidentEdges G u ∩ zeroEdges φ = {e₀} ∧
          ({G.src e₀, G.dst e₀} : Finset V) = {u, v} ∧ u ≠ v := by
      intro u hu
      rcases (mem_edgeEndpoints_iff G (zeroEdges φ) u).mp hu with ⟨e₀, he₀_mem⟩
      have heq : incidentEdges G u ∩ zeroEdges φ = {e₀} :=
        (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr he₀_mem)
          (by simpa using hmatch_φ u)).symm
      rcases Finset.mem_inter.mp he₀_mem with ⟨hu_inc, he₀_Z⟩
      rcases (Finset.mem_filter.mp hu_inc).2 with hdst | hsrc
      · refine ⟨e₀, G.src e₀, he₀_Z, heq, ?_, fun h => hcubic.1 e₀ (h.symm.trans hdst.symm)⟩
        rw [hdst, Finset.pair_comm]
      · exact ⟨e₀, G.dst e₀, he₀_Z, heq, by rw [hsrc], fun h => hcubic.1 e₀ (hsrc.trans h)⟩
    rcases hex_ep u₁ hu₁_D with ⟨e₁, v₁, he₁_Z, _, hep₁, hu1_ne_v1⟩
    rcases hex_ep u₂ hu₂_D with ⟨e₂, v₂, he₂_Z, _, hep₂, hu2_ne_v2⟩
    have he12_ne : e₁ ≠ e₂ := by
      rintro rfl
      have hu₂_ep : u₂ ∈ ({u₁, v₁} : Finset V) := by
        rw [← hep₁]; rw [hep₂]; simp
      have hu₂_eq_v₁ : u₂ = v₁ := by
        rcases Finset.mem_insert.mp hu₂_ep with h | h
        · exact False.elim (hu12_ne h.symm)
        · exact Finset.mem_singleton.mp h
      subst hu₂_eq_v₁
      exact not_mem_kempeComp_of_mem_zeroEdges_of_minimal hφ hmin_φ he₁_Z hep₁
        c10_ne_0 c01_ne_0 c10_ne_c01 hu₂_in_u₁
    have hZ_rem1 : (zeroEdges f \ {e₁, e₂}).card = 1 := by
      have hsub12 : ({e₁, e₂} : Finset E) ⊆ zeroEdges f := by
        rw [← hZφ]
        exact Finset.insert_subset_iff.mpr ⟨he₁_Z, Finset.singleton_subset_iff.mpr he₂_Z⟩
      have hcard_sd := Finset.card_sdiff_add_card_eq_card hsub12
      rw [Finset.card_pair he12_ne, hZ3] at hcard_sd
      omega
    rcases Finset.card_eq_one.mp hZ_rem1 with ⟨e₃, he₃_sd⟩
    have he₃_mem_sd : e₃ ∈ zeroEdges f \ {e₁, e₂} := by rw [he₃_sd]; simp
    have he₃_Zf : e₃ ∈ zeroEdges f := (Finset.mem_sdiff.mp he₃_mem_sd).1
    have he₃_Z : e₃ ∈ zeroEdges φ := by rwa [hZφ]
    have he₃_not12 : e₃ ∉ ({e₁, e₂} : Finset E) := (Finset.mem_sdiff.mp he₃_mem_sd).2
    have he13_ne : e₁ ≠ e₃ := fun h => he₃_not12 (by simp [h])
    have he23_ne : e₂ ≠ e₃ := fun h => he₃_not12 (by simp [h])
    have hZf_eq : zeroEdges f = {e₁, e₂, e₃} := by
      ext e
      by_cases he12 : e ∈ ({e₁, e₂} : Finset E)
      · rcases Finset.mem_insert.mp he12 with rfl | h
        · simp [hZφ ▸ he₁_Z]
        · rw [Finset.mem_singleton.mp h]; simp [hZφ ▸ he₂_Z]
      · have hiff : e ∈ zeroEdges f \ {e₁, e₂} ↔ e = e₃ := by
          rw [he₃_sd, Finset.mem_singleton]
        rw [Finset.mem_sdiff] at hiff
        simp only [Finset.mem_insert, Finset.mem_singleton] at he12 ⊢
        push Not at he12
        refine ⟨fun he => Or.inr (Or.inr (hiff.mp ⟨he, by simp [he12]⟩)), ?_⟩
        rintro (rfl | rfl | rfl)
        · exact False.elim (he12.1 rfl)
        · exact False.elim (he12.2 rfl)
        · exact he₃_Zf
    let u₃ := G.src e₃
    let v₃ := G.dst e₃
    have hep₃ : ({G.src e₃, G.dst e₃} : Finset V) = {u₃, v₃} := rfl
    -- Pairwise disjointness of endpoints of distinct zero edges in a matching.
    have hep_disj : ∀ {ea eb : E}, ea ∈ zeroEdges φ → eb ∈ zeroEdges φ → ea ≠ eb →
        Disjoint ({G.src ea, G.dst ea} : Finset V) ({G.src eb, G.dst eb} : Finset V) := by
      intro ea eb hea heb hne
      rw [Finset.disjoint_left]
      intro w hwa hwb
      have hinc_a : ea ∈ incidentEdges G w ∩ zeroEdges φ := by
        refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hea⟩
        rcases Finset.mem_insert.mp hwa with rfl | h
        · exact Or.inr rfl
        · exact Or.inl (Finset.mem_singleton.mp h).symm
      have hinc_b : eb ∈ incidentEdges G w ∩ zeroEdges φ := by
        refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, heb⟩
        rcases Finset.mem_insert.mp hwb with rfl | h
        · exact Or.inr rfl
        · exact Or.inl (Finset.mem_singleton.mp h).symm
      have h2 := (Finset.card_pair hne).symm.trans_le
        (Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hinc_a, Finset.singleton_subset_iff.mpr hinc_b⟩))
      have h1 := hmatch_φ w
      omega
    have hd12 := hep_disj he₁_Z he₂_Z he12_ne
    have hd13 := hep_disj he₁_Z he₃_Z he13_ne
    have hd23 := hep_disj he₂_Z he₃_Z he23_ne
    rw [hep₁, hep₂] at hd12
    rw [hep₁, hep₃] at hd13
    rw [hep₂, hep₃] at hd23
    have in_D_of_ep : ∀ {e₀ : E} {w : V}, e₀ ∈ zeroEdges φ →
        w ∈ ({G.src e₀, G.dst e₀} : Finset V) → w ∈ edgeEndpoints G (zeroEdges φ) := by
      intro e₀ w he₀ hw
      rw [mem_edgeEndpoints_iff]
      refine ⟨e₀, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, he₀⟩⟩
      rcases Finset.mem_insert.mp hw with rfl | h
      · exact Or.inr rfl
      · exact Or.inl (Finset.mem_singleton.mp h).symm
    have in_c11_of_ne : ∀ {w : V}, w ∈ edgeEndpoints G (zeroEdges φ) →
        w ≠ u₁ → w ≠ u₂ → w ∈ partnerVerts G φ (1, 1) := by
      intro w hw h1 h2
      rcases hD_cover w hw with rfl | rfl | h11
      · exact False.elim (h1 rfl)
      · exact False.elim (h2 rfl)
      · exact h11
    have hne_disj : ∀ {A B : Finset V} {x y : V}, Disjoint A B → x ∈ A → y ∈ B → x ≠ y :=
      fun hd hx hy h => Finset.disjoint_left.mp hd hx (h ▸ hy)
    have hv₁_c11 : v₁ ∈ partnerVerts G φ (1, 1) :=
      in_c11_of_ne (in_D_of_ep he₁_Z (by rw [hep₁]; simp)) hu1_ne_v1.symm
        (hne_disj hd12 (by simp) (by simp))
    have hv₂_c11 : v₂ ∈ partnerVerts G φ (1, 1) :=
      in_c11_of_ne (in_D_of_ep he₂_Z (by rw [hep₂]; simp))
        (hne_disj hd12.symm (by simp) (by simp)) hu2_ne_v2.symm
    have hu₃_c11 : u₃ ∈ partnerVerts G φ (1, 1) :=
      in_c11_of_ne (in_D_of_ep he₃_Z (by rw [hep₃]; simp))
        (hne_disj hd13.symm (by simp) (by simp))
        (hne_disj hd23.symm (by simp) (by simp))
    have hv₃_c11 : v₃ ∈ partnerVerts G φ (1, 1) :=
      in_c11_of_ne (in_D_of_ep he₃_Z (by rw [hep₃]; simp))
        (hne_disj hd13.symm (by simp) (by simp))
        (hne_disj hd23.symm (by simp) (by simp))
    have hp11_eq : partnerVerts G φ (1, 1) = {v₁, v₂, u₃, v₃} := by
      apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl
        · exact hv₁_c11
        · exact hv₂_c11
        · exact hu₃_c11
        · exact hv₃_c11
      · have h1 : v₁ ∉ ({v₂, u₃, v₃} : Finset V) := by
          have h12' : v₁ ≠ v₂ := hne_disj hd12 (by simp) (by simp)
          have h13' : v₁ ≠ u₃ := hne_disj hd13 (by simp) (by simp)
          have h13'' : v₁ ≠ v₃ := hne_disj hd13 (by simp) (by simp)
          simp [h12', h13', h13'']
        have h2 : v₂ ∉ ({u₃, v₃} : Finset V) := by
          have h23' : v₂ ≠ u₃ := hne_disj hd23 (by simp) (by simp)
          have h23'' : v₂ ≠ v₃ := hne_disj hd23 (by simp) (by simp)
          simp [h23', h23'']
        have h3 : u₃ ≠ v₃ := hcubic.1 e₃
        rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
          Finset.card_pair h3, hc11_4]
    have hpos_swap : ∀ ψ : E → ZMod 2 × ZMod 2,
        IsCirculation G ψ → zeroEdges ψ = zeroEdges φ →
        ∀ col : ZMod 2 × ZMod 2, col ≠ 0 → 1 ≤ (partnerVerts G ψ col).card := by
      intro ψ hψ hZψ col hcol
      have hZψ_f : zeroEdges ψ = zeroEdges f := hZψ.trans hZφ
      have hmψ : ∀ w : V, (incidentEdges G w ∩ zeroEdges ψ).card ≤ 1 := by rwa [hZψ_f]
      have hDψ : (edgeEndpoints G (zeroEdges ψ)).card = 6 := by rwa [hZψ_f]
      exact card_partnerVerts_pos_of_allPairsJoin hbr hcubic hcyc6 h5 hψ hmψ hDψ
        (fun c₁ c₂ h1 h2 h12 => by rw [hZψ_f]; exact hall_D ψ hψ hZψ_f c₁ c₂ h1 h2 h12) hcol
    have hc11_add_10 : ((1, 1) : ZMod 2 × ZMod 2) + (1, 0) = (0, 1) := by decide
    have hc11_add_01 : ((1, 1) : ZMod 2 × ZMod 2) + (0, 1) = (1, 0) := by decide
    have harms_10 := isolated_pair_arms_of_singleton_partner hbr hcubic hcyc6 h5 hφ hmin_φ
      hmatch_φ hD6_φ hpos_swap c10_ne_0 c11_ne_0 c10_ne_c11
      hc11_add_10 he₁_Z he₃_Z he13_ne hep₁ hep₃ hp10_eq hv₁_c11 hu₃_c11 hv₃_c11
    have harms_01 := isolated_pair_arms_of_singleton_partner hbr hcubic hcyc6 h5 hφ hmin_φ
      hmatch_φ hD6_φ hpos_swap c01_ne_0 c11_ne_0 c01_ne_c11
      hc11_add_01 he₂_Z he₃_Z he23_ne hep₂ hep₃ hp01_eq hv₂_c11 hu₃_c11 hv₃_c11
    rw [hZφ] at harms_10 harms_01
    exact ⟨hwo_eq4, hodd_ge6, φ, e₁, e₂, e₃, u₁, v₁, u₂, v₂, u₃, v₃,
      hφ, hZφ, hZf_eq, he12_ne, he13_ne, he23_ne, hep₁, hep₂, hep₃,
      hp10_eq, hp01_eq, hp11_eq, hcross_eq, harms_10, harms_01⟩

end TruthMines.TutteFiveFlowConjecture
