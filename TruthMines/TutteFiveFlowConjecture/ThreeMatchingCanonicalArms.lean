import TruthMines.TutteFiveFlowConjecture.CubicThreeMatchingArms
import TruthMines.TutteFiveFlowConjecture.ThreeMatchingKempePartitions

/-!
# Universal `(1, 1, 4)` Triality and Dual Monochromatic `≥ 7`-Cut Arms in the Cross-Joined `3 K_2` Branch (`r_f = 3`)

Establishes the **Universal `(1, 1, 4)` Triality Theorem** on the all-pairs Kempe-cross-joined
`3 K_2`-matching branch (`Branch 4`) of `cyclicallySixConnected_flowResistance_three_master_classification`:

- `IsCanonicalCrossJoinArms G f ea eb ec`:
  packages a canonical `(1, 1, 4)` zero-set-preserving Klein-four circulation `φ` for an ordered
  triple `(ea, eb, ec)` of distinct zero edges (`zeroEdges φ = zeroEdges f = {ea, eb, ec}`),
  having singleton partner classes `partnerVerts G φ (1, 0) = {ua}` (on `ea`),
  `partnerVerts G φ (0, 1) = {ub}` (on `eb`), `4`-element partner class
  `partnerVerts G φ (1, 1) = {va, vb, uc, vc}` (containing both endpoints of `ec`), unique
  `((1, 0), (0, 1))`-cross-join `{ua, ub}`, two disjoint `≥ 7`-cut `(0, 1)`-monochromatic
  `((1, 0), (1, 1))`-arms, and two disjoint `≥ 7`-cut `(1, 0)`-monochromatic
  `((0, 1), (1, 1))`-arms.
- `exists_canonical_four_one_one_arms_of_allPairsCrossJoin`:
  on any cyclically `6`-edge-connected bridgeless loopless cubic multigraph `G` with
  `flowResistance G = 3`, if a `3 K_2`-matching minimal `4`-flow `f` (`|Z(f)| = 3`,
  `|V(Z(f))| = 6`) satisfies the all-pairs Kempe cross-join condition across all Klein-four lifts,
  then **either** `HasNowhereZeroIntFlow G 5`, **or** `weakOddness G = 4 ∧ 6 ≤ oddness G` and
  `zeroEdges f = {e₁, e₂, e₃}` simultaneously admits **all three** cyclic canonical `(1, 1, 4)`
  cross-joined Klein-four circulations (`IsCanonicalCrossJoinArms G f e₁ e₂ e₃`,
  `IsCanonicalCrossJoinArms G f e₂ e₃ e₁`, and `IsCanonicalCrossJoinArms G f e₃ e₁ e₂`).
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

private lemma kleinSwap_comm_local :
    ∀ a b x : ZMod 2 × ZMod 2, kleinSwap a b x = kleinSwap b a x := by
  decide

private lemma kleinSwap_eq_other_iff_local :
    ∀ a c b x : ZMod 2 × ZMod 2, b ≠ a → b ≠ c → (kleinSwap a c x = b ↔ x = b) := by
  decide

private lemma kempeSwapComponent_comm_local
    {V E : Type} [Fintype V] [Fintype E]
    (G : OrientedGraph V E) (φ : E → ZMod 2 × ZMod 2)
    (a c : ZMod 2 × ZMod 2) (u : V) :
    kempeSwapComponent G φ a c u = kempeSwapComponent G φ c a u := by
  classical
  funext e
  have hdef : ∀ (p q : ZMod 2 × ZMod 2),
      kempeSwapComponent G φ p q u e =
        if e ∈ kempeEdges φ p q ∧ G.src e ∈ compOf G (kempeEdges φ p q) u then
          kleinSwap p q (φ e)
        else φ e := by
    intro p q
    simp [kempeSwapComponent]
  simp only [hdef, kempeEdges_symm_local φ a c, kleinSwap_comm_local a c (φ e)]

private lemma partnerVerts_kempeSwapComponent_left_local
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    (hmatch : ∀ w : V, (incidentEdges G w ∩ zeroEdges φ).card ≤ 1)
    {a c : ZMod 2 × ZMod 2} (ha : a ≠ 0) (hc : c ≠ 0) (u : V) :
    let K := compOf G (kempeEdges φ a c) u
    partnerVerts G (kempeSwapComponent G φ a c u) a =
      (partnerVerts G φ a \ K) ∪ (partnerVerts G φ c ∩ K) := by
  intro K
  rw [kempeSwapComponent_comm_local G φ a c u,
    partnerVerts_kempeSwapComponent_right hcubic hφ hmatch hc ha u,
    kempeEdges_symm_local φ c a]

private lemma partnerVerts_kempeSwapComponent_other_local
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (φ : E → ZMod 2 × ZMod 2)
    {a c b : ZMod 2 × ZMod 2} (ha : a ≠ 0) (hc : c ≠ 0)
    (hba : b ≠ a) (hbc : b ≠ c) (u : V) :
    partnerVerts G (kempeSwapComponent G φ a c u) b = partnerVerts G φ b := by
  have hZ : zeroEdges (kempeSwapComponent G φ a c u) = zeroEdges φ :=
    zeroEdges_kempeSwapComponent G φ ha hc u
  have hcol : colorEdges (kempeSwapComponent G φ a c u) b = colorEdges φ b := by
    classical
    ext e
    simp only [colorEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    have hdef : kempeSwapComponent G φ a c u e =
        if e ∈ kempeEdges φ a c ∧ G.src e ∈ compOf G (kempeEdges φ a c) u then
          kleinSwap a c (φ e)
        else φ e := by
      dsimp [kempeSwapComponent]
      by_cases h : e ∈ kempeEdges φ a c ∧ G.src e ∈ compOf G (kempeEdges φ a c) u <;> simp [h]
    rw [hdef]
    split_ifs
    · exact kleinSwap_eq_other_iff_local a c b (φ e) hba hbc
    · rfl
  simp only [partnerVerts, hZ, hcol]

/-- Canonical `(1, 1, 4)` cross-joined Klein-four lift of `f` for an ordered triple `(ea, eb, ec)`
of zero edges: `ea` and `eb` carry the singleton `(1, 0)` and `(0, 1)` partner endpoints `{ua}` and
`{ub}` linked by the unique `((1, 0), (0, 1))`-cross-join, while `ec` has both endpoints in the
`4`-element `(1, 1)` partner class `{va, vb, uc, vc}` together with two disjoint `≥ 7`-cut
`(0, 1)`-monochromatic `((1, 0), (1, 1))`-arms and two disjoint `≥ 7`-cut `(1, 0)`-monochromatic
`((0, 1), (1, 1))`-arms. -/
def IsCanonicalCrossJoinArms
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (f : E → ℤ) (ea eb ec : E) : Prop :=
  ∃ (φ : E → ZMod 2 × ZMod 2) (ua va ub vb uc vc : V),
    IsCirculation G φ ∧
    zeroEdges φ = zeroEdges f ∧
    ({G.src ea, G.dst ea} : Finset V) = {ua, va} ∧
    ({G.src eb, G.dst eb} : Finset V) = {ub, vb} ∧
    ({G.src ec, G.dst ec} : Finset V) = {uc, vc} ∧
    partnerVerts G φ (1, 0) = {ua} ∧
    partnerVerts G φ (0, 1) = {ub} ∧
    partnerVerts G φ (1, 1) = {va, vb, uc, vc} ∧
    compOf G (kempeEdges φ (1, 0) (0, 1)) ua ∩ edgeEndpoints G (zeroEdges f) = {ua, ub} ∧
    (∃ wc ∈ ({uc, vc} : Finset V),
      let K₁ := compOf G (kempeEdges φ (1, 0) (1, 1)) va
      let K₃ := compOf G (kempeEdges φ (1, 0) (1, 1)) wc
      Disjoint K₁ K₃ ∧
      K₁ ∩ edgeEndpoints G (zeroEdges f) = {va} ∧
      K₃ ∩ edgeEndpoints G (zeroEdges f) = {wc} ∧
      ContainsCycleIn G K₁ ∧ Odd K₁.card ∧ Odd (cutEdges G K₁).card ∧
      7 ≤ (cutEdges G K₁).card ∧ 6 ≤ (cutEdges G K₁ ∩ colorEdges φ (0, 1)).card ∧
      ea ∈ cutEdges G K₁ ∧ cutEdges G K₁ \ {ea} ⊆ colorEdges φ (0, 1) ∧
      ContainsCycleIn G K₃ ∧ Odd K₃.card ∧ Odd (cutEdges G K₃).card ∧
      7 ≤ (cutEdges G K₃).card ∧ 6 ≤ (cutEdges G K₃ ∩ colorEdges φ (0, 1)).card ∧
      ec ∈ cutEdges G K₃ ∧ cutEdges G K₃ \ {ec} ⊆ colorEdges φ (0, 1)) ∧
    (∃ wc' ∈ ({uc, vc} : Finset V),
      let K₂' := compOf G (kempeEdges φ (0, 1) (1, 1)) vb
      let K₃' := compOf G (kempeEdges φ (0, 1) (1, 1)) wc'
      Disjoint K₂' K₃' ∧
      K₂' ∩ edgeEndpoints G (zeroEdges f) = {vb} ∧
      K₃' ∩ edgeEndpoints G (zeroEdges f) = {wc'} ∧
      ContainsCycleIn G K₂' ∧ Odd K₂'.card ∧ Odd (cutEdges G K₂').card ∧
      7 ≤ (cutEdges G K₂').card ∧ 6 ≤ (cutEdges G K₂' ∩ colorEdges φ (1, 0)).card ∧
      eb ∈ cutEdges G K₂' ∧ cutEdges G K₂' \ {eb} ⊆ colorEdges φ (1, 0) ∧
      ContainsCycleIn G K₃' ∧ Odd K₃'.card ∧ Odd (cutEdges G K₃').card ∧
      7 ≤ (cutEdges G K₃').card ∧ 6 ≤ (cutEdges G K₃' ∩ colorEdges φ (1, 0)).card ∧
      ec ∈ cutEdges G K₃' ∧ cutEdges G K₃' \ {ec} ⊆ colorEdges φ (1, 0))

private lemma isCanonicalCrossJoinArms_of_c11_card_four
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G) (hcubic : IsLooplessCubic G)
    (hcyc6 : IsCyclicallyKEdgeConnected G 6) (hrf3 : flowResistance G = 3)
    (hno5 : ¬ HasNowhereZeroIntFlow G 5)
    {f : E → ℤ} (hZ3 : (zeroEdges f).card = 3)
    (hmatch : ∀ w : V, (incidentEdges G w ∩ zeroEdges f).card ≤ 1)
    (hD6 : (edgeEndpoints G (zeroEdges f)).card = 6)
    (hall_D : ∀ ψ : E → ZMod 2 × ZMod 2,
      IsCirculation G ψ → zeroEdges ψ = zeroEdges f →
      ∀ c₁ c₂ : ZMod 2 × ZMod 2, c₁ ≠ 0 → c₂ ≠ 0 → c₁ ≠ c₂ →
        ∃ x ∈ edgeEndpoints G (zeroEdges f),
          ∃ y ∈ edgeEndpoints G (zeroEdges f),
            x ≠ y ∧ y ∈ compOf G (kempeEdges ψ c₁ c₂) x)
    {ea eb ec : E} (hZf_eq : zeroEdges f = {ea, eb, ec})
    (hab : ea ≠ eb) (hac : ea ≠ ec) (hbc : eb ≠ ec)
    {ψ : E → ZMod 2 × ZMod 2} (hψ : IsCirculation G ψ) (hZψ : zeroEdges ψ = zeroEdges f)
    (hc10 : (partnerVerts G ψ (1, 0)).card = 1)
    (hc01 : (partnerVerts G ψ (0, 1)).card = 1)
    (hc11 : (partnerVerts G ψ (1, 1)).card = 4)
    (hec_sub : ({G.src ec, G.dst ec} : Finset V) ⊆ partnerVerts G ψ (1, 1)) :
    IsCanonicalCrossJoinArms G f ea eb ec := by
  have hm_ψ : ∀ w : V, (incidentEdges G w ∩ zeroEdges ψ).card ≤ 1 := by rwa [hZψ]
  have hmin_ψ : (zeroEdges ψ).card = flowResistance G := by rw [hZψ, hZ3, hrf3]
  rcases Finset.card_eq_one.mp hc10 with ⟨xa, hxa_eq⟩
  rcases Finset.card_eq_one.mp hc01 with ⟨xb, hxb_eq⟩
  have hxa_p10 : xa ∈ partnerVerts G ψ (1, 0) := by rw [hxa_eq]; simp
  have hxb_p01 : xb ∈ partnerVerts G ψ (0, 1) := by rw [hxb_eq]; simp
  have hxa_D : xa ∈ edgeEndpoints G (zeroEdges ψ) := (Finset.mem_filter.mp hxa_p10).1
  have hxb_D : xb ∈ edgeEndpoints G (zeroEdges ψ) := (Finset.mem_filter.mp hxb_p01).1
  have hxab_ne : xa ≠ xb := fun heq =>
    Finset.disjoint_left.mp
      (partnerVerts_disjoint_of_ne hcubic hψ hm_ψ c10_ne_0 c01_ne_0 c10_ne_c01)
      hxa_p10 (heq ▸ hxb_p01)
  have hD_cover_ψ : ∀ z ∈ edgeEndpoints G (zeroEdges ψ),
      z = xa ∨ z = xb ∨ z ∈ partnerVerts G ψ (1, 1) := by
    intro z hzD
    rcases exists_hasPartnerColor_of_zeroDeg_eq_one hcubic hψ
        (zeroDeg_eq_one_of_mem_matching hm_ψ hzD) with ⟨cz, hcz, _⟩
    have hcz_cases : cz = (1, 0) ∨ cz = (0, 1) ∨ cz = (1, 1) := by
      rcases cz with ⟨x, y⟩
      fin_cases x <;> fin_cases y
      · exact False.elim (hcz.1 rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
    rcases hcz_cases with rfl | rfl | rfl
    · have hm : z ∈ partnerVerts G ψ (1, 0) := (mem_partnerVerts_iff c10_ne_0 z).mpr ⟨hzD, hcz⟩
      rw [hxa_eq, Finset.mem_singleton] at hm; exact Or.inl hm
    · have hm : z ∈ partnerVerts G ψ (0, 1) := (mem_partnerVerts_iff c01_ne_0 z).mpr ⟨hzD, hcz⟩
      rw [hxb_eq, Finset.mem_singleton] at hm; exact Or.inr (Or.inl hm)
    · exact Or.inr (Or.inr ((mem_partnerVerts_iff c11_ne_0 z).mpr ⟨hzD, hcz⟩))
  rcases hall_D ψ hψ hZψ (1, 0) (0, 1) c10_ne_0 c01_ne_0 c10_ne_c01 with
    ⟨x₀, hx₀D, y₀, hy₀D, hxy₀, hy₀_in⟩
  have hx₀D' : x₀ ∈ edgeEndpoints G (zeroEdges ψ) := by rwa [hZψ]
  have hy₀D' : y₀ ∈ edgeEndpoints G (zeroEdges ψ) := by rwa [hZψ]
  have hxb_in_xa : xb ∈ compOf G (kempeEdges ψ (1, 0) (0, 1)) xa := by
    have hx_not11 : x₀ ∉ partnerVerts G ψ (1, 1) := by
      intro hp11
      have hs := compOf_kempeEdges_eq_singleton_of_mem_third_partnerVerts
        hcubic hψ hm_ψ c10_ne_0 c01_ne_0 c11_ne_0 c10_ne_c11 c01_ne_c11 hp11
      rw [hs, Finset.mem_singleton] at hy₀_in; exact hxy₀ hy₀_in.symm
    have hy_not11 : y₀ ∉ partnerVerts G ψ (1, 1) := by
      intro hq11
      have hsymm : x₀ ∈ compOf G (kempeEdges ψ (1, 0) (0, 1)) y₀ := by
        rw [compOf_eq_of_mem G _ hy₀_in]; exact mem_compOf_self G _ x₀
      have hs := compOf_kempeEdges_eq_singleton_of_mem_third_partnerVerts
        hcubic hψ hm_ψ c10_ne_0 c01_ne_0 c11_ne_0 c10_ne_c11 c01_ne_c11 hq11
      rw [hs, Finset.mem_singleton] at hsymm; exact hxy₀ hsymm
    have hx_12 : x₀ = xa ∨ x₀ = xb := by
      rcases hD_cover_ψ x₀ hx₀D' with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact False.elim (hx_not11 h)
    have hy_12 : y₀ = xa ∨ y₀ = xb := by
      rcases hD_cover_ψ y₀ hy₀D' with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact False.elim (hy_not11 h)
    rcases hx_12 with hx | hx <;> rcases hy_12 with hy | hy
    · exact False.elim (hxy₀ (hx.trans hy.symm))
    · rw [← hx, ← hy]; exact hy₀_in
    · have hy' : x₀ ∈ compOf G (kempeEdges ψ (1, 0) (0, 1)) y₀ := by
        rw [compOf_eq_of_mem G _ hy₀_in]; exact mem_compOf_self G _ x₀
      rwa [hx, hy] at hy'
    · exact False.elim (hxy₀ (hx.trans hy.symm))
  have mem_ab_of_not11 : ∀ w ∈ edgeEndpoints G (zeroEdges ψ),
      w ∉ partnerVerts G ψ (1, 1) →
      w ∈ ({G.src ea, G.dst ea} : Finset V) ∨ w ∈ ({G.src eb, G.dst eb} : Finset V) := by
    intro w hwD hnot11
    have hwDf : w ∈ edgeEndpoints G (zeroEdges f) := by rwa [← hZψ]
    rcases (mem_edgeEndpoints_iff G (zeroEdges f) w).mp hwDf with ⟨e₀, he₀_mem⟩
    rcases Finset.mem_inter.mp he₀_mem with ⟨hw_inc, he₀_Zf⟩
    have hw_ep : w ∈ ({G.src e₀, G.dst e₀} : Finset V) := by
      rcases (Finset.mem_filter.mp hw_inc).2 with hdst | hsrc
      · simp [hdst]
      · simp [hsrc]
    rw [hZf_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at he₀_Zf
    rcases he₀_Zf with rfl | rfl | rfl
    · exact Or.inl hw_ep
    · exact Or.inr hw_ep
    · exact False.elim (hnot11 (hec_sub hw_ep))
  have hxa_not11 : xa ∉ partnerVerts G ψ (1, 1) :=
    Finset.disjoint_left.mp
      (partnerVerts_disjoint_of_ne hcubic hψ hm_ψ c10_ne_0 c11_ne_0 c10_ne_c11) hxa_p10
  have hxb_not11 : xb ∉ partnerVerts G ψ (1, 1) :=
    Finset.disjoint_left.mp
      (partnerVerts_disjoint_of_ne hcubic hψ hm_ψ c01_ne_0 c11_ne_0 c01_ne_c11) hxb_p01
  have hea_Zψ : ea ∈ zeroEdges ψ := by rw [hZψ, hZf_eq]; simp
  have heb_Zψ : eb ∈ zeroEdges ψ := by rw [hZψ, hZf_eq]; simp
  have hec_Zψ : ec ∈ zeroEdges ψ := by rw [hZψ, hZf_eq]; simp
  have hnot_same_edge : ∀ e₀ ∈ zeroEdges ψ,
      ¬ (xa ∈ ({G.src e₀, G.dst e₀} : Finset V) ∧ xb ∈ ({G.src e₀, G.dst e₀} : Finset V)) := by
    intro e₀ he₀ ⟨ha_ep, hb_ep⟩
    have heq_ep : ({G.src e₀, G.dst e₀} : Finset V) = {xa, xb} := by
      apply (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨ha_ep, Finset.singleton_subset_iff.mpr hb_ep⟩) ?_).symm
      rw [Finset.card_pair hxab_ne]
      exact Finset.card_le_two
    exact not_mem_kempeComp_of_mem_zeroEdges_of_minimal hψ hmin_ψ he₀ heq_ep
      c10_ne_0 c01_ne_0 c10_ne_c01 hxb_in_xa
  -- Orient `(1, 0)` onto `ea` and `(0, 1)` onto `eb` (using `globalKleinSwap` if reversed).
  have hex_aligned : ∃ (φ : E → ZMod 2 × ZMod 2) (ua ub : V),
      IsCirculation G φ ∧ zeroEdges φ = zeroEdges f ∧
      ua ∈ ({G.src ea, G.dst ea} : Finset V) ∧
      ub ∈ ({G.src eb, G.dst eb} : Finset V) ∧
      partnerVerts G φ (1, 0) = {ua} ∧
      partnerVerts G φ (0, 1) = {ub} ∧
      (partnerVerts G φ (1, 1)).card = 4 ∧
      ({G.src ec, G.dst ec} : Finset V) ⊆ partnerVerts G φ (1, 1) := by
    rcases mem_ab_of_not11 xa hxa_D hxa_not11 with hxa_a | hxa_b <;>
      rcases mem_ab_of_not11 xb hxb_D hxb_not11 with hxb_a | hxb_b
    · exact False.elim (hnot_same_edge ea hea_Zψ ⟨hxa_a, hxb_a⟩)
    · exact ⟨ψ, xa, xb, hψ, hZψ, hxa_a, hxb_b, hxa_eq, hxb_eq, hc11, hec_sub⟩
    · let φ' := globalKleinSwap (1, 0) (0, 1) ψ
      have hφ' : IsCirculation G φ' := isCirculation_globalKleinSwap hψ c10_ne_0 c01_ne_0
      have hZφ' : zeroEdges φ' = zeroEdges f :=
        (zeroEdges_globalKleinSwap ψ c10_ne_0 c01_ne_0).trans hZψ
      have hp10' : partnerVerts G φ' (1, 0) = {xb} := by
        rw [partnerVerts_globalKleinSwap G ψ c10_ne_0 c01_ne_0 (1, 0)]
        have hs : kleinSwap (1, 0) (0, 1) (1, 0) = (0, 1) := by decide
        rw [hs, hxb_eq]
      have hp01' : partnerVerts G φ' (0, 1) = {xa} := by
        rw [partnerVerts_globalKleinSwap G ψ c10_ne_0 c01_ne_0 (0, 1)]
        have hs : kleinSwap (1, 0) (0, 1) (0, 1) = (1, 0) := by decide
        rw [hs, hxa_eq]
      have hp11' : partnerVerts G φ' (1, 1) = partnerVerts G ψ (1, 1) := by
        rw [partnerVerts_globalKleinSwap G ψ c10_ne_0 c01_ne_0 (1, 1)]
        have hs : kleinSwap (1, 0) (0, 1) (1, 1) = (1, 1) := by decide
        rw [hs]
      exact ⟨φ', xb, xa, hφ', hZφ', hxb_a, hxa_b, hp10', hp01',
        by rw [hp11', hc11], by rwa [hp11']⟩
    · exact False.elim (hnot_same_edge eb heb_Zψ ⟨hxa_b, hxb_b⟩)
  rcases hex_aligned with ⟨φ, ua, ub, hφ, hZφ, hua_ep, hub_ep, hp10_eq, hp01_eq, hc11_4, hec_sub'⟩
  have hm_φ : ∀ w : V, (incidentEdges G w ∩ zeroEdges φ).card ≤ 1 := by rwa [hZφ]
  have hD6_φ : (edgeEndpoints G (zeroEdges φ)).card = 6 := by rwa [hZφ]
  have hmin_φ : (zeroEdges φ).card = flowResistance G := by rw [hZφ, hZ3, hrf3]
  have hea_Z : ea ∈ zeroEdges φ := by rw [hZφ, hZf_eq]; simp
  have heb_Z : eb ∈ zeroEdges φ := by rw [hZφ, hZf_eq]; simp
  have hec_Z : ec ∈ zeroEdges φ := by rw [hZφ, hZf_eq]; simp
  have hua_p10 : ua ∈ partnerVerts G φ (1, 0) := by rw [hp10_eq]; simp
  have hub_p01 : ub ∈ partnerVerts G φ (0, 1) := by rw [hp01_eq]; simp
  have hua_D : ua ∈ edgeEndpoints G (zeroEdges φ) := (Finset.mem_filter.mp hua_p10).1
  have hub_D : ub ∈ edgeEndpoints G (zeroEdges φ) := (Finset.mem_filter.mp hub_p01).1
  have huab_ne : ua ≠ ub := fun heq =>
    Finset.disjoint_left.mp
      (partnerVerts_disjoint_of_ne hcubic hφ hm_φ c10_ne_0 c01_ne_0 c10_ne_c01)
      hua_p10 (heq ▸ hub_p01)
  have hD_cover : ∀ z ∈ edgeEndpoints G (zeroEdges φ),
      z = ua ∨ z = ub ∨ z ∈ partnerVerts G φ (1, 1) := by
    intro z hzD
    rcases exists_hasPartnerColor_of_zeroDeg_eq_one hcubic hφ
        (zeroDeg_eq_one_of_mem_matching hm_φ hzD) with ⟨cz, hcz, _⟩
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
  rcases hall_D φ hφ hZφ (1, 0) (0, 1) c10_ne_0 c01_ne_0 c10_ne_c01 with
    ⟨x₁, hx₁D, y₁, hy₁D, hxy₁, hy₁_in⟩
  have hx₁D' : x₁ ∈ edgeEndpoints G (zeroEdges φ) := by rwa [hZφ]
  have hy₁D' : y₁ ∈ edgeEndpoints G (zeroEdges φ) := by rwa [hZφ]
  have hub_in_ua : ub ∈ compOf G (kempeEdges φ (1, 0) (0, 1)) ua := by
    have hx_not11 : x₁ ∉ partnerVerts G φ (1, 1) := by
      intro hp11
      have hs := compOf_kempeEdges_eq_singleton_of_mem_third_partnerVerts
        hcubic hφ hm_φ c10_ne_0 c01_ne_0 c11_ne_0 c10_ne_c11 c01_ne_c11 hp11
      rw [hs, Finset.mem_singleton] at hy₁_in; exact hxy₁ hy₁_in.symm
    have hy_not11 : y₁ ∉ partnerVerts G φ (1, 1) := by
      intro hq11
      have hsymm : x₁ ∈ compOf G (kempeEdges φ (1, 0) (0, 1)) y₁ := by
        rw [compOf_eq_of_mem G _ hy₁_in]; exact mem_compOf_self G _ x₁
      have hs := compOf_kempeEdges_eq_singleton_of_mem_third_partnerVerts
        hcubic hφ hm_φ c10_ne_0 c01_ne_0 c11_ne_0 c10_ne_c11 c01_ne_c11 hq11
      rw [hs, Finset.mem_singleton] at hsymm; exact hxy₁ hsymm
    have hx_12 : x₁ = ua ∨ x₁ = ub := by
      rcases hD_cover x₁ hx₁D' with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact False.elim (hx_not11 h)
    have hy_12 : y₁ = ua ∨ y₁ = ub := by
      rcases hD_cover y₁ hy₁D' with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact False.elim (hy_not11 h)
    rcases hx_12 with hx | hx <;> rcases hy_12 with hy | hy
    · exact False.elim (hxy₁ (hx.trans hy.symm))
    · rw [← hx, ← hy]; exact hy₁_in
    · have hy' : x₁ ∈ compOf G (kempeEdges φ (1, 0) (0, 1)) y₁ := by
        rw [compOf_eq_of_mem G _ hy₁_in]; exact mem_compOf_self G _ x₁
      rwa [hx, hy] at hy'
    · exact False.elim (hxy₁ (hx.trans hy.symm))
  have hcross_eq :
      compOf G (kempeEdges φ (1, 0) (0, 1)) ua ∩ edgeEndpoints G (zeroEdges f) = {ua, ub} := by
    rw [← hZφ]
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hz_in, hzD⟩
      rcases hD_cover z hzD with rfl | rfl | hz11
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exfalso
        have hua_in_z : ua ∈ compOf G (kempeEdges φ (1, 0) (0, 1)) z := by
          rw [compOf_eq_of_mem G _ hz_in]; exact mem_compOf_self G _ ua
        have hs := compOf_kempeEdges_eq_singleton_of_mem_third_partnerVerts
          hcubic hφ hm_φ c10_ne_0 c01_ne_0 c11_ne_0 c10_ne_c11 c01_ne_c11 hz11
        rw [hs, Finset.mem_singleton] at hua_in_z
        exact Finset.disjoint_left.mp
          (partnerVerts_disjoint_of_ne hcubic hφ hm_φ c10_ne_0 c11_ne_0 c10_ne_c11)
          hua_p10 (hua_in_z ▸ hz11)
    · rintro (hz | hz)
      · rw [hz]; exact ⟨mem_compOf_self G _ ua, hua_D⟩
      · rw [hz]; exact ⟨hub_in_ua, hub_D⟩
  have hex_other : ∀ (e₀ : E) (u : V), u ∈ ({G.src e₀, G.dst e₀} : Finset V) →
      ∃ v : V, ({G.src e₀, G.dst e₀} : Finset V) = {u, v} ∧ u ≠ v := by
    intro e₀ u hu
    rcases Finset.mem_insert.mp hu with rfl | h
    · exact ⟨G.dst e₀, rfl, hcubic.1 e₀⟩
    · rw [Finset.mem_singleton.mp h]
      exact ⟨G.src e₀, Finset.pair_comm _ _, (hcubic.1 e₀).symm⟩
  rcases hex_other ea ua hua_ep with ⟨va, hep_a, hua_ne_va⟩
  rcases hex_other eb ub hub_ep with ⟨vb, hep_b, hub_ne_vb⟩
  let uc := G.src ec
  let vc := G.dst ec
  have hep_c : ({G.src ec, G.dst ec} : Finset V) = {uc, vc} := rfl
  have hep_disj : ∀ {e₁' e₂' : E}, e₁' ∈ zeroEdges φ → e₂' ∈ zeroEdges φ → e₁' ≠ e₂' →
      Disjoint ({G.src e₁', G.dst e₁'} : Finset V) ({G.src e₂', G.dst e₂'} : Finset V) := by
    intro e₁' e₂' h1 h2 hne
    rw [Finset.disjoint_left]
    intro w hwa hwb
    have hinc1 : e₁' ∈ incidentEdges G w ∩ zeroEdges φ := by
      refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, h1⟩
      rcases Finset.mem_insert.mp hwa with rfl | h
      · exact Or.inr rfl
      · exact Or.inl (Finset.mem_singleton.mp h).symm
    have hinc2 : e₂' ∈ incidentEdges G w ∩ zeroEdges φ := by
      refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, h2⟩
      rcases Finset.mem_insert.mp hwb with rfl | h
      · exact Or.inr rfl
      · exact Or.inl (Finset.mem_singleton.mp h).symm
    have h2' := (Finset.card_pair hne).symm.trans_le
      (Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hinc1, Finset.singleton_subset_iff.mpr hinc2⟩))
    have h1' := hm_φ w
    omega
  have hd_ab := hep_disj hea_Z heb_Z hab; rw [hep_a, hep_b] at hd_ab
  have hd_ac := hep_disj hea_Z hec_Z hac; rw [hep_a, hep_c] at hd_ac
  have hd_bc := hep_disj heb_Z hec_Z hbc; rw [hep_b, hep_c] at hd_bc
  have in_D_of_ep : ∀ {e₀ : E} {w : V}, e₀ ∈ zeroEdges φ →
      w ∈ ({G.src e₀, G.dst e₀} : Finset V) → w ∈ edgeEndpoints G (zeroEdges φ) := by
    intro e₀ w he₀ hw
    rw [mem_edgeEndpoints_iff]
    refine ⟨e₀, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, he₀⟩⟩
    rcases Finset.mem_insert.mp hw with rfl | h
    · exact Or.inr rfl
    · exact Or.inl (Finset.mem_singleton.mp h).symm
  have hne_disj : ∀ {A B : Finset V} {x y : V}, Disjoint A B → x ∈ A → y ∈ B → x ≠ y :=
    fun hd hx hy h => Finset.disjoint_left.mp hd hx (h ▸ hy)
  have in_c11_of_ne : ∀ {w : V}, w ∈ edgeEndpoints G (zeroEdges φ) →
      w ≠ ua → w ≠ ub → w ∈ partnerVerts G φ (1, 1) := by
    intro w hw h1 h2
    rcases hD_cover w hw with rfl | rfl | h11
    · exact False.elim (h1 rfl)
    · exact False.elim (h2 rfl)
    · exact h11
  have hva_c11 : va ∈ partnerVerts G φ (1, 1) :=
    in_c11_of_ne (in_D_of_ep hea_Z (by rw [hep_a]; simp)) hua_ne_va.symm
      (hne_disj hd_ab (by simp) (by simp))
  have hvb_c11 : vb ∈ partnerVerts G φ (1, 1) :=
    in_c11_of_ne (in_D_of_ep heb_Z (by rw [hep_b]; simp))
      (hne_disj hd_ab.symm (by simp) (by simp)) hub_ne_vb.symm
  have huc_c11 : uc ∈ partnerVerts G φ (1, 1) := hec_sub' (by simp [uc])
  have hvc_c11 : vc ∈ partnerVerts G φ (1, 1) := hec_sub' (by simp [vc])
  have hp11_eq : partnerVerts G φ (1, 1) = {va, vb, uc, vc} := by
    apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact hva_c11
      · exact hvb_c11
      · exact huc_c11
      · exact hvc_c11
    · have h1 : va ∉ ({vb, uc, vc} : Finset V) := by
        have h_ab : va ≠ vb := hne_disj hd_ab (by simp) (by simp)
        have h_ac1 : va ≠ uc := hne_disj hd_ac (by simp) (by simp)
        have h_ac2 : va ≠ vc := hne_disj hd_ac (by simp) (by simp)
        simp [h_ab, h_ac1, h_ac2]
      have h2 : vb ∉ ({uc, vc} : Finset V) := by
        have h_bc1 : vb ≠ uc := hne_disj hd_bc (by simp) (by simp)
        have h_bc2 : vb ≠ vc := hne_disj hd_bc (by simp) (by simp)
        simp [h_bc1, h_bc2]
      have h3 : uc ≠ vc := hcubic.1 ec
      rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
        Finset.card_pair h3, hc11_4]
  have hpos_swap : ∀ χ : E → ZMod 2 × ZMod 2,
      IsCirculation G χ → zeroEdges χ = zeroEdges φ →
      ∀ col : ZMod 2 × ZMod 2, col ≠ 0 → 1 ≤ (partnerVerts G χ col).card := by
    intro χ hχ hZχ col hcol
    have hZχ_f : zeroEdges χ = zeroEdges f := hZχ.trans hZφ
    have hmχ : ∀ w : V, (incidentEdges G w ∩ zeroEdges χ).card ≤ 1 := by rwa [hZχ_f]
    have hDχ : (edgeEndpoints G (zeroEdges χ)).card = 6 := by rwa [hZχ_f]
    exact card_partnerVerts_pos_of_allPairsJoin hbr hcubic hcyc6 hno5 hχ hmχ hDχ
      (fun c₁ c₂ h1 h2 h12 => by rw [hZχ_f]; exact hall_D χ hχ hZχ_f c₁ c₂ h1 h2 h12) hcol
  have hc11_add_10 : ((1, 1) : ZMod 2 × ZMod 2) + (1, 0) = (0, 1) := by decide
  have hc11_add_01 : ((1, 1) : ZMod 2 × ZMod 2) + (0, 1) = (1, 0) := by decide
  have harms_10 := isolated_pair_arms_of_singleton_partner hbr hcubic hcyc6 hno5 hφ hmin_φ
    hm_φ hD6_φ hpos_swap c10_ne_0 c11_ne_0 c10_ne_c11
    hc11_add_10 hea_Z hec_Z hac hep_a hep_c hp10_eq hva_c11 huc_c11 hvc_c11
  have harms_01 := isolated_pair_arms_of_singleton_partner hbr hcubic hcyc6 hno5 hφ hmin_φ
    hm_φ hD6_φ hpos_swap c01_ne_0 c11_ne_0 c01_ne_c11
    hc11_add_01 heb_Z hec_Z hbc hep_b hep_c hp01_eq hvb_c11 huc_c11 hvc_c11
  rw [hZφ] at harms_10 harms_01
  exact ⟨φ, ua, va, ub, vb, uc, vc, hφ, hZφ, hep_a, hep_b, hep_c,
    hp10_eq, hp01_eq, hp11_eq, hcross_eq, harms_10, harms_01⟩

/-- **Cyclic `(1, 1, 4)` Rotation Step (`(ea, eb, ec) → ea ⊆ partnerVerts _ (1, 1)`)**:
from a canonical `(1, 1, 4)` lift `φ` for `(ea, eb, ec)` (where `ea` carries the singleton `(1, 0)`
partner `{ua}`), either `1` swap (`((1, 0), (1, 1))` at `ua`) or `3` swaps (`((1, 0), (1, 1))` at
`ua`, followed by `((1, 0), (0, 1))` at `vb`, followed by an isolated `((0, 1), (1, 1))` arm on
`eb`) produces a `(1, 1, 4)` lift `ψ` whose `4`-element `(1, 1)` class contains both endpoints of
`ea`. -/
private lemma exists_lift_c11_card_four_with_first_edge
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G) (hcubic : IsLooplessCubic G)
    (hcyc6 : IsCyclicallyKEdgeConnected G 6) (hrf3 : flowResistance G = 3)
    (hno5 : ¬ HasNowhereZeroIntFlow G 5)
    {f : E → ℤ} (hZ3 : (zeroEdges f).card = 3)
    (hmatch : ∀ w : V, (incidentEdges G w ∩ zeroEdges f).card ≤ 1)
    (hD6 : (edgeEndpoints G (zeroEdges f)).card = 6)
    (hall_D : ∀ ψ : E → ZMod 2 × ZMod 2,
      IsCirculation G ψ → zeroEdges ψ = zeroEdges f →
      ∀ c₁ c₂ : ZMod 2 × ZMod 2, c₁ ≠ 0 → c₂ ≠ 0 → c₁ ≠ c₂ →
        ∃ x ∈ edgeEndpoints G (zeroEdges f),
          ∃ y ∈ edgeEndpoints G (zeroEdges f),
            x ≠ y ∧ y ∈ compOf G (kempeEdges ψ c₁ c₂) x)
    {ea eb ec : E} (hZf_eq : zeroEdges f = {ea, eb, ec})
    (_hab : ea ≠ eb) (hac : ea ≠ ec) (_hbc : eb ≠ ec)
    (hcan : IsCanonicalCrossJoinArms G f ea eb ec) :
    ∃ ψ : E → ZMod 2 × ZMod 2,
      IsCirculation G ψ ∧
      zeroEdges ψ = zeroEdges f ∧
      (partnerVerts G ψ (1, 0)).card = 1 ∧
      (partnerVerts G ψ (0, 1)).card = 1 ∧
      (partnerVerts G ψ (1, 1)).card = 4 ∧
      ({G.src ea, G.dst ea} : Finset V) ⊆ partnerVerts G ψ (1, 1) := by
  have hpos_of : ∀ (χ : E → ZMod 2 × ZMod 2),
      IsCirculation G χ → zeroEdges χ = zeroEdges f →
      ∀ col : ZMod 2 × ZMod 2, col ≠ 0 → 1 ≤ (partnerVerts G χ col).card := by
    intro χ hχ hZχ col hcol
    have hmχ : ∀ w : V, (incidentEdges G w ∩ zeroEdges χ).card ≤ 1 := by rwa [hZχ]
    have hDχ : (edgeEndpoints G (zeroEdges χ)).card = 6 := by rwa [hZχ]
    exact card_partnerVerts_pos_of_allPairsJoin hbr hcubic hcyc6 hno5 hχ hmχ hDχ
      (fun c₁ c₂ h1 h2 h12 => by rw [hZχ]; exact hall_D χ hχ hZχ c₁ c₂ h1 h2 h12) hcol
  have hsum_of : ∀ (χ : E → ZMod 2 × ZMod 2),
      IsCirculation G χ → zeroEdges χ = zeroEdges f →
      (partnerVerts G χ (1, 0)).card + (partnerVerts G χ (0, 1)).card +
        (partnerVerts G χ (1, 1)).card = 6 := by
    intro χ hχ hZχ
    have hmχ : ∀ w : V, (incidentEdges G w ∩ zeroEdges χ).card ≤ 1 := by rwa [hZχ]
    have hs := partnerVerts_card_sum_eq hcubic hχ hmχ
      c10_ne_0 c01_ne_0 c11_ne_0 c10_ne_c01 c10_ne_c11 c01_ne_c11
    rwa [hZχ, hD6] at hs
  rcases hcan with ⟨φ, ua, va, ub, vb, uc, vc,
    hφ, hZφ, hep_a, hep_b, hep_c, hp10_eq, hp01_eq, hp11_eq, _, _, _⟩
  have hm_φ : ∀ w : V, (incidentEdges G w ∩ zeroEdges φ).card ≤ 1 := by rwa [hZφ]
  have hmin_φ : (zeroEdges φ).card = flowResistance G := by rw [hZφ, hZ3, hrf3]
  have hea_Z : ea ∈ zeroEdges φ := by rw [hZφ, hZf_eq]; simp
  have heb_Z : eb ∈ zeroEdges φ := by rw [hZφ, hZf_eq]; simp
  have hec_Z : ec ∈ zeroEdges φ := by rw [hZφ, hZf_eq]; simp
  -- Disjointness of endpoints of distinct zero edges.
  have hep_disj : ∀ {e₁' e₂' : E}, e₁' ∈ zeroEdges φ → e₂' ∈ zeroEdges φ → e₁' ≠ e₂' →
      Disjoint ({G.src e₁', G.dst e₁'} : Finset V) ({G.src e₂', G.dst e₂'} : Finset V) := by
    intro e₁' e₂' h1 h2 hne
    rw [Finset.disjoint_left]
    intro w hwa hwb
    have hinc1 : e₁' ∈ incidentEdges G w ∩ zeroEdges φ := by
      refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, h1⟩
      rcases Finset.mem_insert.mp hwa with rfl | h
      · exact Or.inr rfl
      · exact Or.inl (Finset.mem_singleton.mp h).symm
    have hinc2 : e₂' ∈ incidentEdges G w ∩ zeroEdges φ := by
      refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, h2⟩
      rcases Finset.mem_insert.mp hwb with rfl | h
      · exact Or.inr rfl
      · exact Or.inl (Finset.mem_singleton.mp h).symm
    have h2' := (Finset.card_pair hne).symm.trans_le
      (Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hinc1, Finset.singleton_subset_iff.mpr hinc2⟩))
    have h1' := hm_φ w
    omega
  have hd_ac := hep_disj hea_Z hec_Z hac; rw [hep_a, hep_c] at hd_ac
  have hua_ne_va : ua ≠ va := by
    intro h; rw [h, Finset.pair_eq_singleton] at hep_a
    have hcard := congrArg Finset.card hep_a
    rw [Finset.card_pair (hcubic.1 ea), Finset.card_singleton] at hcard; omega
  have hub_ne_vb : ub ≠ vb := by
    intro h; rw [h, Finset.pair_eq_singleton] at hep_b
    have hcard := congrArg Finset.card hep_b
    rw [Finset.card_pair (hcubic.1 eb), Finset.card_singleton] at hcard; omega
  -- Step 1: swap `((1, 0), (1, 1))` at `ua`.
  set J := compOf G (kempeEdges φ (1, 0) (1, 1)) ua
  let ψ₁ := kempeSwapComponent G φ (1, 0) (1, 1) ua
  have hψ₁ : IsCirculation G ψ₁ := isCirculation_kempeSwapComponent hφ c10_ne_0 c11_ne_0 ua
  have hZψ₁ : zeroEdges ψ₁ = zeroEdges f :=
    (zeroEdges_kempeSwapComponent G φ c10_ne_0 c11_ne_0 ua).trans hZφ
  have hva_not_J : va ∉ J :=
    not_mem_kempeComp_of_mem_zeroEdges_of_minimal hφ hmin_φ hea_Z hep_a
      c10_ne_0 c11_ne_0 c10_ne_c11
  have hp11_ψ₁ : partnerVerts G ψ₁ (1, 1) = (partnerVerts G φ (1, 1) \ J) ∪ {ua} := by
    have hr := partnerVerts_kempeSwapComponent_right hcubic hφ hm_φ c10_ne_0 c11_ne_0 ua
    dsimp only at hr
    have ha_int : partnerVerts G φ (1, 0) ∩ J = {ua} := by
      rw [hp10_eq, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr (mem_compOf_self G _ ua))]
    rw [hr, ha_int]
  have hp01_ψ₁ : partnerVerts G ψ₁ (0, 1) = {ub} := by
    rw [partnerVerts_kempeSwapComponent_other_local G φ c10_ne_0 c11_ne_0
      c10_ne_c01.symm c01_ne_c11 ua, hp01_eq]
  have hp10_ψ₁ : partnerVerts G ψ₁ (1, 0) = partnerVerts G φ (1, 1) ∩ J := by
    have hl := partnerVerts_kempeSwapComponent_left_local hcubic hφ hm_φ c10_ne_0 c11_ne_0 ua
    dsimp only at hl
    have ha_sd : partnerVerts G φ (1, 0) \ J = ∅ := by
      rw [hp10_eq, Finset.sdiff_eq_empty_iff_subset, Finset.singleton_subset_iff]
      exact mem_compOf_self G _ ua
    rw [hl, ha_sd, Finset.empty_union]
  have hua_c11_ψ₁ : ua ∈ partnerVerts G ψ₁ (1, 1) := by rw [hp11_ψ₁]; simp
  have hva_c11_ψ₁ : va ∈ partnerVerts G ψ₁ (1, 1) := by
    rw [hp11_ψ₁, Finset.mem_union, Finset.mem_sdiff, hp11_eq]
    exact Or.inl ⟨by simp, hva_not_J⟩
  have hea_sub_ψ₁ : ({G.src ea, G.dst ea} : Finset V) ⊆ partnerVerts G ψ₁ (1, 1) := by
    rw [hep_a]
    exact Finset.insert_subset_iff.mpr ⟨hua_c11_ψ₁, Finset.singleton_subset_iff.mpr hva_c11_ψ₁⟩
  -- At least one of `{uc, vc}` is not in `J`, so `3 ≤ (partnerVerts G ψ₁ (1, 1)).card`.
  have hnot_both_c : ¬ (uc ∈ J ∧ vc ∈ J) := by
    rintro ⟨huc_J, hvc_J⟩
    have hvc_in_uc : vc ∈ compOf G (kempeEdges φ (1, 0) (1, 1)) uc := by
      rw [compOf_eq_of_mem G _ huc_J]; exact hvc_J
    exact not_mem_kempeComp_of_mem_zeroEdges_of_minimal hφ hmin_φ hec_Z hep_c
      c10_ne_0 c11_ne_0 c10_ne_c11 hvc_in_uc
  have hcard11_ge3 : 3 ≤ (partnerVerts G ψ₁ (1, 1)).card := by
    have hex_wc : ∃ wc ∈ ({uc, vc} : Finset V), wc ∉ J := by
      by_cases huc_J : uc ∈ J
      · exact ⟨vc, by simp, fun hvc_J => hnot_both_c ⟨huc_J, hvc_J⟩⟩
      · exact ⟨uc, by simp, huc_J⟩
    rcases hex_wc with ⟨wc, hwc_ep, hwc_notJ⟩
    have hwc_c11_ψ₁ : wc ∈ partnerVerts G ψ₁ (1, 1) := by
      rw [hp11_ψ₁, Finset.mem_union, Finset.mem_sdiff, hp11_eq]
      refine Or.inl ⟨?_, hwc_notJ⟩
      rcases Finset.mem_insert.mp hwc_ep with rfl | h
      · simp
      · rw [Finset.mem_singleton.mp h]; simp
    have hua_ne_wc : ua ≠ wc := fun h => Finset.disjoint_left.mp hd_ac (by simp) (h ▸ hwc_ep)
    have hva_ne_wc : va ≠ wc := fun h => Finset.disjoint_left.mp hd_ac (by simp) (h ▸ hwc_ep)
    have hsub3 : ({ua, va, wc} : Finset V) ⊆ partnerVerts G ψ₁ (1, 1) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact hua_c11_ψ₁
      · exact hva_c11_ψ₁
      · exact hwc_c11_ψ₁
    have hc3 : ({ua, va, wc} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hua_ne_va, hua_ne_wc]),
        Finset.card_pair hva_ne_wc]
    exact hc3 ▸ Finset.card_le_card hsub3
  have hp1_10 := hpos_of ψ₁ hψ₁ hZψ₁ (1, 0) c10_ne_0
  have hc01_ψ₁ : (partnerVerts G ψ₁ (0, 1)).card = 1 := by rw [hp01_ψ₁, Finset.card_singleton]
  have hs1 := hsum_of ψ₁ hψ₁ hZψ₁
  by_cases hc11_4 : (partnerVerts G ψ₁ (1, 1)).card = 4
  · exact ⟨ψ₁, hψ₁, hZψ₁, by omega, hc01_ψ₁, hc11_4, hea_sub_ψ₁⟩
  · -- `card = 3` subcase: `(partnerVerts G ψ₁ (1, 0)).card = 2` and `vb ∈ partnerVerts G ψ₁ (1, 0)`.
    have hc11_3 : (partnerVerts G ψ₁ (1, 1)).card = 3 := by omega
    have hc10_2 : (partnerVerts G ψ₁ (1, 0)).card = 2 := by omega
    have hvb_p10_ψ₁ : vb ∈ partnerVerts G ψ₁ (1, 0) := by
      by_contra hvb_not
      have hsub_ucvc : partnerVerts G ψ₁ (1, 0) ⊆ {uc, vc} := by
        intro z hz
        have hz' := hz
        rw [hp10_ψ₁, hp11_eq, Finset.mem_inter] at hz'
        rcases hz' with ⟨hz_in4, hz_J⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in4
        rcases hz_in4 with rfl | rfl | rfl | rfl
        · exact False.elim (hva_not_J hz_J)
        · exact False.elim (hvb_not hz)
        · simp
        · simp
      have heq_ucvc : ({uc, vc} : Finset V) = partnerVerts G ψ₁ (1, 0) :=
        (Finset.eq_of_subset_of_card_le hsub_ucvc (by rw [hc10_2]; exact Finset.card_le_two)).symm
      have huc_in : uc ∈ partnerVerts G ψ₁ (1, 0) := by rw [← heq_ucvc]; simp
      have hvc_in : vc ∈ partnerVerts G ψ₁ (1, 0) := by rw [← heq_ucvc]; simp
      rw [hp10_ψ₁, Finset.mem_inter] at huc_in hvc_in
      exact hnot_both_c ⟨huc_in.2, hvc_in.2⟩
    -- Step 2: in `kempeEdges ψ₁ (1, 0) (0, 1)`, the cross-join `M` avoids `vb`.
    have hm_ψ₁ : ∀ w : V, (incidentEdges G w ∩ zeroEdges ψ₁).card ≤ 1 := by rwa [hZψ₁]
    have hD6_ψ₁ : (edgeEndpoints G (zeroEdges ψ₁)).card = 6 := by rwa [hZψ₁]
    have hmin_ψ₁ : (zeroEdges ψ₁).card = flowResistance G := by rw [hZψ₁, hZ3, hrf3]
    have heb_Zψ₁ : eb ∈ zeroEdges ψ₁ := by rw [hZψ₁, hZf_eq]; simp
    rcases hall_D ψ₁ hψ₁ hZψ₁ (1, 0) (0, 1) c10_ne_0 c01_ne_0 c10_ne_c01 with
      ⟨xm, hxm_Df, ym, hym_Df, hxym, hym_in⟩
    set M := compOf G (kempeEdges ψ₁ (1, 0) (0, 1)) xm
    have hxm_D : xm ∈ edgeEndpoints G (zeroEdges ψ₁) := by rwa [hZψ₁]
    have hym_D : ym ∈ edgeEndpoints G (zeroEdges ψ₁) := by rwa [hZψ₁]
    have hM_ge2 : 2 ≤ (M ∩ edgeEndpoints G (zeroEdges ψ₁)).card := by
      have hsub : ({xm, ym} : Finset V) ⊆ M ∩ edgeEndpoints G (zeroEdges ψ₁) := by
        intro z hz
        rcases Finset.mem_insert.mp hz with hz_eq | h
        · rw [hz_eq]; exact Finset.mem_inter.mpr ⟨mem_compOf_self G _ xm, hxm_D⟩
        · rw [Finset.mem_singleton.mp h]; exact Finset.mem_inter.mpr ⟨hym_in, hym_D⟩
      simpa [Finset.card_pair hxym] using Finset.card_le_card hsub
    have hvb_not_M : vb ∉ M := by
      intro hvb_M
      have hM_eq_vb : M = compOf G (kempeEdges ψ₁ (1, 0) (0, 1)) vb :=
        (compOf_eq_of_mem G _ hvb_M).symm
      have hub_not_M : ub ∉ M := by
        intro hub_M
        rw [hM_eq_vb] at hub_M
        have hep_b' : ({G.src eb, G.dst eb} : Finset V) = {vb, ub} := by
          rw [hep_b, Finset.pair_comm]
        exact not_mem_kempeComp_of_mem_zeroEdges_of_minimal hψ₁ hmin_ψ₁ heb_Zψ₁ hep_b'
          c10_ne_0 c01_ne_0 c10_ne_c01 hub_M
      have hM_sub_10 : M ∩ edgeEndpoints G (zeroEdges ψ₁) ⊆ partnerVerts G ψ₁ (1, 0) := by
        intro z hz
        rcases Finset.mem_inter.mp hz with ⟨hz_M, hz_D⟩
        rcases exists_hasPartnerColor_of_zeroDeg_eq_one hcubic hψ₁
            (zeroDeg_eq_one_of_mem_matching hm_ψ₁ hz_D) with ⟨cz, hcz, _⟩
        have hcz_cases : cz = (1, 0) ∨ cz = (0, 1) ∨ cz = (1, 1) := by
          rcases cz with ⟨x, y⟩
          fin_cases x <;> fin_cases y
          · exact False.elim (hcz.1 rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr rfl)
        rcases hcz_cases with rfl | rfl | rfl
        · exact (mem_partnerVerts_iff c10_ne_0 z).mpr ⟨hz_D, hcz⟩
        · exfalso
          have hm01 : z ∈ partnerVerts G ψ₁ (0, 1) :=
            (mem_partnerVerts_iff c01_ne_0 z).mpr ⟨hz_D, hcz⟩
          rw [hp01_ψ₁, Finset.mem_singleton] at hm01
          exact hub_not_M (hm01 ▸ hz_M)
        · exfalso
          have hm11 : z ∈ partnerVerts G ψ₁ (1, 1) :=
            (mem_partnerVerts_iff c11_ne_0 z).mpr ⟨hz_D, hcz⟩
          have hvb_in_z : vb ∈ compOf G (kempeEdges ψ₁ (1, 0) (0, 1)) z := by
            have hMz : compOf G (kempeEdges ψ₁ (1, 0) (0, 1)) z = M :=
              compOf_eq_of_mem G _ hz_M
            rwa [hMz]
          have hs := compOf_kempeEdges_eq_singleton_of_mem_third_partnerVerts
            hcubic hψ₁ hm_ψ₁ c10_ne_0 c01_ne_0 c11_ne_0 c10_ne_c11 c01_ne_c11 hm11
          rw [hs, Finset.mem_singleton] at hvb_in_z
          exact Finset.disjoint_left.mp
            (partnerVerts_disjoint_of_ne hcubic hψ₁ hm_ψ₁ c10_ne_0 c11_ne_0 c10_ne_c11)
            hvb_p10_ψ₁ (hvb_in_z ▸ hm11)
      have heq_10 : partnerVerts G ψ₁ (1, 0) = M ∩ edgeEndpoints G (zeroEdges ψ₁) :=
        (Finset.eq_of_subset_of_card_le hM_sub_10 (by rw [hc10_2]; exact hM_ge2)).symm
      let χ := kempeSwapComponent G ψ₁ (1, 0) (0, 1) xm
      have hχ : IsCirculation G χ := isCirculation_kempeSwapComponent hψ₁ c10_ne_0 c01_ne_0 xm
      have hZχ : zeroEdges χ = zeroEdges f :=
        (zeroEdges_kempeSwapComponent G ψ₁ c10_ne_0 c01_ne_0 xm).trans hZψ₁
      have hp10_χ := partnerVerts_kempeSwapComponent_left_local hcubic hψ₁ hm_ψ₁
        c10_ne_0 c01_ne_0 xm
      dsimp only at hp10_χ
      have hsd0 : partnerVerts G ψ₁ (1, 0) \ M = ∅ := by
        rw [Finset.sdiff_eq_empty_iff_subset, heq_10]; exact Finset.inter_subset_left
      have hint0 : partnerVerts G ψ₁ (0, 1) ∩ M = ∅ := by
        rw [hp01_ψ₁, Finset.eq_empty_iff_forall_notMem]
        intro z hz
        rcases Finset.mem_inter.mp hz with ⟨hz_ub, hz_M⟩
        rw [Finset.mem_singleton] at hz_ub
        exact hub_not_M (hz_ub ▸ hz_M)
      rw [hsd0, hint0, Finset.empty_union] at hp10_χ
      have hpos_χ := hpos_of χ hχ hZχ (1, 0) c10_ne_0
      rw [hp10_χ, Finset.card_empty] at hpos_χ
      omega
    -- Swap `((1, 0), (0, 1))` on the isolated arm `L` at `vb`.
    set L := compOf G (kempeEdges ψ₁ (1, 0) (0, 1)) vb
    have hvb_D₁ : vb ∈ edgeEndpoints G (zeroEdges ψ₁) := (Finset.mem_filter.mp hvb_p10_ψ₁).1
    have hM_ne_L : M ≠ L := fun heq => hvb_not_M (heq ▸ mem_compOf_self G _ vb)
    have hL_le1 : (L ∩ edgeEndpoints G (zeroEdges ψ₁)).card ≤ 1 := by
      by_contra hgt1
      have hge2 : 2 ≤ (L ∩ edgeEndpoints G (zeroEdges ψ₁)).card := by omega
      exact hno5 (weakOddness_le_two_and_fiveFlow_of_two_kempeJoins
        hbr hcubic hψ₁ hm_ψ₁ hD6_ψ₁.le c10_ne_0 c01_ne_0 c10_ne_c01 hM_ne_L hM_ge2 hge2).2
    have hL_eq : L ∩ edgeEndpoints G (zeroEdges ψ₁) = {vb} :=
      (Finset.eq_of_subset_of_card_le
        (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨mem_compOf_self G _ vb, hvb_D₁⟩))
        (by simpa using hL_le1)).symm
    let ψ₂ := kempeSwapComponent G ψ₁ (1, 0) (0, 1) vb
    have hψ₂ : IsCirculation G ψ₂ := isCirculation_kempeSwapComponent hψ₁ c10_ne_0 c01_ne_0 vb
    have hZψ₂ : zeroEdges ψ₂ = zeroEdges f :=
      (zeroEdges_kempeSwapComponent G ψ₁ c10_ne_0 c01_ne_0 vb).trans hZψ₁
    have hp11_ψ₂ : partnerVerts G ψ₂ (1, 1) = partnerVerts G ψ₁ (1, 1) :=
      partnerVerts_kempeSwapComponent_other_local G ψ₁ c10_ne_0 c01_ne_0
        c10_ne_c11.symm c01_ne_c11.symm vb
    have hub_not_L : ub ∉ L := by
      intro hub_L
      have hub_D₁ : ub ∈ edgeEndpoints G (zeroEdges ψ₁) := by
        have hm01 : ub ∈ partnerVerts G ψ₁ (0, 1) := by rw [hp01_ψ₁]; simp
        exact (Finset.mem_filter.mp hm01).1
      have h_in : ub ∈ L ∩ edgeEndpoints G (zeroEdges ψ₁) := Finset.mem_inter.mpr ⟨hub_L, hub_D₁⟩
      rw [hL_eq, Finset.mem_singleton] at h_in
      exact hub_ne_vb h_in
    have hp01_ψ₂ : partnerVerts G ψ₂ (0, 1) = {ub, vb} := by
      have hr := partnerVerts_kempeSwapComponent_right hcubic hψ₁ hm_ψ₁ c10_ne_0 c01_ne_0 vb
      dsimp only at hr
      have hsd_ub : partnerVerts G ψ₁ (0, 1) \ L = {ub} := by
        rw [hp01_ψ₁]
        ext z
        simp only [Finset.mem_sdiff, Finset.mem_singleton]
        exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hub_not_L⟩⟩
      have hint_vb : partnerVerts G ψ₁ (1, 0) ∩ L = {vb} := by
        ext z; simp only [Finset.mem_inter, Finset.mem_singleton]
        refine ⟨fun ⟨hz10, hzL⟩ => ?_, fun h => h ▸ ⟨hvb_p10_ψ₁, mem_compOf_self G _ vb⟩⟩
        have hz_in : z ∈ L ∩ edgeEndpoints G (zeroEdges ψ₁) :=
          Finset.mem_inter.mpr ⟨hzL, (Finset.mem_filter.mp hz10).1⟩
        rwa [hL_eq, Finset.mem_singleton] at hz_in
      rw [hr, hsd_ub, hint_vb]
      ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    -- Step 3: in `kempeEdges ψ₂ (0, 1) (1, 1)`, at least one of `{ub, vb}` is outside the cross-join `N`.
    have hm_ψ₂ : ∀ w : V, (incidentEdges G w ∩ zeroEdges ψ₂).card ≤ 1 := by rwa [hZψ₂]
    have hD6_ψ₂ : (edgeEndpoints G (zeroEdges ψ₂)).card = 6 := by rwa [hZψ₂]
    have hmin_ψ₂ : (zeroEdges ψ₂).card = flowResistance G := by rw [hZψ₂, hZ3, hrf3]
    have heb_Zψ₂ : eb ∈ zeroEdges ψ₂ := by rw [hZψ₂, hZf_eq]; simp
    rcases hall_D ψ₂ hψ₂ hZψ₂ (0, 1) (1, 1) c01_ne_0 c11_ne_0 c01_ne_c11 with
      ⟨xn, hxn_Df, yn, hyn_Df, hxyn, hyn_in⟩
    set N := compOf G (kempeEdges ψ₂ (0, 1) (1, 1)) xn
    have hxn_D : xn ∈ edgeEndpoints G (zeroEdges ψ₂) := by rwa [hZψ₂]
    have hyn_D : yn ∈ edgeEndpoints G (zeroEdges ψ₂) := by rwa [hZψ₂]
    have hN_ge2 : 2 ≤ (N ∩ edgeEndpoints G (zeroEdges ψ₂)).card := by
      have hsub : ({xn, yn} : Finset V) ⊆ N ∩ edgeEndpoints G (zeroEdges ψ₂) := by
        intro z hz
        rcases Finset.mem_insert.mp hz with hz_eq | h
        · rw [hz_eq]; exact Finset.mem_inter.mpr ⟨mem_compOf_self G _ xn, hxn_D⟩
        · rw [Finset.mem_singleton.mp h]; exact Finset.mem_inter.mpr ⟨hyn_in, hyn_D⟩
      simpa [Finset.card_pair hxyn] using Finset.card_le_card hsub
    have hex_w2 : ∃ w₂ ∈ partnerVerts G ψ₂ (0, 1), w₂ ∉ N := by
      by_cases hub_N : ub ∈ N
      · refine ⟨vb, by rw [hp01_ψ₂]; simp, fun hvb_N => ?_⟩
        have hvb_in_ub : vb ∈ compOf G (kempeEdges ψ₂ (0, 1) (1, 1)) ub := by
          rw [compOf_eq_of_mem G _ hub_N]; exact hvb_N
        exact not_mem_kempeComp_of_mem_zeroEdges_of_minimal hψ₂ hmin_ψ₂ heb_Zψ₂ hep_b
          c01_ne_0 c11_ne_0 c01_ne_c11 hvb_in_ub
      · exact ⟨ub, by rw [hp01_ψ₂]; simp, hub_N⟩
    rcases hex_w2 with ⟨w₂, hw₂_01, hw₂_not_N⟩
    set Kw := compOf G (kempeEdges ψ₂ (0, 1) (1, 1)) w₂
    have hw₂_D₂ : w₂ ∈ edgeEndpoints G (zeroEdges ψ₂) := (Finset.mem_filter.mp hw₂_01).1
    have hN_ne_Kw : N ≠ Kw := fun heq => hw₂_not_N (heq ▸ mem_compOf_self G _ w₂)
    have hKw_le1 : (Kw ∩ edgeEndpoints G (zeroEdges ψ₂)).card ≤ 1 := by
      by_contra hgt1
      have hge2 : 2 ≤ (Kw ∩ edgeEndpoints G (zeroEdges ψ₂)).card := by omega
      exact hno5 (weakOddness_le_two_and_fiveFlow_of_two_kempeJoins
        hbr hcubic hψ₂ hm_ψ₂ hD6_ψ₂.le c01_ne_0 c11_ne_0 c01_ne_c11 hN_ne_Kw hN_ge2 hge2).2
    have hKw_eq : Kw ∩ edgeEndpoints G (zeroEdges ψ₂) = {w₂} :=
      (Finset.eq_of_subset_of_card_le
        (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨mem_compOf_self G _ w₂, hw₂_D₂⟩))
        (by simpa using hKw_le1)).symm
    let ψ₃ := kempeSwapComponent G ψ₂ (0, 1) (1, 1) w₂
    have hψ₃ : IsCirculation G ψ₃ := isCirculation_kempeSwapComponent hψ₂ c01_ne_0 c11_ne_0 w₂
    have hZψ₃ : zeroEdges ψ₃ = zeroEdges f :=
      (zeroEdges_kempeSwapComponent G ψ₂ c01_ne_0 c11_ne_0 w₂).trans hZψ₂
    have hp11_ψ₃ := partnerVerts_kempeSwapComponent_right hcubic hψ₂ hm_ψ₂ c01_ne_0 c11_ne_0 w₂
    dsimp only at hp11_ψ₃
    have h11_int_Kw : partnerVerts G ψ₂ (1, 1) ∩ Kw = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz
      rcases Finset.mem_inter.mp hz with ⟨hz11, hzKw⟩
      have hz_in : z ∈ Kw ∩ edgeEndpoints G (zeroEdges ψ₂) :=
        Finset.mem_inter.mpr ⟨hzKw, (Finset.mem_filter.mp hz11).1⟩
      rw [hKw_eq, Finset.mem_singleton] at hz_in
      subst hz_in
      exact Finset.disjoint_left.mp
        (partnerVerts_disjoint_of_ne hcubic hψ₂ hm_ψ₂ c01_ne_0 c11_ne_0 c01_ne_c11)
        hw₂_01 hz11
    have h11_sd_Kw : partnerVerts G ψ₂ (1, 1) \ Kw = partnerVerts G ψ₂ (1, 1) := by
      rw [Finset.sdiff_eq_self_iff_disjoint]
      rw [Finset.disjoint_iff_inter_eq_empty, h11_int_Kw]
    have h01_int_Kw : partnerVerts G ψ₂ (0, 1) ∩ Kw = {w₂} := by
      ext z; simp only [Finset.mem_inter, Finset.mem_singleton]
      refine ⟨fun ⟨hz01, hzKw⟩ => ?_, fun h => h ▸ ⟨hw₂_01, mem_compOf_self G _ w₂⟩⟩
      have hz_in : z ∈ Kw ∩ edgeEndpoints G (zeroEdges ψ₂) :=
        Finset.mem_inter.mpr ⟨hzKw, (Finset.mem_filter.mp hz01).1⟩
      rwa [hKw_eq, Finset.mem_singleton] at hz_in
    rw [h11_sd_Kw, h01_int_Kw] at hp11_ψ₃
    have hw₂_not11 : w₂ ∉ partnerVerts G ψ₂ (1, 1) :=
      Finset.disjoint_left.mp
        (partnerVerts_disjoint_of_ne hcubic hψ₂ hm_ψ₂ c01_ne_0 c11_ne_0 c01_ne_c11) hw₂_01
    have hc11_ψ₃ : (partnerVerts G ψ₃ (1, 1)).card = 4 := by
      rw [hp11_ψ₃, Finset.union_comm, ← Finset.insert_eq,
        Finset.card_insert_of_notMem hw₂_not11, hp11_ψ₂, hc11_3]
    have hea_sub_ψ₃ : ({G.src ea, G.dst ea} : Finset V) ⊆ partnerVerts G ψ₃ (1, 1) := by
      rw [hp11_ψ₃, hp11_ψ₂]
      exact hea_sub_ψ₁.trans Finset.subset_union_left
    have hp3_10 := hpos_of ψ₃ hψ₃ hZψ₃ (1, 0) c10_ne_0
    have hp3_01 := hpos_of ψ₃ hψ₃ hZψ₃ (0, 1) c01_ne_0
    have hs3 := hsum_of ψ₃ hψ₃ hZψ₃
    exact ⟨ψ₃, hψ₃, hZψ₃, by omega, by omega, hc11_ψ₃, hea_sub_ψ₃⟩
/-- **Universal `(1, 1, 4)` Triality & Dual `≥ 7`-Cut Monochromatic Arm Pair Theorem**:
in the all-pairs Kempe-cross-join `3 K_2`-matching branch (`Branch 4`) on any cyclically
`6`-edge-connected bridgeless loopless cubic multigraph `G` with `flowResistance G = 3`, either
`HasNowhereZeroIntFlow G 5`, or `weakOddness G = 4 ∧ 6 ≤ oddness G` and `zeroEdges f = {e₁, e₂, e₃}`
simultaneously admits **all three** cyclic canonical `(1, 1, 4)` cross-joined Klein-four
circulations (`IsCanonicalCrossJoinArms G f e₁ e₂ e₃`, `IsCanonicalCrossJoinArms G f e₂ e₃ e₁`,
and `IsCanonicalCrossJoinArms G f e₃ e₁ e₂`). -/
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
      ∃ e₁ e₂ e₃ : E,
        zeroEdges f = {e₁, e₂, e₃} ∧
        e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ ∧
        IsCanonicalCrossJoinArms G f e₁ e₂ e₃ ∧
        IsCanonicalCrossJoinArms G f e₂ e₃ e₁ ∧
        IsCanonicalCrossJoinArms G f e₃ e₁ e₂) := by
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
    have h123 : IsCanonicalCrossJoinArms G f e₁ e₂ e₃ :=
      ⟨φ, u₁, v₁, u₂, v₂, u₃, v₃, hφ, hZφ, hep₁, hep₂, hep₃,
        hp10_eq, hp01_eq, hp11_eq, hcross_eq, harms_10, harms_01⟩
    have hZf_231 : zeroEdges f = {e₂, e₃, e₁} := by
      rw [hZf_eq]; ext e; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have hZf_312 : zeroEdges f = {e₃, e₁, e₂} := by
      rw [hZf_eq]; ext e; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rcases exists_lift_c11_card_four_with_first_edge hbr hcubic hcyc6 hrf3 h5 hZ3 hmatch hD6
        hall_D hZf_eq he12_ne he13_ne he23_ne h123 with
      ⟨ψ₂₃₁, hψ₂₃₁, hZψ₂₃₁, hc10_231, hc01_231, hc11_231, he1_sub⟩
    have h231 : IsCanonicalCrossJoinArms G f e₂ e₃ e₁ :=
      isCanonicalCrossJoinArms_of_c11_card_four hbr hcubic hcyc6 hrf3 h5 hZ3 hmatch hD6
        hall_D hZf_231 he23_ne he12_ne.symm he13_ne.symm
        hψ₂₃₁ hZψ₂₃₁ hc10_231 hc01_231 hc11_231 he1_sub
    rcases exists_lift_c11_card_four_with_first_edge hbr hcubic hcyc6 hrf3 h5 hZ3 hmatch hD6
        hall_D hZf_231 he23_ne he12_ne.symm he13_ne.symm h231 with
      ⟨ψ₃₁₂, hψ₃₁₂, hZψ₃₁₂, hc10_312, hc01_312, hc11_312, he2_sub⟩
    have h312 : IsCanonicalCrossJoinArms G f e₃ e₁ e₂ :=
      isCanonicalCrossJoinArms_of_c11_card_four hbr hcubic hcyc6 hrf3 h5 hZ3 hmatch hD6
        hall_D hZf_312 he13_ne.symm he23_ne.symm he12_ne
        hψ₃₁₂ hZψ₃₁₂ hc10_312 hc01_312 hc11_312 he2_sub
    exact ⟨hwo_eq4, hodd_ge6, e₁, e₂, e₃, hZf_eq, he12_ne, he13_ne, he23_ne, h123, h231, h312⟩

end TruthMines.TutteFiveFlowConjecture
