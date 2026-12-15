import TruthMines.TutteFiveFlowConjecture.HubClawBipartiteCut
import TruthMines.TutteFiveFlowConjecture.ThreeMatchingCanonicalArms

/-!
# Unconditional Elimination of the `K_{1,3}` Hub-Claw Branch on Cyclically `6`-Edge-Connected Cubic Graphs

Proves—with **zero** flow-value bounds (`|f| ≤ 2` not assumed), **zero** girth hypotheses, and
**zero** auxiliary cut assumptions—that every finite loopless cubic multigraph `G` with
`IsCyclicallyKEdgeConnected G 6` admitting an integer `4`-flow `f` whose zero set lies inside the
incident edges of a single vertex `h` (`zeroEdges f ⊆ incidentEdges G h`) admits a nowhere-zero
integer `5`-flow (`HasNowhereZeroIntFlow G 5`).

Consequently (`cyclicallySixConnected_flowResistance_three_threeMatching_classification`), on every
cyclically `6`-edge-connected loopless cubic graph with `flowResistance G = 3`, the `K_{1,3}`
hub-claw counterexample branch is unconditionally eliminated: either `HasNowhereZeroIntFlow G 5`,
or **every** minimal integer `4`-flow (`(zeroEdges f).card = 3`) is a `3 K_2` matching
(`|V(Z(f))| = 6`) belonging to either the `6`-disjoint-arm `ω(G) = 6` branch or the canonical
`(1, 1, 4)` cross-joined `ω'(G) = 4, ω(G) ≥ 6` branch.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-! ### Eight-Region `4`-Cut Contradiction and Unconditional Hub-Claw Elimination -/

private lemma region_mask_zero :
    ∀ p0 q0 p1 q1 p2 q2 : Bool,
      (q0 = true → p0 = true) →
      (q1 = true → p1 = true) →
      (q2 = true → p2 = true) →
      let a := (if p0 then 1 else 0) + (if p1 then 2 else 0) + (if p2 then 4 else 0)
      let b := (if q0 then 1 else 0) + (if q1 then 2 else 0) + (if q2 then 4 else 0)
      (b &&& (7 - a)) = 0 := by
  decide

private lemma branch1_venn_unsat_fast
    (p0 n0 p1 n1 p2 n2 p5 n5 p6 n6 p7 n7 : ℕ)
    (F00 F10 F20 F22 F30 F31 F32 F40 F50 F51 F54 F55 F60 F62 F64 F70 F71 F72 F73 F74 F75 F76 F77 : ℕ)
    (hleaf1 : 2 ≤ p1 + n1)
    (hin0 : F00 + F10 + F20 + F30 + F40 + F50 + F60 + F70 = 2 * n0)
    (hin2 : F22 + F32 + F62 + F72 = 2 * n2)
    (hin5 : F55 + F75 = 2 * n5)
    (hout5 : F50 + F51 + F54 + F55 = 2 * p5)
    (hout7 : F70 + F71 + F72 + F73 + F74 + F75 + F76 + F77 = 2 * p7)
    (hX0 : F10 + F30 + F32 + F50 + F54 + F70 + F72 + F74 + F76 = 4)
    (hX1 : F20 + F30 + F31 + F60 + F64 + F70 + F71 + F74 + F75 = 4)
    (hX2 : F40 + F50 + F51 + F60 + F62 + F70 + F71 + F72 + F73 = 4)
    (hC1 : 4 ≤ F10 + F30 + F32 + F51 + F71 + F73)
    (hC2_4 : 4 ≤ F20 + F30 + F31 + F40 + F54 + F60 + F70 + F71 + F75)
    (hC2_5 : 4 ≤ p0 + n0 + p1 + n1 + p5 + n5 + 1 →
      5 ≤ F20 + F30 + F31 + F40 + F54 + F60 + F70 + F71 + F75)
    (hC3_5 : 4 ≤ p2 + n2 + p6 + n6 + p7 + n7 + 1 →
      5 ≤ F20 + F32 + F60 + F64 + F70 + F71 + F73 + F74 + F75)
    (hC4_4 : 4 ≤ F60 + F62 + F64 + F76) :
    False := by
  omega

/-- **Unconditional `K_{1,3}` Hub-Claw `5`-Flow Theorem on Cyclically `6`-Edge-Connected Cubic Graphs**:
every finite loopless cubic multigraph `G` with `IsCyclicallyKEdgeConnected G 6` admitting an
integer `4`-flow `f` whose zero edges lie inside the incident edges of a single vertex `h`
(`zeroEdges f ⊆ incidentEdges G h`) admits a nowhere-zero integer `5`-flow, with zero flow-value
bounds (`|f| ≤ 2` not required) and zero girth or extra cut assumptions. -/
theorem hasNowhereZeroIntFlow_five_of_cyclicallySixConnected_hubClaw_intFourFlow
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    (hcyc6 : IsCyclicallyKEdgeConnected G 6)
    {f : E → ℤ} (hf : IsIntFourFlow G f) {h : V}
    (hZ_sub : zeroEdges f ⊆ incidentEdges G h) :
    HasNowhereZeroIntFlow G 5 := by
  have hbr : IsBridgeless G := isBridgeless_of_isLooplessCubic_of_cyclicallySixConnected hcubic hcyc6
  by_contra hno5
  have hrf_ge3 : 3 ≤ flowResistance G := by
    by_contra hlt3
    exact hno5 (hasNowhereZeroIntFlow_five_of_cyclicallySixConnected_flowResistance_le_two
      hbr hcubic hcyc6 (by omega))
  have hinc3 : (incidentEdges G h).card = 3 := card_incidentEdges_of_isLooplessCubic hcubic h
  have hZf_le3 : (zeroEdges f).card ≤ 3 := (Finset.card_le_card hZ_sub).trans hinc3.le
  have hrf_le_Zf : flowResistance G ≤ (zeroEdges f).card :=
    (flowResistance_le_iff G _).mpr ⟨f, hf, le_rfl⟩
  have hrf3 : flowResistance G = 3 := by omega
  have hZ3 : (zeroEdges f).card = 3 := by omega
  have hZf_eq : zeroEdges f = incidentEdges G h :=
    Finset.eq_of_subset_of_card_le hZ_sub (by omega)
  have hD4_f : (edgeEndpoints G (zeroEdges f)).card = 4 := by
    rcases cubic_flowResistance_three_zeroEdges_dichotomy hcubic hrf3 hf hZ3 with
      ⟨_, _, hD4, _, _⟩ | ⟨hmatch, _, _⟩
    · exact hD4
    · exfalso
      have hm := hmatch h
      rw [hZf_eq, Finset.inter_self, hinc3] at hm
      omega
  rcases (exists_intFourFlow_zeroSubset_iff_kleinFour G (zeroEdges f)).mp
      ⟨f, hf, Finset.Subset.refl _⟩ with ⟨φ₀, hφ₀, hZφ₀_sub⟩
  have hZφ₀_eq : zeroEdges φ₀ = incidentEdges G h := by
    rw [← hZf_eq]
    apply Finset.eq_of_subset_of_card_le hZφ₀_sub
    have hle : flowResistance G ≤ (zeroEdges φ₀).card :=
      (flowResistance_le_iff G _).mpr
        ((hasFlowResistanceLe_iff_kleinFourZerosLe G _).mpr ⟨φ₀, hφ₀, le_rfl⟩)
    omega
  have hmin₀ : (zeroEdges φ₀).card = flowResistance G := by rw [hZφ₀_eq, hinc3, hrf3]
  have hD4_₀ : (edgeEndpoints G (zeroEdges φ₀)).card = 4 := by rwa [hZφ₀_eq, ← hZf_eq]
  rcases exists_isHubClawZero_of_zeroEdges_eq_incidentEdges hcubic hZφ₀_eq hD4_₀ with
    ⟨e₁, e₂, e₃, w₁, w₂, w₃, hc₀⟩
  rcases hubClaw_minimal_align_three_leaves hcubic hφ₀ hmin₀ hc₀
      (by decide : ((1, 0) : ZMod 2 × ZMod 2) ≠ 0) with
    ⟨φ, hφ, _, hc, hw₁, hw₂, hw₃⟩
  let W₀ : Finset V := {h, w₁, w₂, w₃}
  let E₁ : Finset E := colorEdges φ (1, 0)
  let H : Finset E := colorEdges φ (0, 1) ∪ colorEdges φ (1, 1)
  rcases hc.hub_ne_leaves hcubic.1 with ⟨hh1, hh2, hh3⟩
  rcases exists_hubClaw_bipartition hcubic hφ hc hw₁ hw₂ hw₃ with
    ⟨Rpos, Rneg, posEnd, negEnd, hdisj_pn, hdisj_pW, hdisj_nW, hunion_pn,
      hcard_eq, hpos_neg_H, hcount_S⟩
  rcases exists_bad_hubClaw_sixCut hcubic hcyc6 hc hdisj_pn hdisj_pW hdisj_nW hunion_pn
      hcard_eq hpos_neg_H hcount_S ({w₁, w₂} : Finset V)
      (by intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢; tauto)
      (Finset.card_pair hc.ne12_u) hno5 with
    ⟨X₀, hc1_0, hcH_0, hmono_0, hW_0⟩
  rcases exists_bad_hubClaw_sixCut hcubic hcyc6 hc hdisj_pn hdisj_pW hdisj_nW hunion_pn
      hcard_eq hpos_neg_H hcount_S ({w₁, w₃} : Finset V)
      (by intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢; tauto)
      (Finset.card_pair hc.ne13_u) hno5 with
    ⟨X₁, hc1_1, hcH_1, hmono_1, hW_1⟩
  rcases exists_bad_hubClaw_sixCut hcubic hcyc6 hc hdisj_pn hdisj_pW hdisj_nW hunion_pn
      hcard_eq hpos_neg_H hcount_S ({h, w₃} : Finset V)
      (by intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢; tauto)
      (Finset.card_pair hh3) hno5 with
    ⟨X₂, hc1_2, hcH_2, hmono_2, hW_2⟩
  let regionOf : V → Fin 8 := fun v =>
    ⟨(if v ∈ X₀ then 1 else 0) + (if v ∈ X₁ then 2 else 0) + (if v ∈ X₂ then 4 else 0), by
      by_cases a0 : v ∈ X₀ <;> by_cases a1 : v ∈ X₁ <;> by_cases a2 : v ∈ X₂ <;> simp [a0, a1, a2]⟩
  let reg : Fin 8 → Finset V := fun a => Finset.univ.filter (fun v => regionOf v = a)
  let p : Fin 8 → ℕ := fun a => (reg a ∩ Rpos).card
  let n : Fin 8 → ℕ := fun a => (reg a ∩ Rneg).card
  let F : Fin 8 → Fin 8 → ℕ := fun a b =>
    (H.filter (fun e => regionOf (posEnd e) = a ∧ regionOf (negEnd e) = b)).card
  have hreg_h : regionOf h = 4 := by
    have h0 : h ∉ X₀ := by rw [hW_0 h (by simp)]; simp [hh1, hh2]
    have h1 : h ∉ X₁ := by rw [hW_1 h (by simp)]; simp [hh1, hh3]
    have h2 : h ∈ X₂ := by rw [hW_2 h (by simp)]; simp
    ext; simp [regionOf, h0, h1, h2]
  have hreg_w1 : regionOf w₁ = 3 := by
    have h0 : w₁ ∈ X₀ := by rw [hW_0 w₁ (by simp)]; simp
    have h1 : w₁ ∈ X₁ := by rw [hW_1 w₁ (by simp)]; simp
    have h2 : w₁ ∉ X₂ := by rw [hW_2 w₁ (by simp)]; simp [hh1.symm, hc.ne13_u]
    ext; simp [regionOf, h0, h1, h2]
  have hreg_w2 : regionOf w₂ = 1 := by
    have h0 : w₂ ∈ X₀ := by rw [hW_0 w₂ (by simp)]; simp
    have h1 : w₂ ∉ X₁ := by rw [hW_1 w₂ (by simp)]; simp [hc.ne12_u.symm, hc.ne23_u]
    have h2 : w₂ ∉ X₂ := by rw [hW_2 w₂ (by simp)]; simp [hh2.symm, hc.ne23_u]
    ext; simp [regionOf, h0, h1, h2]
  have hreg_w3 : regionOf w₃ = 6 := by
    have h0 : w₃ ∉ X₀ := by rw [hW_0 w₃ (by simp)]; simp [hc.ne13_u.symm, hc.ne23_u.symm]
    have h1 : w₃ ∈ X₁ := by rw [hW_1 w₃ (by simp)]; simp
    have h2 : w₃ ∈ X₂ := by rw [hW_2 w₃ (by simp)]; simp
    ext; simp [regionOf, h0, h1, h2]
  have hF_zero : ∀ a b : Fin 8, (b.val &&& (7 - a.val)) ≠ 0 → F a b = 0 := by
    intro a b hmask
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heH, rfl, rfl⟩
    have hm := region_mask_zero
      (decide (posEnd e ∈ X₀)) (decide (negEnd e ∈ X₀))
      (decide (posEnd e ∈ X₁)) (decide (negEnd e ∈ X₁))
      (decide (posEnd e ∈ X₂)) (decide (negEnd e ∈ X₂))
      (fun hq => decide_eq_true (hmono_0 e heH (of_decide_eq_true hq)))
      (fun hq => decide_eq_true (hmono_1 e heH (of_decide_eq_true hq)))
      (fun hq => decide_eq_true (hmono_2 e heH (of_decide_eq_true hq)))
    dsimp only at hm
    simp only [regionOf, decide_eq_true_eq] at hmask hm
    exact hmask hm
  have hF_row : ∀ a : Fin 8, (∑ b : Fin 8, F a b) = 2 * p a := by
    intro a
    rw [← (hcount_S (reg a)).1]
    have hmaps : ∀ e ∈ H.filter (fun e => posEnd e ∈ reg a),
        regionOf (negEnd e) ∈ (Finset.univ : Finset (Fin 8)) := fun _ _ => Finset.mem_univ _
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun b _ => ?_
    apply congrArg Finset.card; ext e
    simp only [Finset.mem_filter, reg, Finset.mem_univ, true_and]; tauto
  have hF_col : ∀ b : Fin 8, (∑ a : Fin 8, F a b) = 2 * n b := by
    intro b
    rw [← (hcount_S (reg b)).2]
    have hmaps : ∀ e ∈ H.filter (fun e => negEnd e ∈ reg b),
        regionOf (posEnd e) ∈ (Finset.univ : Finset (Fin 8)) := fun _ _ => Finset.mem_univ _
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun a _ => ?_
    apply congrArg Finset.card; ext e
    simp only [Finset.mem_filter, reg, Finset.mem_univ, true_and]; tauto
  have hE₁_same_reg : ∀ e ∈ E₁, regionOf (G.src e) = regionOf (G.dst e) := by
    intro e he1
    have hsame : ∀ (k : ℕ) {Y : Finset V}, (cutEdges G Y ∩ E₁).card = 0 →
        (if G.src e ∈ Y then k else 0) = (if G.dst e ∈ Y then k else 0) := by
      intro k Y hY0
      have hnc : e ∉ cutEdges G Y := fun hc => by
        have := Finset.card_pos.mpr ⟨e, Finset.mem_inter.mpr ⟨hc, he1⟩⟩; omega
      rw [mem_cutEdges_iff, CrossesCut] at hnc
      by_cases hs : G.src e ∈ Y <;> by_cases hd : G.dst e ∈ Y <;> simp [hs, hd] at hnc ⊢
    have i0 := hsame 1 hc1_0
    have i1 := hsame 2 hc1_1
    have i2 := hsame 4 hc1_2
    ext; dsimp [regionOf]; omega
  have hleaf_ge2 : ∀ {w : V} {a : Fin 8},
      regionOf w = a →
      (∀ u ∈ W₀, regionOf u = a → u = w) →
      HasPartnerColor G φ w (1, 0) →
      2 ≤ p a + n a := by
    intro w a hwa huniq hpw
    let otherEnd : E → V := fun e => if G.src e = w then G.dst e else G.src e
    have hmaps_to : ∀ e ∈ incidentEdges G w ∩ E₁, otherEnd e ∈ (reg a ∩ Rpos) ∪ (reg a ∩ Rneg) := by
      intro e he
      rcases Finset.mem_inter.mp he with ⟨hinc, he1⟩
      have hreg_eq := hE₁_same_reg e he1
      have hother_ne : otherEnd e ≠ w := by
        rcases (Finset.mem_filter.mp hinc).2 with hdst | hsrc
        · have hns : G.src e ≠ w := fun hs => hcubic.1 e (hs.trans hdst.symm)
          simp [otherEnd, hns]
        · have hnd : G.dst e ≠ w := fun hd => hcubic.1 e (hsrc.trans hd.symm)
          simp [otherEnd, hsrc, hnd]
      have hother_reg : regionOf (otherEnd e) = a := by
        rcases (Finset.mem_filter.mp hinc).2 with hdst | hsrc
        · have hns : G.src e ≠ w := fun hs => hcubic.1 e (hs.trans hdst.symm)
          simp only [otherEnd, hns, ↓reduceIte]
          rw [hreg_eq, hdst, hwa]
        · simp only [otherEnd, hsrc, ↓reduceIte]
          rw [← hreg_eq, hsrc, hwa]
      have hother_notW : otherEnd e ∉ W₀ := fun hw0 => hother_ne (huniq _ hw0 hother_reg)
      have hother_pn : otherEnd e ∈ Rpos ∪ Rneg := by
        rw [hunion_pn]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hother_notW⟩
      have hmem_reg : otherEnd e ∈ reg a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hother_reg⟩
      rcases Finset.mem_union.mp hother_pn with hp | hn
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hmem_reg, hp⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hmem_reg, hn⟩)
    have hinj_on : ∀ e' ∈ incidentEdges G w ∩ E₁, ∀ e'' ∈ incidentEdges G w ∩ E₁,
        otherEnd e' = otherEnd e'' → e' = e'' := by
      intro e' he' e'' he'' heq_y
      let y := otherEnd e'
      have hy_union := hmaps_to e' he'
      have hy_notW : y ∉ edgeEndpoints G (zeroEdges φ) := by
        rw [hc.edgeEndpoints_eq]
        rcases Finset.mem_union.mp hy_union with hp | hn
        · exact Finset.disjoint_left.mp hdisj_pW (Finset.mem_inter.mp hp).2
        · exact Finset.disjoint_left.mp hdisj_nW (Finset.mem_inter.mp hn).2
      have hdeg1 := card_incident_colorEdges_of_notMem_zero hcubic hφ
        (by decide : ((1, 0) : ZMod 2 × ZMod 2) ≠ 0) hy_notW
      rcases Finset.card_eq_one.mp hdeg1 with ⟨ey, hey⟩
      have hin_y : ∀ e₀ ∈ incidentEdges G w ∩ E₁, otherEnd e₀ = y → e₀ = ey := by
        intro e₀ he₀ hy₀
        rcases Finset.mem_inter.mp he₀ with ⟨hinc₀, he1₀⟩
        have hinc_y : e₀ ∈ incidentEdges G y := by
          rw [← hy₀]
          rcases (Finset.mem_filter.mp hinc₀).2 with hdst | hsrc
          · by_cases hs : G.src e₀ = w
            · exact False.elim (hcubic.1 e₀ (hs.trans hdst.symm))
            · simp [otherEnd, hs, incidentEdges]
          · simp [otherEnd, hsrc, incidentEdges]
        exact Finset.mem_singleton.mp (hey ▸ Finset.mem_inter.mpr ⟨hinc_y, he1₀⟩)
      exact (hin_y e' he' rfl).trans (hin_y e'' he'' heq_y.symm).symm
    have hcard_img := Finset.card_le_card_of_injOn otherEnd hmaps_to hinj_on
    rw [hpw.2, Finset.card_union_of_disjoint
      (hdisj_pn.mono Finset.inter_subset_right Finset.inter_subset_right)] at hcard_img
    exact hcard_img
  have hW_cases : ∀ u ∈ W₀, u = h ∨ u = w₁ ∨ u = w₂ ∨ u = w₃ := fun u hu => by simpa [W₀] using hu
  have hleaf1 : 2 ≤ p 1 + n 1 := hleaf_ge2 hreg_w2
    (fun u hu hru => by
      rcases hW_cases u hu with rfl | rfl | rfl | rfl <;>
        simp [hreg_h, hreg_w1, hreg_w2, hreg_w3] at hru ⊢) hw₂
  have hleaf3 : 2 ≤ p 3 + n 3 := hleaf_ge2 hreg_w1
    (fun u hu hru => by
      rcases hW_cases u hu with rfl | rfl | rfl | rfl <;>
        simp [hreg_h, hreg_w1, hreg_w2, hreg_w3] at hru ⊢) hw₁
  have hleaf6 : 2 ≤ p 6 + n 6 := hleaf_ge2 hreg_w3
    (fun u hu hru => by
      rcases hW_cases u hu with rfl | rfl | rfl | rfl <;>
        simp [hreg_h, hreg_w1, hreg_w2, hreg_w3] at hru ⊢) hw₃
  have hreg_card : ∀ a : Fin 8,
      (reg a).card = p a + n a + (reg a ∩ W₀).card := by
    intro a
    have heq : reg a = ((reg a ∩ Rpos) ∪ (reg a ∩ Rneg)) ∪ (reg a ∩ W₀) := by
      ext v
      have hcov : v ∈ Rpos ∪ Rneg ∨ v ∈ W₀ := by
        rw [hunion_pn]
        by_cases hv : v ∈ W₀
        · exact Or.inr hv
        · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)
      by_cases hva : v ∈ reg a
      · rcases hcov with hpn | hw
        · rcases Finset.mem_union.mp hpn with hp | hn
          · simp [hva, hp]
          · simp [hva, hn]
        · simp [hva, hw]
      · simp [hva]
    have hd1 : Disjoint (reg a ∩ Rpos) (reg a ∩ Rneg) :=
      hdisj_pn.mono Finset.inter_subset_right Finset.inter_subset_right
    have hd2 : Disjoint ((reg a ∩ Rpos) ∪ (reg a ∩ Rneg)) (reg a ∩ W₀) := by
      rw [Finset.disjoint_union_left]
      exact ⟨hdisj_pW.mono Finset.inter_subset_right Finset.inter_subset_right,
        hdisj_nW.mono Finset.inter_subset_right Finset.inter_subset_right⟩
    conv_lhs => rw [heq]
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  have hreg_W₀_card : ∀ a : Fin 8,
      (reg a ∩ W₀).card = if a = 1 ∨ a = 3 ∨ a = 4 ∨ a = 6 then 1 else 0 := by
    intro a
    have hsub : reg a ∩ W₀ = W₀.filter (fun u => regionOf u = a) := by
      ext u; simp [reg, and_comm]
    have hm1 : h ∉ ({w₁, w₂, w₃} : Finset V) := by simp [hh1, hh2, hh3]
    have hm2 : w₁ ∉ ({w₂, w₃} : Finset V) := by simp [hc.ne12_u, hc.ne13_u]
    have hm3 : w₂ ∉ ({w₃} : Finset V) := by simp [hc.ne23_u]
    rw [hsub, Finset.card_filter,
      show W₀ = insert h (insert w₁ (insert w₂ ({w₃} : Finset V))) from rfl,
      Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_insert hm3, Finset.sum_singleton]
    fin_cases a <;> simp [hreg_h, hreg_w1, hreg_w2, hreg_w3]
  let regionSet : Finset (Fin 8) → Finset V := fun S =>
    Finset.univ.filter (fun v => regionOf v ∈ S)
  have hregionSet_compl : ∀ S : Finset (Fin 8),
      Finset.univ \ regionSet S = regionSet (Finset.univ \ S) := by
    intro S; ext v; simp [regionSet]
  have hregionSet_card : ∀ S : Finset (Fin 8),
      (regionSet S).card = ∑ a ∈ S, (reg a).card := by
    intro S
    have hmaps : ∀ v ∈ regionSet S, regionOf v ∈ S := fun v hv => (Finset.mem_filter.mp hv).2
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun a ha => ?_
    apply congrArg Finset.card; ext v; simp [regionSet, reg]
    intro h; rw [h]; exact ha
  have hcutH_regionSet : ∀ S : Finset (Fin 8),
      (cutEdges G (regionSet S) ∩ H).card =
        ∑ a : Fin 8, ∑ b : Fin 8,
          if (a ∈ S ∧ b ∉ S) ∨ (a ∉ S ∧ b ∈ S) then F a b else 0 := by
    intro S
    have heq : cutEdges G (regionSet S) ∩ H =
        H.filter (fun e =>
          (regionOf (posEnd e) ∈ S ∧ regionOf (negEnd e) ∉ S) ∨
          (regionOf (posEnd e) ∉ S ∧ regionOf (negEnd e) ∈ S)) := by
      ext e
      simp only [Finset.mem_inter, mem_cutEdges_iff, CrossesCut, Finset.mem_filter,
        regionSet, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hcr, heH⟩
        refine ⟨heH, ?_⟩
        rcases (hpos_neg_H e heH).2.2 with ⟨hs, hd⟩ | ⟨hs, hd⟩
        · rw [hs, hd] at hcr; exact hcr
        · rw [hs, hd] at hcr; tauto
      · rintro ⟨heH, hcr⟩
        refine ⟨?_, heH⟩
        rcases (hpos_neg_H e heH).2.2 with ⟨hs, hd⟩ | ⟨hs, hd⟩
        · rw [hs, hd]; exact hcr
        · rw [hs, hd]; tauto
    rw [heq]
    let pairs := (Finset.univ : Finset (Fin 8 × Fin 8)).filter
      (fun ab => (ab.1 ∈ S ∧ ab.2 ∉ S) ∨ (ab.1 ∉ S ∧ ab.2 ∈ S))
    have hmaps : ∀ e ∈ H.filter (fun e =>
        (regionOf (posEnd e) ∈ S ∧ regionOf (negEnd e) ∉ S) ∨
        (regionOf (posEnd e) ∉ S ∧ regionOf (negEnd e) ∈ S)),
        (regionOf (posEnd e), regionOf (negEnd e)) ∈ pairs := by
      intro e he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib : ∀ ab ∈ pairs,
        ((H.filter (fun e =>
          (regionOf (posEnd e) ∈ S ∧ regionOf (negEnd e) ∉ S) ∨
          (regionOf (posEnd e) ∉ S ∧ regionOf (negEnd e) ∈ S))).filter
          (fun e => (regionOf (posEnd e), regionOf (negEnd e)) = ab)).card = F ab.1 ab.2 := by
      intro ⟨a, b⟩ hab
      have hcond := (Finset.mem_filter.mp hab).2
      apply congrArg Finset.card; ext e
      simp only [Finset.mem_filter, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨heH, _⟩, rfl, rfl⟩; exact ⟨heH, rfl, rfl⟩
      · rintro ⟨heH, ha, hb⟩; rw [ha, hb]; exact ⟨⟨heH, hcond⟩, rfl, rfl⟩
    rw [Finset.sum_congr rfl hfib, Finset.sum_filter, Fintype.sum_prod_type]
  have hcut_regionSet : ∀ S : Finset (Fin 8),
      (cutEdges G (regionSet S)).card =
        ((if (4 ∈ S ∧ 3 ∉ S) ∨ (4 ∉ S ∧ 3 ∈ S) then 1 else 0) +
         (if (4 ∈ S ∧ 1 ∉ S) ∨ (4 ∉ S ∧ 1 ∈ S) then 1 else 0) +
         (if (4 ∈ S ∧ 6 ∉ S) ∨ (4 ∉ S ∧ 6 ∈ S) then 1 else 0)) +
        (cutEdges G (regionSet S) ∩ H).card := by
    intro S
    have hE1_0 : (cutEdges G (regionSet S) ∩ E₁).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      rcases Finset.mem_inter.mp he with ⟨hcr, he1⟩
      rw [mem_cutEdges_iff, CrossesCut] at hcr
      simp only [regionSet, Finset.mem_filter, Finset.mem_univ, true_and,
        hE₁_same_reg e he1] at hcr
      tauto
    have hd0H : Disjoint (cutEdges G (regionSet S) ∩ zeroEdges φ) (cutEdges G (regionSet S) ∩ H) := by
      rw [Finset.disjoint_left]; intro e a b
      have ha := (Finset.mem_filter.mp (Finset.mem_inter.mp a).2).2
      rcases Finset.mem_union.mp (Finset.mem_inter.mp b).2 with hb2 | hb3
      · have hb := (Finset.mem_filter.mp hb2).2; rw [ha] at hb; exact absurd hb (by decide)
      · have hb := (Finset.mem_filter.mp hb3).2; rw [ha] at hb; exact absurd hb (by decide)
    have hun : (cutEdges G (regionSet S) ∩ zeroEdges φ) ∪ (cutEdges G (regionSet S) ∩ H) =
        cutEdges G (regionSet S) := by
      ext e
      rw [Finset.mem_union]
      constructor
      · rintro (h | h) <;> exact (Finset.mem_inter.mp h).1
      · intro he
        have h4 : ∀ c : ZMod 2 × ZMod 2,
            c = (0, 0) ∨ c = (1, 0) ∨ c = (0, 1) ∨ c = (1, 1) := by decide
        rcases h4 (φ e) with h0 | h1 | h2 | h3
        · exact Or.inl (Finset.mem_inter.mpr ⟨he, Finset.mem_filter.mpr ⟨Finset.mem_univ e, h0⟩⟩)
        · exfalso
          have he1 : e ∈ E₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ e, h1⟩
          have := Finset.card_pos.mpr ⟨e, Finset.mem_inter.mpr ⟨he, he1⟩⟩
          omega
        · exact Or.inr (Finset.mem_inter.mpr ⟨he,
            Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ e, h2⟩)⟩)
        · exact Or.inr (Finset.mem_inter.mpr ⟨he,
            Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ e, h3⟩)⟩)
    conv_lhs => rw [← hun]
    rw [Finset.card_union_of_disjoint hd0H]
    congr 1
    rw [hc.zero_eq, hc.inc_h]
    have hsp : ∀ {e : E} {u : V}, ({G.src e, G.dst e} : Finset V) = {h, u} →
        (e ∈ cutEdges G (regionSet S) ↔
          ((4 ∈ S ∧ regionOf u ∉ S) ∨ (4 ∉ S ∧ regionOf u ∈ S))) := by
      intro e u hep
      rw [mem_cutEdges_iff, CrossesCut]
      have hs : G.src e = h ∨ G.src e = u := by
        have : G.src e ∈ ({h, u} : Finset V) := hep ▸ by simp
        simpa using this
      have hd : G.dst e = h ∨ G.dst e = u := by
        have : G.dst e ∈ ({h, u} : Finset V) := hep ▸ by simp
        simpa using this
      rcases hs with hs0 | hs0 <;> rcases hd with hd0 | hd0
      · exact False.elim (hcubic.1 e (hs0.trans hd0.symm))
      · simp [regionSet, hs0, hd0, hreg_h]
      · simp [regionSet, hs0, hd0, hreg_h]; tauto
      · exact False.elim (hcubic.1 e (hs0.trans hd0.symm))
    have hs1 := (hsp hc.ep1).trans (by rw [hreg_w1])
    have hs2 := (hsp hc.ep2).trans (by rw [hreg_w2])
    have hs3 := (hsp hc.ep3).trans (by rw [hreg_w3])
    have hfilt : cutEdges G (regionSet S) ∩ ({e₁, e₂, e₃} : Finset E) =
        ({e₁, e₂, e₃} : Finset E).filter (fun e => e ∈ cutEdges G (regionSet S)) := by
      ext e; simp [and_comm]
    have hm1 : e₁ ∉ ({e₂, e₃} : Finset E) := by simp [hc.ne12_e, hc.ne13_e]
    have hm2 : e₂ ∉ ({e₃} : Finset E) := by simp [hc.ne23_e]
    rw [hfilt, Finset.card_filter,
      show ({e₁, e₂, e₃} : Finset E) = insert e₁ (insert e₂ ({e₃} : Finset E)) from rfl,
      Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_singleton]
    have i1 : (if e₁ ∈ cutEdges G (regionSet S) then 1 else 0) =
        (if (4 ∈ S ∧ 3 ∉ S) ∨ (4 ∉ S ∧ 3 ∈ S) then 1 else 0) := if_congr hs1 rfl rfl
    have i2 : (if e₂ ∈ cutEdges G (regionSet S) then 1 else 0) =
        (if (4 ∈ S ∧ 1 ∉ S) ∨ (4 ∉ S ∧ 1 ∈ S) then 1 else 0) := if_congr hs2 rfl rfl
    have i3 : (if e₃ ∈ cutEdges G (regionSet S) then 1 else 0) =
        (if (4 ∈ S ∧ 6 ∉ S) ∨ (4 ∉ S ∧ 6 ∈ S) then 1 else 0) := if_congr hs3 rfl rfl
    omega
  have hX₀_eq : X₀ = regionSet ({1, 3, 5, 7} : Finset (Fin 8)) := by
    ext v; simp only [regionSet, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases a0 : v ∈ X₀ <;> by_cases a1 : v ∈ X₁ <;> by_cases a2 : v ∈ X₂ <;>
      simp [regionOf, a0, a1, a2, Fin.ext_iff]
  have hX₁_eq : X₁ = regionSet ({2, 3, 6, 7} : Finset (Fin 8)) := by
    ext v; simp only [regionSet, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases a0 : v ∈ X₀ <;> by_cases a1 : v ∈ X₁ <;> by_cases a2 : v ∈ X₂ <;>
      simp [regionOf, a0, a1, a2, Fin.ext_iff]
  have hX₂_eq : X₂ = regionSet ({4, 5, 6, 7} : Finset (Fin 8)) := by
    ext v; simp only [regionSet, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases a0 : v ∈ X₀ <;> by_cases a1 : v ∈ X₁ <;> by_cases a2 : v ∈ X₂ <;>
      simp [regionOf, a0, a1, a2, Fin.ext_iff]
  have z01 := hF_zero 0 1 (by decide); have z02 := hF_zero 0 2 (by decide)
  have z03 := hF_zero 0 3 (by decide); have z04 := hF_zero 0 4 (by decide)
  have z05 := hF_zero 0 5 (by decide); have z06 := hF_zero 0 6 (by decide)
  have z07 := hF_zero 0 7 (by decide); have z12 := hF_zero 1 2 (by decide)
  have z13 := hF_zero 1 3 (by decide); have z14 := hF_zero 1 4 (by decide)
  have z15 := hF_zero 1 5 (by decide); have z16 := hF_zero 1 6 (by decide)
  have z17 := hF_zero 1 7 (by decide); have z21 := hF_zero 2 1 (by decide)
  have z23 := hF_zero 2 3 (by decide); have z24 := hF_zero 2 4 (by decide)
  have z25 := hF_zero 2 5 (by decide); have z26 := hF_zero 2 6 (by decide)
  have z27 := hF_zero 2 7 (by decide); have z34 := hF_zero 3 4 (by decide)
  have z35 := hF_zero 3 5 (by decide); have z36 := hF_zero 3 6 (by decide)
  have z37 := hF_zero 3 7 (by decide); have z41 := hF_zero 4 1 (by decide)
  have z42 := hF_zero 4 2 (by decide); have z43 := hF_zero 4 3 (by decide)
  have z45 := hF_zero 4 5 (by decide); have z46 := hF_zero 4 6 (by decide)
  have z47 := hF_zero 4 7 (by decide); have z52 := hF_zero 5 2 (by decide)
  have z53 := hF_zero 5 3 (by decide); have z56 := hF_zero 5 6 (by decide)
  have z57 := hF_zero 5 7 (by decide); have z61 := hF_zero 6 1 (by decide)
  have z63 := hF_zero 6 3 (by decide); have z65 := hF_zero 6 5 (by decide)
  have z67 := hF_zero 6 7 (by decide)
  have hin0 : F 0 0 + F 1 0 + F 2 0 + F 3 0 + F 4 0 + F 5 0 + F 6 0 + F 7 0 = 2 * n 0 := by
    have h := hF_col 0; rw [Fin.sum_univ_eight] at h; omega
  have hin2 : F 2 2 + F 3 2 + F 6 2 + F 7 2 = 2 * n 2 := by
    have h := hF_col 2; rw [Fin.sum_univ_eight] at h; omega
  have hin5 : F 5 5 + F 7 5 = 2 * n 5 := by
    have h := hF_col 5; rw [Fin.sum_univ_eight] at h; omega
  have hout5 : F 5 0 + F 5 1 + F 5 4 + F 5 5 = 2 * p 5 := by
    have h := hF_row 5; rw [Fin.sum_univ_eight] at h; omega
  have hout7 : F 7 0 + F 7 1 + F 7 2 + F 7 3 + F 7 4 + F 7 5 + F 7 6 + F 7 7 = 2 * p 7 := by
    have h := hF_row 7; rw [Fin.sum_univ_eight] at h; omega
  have hX0_eq4 : F 1 0 + F 3 0 + F 3 2 + F 5 0 + F 5 4 + F 7 0 + F 7 2 + F 7 4 + F 7 6 = 4 := by
    have h := hcH_0; rw [hX₀_eq, hcutH_regionSet] at h
    simp only [Fin.sum_univ_eight] at h
    norm_num [Finset.mem_insert, Finset.mem_singleton] at h
    omega
  have hX1_eq4 : F 2 0 + F 3 0 + F 3 1 + F 6 0 + F 6 4 + F 7 0 + F 7 1 + F 7 4 + F 7 5 = 4 := by
    have h := hcH_1; rw [hX₁_eq, hcutH_regionSet] at h
    simp only [Fin.sum_univ_eight] at h
    norm_num [Finset.mem_insert, Finset.mem_singleton] at h
    omega
  have hX2_eq4 : F 4 0 + F 5 0 + F 5 1 + F 6 0 + F 6 2 + F 7 0 + F 7 1 + F 7 2 + F 7 3 = 4 := by
    have h := hcH_2; rw [hX₂_eq, hcutH_regionSet] at h
    simp only [Fin.sum_univ_eight] at h
    norm_num [Finset.mem_insert, Finset.mem_singleton] at h
    omega
  have hrc0 : (reg 0).card = p 0 + n 0 := (hreg_card 0).trans (by rw [hreg_W₀_card 0]; simp)
  have hrc1 : (reg 1).card = p 1 + n 1 + 1 := (hreg_card 1).trans (by rw [hreg_W₀_card 1]; simp)
  have hrc2 : (reg 2).card = p 2 + n 2 := (hreg_card 2).trans (by rw [hreg_W₀_card 2]; simp)
  have hrc3 : (reg 3).card = p 3 + n 3 + 1 := (hreg_card 3).trans (by rw [hreg_W₀_card 3]; simp)
  have hrc4 : (reg 4).card = p 4 + n 4 + 1 := (hreg_card 4).trans (by rw [hreg_W₀_card 4]; simp)
  have hrc5 : (reg 5).card = p 5 + n 5 := (hreg_card 5).trans (by rw [hreg_W₀_card 5]; simp)
  have hrc6 : (reg 6).card = p 6 + n 6 + 1 := (hreg_card 6).trans (by rw [hreg_W₀_card 6]; simp)
  have hrc7 : (reg 7).card = p 7 + n 7 := (hreg_card 7).trans (by rw [hreg_W₀_card 7]; simp)
  have hcompl_ge : ∀ {S : Finset (Fin 8)} {a b : Fin 8},
      a ≠ b → a ∉ S → b ∉ S →
      (reg a).card + (reg b).card ≤ (Finset.univ \ regionSet S).card := by
    intro S a b hab ha hb
    rw [hregionSet_compl S, hregionSet_card (Finset.univ \ S)]
    have hpair : ∑ x ∈ ({a, b} : Finset (Fin 8)), (reg x).card = (reg a).card + (reg b).card :=
      Finset.sum_pair hab
    rw [← hpair]
    refine Finset.sum_le_sum_of_subset fun x hx => ?_
    rcases Finset.mem_insert.mp hx with hxa | hx'
    · rw [hxa]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩
    · rw [Finset.mem_singleton.mp hx']
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩
  have hC1 : 4 ≤ F 1 0 + F 3 0 + F 3 2 + F 5 1 + F 7 1 + F 7 3 := by
    let S₁ : Finset (Fin 8) := {1, 3}
    have hv1 : 4 ≤ (regionSet S₁).card := by
      rw [hregionSet_card S₁]
      have hp : ∑ x ∈ S₁, (reg x).card = (reg 1).card + (reg 3).card :=
        Finset.sum_pair (by decide : (1 : Fin 8) ≠ 3)
      omega
    have hvc1 : 4 ≤ (Finset.univ \ regionSet S₁).card := by
      have hle := hcompl_ge (S := S₁) (a := 4) (b := 6) (by decide) (by decide) (by decide)
      omega
    have hcut := t_add_two_le_cutEdges_of_cyclicallySixConnected hcubic hcyc6
      (regionSet S₁) (by decide) le_rfl hv1 hvc1
    rw [hcut_regionSet S₁, hcutH_regionSet S₁] at hcut
    simp only [Fin.sum_univ_eight] at hcut
    norm_num [S₁, Finset.mem_insert, Finset.mem_singleton] at hcut
    omega
  let S₂ : Finset (Fin 8) := {0, 1, 5}
  have hS₂_card : (regionSet S₂).card = p 0 + n 0 + p 1 + n 1 + p 5 + n 5 + 1 := by
    rw [hregionSet_card S₂]
    have hp1 : ∑ x ∈ S₂, (reg x).card = (reg 0).card + ∑ x ∈ ({1, 5} : Finset (Fin 8)), (reg x).card :=
      Finset.sum_insert (by decide : (0 : Fin 8) ∉ ({1, 5} : Finset (Fin 8)))
    have hp2 : ∑ x ∈ ({1, 5} : Finset (Fin 8)), (reg x).card = (reg 1).card + (reg 5).card :=
      Finset.sum_pair (by decide : (1 : Fin 8) ≠ 5)
    omega
  have hvc2 : 4 ≤ (Finset.univ \ regionSet S₂).card := by
    have hle := hcompl_ge (S := S₂) (a := 4) (b := 6) (by decide) (by decide) (by decide)
    omega
  have hC2_4 : 4 ≤ F 2 0 + F 3 0 + F 3 1 + F 4 0 + F 5 4 + F 6 0 + F 7 0 + F 7 1 + F 7 5 := by
    have hcut := t_add_two_le_cutEdges_of_cyclicallySixConnected hcubic hcyc6
      (regionSet S₂) (by decide : 1 ≤ 3) (by decide : 3 ≤ 4) (by omega) (by omega)
    rw [hcut_regionSet S₂, hcutH_regionSet S₂] at hcut
    simp only [Fin.sum_univ_eight] at hcut
    norm_num [S₂, Finset.mem_insert, Finset.mem_singleton] at hcut
    omega
  have hC2_5 : 4 ≤ p 0 + n 0 + p 1 + n 1 + p 5 + n 5 + 1 →
      5 ≤ F 2 0 + F 3 0 + F 3 1 + F 4 0 + F 5 4 + F 6 0 + F 7 0 + F 7 1 + F 7 5 := by
    intro h4
    have hcut := t_add_two_le_cutEdges_of_cyclicallySixConnected hcubic hcyc6
      (regionSet S₂) (by decide : 1 ≤ 4) le_rfl (by omega) hvc2
    rw [hcut_regionSet S₂, hcutH_regionSet S₂] at hcut
    simp only [Fin.sum_univ_eight] at hcut
    norm_num [S₂, Finset.mem_insert, Finset.mem_singleton] at hcut
    omega
  let S₃ : Finset (Fin 8) := {2, 6, 7}
  have hS₃_card : (regionSet S₃).card = p 2 + n 2 + p 6 + n 6 + p 7 + n 7 + 1 := by
    rw [hregionSet_card S₃]
    have hp1 : ∑ x ∈ S₃, (reg x).card = (reg 2).card + ∑ x ∈ ({6, 7} : Finset (Fin 8)), (reg x).card :=
      Finset.sum_insert (by decide : (2 : Fin 8) ∉ ({6, 7} : Finset (Fin 8)))
    have hp2 : ∑ x ∈ ({6, 7} : Finset (Fin 8)), (reg x).card = (reg 6).card + (reg 7).card :=
      Finset.sum_pair (by decide : (6 : Fin 8) ≠ 7)
    omega
  have hvc3 : 4 ≤ (Finset.univ \ regionSet S₃).card := by
    have hle := hcompl_ge (S := S₃) (a := 1) (b := 3) (by decide) (by decide) (by decide)
    omega
  have hC3_5 : 4 ≤ p 2 + n 2 + p 6 + n 6 + p 7 + n 7 + 1 →
      5 ≤ F 2 0 + F 3 2 + F 6 0 + F 6 4 + F 7 0 + F 7 1 + F 7 3 + F 7 4 + F 7 5 := by
    intro h4
    have hcut := t_add_two_le_cutEdges_of_cyclicallySixConnected hcubic hcyc6
      (regionSet S₃) (by decide : 1 ≤ 4) le_rfl (by omega) hvc3
    rw [hcut_regionSet S₃, hcutH_regionSet S₃] at hcut
    simp only [Fin.sum_univ_eight] at hcut
    norm_num [S₃, Finset.mem_insert, Finset.mem_singleton] at hcut
    omega
  have hC4_4 : 4 ≤ F 6 0 + F 6 2 + F 6 4 + F 7 6 := by
    let S₄ : Finset (Fin 8) := {6}
    have hv4 : 3 ≤ (regionSet S₄).card := by
      rw [hregionSet_card S₄, Finset.sum_singleton]
      omega
    have hvc4 : 3 ≤ (Finset.univ \ regionSet S₄).card := by
      have hle := hcompl_ge (S := S₄) (a := 1) (b := 3) (by decide) (by decide) (by decide)
      omega
    have hcut := t_add_two_le_cutEdges_of_cyclicallySixConnected hcubic hcyc6
      (regionSet S₄) (by decide : 1 ≤ 3) (by decide : 3 ≤ 4) hv4 hvc4
    rw [hcut_regionSet S₄, hcutH_regionSet S₄] at hcut
    simp only [Fin.sum_univ_eight] at hcut
    norm_num [S₄, Finset.mem_singleton] at hcut
    omega
  exact branch1_venn_unsat_fast
    (p 0) (n 0) (p 1) (n 1) (p 2) (n 2) (p 5) (n 5) (p 6) (n 6) (p 7) (n 7)
    (F 0 0) (F 1 0) (F 2 0) (F 2 2) (F 3 0) (F 3 1) (F 3 2) (F 4 0)
    (F 5 0) (F 5 1) (F 5 4) (F 5 5) (F 6 0) (F 6 2) (F 6 4)
    (F 7 0) (F 7 1) (F 7 2) (F 7 3) (F 7 4) (F 7 5) (F 7 6) (F 7 7)
    hleaf1 hin0 hin2 hin5 hout5 hout7 hX0_eq4 hX1_eq4 hX2_eq4 hC1 hC2_4 hC2_5 hC3_5 hC4_4

/-- **Unconditional `3 K_2`-Matching Reduction on Cyclically `6`-Edge-Connected Cubic Graphs at `r_f(G) = 3`**:
with the `K_{1,3}` hub-claw branch unconditionally eliminated by
`hasNowhereZeroIntFlow_five_of_cyclicallySixConnected_hubClaw_intFourFlow`, every cyclically
`6`-edge-connected loopless cubic multigraph `G` with `flowResistance G = 3` and every minimal
integer `4`-flow `f` (`(zeroEdges f).card = 3`) satisfies either `HasNowhereZeroIntFlow G 5`, or
`Z(f)` is a `3 K_2` matching (`|V(Z(f))| = 6`) belonging to one of the two `3 K_2` configurations:
1. **Six-Arm `3 K_2` Matching (`ω(G) = 6`)**: `6` pairwise disjoint `≥ 7`-cut monochromatic
   `a`-boundary Kempe arms;
2. **Canonical `(1, 1, 4)` Cross-Joined `3 K_2` Matching (`ω'(G) = 4, ω(G) ≥ 6`)**:
   `partnerVerts G φ (1, 0) = {u₁}`, `partnerVerts G φ (0, 1) = {u₂}`,
   `partnerVerts G φ (1, 1) = {v₁, v₂, u₃, v₃}`, unique `((1, 0), (0, 1))`-cross-join `{u₁, u₂}`,
   two disjoint `≥ 7`-cut `(0, 1)`-monochromatic `((1, 0), (1, 1))`-arms, and two disjoint
   `≥ 7`-cut `(1, 0)`-monochromatic `((0, 1), (1, 1))`-arms. -/
theorem cyclicallySixConnected_flowResistance_three_threeMatching_classification
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    (hcyc6 : IsCyclicallyKEdgeConnected G 6) (hrf3 : flowResistance G = 3)
    {f : E → ℤ} (hf : IsIntFourFlow G f) (hZ3 : (zeroEdges f).card = 3) :
    HasNowhereZeroIntFlow G 5 ∨
    ((∀ w : V, (incidentEdges G w ∩ zeroEdges f).card ≤ 1) ∧
      (edgeEndpoints G (zeroEdges f)).card = 6 ∧
      (((weakOddness G = 4 ∨ weakOddness G = 6) ∧ oddness G = 6 ∧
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
            e₃ ∈ cutEdges G K₃' ∧ cutEdges G K₃' \ {e₃} ⊆ colorEdges φ (1, 0))))) := by
  have hbr : IsBridgeless G := isBridgeless_of_isLooplessCubic_of_cyclicallySixConnected hcubic hcyc6
  by_cases h5 : HasNowhereZeroIntFlow G 5
  · exact Or.inl h5
  · rcases cyclicallySixConnected_flowResistance_three_master_classification
        hbr hcubic hcyc6 hrf3 hf hZ3 with
      ⟨_, h5'⟩ | ⟨_, h, _, _, _, _, _, _, _, hZf_eq, _⟩ |
      ⟨hmatch, hD6, φ', a, b, cStar, hφ', hZφ', ha, hb, hcs, hbcs, ha_eq, hdisj6, harms6⟩ |
      ⟨hmatch, hD6, hex_lift, hall_join⟩
    · exact Or.inl h5'
    · exact Or.inl (hasNowhereZeroIntFlow_five_of_cyclicallySixConnected_hubClaw_intFourFlow
        hcubic hcyc6 hf (hZf_eq.le))
    · right
      refine ⟨hmatch, hD6, Or.inl ?_⟩
      have hba : b ≠ a := by
        intro h; apply hcs
        have : ∀ x y : ZMod 2 × ZMod 2, x + (x + y) = y := by decide
        have hz : ∀ x : ZMod 2 × ZMod 2, x + x = 0 := by decide
        have h1 := this b cStar; rw [← ha_eq, ← h, hz] at h1; exact h1.symm
      have hcsa : cStar ≠ a := by
        intro h; apply hb
        have : ∀ x y : ZMod 2 × ZMod 2, (x + y) + y = x := by decide
        have hz : ∀ x : ZMod 2 × ZMod 2, x + x = 0 := by decide
        have h1 := this b cStar; rw [← ha_eq, ← h, hz] at h1; exact h1.symm
      have hm_φ' : ∀ w : V, (incidentEdges G w ∩ zeroEdges φ').card ≤ 1 := by rwa [hZφ']
      have hD_φ' : (edgeEndpoints G (zeroEdges φ')).card ≤ 6 := by rw [hZφ', hD6]
      have havoid : ∀ u ∈ edgeEndpoints G (zeroEdges φ'),
          (incidentEdges G u ∩ colorEdges φ' a).card = 0 := by
        intro u hu
        rcases exists_hasPartnerColor_of_zeroDeg_eq_one hcubic hφ'
            (zeroDeg_eq_one_of_mem_matching hm_φ' hu) with ⟨cu, hcu, hcu_zero⟩
        by_cases hcua : cu = a
        · exfalso
          have hua : u ∈ partnerVerts G φ' a := (mem_partnerVerts_iff ha u).mpr ⟨hu, hcua ▸ hcu⟩
          have hsingle := compOf_kempeEdges_eq_singleton_of_mem_third_partnerVerts
            hcubic hφ' hm_φ' hb hcs ha hba hcsa hua
          have h7 := (harms6 u (hZφ' ▸ hu)).2.2.2.1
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
      have ho_le6 : oddness G ≤ 6 :=
        oddness_le_six_of_threeMatching_avoiding_color hcubic hφ' hm_φ' hD_φ' ha havoid
      have ho_gt4 : ¬ (oddness G ≤ 4) := fun hle4 =>
        h5 (hasNowhereZeroIntFlow_five_of_cyclicallySixConnected_oddness_le_four hbr hcubic hcyc6 hle4)
      rcases even_oddness_of_isLooplessCubic hcubic with ⟨ko, hko⟩
      have ho_eq6 : oddness G = 6 := by omega
      have hwo_ge4 : 4 ≤ weakOddness G := four_le_weakOddness_of_not_fiveFlow hbr hcubic h5
      have hwo_le6 : weakOddness G ≤ 6 := by
        have := weakOddness_le_two_mul_flowResistance hcubic (G := G)
        omega
      rcases even_weakOddness_of_isLooplessCubic hcubic with ⟨kw, hkw⟩
      have hwo_46 : weakOddness G = 4 ∨ weakOddness G = 6 := by omega
      exact ⟨hwo_46, ho_eq6, φ', a, b, cStar, hφ', hZφ', ha, hb, hcs, hbcs, ha_eq, hdisj6, harms6⟩
    · rcases exists_canonical_four_one_one_arms_of_allPairsCrossJoin
          hbr hcubic hcyc6 hrf3 hZ3 hmatch hD6 hex_lift hall_join with h5' | hcan
      · exact Or.inl h5'
      · exact Or.inr ⟨hmatch, hD6, Or.inr hcan⟩

end TruthMines.TutteFiveFlowConjecture
