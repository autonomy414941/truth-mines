/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.ErdosHajnal.C6SequentialCommonFiberAndChordLock

/-!
# Complete Deep-Shell (`s ≥ 3`) Bridge-Hub Elimination and Macroscopic Private-Fiber `2 K_2`-Free Chain Dichotomy for Single-Forbidden `C_6`

This module eliminates the entire bridge-hub branch across all deep BFS shells `L_s(r₀)` (`3 ≤ s`)
on primal bounded-degree cores `U' ⊆ W` under **unchanged `hE_pivot`**, confining bridge-hub
configurations exclusively to single-layer `L_2(u₀)`:

1. **Complete Deep-Shell (`s ≥ 3`) Bridge-Hub Elimination & Full Heavy-Probe Unification**
   (`primalCore_radiusThreeLock_or_deepFullHeavyProbes_of_inducedFree_cycleGraph_six`):
   * On any `< |U'| / 32`-degree half-core `U' ⊆ W` (`64 ≤ W.card`, `W.card < 2 * U'.card`,
     `64 ≤ K₀`, `8 ≤ a`, `subIndepNum G W = a`, `hno_pure`) in an `InducedFree (cycleGraph 6)`
     graph `G` (`0 < c`, unchanged `hE_pivot`), **either** some `u₀ ∈ U'` enters radius-`3` lock
     `7 * U'.card < 8 * |B_3({u₀})|` (collapsing to `L_2(u₀)`), **or** `W` closes its scale-free
     active potential immediately, **or** `G[U']` concentrates into a deep single layer `L_s(r₀)`
     (`3 ≤ s`) inside the giant component `C_star` where `2 ^ 32 * deg_{U'}(z_R) < U'.card ≤ W.card`
     **refutes every `W.card < 2 ^ 30 * |F_L(z_R)|` bridge hub (`W.card < W.card`)**, forcing
     `(U_left_act, U_right_act)` directly into full-size `((7 * a) / 8 + 1)` heavy probes
     `(I_A, I_B)` (`2 * 37 * 22 = 1628 ≤ 16384`).
2. **Macroscopic Shared-vs.-Private Fiber Split & `2 K_2`-Free Chain Law Across `z_1 ≁ z_2`**
   (`nonAdj_macroscopicBridgePair_commonOrPrivateChain_of_inducedFree_cycleGraph_six`):
   * Across any non-adjacent bridge pair `z_1 ≁ z_2` with `W.card ≤ K_1 * |F_1|` and
     `W.card ≤ K_1 * |F_2|`, either `F_{12} = F_1 ∩ F_2` already has `W.card ≤ (2 * K_1) * |F_{12}|`
     or **both** private fibers `P_1 = F_1 \ F_{12}` and `P_2 = F_2 \ F_{12}` satisfy
     `W.card < (2 * K_1) * |P_i|` and forbid induced `2 K_2` matchings of `G`-edges between any
     independent subsets `J_1 ⊆ P_1`, `J_2 ⊆ P_2`.
-/

@[expose] public section

set_option autoImplicit false

open Finset SimpleGraph

namespace TruthMines.ErdosHajnal

section ClassicalDeepShellBridgeEliminationSection

open Classical

/-- **Complete Deep-Shell (`s ≥ 3`) Bridge-Hub Elimination & Full-Size `((7 a) / 8 + 1)` Heavy-Probe
Unification Under Unchanged `hE_pivot`**:
Let `G` satisfy `InducedFree (cycleGraph 6) G`, and let `U' ⊆ W` (`64 ≤ W.card`,
`W.card < 2 * U'.card`, `64 ≤ K₀`, `8 ≤ a`, `subIndepNum G W = a`, `0 < c`,
`(c * Real.log 128) / (- Real.log (15 / 16)) ≤ E`,
`∀ u ∈ U', 32 * (U'.filter (fun w => G.Adj u w)).card < U'.card`) on a `(1 / K₀)`-pure-pair-free
node `W`. Then **either**:
1. **Single-Root Radius-`3` Lock (`→ L_2(u₀)`)**:
   `∃ u₀ ∈ U', 7 * U'.card < 8 * (iteratedBall G U' {u₀} 3).card`,
2. **Immediate Scale-Free Potential Closure**:
   `∃ Z ⊆ W, Z.Nonempty ∧ Z.card < W.card ∧ (W.card : ℝ) ^ c * (subIndepNum G Z : ℝ) ^ E ≤ (Z.card : ℝ) ^ c * (a : ℝ) ^ E`, **or**
3. **Deep Single-Layer `L_s(r₀)` (`3 ≤ s`) Full-Size `((7 * a) / 8 + 1)` Heavy Probes (Zero Bridge
   Hubs)**:
   `∃ (r₀ : V) (s : ℕ) (U_L U_R I_A I_B : Finset V)`, `r₀ ∈ U'`, `3 ≤ s`,
   `U_L ⊆ bfsLayer G U' {r₀} s`, `U_R ⊆ bfsLayer G U' {r₀} s`, `Disjoint U_L U_R`,
   `W.card ≤ 18 * U_L.card`, `W.card ≤ 22 * U_R.card`, `I_A ⊆ U_L`, `I_B ⊆ U_R`,
   `G.IsIndepSet (I_A : Set V)`, `G.IsIndepSet (I_B : Set V)`,
   `I_A.card = (7 * a) / 8 + 1`, `I_B.card = (7 * a) / 8 + 1`, every `x ∈ I_A` and `y ∈ I_B` has
   macroscopic `(> 7 * a / 8)`-persisting non-neighborhoods in `(U_R, U_L)`, and `(I_A, I_B)`
   carries an exact `((3 * a) / 8 + 1) × ((3 * a) / 8 + 1)` complete pair or an induced `2 K_2`
   of non-edges with complete common-neighbor residual. -/
theorem primalCore_radiusThreeLock_or_deepFullHeavyProbes_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W U' : Finset V} {K₀ a : ℕ} {c E : ℝ}
    (hc_pos : 0 < c)
    (hE_pivot : (c * Real.log 128) / (- Real.log (15 / 16)) ≤ E)
    (hW_64 : 64 ≤ W.card)
    (hK₀_64 : 64 ≤ K₀)
    (ha_ge8 : 8 ≤ a)
    (hW_ind : subIndepNum G W = a)
    (hU'_W : U' ⊆ W)
    (hW_lt_2U : W.card < 2 * U'.card)
    (hU'_deg : ∀ u ∈ U', 32 * (U'.filter (fun w => G.Adj u w)).card < U'.card)
    (hno_pure : ¬ ∃ A B : Finset V,
      A ⊆ W ∧ B ⊆ W ∧ W.card ≤ K₀ * A.card ∧ W.card ≤ K₀ * B.card ∧ IsPurePair G A B) :
    (∃ u₀ ∈ U', 7 * U'.card < 8 * (iteratedBall G U' {u₀} 3).card) ∨
    (∃ Z ⊆ W, Z.Nonempty ∧ Z.card < W.card ∧
      (W.card : ℝ) ^ c * (subIndepNum G Z : ℝ) ^ E ≤ (Z.card : ℝ) ^ c * (a : ℝ) ^ E) ∨
    (∃ (r₀ : V) (s : ℕ) (U_L U_R I_A I_B : Finset V),
      r₀ ∈ U' ∧ 3 ≤ s ∧
      U_L ⊆ bfsLayer G U' {r₀} s ∧ U_R ⊆ bfsLayer G U' {r₀} s ∧ Disjoint U_L U_R ∧
      W.card ≤ 18 * U_L.card ∧ W.card ≤ 22 * U_R.card ∧
      I_A ⊆ U_L ∧ I_B ⊆ U_R ∧
      G.IsIndepSet (I_A : Set V) ∧ G.IsIndepSet (I_B : Set V) ∧
      I_A.card = (7 * a) / 8 + 1 ∧ I_B.card = (7 * a) / 8 + 1 ∧
      (∀ x ∈ I_A,
        U_R.card < 74 * (U_R.filter (fun y => ¬ G.Adj x y)).card ∧
        7 * a < 8 * subIndepNum G (U_R.filter (fun y => ¬ G.Adj x y))) ∧
      (∀ y ∈ I_B,
        U_L.card < 74 * (U_L.filter (fun x => ¬ G.Adj x y)).card ∧
        7 * a < 8 * subIndepNum G (U_L.filter (fun x => ¬ G.Adj x y))) ∧
      ((∃ P_A ⊆ I_A, ∃ P_B ⊆ I_B,
          (3 * a) / 8 + 1 ≤ P_A.card ∧ (3 * a) / 8 + 1 ≤ P_B.card ∧ IsCompletePair G P_A P_B) ∨
       (∃ u₁ ∈ I_A, ∃ u₂ ∈ I_A, ∃ v₁ ∈ I_B, ∃ v₂ ∈ I_B,
          ¬ G.Adj u₁ v₁ ∧ ¬ G.Adj u₂ v₂ ∧ G.Adj u₁ v₂ ∧ G.Adj u₂ v₁ ∧
          IsCompletePair G
            (I_A.filter (fun x => G.Adj x v₁ ∧ G.Adj x v₂))
            (I_B.filter (fun y => G.Adj u₁ y ∧ G.Adj u₂ y))))) := by
  have hU'_33 : 33 ≤ U'.card := by omega
  have ha_pos : 1 ≤ a := by omega
  have hW_pos : 1 ≤ W.card := by omega
  have hno_anti8 : ∀ {A B : Finset V}, A ⊆ U' → B ⊆ U' →
      U'.card ≤ 8 * A.card → U'.card ≤ 8 * B.card → ¬ IsAnticompletePair G A B := by
    intro A B hAU hBU h8A h8B hanti
    have hKA : W.card ≤ K₀ * A.card := by
      have : 16 * A.card ≤ K₀ * A.card := Nat.mul_le_mul_right _ (by omega)
      omega
    have hKB : W.card ≤ K₀ * B.card := by
      have : 16 * B.card ≤ K₀ * B.card := Nat.mul_le_mul_right _ (by omega)
      omega
    exact hno_pure ⟨A, B, hAU.trans hU'_W, hBU.trans hU'_W, hKA, hKB, Or.inr hanti⟩
  rcases anticompletePair_or_giantComponent G (by omega : 8 ≤ U'.card) with
    ⟨A, B, hAU, hBU, h8A, h8B, hanti⟩ |
    ⟨C_star, hC_U', h7_8_C, _, hC_eq_all⟩
  · exact (hno_anti8 hAU hBU h8A h8B hanti).elim
  · rcases primalGiant_allCenters_radiusThreeLock_or_expSmallTwoBalls G
        hc_pos hE_pivot ha_pos hW_ind hU'_W hC_U' hW_lt_2U h7_8_C with
      ⟨u₀, hu₀C, hlock3⟩ | hclose0 | hall_exp
    · exact Or.inl ⟨u₀, hC_U' hu₀C, hlock3⟩
    · exact Or.inr (Or.inl hclose0)
    · -- Extract `2 ^ 32` degree bound and clear `2 ^ 293`/`2 ^ 294` before arithmetic!
      have hno_lock_all : ∀ u ∈ C_star, U'.card ≤ 8 * (U' \ iteratedBall G U' {u} 3).card :=
        fun u hu => (hall_exp u hu).1
      have hdeg_32pow : ∀ u ∈ C_star,
          2 ^ 32 * (U'.filter (fun y => G.Adj u y)).card < U'.card := by
        intro u hu
        have h293 := (hall_exp u hu).2.2.2
        have hpow : 2 ^ 32 ≤ 2 ^ 293 :=
          Nat.pow_le_pow_right (Nat.succ_pos 1) (Nat.le_add_right 32 261)
        exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hpow) h293
      clear hall_exp
      obtain ⟨r₀, hr₀C⟩ : C_star.Nonempty := Finset.card_pos.mp (by omega)
      have hr₀U' : r₀ ∈ U' := hC_U' hr₀C
      have hball1_r₀ : 8 * (iteratedBall G U' {r₀} 1).card < U'.card := by
        have hsub : iteratedBall G U' {r₀} 1 ⊆ insert r₀ (U'.filter (fun w => G.Adj r₀ w)) := by
          intro w hw
          rcases (mem_iteratedBall_one_singleton_iff G hr₀U').mp hw with ⟨hwU, rfl | hadj⟩
          · exact Finset.mem_insert_self w _
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hwU, hadj⟩)
        have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        have hdeg0 := hU'_deg r₀ hr₀U'
        omega
      have hgiant_r₀ : 7 * U'.card < 8 * (iteratedBall G U' {r₀} U'.card).card := by
        rw [hC_eq_all r₀ hr₀C]; exact h7_8_C
      rcases bfs_anticompletePair_or_twoLayer_concentration G
          (by omega : 8 ≤ U'.card) hr₀U' hball1_r₀ hgiant_r₀ with
        ⟨A, B, hAU, hBU, h8A, h8B, hanti⟩ |
        ⟨t, ht2, _, h8_in, h8_out, h3_4_shell⟩
      · exact (hno_anti8 hAU hBU h8A h8B hanti).elim
      · obtain ⟨_, hdeep⟩ := primalGiant_deepSingleLayer_activeCrossHalves G
          hc_pos hE_pivot hW_64 hK₀_64 ha_pos hW_ind hU'_W hW_lt_2U hr₀U' hU'_deg
          (hno_lock_all r₀ hr₀C) ht2 h8_in h8_out h3_4_shell hno_pure
        rcases hdeep with hclose1 |
          ⟨s, _, U_left, U_right, U_left_act, U_right_act, hs3, _, _, hsmall_pre,
           _, hUl_Ls, hUr_Ls, _, _, _, _, hUla_Ul, hUra_Ur, hdisj_act, h5_64_L, h1_16_R⟩
        · exact Or.inr (Or.inl hclose1)
        · clear hsmall_pre
          have hLs_C : bfsLayer G U' {r₀} s ⊆ C_star := by
            have hCr : IsClosedIn G U' C_star := by
              rw [← hC_eq_all r₀ hr₀C]
              exact isClosedIn_iteratedBall_card G U' {r₀}
            have hS_sub : ({r₀} : Finset V) ∩ U' ⊆ C_star := by
              intro z hz
              rw [Finset.mem_singleton.mp (Finset.mem_inter.mp hz).1]
              exact hr₀C
            exact (bfsLayer_subset_iteratedBall G U' {r₀} s).trans
              (iteratedBall_subset_of_isClosedIn G hCr hS_sub s)
          have hLs_W : bfsLayer G U' {r₀} s ⊆ W :=
            (bfsLayer_subset G U' {r₀} s).trans hU'_W
          have hUla_W : U_left_act ⊆ W := (hUla_Ul.trans hUl_Ls).trans hLs_W
          have hUra_W : U_right_act ⊆ W := (hUra_Ur.trans hUr_Ls).trans hLs_W
          rcases activeCrossHalf_threeQuarter_fifteenSixteenthsPacking_or_dropClosure G
              hc_pos hE_pivot hW_pos ha_pos hW_ind hUla_W (by omega) with
            ⟨Z_L, hZL, hZL_ne, hZL_lt, _, _, hZL_pot⟩ |
            ⟨T_L, J_L, hTL_pos, hJL_disj, h3_4_L, _, hJL_props⟩
          · exact Or.inr (Or.inl ⟨Z_L, hZL.trans hUla_W, hZL_ne, hZL_lt, hZL_pot⟩)
          · rcases activeCrossHalf_threeQuarter_fifteenSixteenthsPacking_or_dropClosure G
                hc_pos hE_pivot hW_pos ha_pos hW_ind hUra_W (by omega) with
              ⟨Z_R, hZR, hZR_ne, hZR_lt, _, _, hZR_pot⟩ |
              ⟨T_R, J_R, hTR_pos, hJR_disj, h3_4_R, _, hJR_props⟩
            · exact Or.inr (Or.inl ⟨Z_R, hZR.trans hUra_W, hZR_ne, hZR_lt, hZR_pot⟩)
            · rcases bipartite_crossHalf_hubPinning_or_quadraticNonEdges_of_inducedFree_cycleGraph_six
                  (a := a) hfree hTL_pos hTR_pos (D_q := 6000000) (by decide)
                  hUla_W hUra_W hdisj_act
                  (fun u => (hJL_props u).1) (fun v => (hJR_props v).1)
                  hJL_disj hJR_disj
                  (fun u => (hJL_props u).2.1) (fun v => (hJR_props v).2.1)
                  (fun u => (hJL_props u).2.2) (fun v => (hJR_props v).2.2) with
                ⟨v₀, z_R, hzR_J, h49_256, _⟩ | hquad_non
              · -- Contradiction: `z_R ∈ C_star` has degree `< |U'| / 2 ^ 32` while `|W| < 2 ^ 30 * |F_L|`!
                exfalso
                have hzR_C : z_R ∈ C_star :=
                  hLs_C (hUr_Ls (hUra_Ur ((hJR_props v₀).1 hzR_J)))
                have hFL_sub : U_left_act.filter (fun z => G.Adj z_R z) ⊆
                    U'.filter (fun z => G.Adj z_R z) :=
                  Finset.filter_subset_filter _
                    ((hUla_Ul.trans hUl_Ls).trans (bfsLayer_subset G U' {r₀} s))
                have hFL_le := Finset.card_le_card hFL_sub
                have hdeg_zR := hdeg_32pow z_R hzR_C
                have hU'_le_W := Finset.card_le_card hU'_W
                have h15_256 : 15 * W.card < 256 * (Finset.univ.biUnion J_L).card := by omega
                have h735 : 735 * W.card <
                    256 * 256 * 6000000 * (U_left_act.filter (fun z => G.Adj z_R z)).card := by
                  nlinarith
                omega
              · -- Bridge hubs eliminated! Force full-size `((7 * a) / 8 + 1)` heavy probes `(I_A, I_B)`!
                let U_JL := Finset.univ.biUnion J_L
                let U_JR := Finset.univ.biUnion J_R
                have hUJL_Ls : U_JL ⊆ bfsLayer G U' {r₀} s :=
                  (Finset.biUnion_subset.mpr (fun u _ => (hJL_props u).1)).trans
                    (hUla_Ul.trans hUl_Ls)
                have hUJR_Ls : U_JR ⊆ bfsLayer G U' {r₀} s :=
                  (Finset.biUnion_subset.mpr (fun v _ => (hJR_props v).1)).trans
                    (hUra_Ur.trans hUr_Ls)
                have hdisj_J : Disjoint U_JL U_JR :=
                  hdisj_act.mono
                    (Finset.biUnion_subset.mpr (fun u _ => (hJL_props u).1))
                    (Finset.biUnion_subset.mpr (fun v _ => (hJR_props v).1))
                have h18_L : W.card ≤ 18 * U_JL.card := by dsimp only [U_JL]; omega
                have h22_R : W.card ≤ 22 * U_JR.card := by dsimp only [U_JR]; omega
                have hUJL_pos : 1 ≤ U_JL.card := by omega
                have hUJR_pos : 1 ≤ U_JR.card := by omega
                have h37 : U_JL.card * U_JR.card < 37 * bipNonedges G U_JL U_JR := by
                  have hp : 1 ≤ U_JL.card * U_JR.card := Nat.mul_pos hUJL_pos hUJR_pos
                  change (5999999 * U_JL.card) * U_JR.card ≤
                    216000000 * bipNonedges G U_JL U_JR at hquad_non
                  rw [Nat.mul_assoc] at hquad_non
                  omega
                rcases macroscopic_bipartiteNonEdges_sevenEighthsDrop_or_fullIndepProbes
                    hfree hc_pos hE_pivot ha_ge8 hW_ind (B_den := 37) (by decide)
                    hUJL_pos hUJR_pos (hUJL_Ls.trans hLs_W) (hUJR_Ls.trans hLs_W)
                    hdisj_J h18_L h22_R (by decide) (by decide) h37 with
                  ⟨Z, hZW, hZ_ne, hZ_lt, _, _, hZ_pot⟩ |
                  ⟨I_A, hIA, I_B, hIB, hIA_ind, hIB_ind, hIA_c, hIB_c, hIA_all, hIB_all, hcp_or_2k2⟩
                · exact Or.inr (Or.inl ⟨Z, hZW, hZ_ne, hZ_lt, hZ_pot⟩)
                · right; right
                  exact ⟨r₀, s, U_JL, U_JR, I_A, I_B, hr₀U', hs3,
                    hUJL_Ls, hUJR_Ls, hdisj_J, h18_L, h22_R, hIA, hIB,
                    hIA_ind, hIB_ind, hIA_c, hIB_c, hIA_all, hIB_all, hcp_or_2k2⟩

/-- **Macroscopic Shared-vs.-Private Fiber Split & `2 K_2`-Free Chain Law Across `z₁ ≁ z₂`**:
Let `G` satisfy `InducedFree (cycleGraph 6) G`, `U_L ⊆ W`, and `z₁, z₂ : V` with `¬ G.Adj z₁ z₂`
such that `F₁ := U_L.filter (G.Adj z₁)` and `F₂ := U_L.filter (G.Adj z₂)` satisfy
`W.card ≤ K₁ * F₁.card` and `W.card ≤ K₂ * F₂.card`. Setting
`F_{12} := U_L.filter (fun z => G.Adj z₁ z ∧ G.Adj z₂ z)`,
`P₁ := U_L.filter (fun z => G.Adj z₁ z ∧ ¬ G.Adj z₂ z)`, and
`P₂ := U_L.filter (fun z => G.Adj z₂ z ∧ ¬ G.Adj z₁ z)`, **either**:
1. **Macroscopic Shared Common Fiber (`2 ×` Retention)**:
   `W.card ≤ (2 * K₁) * F_{12}.card ∨ W.card ≤ (2 * K₂) * F_{12}.card`, **or**
2. **Macroscopic Private Fibers `(P₁, P₂)` + Exact `2 K_2`-Free Bipartite Chain Law**:
   `W.card < (2 * K₁) * P₁.card`, `W.card < (2 * K₂) * P₂.card`, and for **every** pair of
   independent subsets `J₁ ⊆ P₁`, `J₂ ⊆ P₂` (`G.IsIndepSet J₁`, `G.IsIndepSet J₂`),
   `∀ x₁ ∈ J₁, ∀ x₂ ∈ J₁, ∀ y₁ ∈ J₂, ∀ y₂ ∈ J₂, G.Adj x₁ y₁ → G.Adj x₂ y₂ → G.Adj x₁ y₂ ∨ G.Adj x₂ y₁`. -/
theorem nonAdj_macroscopicBridgePair_commonOrPrivateChain_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W U_L : Finset V} {z₁ z₂ : V} {K₁ K₂ : ℕ}
    (hn12 : ¬ G.Adj z₁ z₂)
    (hKF₁ : W.card ≤ K₁ * (U_L.filter (fun z => G.Adj z₁ z)).card)
    (hKF₂ : W.card ≤ K₂ * (U_L.filter (fun z => G.Adj z₂ z)).card) :
    let F_12 := U_L.filter (fun z => G.Adj z₁ z ∧ G.Adj z₂ z)
    let P₁ := U_L.filter (fun z => G.Adj z₁ z ∧ ¬ G.Adj z₂ z)
    let P₂ := U_L.filter (fun z => G.Adj z₂ z ∧ ¬ G.Adj z₁ z)
    (W.card ≤ (2 * K₁) * F_12.card ∨ W.card ≤ (2 * K₂) * F_12.card) ∨
    (W.card < (2 * K₁) * P₁.card ∧
     W.card < (2 * K₂) * P₂.card ∧
     ∀ {J₁ J₂ : Finset V},
       J₁ ⊆ P₁ → J₂ ⊆ P₂ →
       G.IsIndepSet (J₁ : Set V) → G.IsIndepSet (J₂ : Set V) →
       ∀ x₁ ∈ J₁, ∀ x₂ ∈ J₁, ∀ y₁ ∈ J₂, ∀ y₂ ∈ J₂,
         G.Adj x₁ y₁ → G.Adj x₂ y₂ → G.Adj x₁ y₂ ∨ G.Adj x₂ y₁) := by
  let F₁ := U_L.filter (fun z => G.Adj z₁ z)
  let F₂ := U_L.filter (fun z => G.Adj z₂ z)
  let F_12 := U_L.filter (fun z => G.Adj z₁ z ∧ G.Adj z₂ z)
  let P₁ := U_L.filter (fun z => G.Adj z₁ z ∧ ¬ G.Adj z₂ z)
  let P₂ := U_L.filter (fun z => G.Adj z₂ z ∧ ¬ G.Adj z₁ z)
  have hpart₁ : F_12.card + P₁.card = F₁.card := by
    have heq1 : F_12 = F₁.filter (fun z => G.Adj z₂ z) := by
      ext z; simp only [F_12, F₁, Finset.mem_filter]; tauto
    have heq2 : P₁ = F₁.filter (fun z => ¬ G.Adj z₂ z) := by
      ext z; simp only [P₁, F₁, Finset.mem_filter]; tauto
    rw [heq1, heq2]
    exact Finset.card_filter_add_card_filter_not _
  have hpart₂ : F_12.card + P₂.card = F₂.card := by
    have heq1 : F_12 = F₂.filter (fun z => G.Adj z₁ z) := by
      ext z; simp only [F_12, F₂, Finset.mem_filter]; tauto
    have heq2 : P₂ = F₂.filter (fun z => ¬ G.Adj z₁ z) := by
      ext z; simp only [P₂, F₂, Finset.mem_filter]; tauto
    rw [heq1, heq2]
    exact Finset.card_filter_add_card_filter_not _
  by_cases hcom : W.card ≤ (2 * K₁) * F_12.card ∨ W.card ≤ (2 * K₂) * F_12.card
  · exact Or.inl hcom
  · right
    push Not at hcom
    obtain ⟨hlt₁, hlt₂⟩ := hcom
    change W.card ≤ K₁ * F₁.card at hKF₁
    change W.card ≤ K₂ * F₂.card at hKF₂
    refine ⟨by nlinarith, by nlinarith, ?_⟩
    intro J₁ J₂ hJ₁ hJ₂ hI₁ hI₂ x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ hxy11 hxy22
    obtain ⟨_, hz1_x1, hnz2_x1⟩ := Finset.mem_filter.mp (hJ₁ hx₁)
    obtain ⟨_, hz1_x2, hnz2_x2⟩ := Finset.mem_filter.mp (hJ₁ hx₂)
    obtain ⟨_, hz2_y1, hnz1_y1⟩ := Finset.mem_filter.mp (hJ₂ hy₁)
    obtain ⟨_, hz2_y2, hnz1_y2⟩ := Finset.mem_filter.mp (hJ₂ hy₂)
    by_contra hnor
    push Not at hnor
    obtain ⟨hn_x1y2, hn_x2y1⟩ := hnor
    have hne_x : x₁ ≠ x₂ := fun h => hn_x1y2 (h ▸ hxy22)
    have hne_y : y₁ ≠ y₂ := fun h => hn_x1y2 (h ▸ hxy11)
    exact not_inducedCycleSix_of_inducedFree_cycleGraph_six hfree
      (x₀ := z₁) (x₁ := x₁) (x₂ := y₁) (x₃ := z₂) (x₄ := y₂) (x₅ := x₂)
      hz1_x1 hxy11 hz2_y1.symm hz2_y2 hxy22.symm hz1_x2.symm
      hnz1_y1 hn12 hnz1_y2
      (fun h => hnz2_x1 h.symm) hn_x1y2 (hI₁ hx₁ hx₂ hne_x)
      (hI₂ hy₁ hy₂ hne_y) (fun h => hn_x2y1 h.symm) hnz2_x2

end ClassicalDeepShellBridgeEliminationSection

end TruthMines.ErdosHajnal
