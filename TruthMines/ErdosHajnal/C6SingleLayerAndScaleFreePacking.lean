/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.ErdosHajnal.C6ShellObstructionAndUnboundedHub

/-!
# Scale-Free Multi-Block Sperner Closure, Linear-Covering (`> |W| / 2048`) Multi-Slice Anchored Packing, and Primal/Dual Single-Layer Distance-`2` BFS Collapse for Single-Forbidden `C_6`

This module upgrades both surviving branches of `C6ShellObstructionAndUnboundedHub.lean` — the
constant-density regime (`W.card < 512 * D_star`) and the primal/dual radius-`3` BFS shell regime
(`t ∈ {2, 3}`):

1. **Bounded-`α` Polynomial Clique Closure and Scale-Free `r`-Block Sperner Complete-Blockade vs.
   `a^{1 / 16}`-Chain-Drop Extraction (Eliminating the Mirsky `α ≤ 32 ω^2` Fallback)**
   (`boundedIndep_closes_activeClique_rpow`,
   `scaleFree_spernerBlockade_or_drop_of_minNondeg_subset_of_inducedFree_cycleGraph_six`):
   * Proves that on any subset `R ⊆ W` (`W.card ≤ 4 * R.card`) with `subIndepNum G R ≤ A₀`
     (`1 ≤ A₀`), once `(4 * 2 ^ A₀) ^ 2 ≤ W.card` and `0 < c ≤ 1 / (2 * A₀)`, Ramsey clique bounds
     close `(W.card : ℝ) ^ c ≤ (subCliqueNum G W : ℝ)` directly via integer squaring
     `W.card ≤ (subCliqueNum G W) ^ (2 * A₀)`.
   * On any `D'`-minimum-non-degree subset `R ⊆ W` (`W.card ≤ 4 * R.card`, `W.card < 1024 * D'`,
     `0 < c ≤ 1 / 96`, `256 ≤ subIndepNum G R`), chooses dynamic block count
     `r := max 2 ⌈(|W| / Δ)^c⌉ ≤ 3 a^{1/16}` and threshold `d₀ := ⌊a^{1/16}⌋ + 1` so that
     `4 (d₀ - 1)^2 r Δ ≤ S₁` holds automatically (`48 a^{3/16} ≤ a < 2 k` for `256 ≤ a`) — replacing
     the non-closing Mirsky `a ≤ 32 ω^2` branch by an **exact scale-free `r`-block complete
     blockade** `(W.card : ℝ) ^ c ≤ ∑_{s : Fin r} |X_s|^c` (closing active potential immediately!)
     or an anchored `(1 / 2)`-drop / `(⌊a^{1/16}⌋ + 1)`-chain-drop slice!
2. **Co-Degeneracy-Free `> |W| / 2048` Disjoint Multi-Slice Anchored Packing & Multi-Slice Union
    Dichotomy on `S_star` (`W.card < 512 * D_star`)**
   (`constDensity_multiSlice_packing_or_scaleFree_closure_of_inducedFree_cycleGraph_six`,
   `multiSlice_threeQuarterDrop_or_crossSlice_rebuilding`,
   `threeQuarterDrop_8192_closes_scaleFree_potential`):
   * Exploits `∀ u ∈ S_star, D_star ≤ nondeg_{S_star}(u)` to peel pairwise-disjoint anchored slices
     from `S_star` until `4 * |⋃ Z_j| > D_star > |W| / 512` **without re-running co-degeneracy
     peeling**, eliminating the `1 / (a^3 log a)` single-slice cardinality loss to cover
     `> |W| / 2048` vertices!
   * Splits the `> |W| / 2048` union into `(1 / 2)`-drop slices vs. `(⌊a^{1/16}⌋ + 1)`-chain-drop
     slices, extracting either a `> |W| / 8192` `(3 / 4)`-multiplicative independence drop (closing
     active potential under the **unchanged** `hE_pivot` via `(3 / 4)^7 < (15 / 16)^{13}`!) or
     strictly cross-slice rebuilt independent packings across anchored slices.
3. **Primal & Dual Single-Layer Distance-`2` BFS Collapse (`t = 2`, `3 |U| < 4 |L_2|`)**
   (`bfs_radiusThree_collapses_to_singleLayerTwo_or_outerDrop`,
   `coBfs_coRadiusThree_collapses_to_singleCoLayerTwo_or_outerCompleteSplit`,
   `hasErdosHajnalProperty_cycleGraph_six_of_singleLayerTwo_and_multiSlice_closure`,
   `c5Unbalanced25_singleLayerTwo_satisfiability_witness`):
   * Collapses both primal (`128 E_H(W) ≤ |W|^2`) and dual (`512 D_star ≤ |W|`) radius-`3` shells
     from `t ∈ {2, 3}` down to the **single exact distance-`2` layer `L_2` (`3 |U| < 4 |L_2|`)**
     (or `< α(W) / 16` bound on `B_1(u₀)` in primal `G`, / `> |W| / 32` `B_1^{Hᶜ}`-complete outer
     subcore in dual `Hᶜ`), integrates all reductions into the master closure theorem for
     `HasErdosHajnalProperty (cycleGraph 6)`, and certifies single-layer `L_2` concentration
     (`|L_2(0)| = 22 / 25`) on an unbalanced `C_5`-blowup (`Fin 25`).
-/

@[expose] public section

set_option autoImplicit false

open Finset SimpleGraph

namespace TruthMines.ErdosHajnal

/-! ## Part 1: Bounded-`α` Polynomial Clique Closure & Scale-Free `r`-Block Sperner Complete Blockade -/

section ClassicalScaleFreeSpernerSection

open Classical

/-- **Bounded-`α` Polynomial Clique Closure (`subIndepNum G R ≤ A₀ ⟹ (W.card : ℝ) ^ c ≤ ω(G[W])`)**:
On any subset `R ⊆ W` covering at least a quarter of `W` (`W.card ≤ 4 * R.card`) whose restricted
independence number satisfies `subIndepNum G R ≤ A₀` (`1 ≤ A₀`), once `(4 * 2 ^ A₀) ^ 2 ≤ W.card`
and `0 < c ≤ 1 / (2 * (A₀ : ℝ))`, Ramsey polynomial clique extraction closes both
`W.card ≤ (subCliqueNum G W) ^ (2 * A₀)` and `(W.card : ℝ) ^ c ≤ (subCliqueNum G W : ℝ)`. -/
theorem boundedIndep_closes_activeClique_rpow
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W R : Finset V} {A₀ : ℕ} {c : ℝ}
    (hA₀ : 1 ≤ A₀) (_hc_pos : 0 < c) (hc_le : c ≤ 1 / (2 * (A₀ : ℝ)))
    (hRW : R ⊆ W) (hW_le_4R : W.card ≤ 4 * R.card)
    (hW_big : (4 * 2 ^ A₀) ^ 2 ≤ W.card)
    (hR_ind : subIndepNum G R ≤ A₀) :
    W.card ≤ (subCliqueNum G W) ^ (2 * A₀) ∧
    (W.card : ℝ) ^ c ≤ (subCliqueNum G W : ℝ) := by
  have h2_pos : 1 ≤ 2 ^ A₀ := Nat.one_le_pow A₀ 2 (by decide)
  have h4_pos : 1 ≤ 4 * 2 ^ A₀ := by omega
  have hW_pos : 1 ≤ W.card := le_trans (Nat.one_le_pow 2 (4 * 2 ^ A₀) h4_pos) hW_big
  have hW_ne : W.Nonempty := Finset.card_pos.mp hW_pos
  let w := subCliqueNum G W
  have hw_pos : 1 ≤ w := one_le_subCliqueNum hW_ne
  have hR_cl : subCliqueNum G R ≤ w := subCliqueNum_mono hRW
  have hR_ramsey : R.card ≤ (subCliqueNum G R + 1) ^ A₀ :=
    card_le_pow_subCliqueNum_add_one_of_subIndepNum_le G (subCliqueNum G R) A₀ le_rfl hR_ind
  have hcl_le_2w : subCliqueNum G R + 1 ≤ 2 * w := by omega
  have hR_le_2w : R.card ≤ 2 ^ A₀ * w ^ A₀ := by
    calc R.card ≤ (subCliqueNum G R + 1) ^ A₀ := hR_ramsey
      _ ≤ (2 * w) ^ A₀ := Nat.pow_le_pow_left hcl_le_2w A₀
      _ = 2 ^ A₀ * w ^ A₀ := Nat.mul_pow 2 w A₀
  have hW_le_lin : W.card ≤ (4 * 2 ^ A₀) * w ^ A₀ := by
    calc W.card ≤ 4 * R.card := hW_le_4R
      _ ≤ 4 * (2 ^ A₀ * w ^ A₀) := Nat.mul_le_mul_left 4 hR_le_2w
      _ = (4 * 2 ^ A₀) * w ^ A₀ := by ring
  have hW_sq : W.card * W.card ≤ W.card * w ^ (2 * A₀) := by
    calc W.card * W.card = W.card ^ 2 := (sq W.card).symm
      _ ≤ ((4 * 2 ^ A₀) * w ^ A₀) ^ 2 := Nat.pow_le_pow_left hW_le_lin 2
      _ = (4 * 2 ^ A₀) ^ 2 * (w ^ A₀) ^ 2 := Nat.mul_pow (4 * 2 ^ A₀) (w ^ A₀) 2
      _ = (4 * 2 ^ A₀) ^ 2 * w ^ (A₀ * 2) := by rw [← pow_mul]
      _ = (4 * 2 ^ A₀) ^ 2 * w ^ (2 * A₀) := by rw [mul_comm A₀ 2]
      _ ≤ W.card * w ^ (2 * A₀) := Nat.mul_le_mul_right (w ^ (2 * A₀)) hW_big
  have hW_pow : W.card ≤ w ^ (2 * A₀) := Nat.le_of_mul_le_mul_left hW_sq hW_pos
  refine ⟨hW_pow, ?_⟩
  have hW_ge1_r : (1 : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hW_pos
  have hA₀_pos_r : (0 : ℝ) < (A₀ : ℝ) := by exact_mod_cast hA₀
  have hexp_pos : (0 : ℝ) ≤ 1 / (2 * (A₀ : ℝ)) := by positivity
  have hW_pow_r : (W.card : ℝ) ≤ (w : ℝ) ^ (2 * A₀) := by exact_mod_cast hW_pow
  calc (W.card : ℝ) ^ c
      ≤ (W.card : ℝ) ^ (1 / (2 * (A₀ : ℝ))) :=
        Real.rpow_le_rpow_of_exponent_le hW_ge1_r hc_le
    _ ≤ ((w : ℝ) ^ (2 * A₀)) ^ (1 / (2 * (A₀ : ℝ))) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hW_pow_r hexp_pos
    _ = ((w : ℝ) ^ ((2 * A₀ : ℕ) : ℝ)) ^ (1 / (2 * (A₀ : ℝ))) := by
        rw [Real.rpow_natCast]
    _ = (w : ℝ) ^ (((2 * A₀ : ℕ) : ℝ) * (1 / (2 * (A₀ : ℝ)))) := by
        rw [← Real.rpow_mul (Nat.cast_nonneg w)]
    _ = (w : ℝ) ^ (1 : ℝ) := by
        congr 1
        have hcast : ((2 * A₀ : ℕ) : ℝ) = 2 * (A₀ : ℝ) := by push_cast; ring
        rw [hcast]
        field_simp [hA₀_pos_r.ne']
    _ = (w : ℝ) := Real.rpow_one (w : ℝ)

/-- **Scale-Free `r`-Block Sperner Complete Blockade vs. Anchored `(1 / 2)`- or `⌊a^{1 / 16}⌋`-Drop Slice**:
Eliminates the Mirsky `α ≤ 32 ω^2` fallback on any `D'`-minimum-non-degree subset `R ⊆ W`
(`W.card < 1024 * D'`, `2 * a ≤ D'`, `4 * a ^ 2 * R.card ≤ D' ^ 2`, `subIndepNum G W ≤ a`,
`256 ≤ subIndepNum G R`, `0 < c ≤ 1 / 96`). Setting `L_1024 := Nat.log 2 (8 * 1024 ^ 3 * a ^ 3) + 3`,
dynamic block count `r := max 2 ⌈(|W| / Δ)^c⌉ ≤ 3 a^{1/16}`, and Sperner chain threshold
`d₀ := ⌊a^{1/16}⌋ + 1` verifies `4 * (d₀ - 1) ^ 2 * r * Δ ≤ S₁` automatically (`48 a^{3/16} ≤ a < 2 k`
since `256 ≤ a` implies `a^{13/16} ≥ 64 ≥ 48`), producing **either**:
1. **Exact Scale-Free `r`-Block Complete Blockade Closing `(W.card : ℝ) ^ c`**:
   `∃ (r : ℕ) (X : Fin r → Finset V), 2 ≤ r ∧ (∀ s : Fin r, X s ⊆ W ∧ (X s).Nonempty) ∧ IsCompleteBlockade G X ∧ (W.card : ℝ) ^ c ≤ ∑ s : Fin r, ((X s).card : ℝ) ^ c`, **or**
2. **Non-Edge-Anchored `(1 / 2)`-Drop or `(⌊a^{1 / 16}⌋ + 1)`-Chain-Drop Slice in `R`**:
   `∃ (Z : Finset V) (p q : V), Z ⊆ R ∧ Z.Nonempty ∧ p ∈ R ∧ q ∈ R ∧ p ≠ q ∧ ¬ G.Adj p q ∧ (∀ z ∈ Z, z ≠ p ∧ z ≠ q ∧ G.Adj p z ∧ ¬ G.Adj q z) ∧ W.card ≤ 64 * 1024 ^ 3 * a ^ 3 * L_1024 * Z.card ∧ (2 * subIndepNum G Z ≤ a ∨ subIndepNum G Z + Nat.floor ((a : ℝ) ^ (1 / 16 : ℝ)) + 1 ≤ a)`. -/
theorem scaleFree_spernerBlockade_or_drop_of_minNondeg_subset_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W R : Finset V} {a D' : ℕ} {c : ℝ}
    (ha_pos : 1 ≤ a) (hW_ind : subIndepNum G W ≤ a)
    (hc_pos : 0 < c) (hc_le96 : c ≤ 1 / 96)
    (hRW : R ⊆ W)
    (hR_minD : ∀ u ∈ R, D' ≤ (R.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card)
    (h2a_le_D' : 2 * a ≤ D') (h4a2R_le_D'2 : 4 * a ^ 2 * R.card ≤ D' ^ 2)
    (hconst1024 : W.card < 1024 * D')
    (hR_bigInd : 256 ≤ subIndepNum G R) :
    let L_1024 := Nat.log 2 (8 * 1024 ^ 3 * a ^ 3) + 3
    (∃ (r : ℕ) (X : Fin r → Finset V),
      2 ≤ r ∧ (∀ s : Fin r, X s ⊆ W ∧ (X s).Nonempty) ∧
      IsCompleteBlockade G X ∧
      (W.card : ℝ) ^ c ≤ Finset.univ.sum (fun s : Fin r => ((X s).card : ℝ) ^ c)) ∨
    (∃ (Z : Finset V) (p q : V),
      Z ⊆ R ∧ Z.Nonempty ∧
      p ∈ R ∧ q ∈ R ∧ p ≠ q ∧ ¬ G.Adj p q ∧
      (∀ z ∈ Z, z ≠ p ∧ z ≠ q ∧ G.Adj p z ∧ ¬ G.Adj q z) ∧
      W.card ≤ 64 * 1024 ^ 3 * a ^ 3 * L_1024 * Z.card ∧
      (2 * subIndepNum G Z ≤ a ∨
       subIndepNum G Z + Nat.floor ((a : ℝ) ^ (1 / 16 : ℝ)) + 1 ≤ a)) := by
  intro L_1024
  have hR_ind_pos : 1 ≤ subIndepNum G R := by omega
  have hR_card_ge : subIndepNum G R ≤ R.card := by
    obtain ⟨J, hJR, _, hJ_card⟩ := exists_isIndepSet_card_eq_subIndepNum G R
    rw [← hJ_card]; exact Finset.card_le_card hJR
  have hR_ne : R.Nonempty := Finset.card_pos.mp (le_trans hR_ind_pos hR_card_ge)
  have hR_le_W : R.card ≤ W.card := Finset.card_le_card hRW
  have hR_ind_a : subIndepNum G R ≤ a := (subIndepNum_mono hRW).trans hW_ind
  have ha_big : 256 ≤ a := le_trans hR_bigInd hR_ind_a
  have hD'_pos : 1 ≤ D' := by omega
  obtain ⟨u, huR, v, hvR, huv_ne, hnot_uv, hD3_cross⟩ :=
    exists_nonedge_crossNonedges_ge_of_minNondeg_core
      G hR_ne ha_pos hR_ind_a hR_minD h2a_le_D' h4a2R_le_D'2
  dsimp only at hD3_cross
  let A := R.filter (fun x => x ≠ u ∧ x ≠ v ∧ ¬ G.Adj u x ∧ G.Adj v x)
  let B := R.filter (fun y => y ≠ u ∧ y ≠ v ∧ G.Adj u y ∧ ¬ G.Adj v y)
  let degB : V → ℕ := fun x => (B.filter (fun y => ¬ G.Adj x y)).card
  let S_tot := ∑ x ∈ A, degB x
  change D' ^ 3 ≤ 8 * a ^ 3 * R.card * S_tot at hD3_cross
  have hD3_pos : 1 ≤ D' ^ 3 := Nat.one_le_pow 3 D' hD'_pos
  have hStot_pos : 1 ≤ S_tot := by
    by_contra h0
    have hs0 : S_tot = 0 := by omega
    rw [hs0, mul_zero] at hD3_cross
    omega
  obtain ⟨A_star, Δ, hA_star_A, hA_star_ne, hΔ_pos, hΔ_le_2B, hA_star_bounds, hStot_le⟩ :=
    exists_truncated_dyadic_regularized_probe_zone A B.card degB
      (fun _ _ => Finset.card_le_card (Finset.filter_subset _ _)) hStot_pos
  have hA_le_W : A.card ≤ W.card :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans hR_le_W
  have hB_le_W : B.card ≤ W.card :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans hR_le_W
  have hAstar_le_W : A_star.card ≤ W.card := (Finset.card_le_card hA_star_A).trans hA_le_W
  have hW3_le : W.card ^ 3 ≤ 1024 ^ 3 * D' ^ 3 := by
    calc W.card ^ 3 ≤ (1024 * D') ^ 3 := Nat.pow_le_pow_left hconst1024.le 3
      _ = 1024 ^ 3 * D' ^ 3 := by ring
  have hquot_le : (A.card * B.card) / S_tot ≤ 8 * 1024 ^ 3 * a ^ 3 := by
    have h1 : ((A.card * B.card) / S_tot) * S_tot ≤ W.card ^ 2 := by
      calc ((A.card * B.card) / S_tot) * S_tot
          ≤ A.card * B.card := Nat.div_mul_le_self _ _
        _ ≤ W.card * W.card := Nat.mul_le_mul hA_le_W hB_le_W
        _ = W.card ^ 2 := (sq W.card).symm
    have h2 : D' ^ 3 ≤ 8 * a ^ 3 * W.card * S_tot :=
      hD3_cross.trans (Nat.mul_le_mul_right S_tot (Nat.mul_le_mul_left (8 * a ^ 3) hR_le_W))
    have h3 : (((A.card * B.card) / S_tot) * D' ^ 3) * S_tot ≤
        (8 * 1024 ^ 3 * a ^ 3 * D' ^ 3) * S_tot := by
      calc (((A.card * B.card) / S_tot) * D' ^ 3) * S_tot
          = ((A.card * B.card) / S_tot) * S_tot * D' ^ 3 := by ring
        _ ≤ W.card ^ 2 * (8 * a ^ 3 * W.card * S_tot) := Nat.mul_le_mul h1 h2
        _ = 8 * a ^ 3 * W.card ^ 3 * S_tot := by ring
        _ ≤ 8 * a ^ 3 * (1024 ^ 3 * D' ^ 3) * S_tot :=
            Nat.mul_le_mul_right S_tot (Nat.mul_le_mul_left (8 * a ^ 3) hW3_le)
        _ = (8 * 1024 ^ 3 * a ^ 3 * D' ^ 3) * S_tot := by ring
    have h4 : ((A.card * B.card) / S_tot) * D' ^ 3 ≤ (8 * 1024 ^ 3 * a ^ 3) * D' ^ 3 := by
      have h3' := Nat.le_of_mul_le_mul_right h3 hStot_pos
      linarith
    exact Nat.le_of_mul_le_mul_right h4 hD3_pos
  have hL_ge : Nat.log 2 ((A.card * B.card) / S_tot) + 3 ≤ L_1024 :=
    Nat.add_le_add_right (Nat.log_mono_right hquot_le) 3
  have hD3_Astar_Δ : D' ^ 3 ≤ 16 * a ^ 3 * L_1024 * W.card * A_star.card * Δ := by
    calc D' ^ 3 ≤ 8 * a ^ 3 * R.card * S_tot := hD3_cross
      _ ≤ 8 * a ^ 3 * W.card *
            (2 * (Nat.log 2 ((A.card * B.card) / S_tot) + 3) * A_star.card * Δ) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left (8 * a ^ 3) hR_le_W) hStot_le
      _ ≤ 8 * a ^ 3 * W.card * (2 * L_1024 * A_star.card * Δ) := by
          refine Nat.mul_le_mul_left _ ?_
          exact Nat.mul_le_mul_right Δ
            (Nat.mul_le_mul_right A_star.card (Nat.mul_le_mul_left 2 hL_ge))
      _ = 16 * a ^ 3 * L_1024 * W.card * A_star.card * Δ := by ring
  have hW_pos : 1 ≤ W.card := le_trans hR_ne.card_pos hR_le_W
  have hW2_pos : 1 ≤ W.card ^ 2 := Nat.one_le_pow 2 W.card hW_pos
  have hW_le_Δ : W.card ≤ 16 * 1024 ^ 3 * a ^ 3 * L_1024 * Δ := by
    have h1 : W.card * W.card ^ 2 ≤ (16 * 1024 ^ 3 * a ^ 3 * L_1024 * Δ) * W.card ^ 2 := by
      calc W.card * W.card ^ 2 = W.card ^ 3 := by ring
        _ ≤ 1024 ^ 3 * D' ^ 3 := hW3_le
        _ ≤ 1024 ^ 3 * (16 * a ^ 3 * L_1024 * W.card * A_star.card * Δ) :=
            Nat.mul_le_mul_left _ hD3_Astar_Δ
        _ ≤ 1024 ^ 3 * (16 * a ^ 3 * L_1024 * W.card * W.card * Δ) := by
            refine Nat.mul_le_mul_left _ ?_
            exact Nat.mul_le_mul_right Δ (Nat.mul_le_mul_left _ hAstar_le_W)
        _ = (16 * 1024 ^ 3 * a ^ 3 * L_1024 * Δ) * W.card ^ 2 := by ring
    exact Nat.le_of_mul_le_mul_right h1 hW2_pos
  by_cases hhalf_drop : 2 * subIndepNum G A_star ≤ a
  · right
    have hΔ_le_2W : Δ ≤ 2 * W.card := hΔ_le_2B.trans (Nat.mul_le_mul_left 2 hB_le_W)
    have hW_le_Astar : W.card ≤ 64 * 1024 ^ 3 * a ^ 3 * L_1024 * A_star.card := by
      have h1 : W.card * W.card ^ 2 ≤
          (32 * 1024 ^ 3 * a ^ 3 * L_1024 * A_star.card) * W.card ^ 2 := by
        calc W.card * W.card ^ 2 = W.card ^ 3 := by ring
          _ ≤ 1024 ^ 3 * D' ^ 3 := hW3_le
          _ ≤ 1024 ^ 3 * (16 * a ^ 3 * L_1024 * W.card * A_star.card * Δ) :=
              Nat.mul_le_mul_left _ hD3_Astar_Δ
          _ ≤ 1024 ^ 3 * (16 * a ^ 3 * L_1024 * W.card * A_star.card * (2 * W.card)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hΔ_le_2W)
          _ = (32 * 1024 ^ 3 * a ^ 3 * L_1024 * A_star.card) * W.card ^ 2 := by ring
      have h32 := Nat.le_of_mul_le_mul_right h1 hW2_pos
      exact h32.trans (Nat.mul_le_mul_right A_star.card
        (Nat.mul_le_mul_right L_1024
          (Nat.mul_le_mul_right (a ^ 3) (by decide : 32 * 1024 ^ 3 ≤ 64 * 1024 ^ 3))))
    refine ⟨A_star, v, u, hA_star_A.trans (Finset.filter_subset _ R), hA_star_ne,
      hvR, huR, huv_ne.symm, fun h => hnot_uv h.symm, ?_, hW_le_Astar, Or.inl hhalf_drop⟩
    intro z hz
    have hzA := (Finset.mem_filter.mp (hA_star_A hz)).2
    exact ⟨hzA.2.1, hzA.1, hzA.2.2.2, hzA.2.2.1⟩
  · -- `a < 2 * k`: invoke `uniformLayer_completeBlockade_or_deep_chainDrop` at scale-free `(r, d₀)`!
    let k := subIndepNum G A_star
    have hk_gt : a < 2 * k := not_le.mp hhalf_drop
    let p_a : ℝ := (a : ℝ) ^ (1 / 16 : ℝ)
    have hp_nonneg : 0 ≤ p_a := Real.rpow_nonneg (Nat.cast_nonneg a) _
    have h1_le_p : (1 : ℝ) ≤ p_a :=
      Real.one_le_rpow (by exact_mod_cast ha_pos) (by positivity)
    have h2_le_p2 : (2 : ℝ) ≤ p_a ^ (2 : ℕ) := by
      have ha_big_r : ((2 : ℝ) ^ (8 : ℕ)) ≤ (a : ℝ) := by
        have : (256 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_big
        linarith
      have hp2_eq : p_a ^ (2 : ℕ) = (a : ℝ) ^ (1 / 8 : ℝ) := by
        rw [← Real.rpow_natCast p_a 2, ← Real.rpow_mul (Nat.cast_nonneg a)]
        norm_num
      rw [hp2_eq]
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ = (2 : ℝ) ^ (((8 : ℕ) : ℝ) * (1 / 8 : ℝ)) := by norm_num
        _ = ((2 : ℝ) ^ ((8 : ℕ) : ℝ)) ^ (1 / 8 : ℝ) :=
            Real.rpow_mul (by norm_num) _ _
        _ = ((2 : ℝ) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) := by rw [Real.rpow_natCast]
        _ ≤ (a : ℝ) ^ (1 / 8 : ℝ) :=
            Real.rpow_le_rpow (by positivity) ha_big_r (by positivity)
    have hp13_ge48 : (48 : ℝ) ≤ p_a ^ (13 : ℕ) := by
      have hp12_ge64 : (64 : ℝ) ≤ p_a ^ (12 : ℕ) := by
        calc (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
          _ ≤ (p_a ^ (2 : ℕ)) ^ (6 : ℕ) := pow_le_pow_left₀ (by positivity) h2_le_p2 6
          _ = p_a ^ (12 : ℕ) := by ring
      have hp12_nonneg : 0 ≤ p_a ^ (12 : ℕ) := pow_nonneg hp_nonneg 12
      calc (48 : ℝ) ≤ 64 * 1 := by norm_num
        _ ≤ p_a ^ (12 : ℕ) * p_a :=
            mul_le_mul hp12_ge64 h1_le_p (by norm_num) hp12_nonneg
        _ = p_a ^ (13 : ℕ) := by ring
    have hp16_eq : p_a ^ (16 : ℕ) = (a : ℝ) := by
      rw [← Real.rpow_natCast p_a 16, ← Real.rpow_mul (Nat.cast_nonneg a)]
      norm_num
    have hp96_eq : p_a ^ (96 : ℕ) = (a : ℝ) ^ (6 : ℕ) := by
      calc p_a ^ (96 : ℕ) = (p_a ^ (16 : ℕ)) ^ (6 : ℕ) := by ring
        _ = (a : ℝ) ^ (6 : ℕ) := by rw [hp16_eq]
    have hL_le : L_1024 ≤ 16 * 1024 ^ 3 * a ^ 3 := by
      have hlog_le : Nat.log 2 (8 * 1024 ^ 3 * a ^ 3) ≤ 8 * 1024 ^ 3 * a ^ 3 :=
        Nat.log_le_self 2 _
      have ha3_pos : 1 ≤ a ^ 3 := Nat.one_le_pow 3 a ha_pos
      dsimp only [L_1024]
      omega
    have hW_le_a6Δ : W.card ≤ (256 * 1024 ^ 6) * a ^ 6 * Δ := by
      calc W.card ≤ 16 * 1024 ^ 3 * a ^ 3 * L_1024 * Δ := hW_le_Δ
        _ ≤ 16 * 1024 ^ 3 * a ^ 3 * (16 * 1024 ^ 3 * a ^ 3) * Δ :=
            Nat.mul_le_mul_right Δ (Nat.mul_le_mul_left _ hL_le)
        _ = (256 * 1024 ^ 6) * a ^ 6 * Δ := by ring
    have hΔ_pos_r : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ_pos
    have hratio_rpow_le : ((W.card : ℝ) / (Δ : ℝ)) ^ c ≤ 2 * p_a := by
      by_cases hle1 : (W.card : ℝ) / (Δ : ℝ) ≤ 1
      · calc ((W.card : ℝ) / (Δ : ℝ)) ^ c
            ≤ (1 : ℝ) ^ c := Real.rpow_le_rpow (by positivity) hle1 hc_pos.le
          _ = 1 := Real.one_rpow c
          _ ≤ 2 * p_a := by linarith
      · push Not at hle1
        have hW_r : (W.card : ℝ) ≤ (2 : ℝ) ^ (96 : ℕ) * (a : ℝ) ^ (6 : ℕ) * (Δ : ℝ) := by
          have h1 : (W.card : ℝ) ≤ ((256 * 1024 ^ 6 : ℕ) : ℝ) * (a : ℝ) ^ (6 : ℕ) * (Δ : ℝ) := by
            exact_mod_cast hW_le_a6Δ
          have h2 : ((256 * 1024 ^ 6 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (96 : ℕ) := by norm_num
          exact h1.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h2 (by positivity)) hΔ_pos_r.le)
        have hdiv_le : (W.card : ℝ) / (Δ : ℝ) ≤ (2 * p_a) ^ (96 : ℕ) := by
          rw [div_le_iff₀ hΔ_pos_r, mul_pow, hp96_eq]
          exact hW_r
        calc ((W.card : ℝ) / (Δ : ℝ)) ^ c
            ≤ ((W.card : ℝ) / (Δ : ℝ)) ^ (1 / 96 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hle1.le hc_le96
          _ ≤ ((2 * p_a) ^ (96 : ℕ)) ^ (1 / 96 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hdiv_le (by positivity)
          _ = ((2 * p_a) ^ ((96 : ℕ) : ℝ)) ^ (1 / 96 : ℝ) := by rw [Real.rpow_natCast]
          _ = (2 * p_a) ^ (((96 : ℕ) : ℝ) * (1 / 96 : ℝ)) := by
              rw [← Real.rpow_mul (by positivity)]
          _ = (2 * p_a) ^ (1 : ℝ) := by norm_num
          _ = 2 * p_a := Real.rpow_one _
    let r : ℕ := max 2 (Nat.ceil (((W.card : ℝ) / (Δ : ℝ)) ^ c))
    have hr_ge2 : 2 ≤ r := le_max_left 2 _
    have hratio_le_r : ((W.card : ℝ) / (Δ : ℝ)) ^ c ≤ (r : ℝ) := by
      calc ((W.card : ℝ) / (Δ : ℝ)) ^ c
          ≤ (Nat.ceil (((W.card : ℝ) / (Δ : ℝ)) ^ c) : ℝ) := Nat.le_ceil _
        _ ≤ (r : ℝ) := by exact_mod_cast le_max_right 2 _
    have hr_le_3p : (r : ℝ) ≤ 3 * p_a := by
      have hceil_le : (Nat.ceil (((W.card : ℝ) / (Δ : ℝ)) ^ c) : ℝ) ≤ 3 * p_a := by
        have hlt := (Nat.ceil_lt_add_one (by positivity :
          0 ≤ ((W.card : ℝ) / (Δ : ℝ)) ^ c)).le
        linarith
      have hmax_r : (r : ℝ) = max (2 : ℝ) (Nat.ceil (((W.card : ℝ) / (Δ : ℝ)) ^ c) : ℝ) := by
        dsimp only [r]; exact_mod_cast rfl
      rw [hmax_r]
      exact max_le (by linarith) hceil_le
    let d₀ : ℕ := Nat.floor ((a : ℝ) ^ (1 / 16 : ℝ)) + 1
    have hd₀_ge2 : 2 ≤ d₀ := by
      have h1_cast : ((1 : ℕ) : ℝ) ≤ (a : ℝ) ^ (1 / 16 : ℝ) := by
        rw [Nat.cast_one]
        exact h1_le_p
      have hfl : 1 ≤ Nat.floor ((a : ℝ) ^ (1 / 16 : ℝ)) := Nat.le_floor h1_cast
      dsimp only [d₀]; omega
    have hd₀_sub_le : ((d₀ - 1 : ℕ) : ℝ) ≤ p_a := by
      have heq : d₀ - 1 = Nat.floor ((a : ℝ) ^ (1 / 16 : ℝ)) := by dsimp only [d₀]; omega
      rw [heq]
      exact Nat.floor_le hp_nonneg
    have h4d2r_le_k : 2 * (4 * (d₀ - 1) ^ 2 * r) ≤ k := by
      have h_real : ((2 * (4 * (d₀ - 1) ^ 2 * r) : ℕ) : ℝ) ≤ (k : ℝ) := by
        have hcast : ((2 * (4 * (d₀ - 1) ^ 2 * r) : ℕ) : ℝ) =
            8 * ((d₀ - 1 : ℕ) : ℝ) ^ (2 : ℕ) * (r : ℝ) := by push_cast; ring
        rw [hcast]
        have hd_sq : ((d₀ - 1 : ℕ) : ℝ) ^ (2 : ℕ) ≤ p_a ^ (2 : ℕ) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hd₀_sub_le 2
        have hprod : 8 * ((d₀ - 1 : ℕ) : ℝ) ^ (2 : ℕ) * (r : ℝ) ≤ 24 * p_a ^ (3 : ℕ) := by
          calc 8 * ((d₀ - 1 : ℕ) : ℝ) ^ (2 : ℕ) * (r : ℝ)
              ≤ 8 * p_a ^ (2 : ℕ) * (3 * p_a) := by
                have h1 : 8 * ((d₀ - 1 : ℕ) : ℝ) ^ (2 : ℕ) ≤ 8 * p_a ^ (2 : ℕ) :=
                  mul_le_mul_of_nonneg_left hd_sq (by norm_num)
                exact mul_le_mul h1 hr_le_3p (Nat.cast_nonneg _) (by positivity)
            _ = 24 * p_a ^ (3 : ℕ) := by ring
        have hp3_nonneg : 0 ≤ p_a ^ (3 : ℕ) := pow_nonneg hp_nonneg 3
        have h48_le_p16 : 48 * p_a ^ (3 : ℕ) ≤ p_a ^ (16 : ℕ) := by
          calc 48 * p_a ^ (3 : ℕ) ≤ p_a ^ (13 : ℕ) * p_a ^ (3 : ℕ) :=
                mul_le_mul_of_nonneg_right hp13_ge48 hp3_nonneg
            _ = p_a ^ (16 : ℕ) := by ring
        have ha_lt_2k_r : (a : ℝ) < 2 * (k : ℝ) := by exact_mod_cast hk_gt
        linarith
      exact_mod_cast h_real
    have hd₀_le_k : d₀ ≤ k := by
      have hr_pos : 1 ≤ r := by omega
      have hsq : d₀ - 1 ≤ (d₀ - 1) ^ 2 := Nat.le_self_pow (by decide) _
      have hmul : d₀ - 1 ≤ (d₀ - 1) ^ 2 * r :=
        hsq.trans (Nat.le_mul_of_pos_right _ hr_pos)
      have h4 : 4 * (d₀ - 1) ≤ 4 * (d₀ - 1) ^ 2 * r := by
        calc 4 * (d₀ - 1) ≤ 4 * ((d₀ - 1) ^ 2 * r) := Nat.mul_le_mul_left 4 hmul
          _ = 4 * (d₀ - 1) ^ 2 * r := by ring
      omega
    have hk_pos : 1 ≤ k := by omega
    obtain ⟨JA, hJA_star, hJA_ind, hJA_card⟩ := exists_isIndepSet_card_eq_subIndepNum G A_star
    have hcard_eq : Fintype.card {x // x ∈ JA} = k := by rw [Fintype.card_coe, hJA_card]
    let eA : Fin k ≃ {x // x ∈ JA} :=
      (finCongr hcard_eq.symm).trans (Fintype.equivFin {x // x ∈ JA}).symm
    let I : Fin k → V := fun i => (eA i).1
    have hI_inj : Function.Injective I := fun i₁ i₂ h => eA.injective (Subtype.ext h)
    have hI_star : ∀ i : Fin k, I i ∈ A_star := fun i => hJA_star (eA i).2
    have hI_A : ∀ i : Fin k, I i ∈ A := fun i => hA_star_A (hI_star i)
    have hI_ind : ∀ i j : Fin k, i ≠ j → ¬ G.Adj (I i) (I j) :=
      fun i j hij => hJA_ind (eA i).2 (eA j).2 (fun h => hij (hI_inj h))
    have hI_upper : ∀ i : Fin k, (B.filter (fun y => ¬ G.Adj y (I i))).card ≤ Δ := by
      intro i
      have hsym : B.filter (fun y => ¬ G.Adj y (I i)) =
          B.filter (fun y => ¬ G.Adj (I i) y) := by ext y; simp [G.adj_comm]
      rw [hsym]
      exact (hA_star_bounds (I i) (hI_star i)).1
    let S₁ := ∑ i : Fin k, (B.filter (fun y => ¬ G.Adj y (I i))).card
    have hkΔ_le_2S₁ : k * Δ ≤ 2 * S₁ := by
      calc k * Δ = ∑ _i : Fin k, Δ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ ∑ i : Fin k, 2 * (B.filter (fun y => ¬ G.Adj y (I i))).card := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            have hsym : B.filter (fun y => ¬ G.Adj y (I i)) =
                B.filter (fun y => ¬ G.Adj (I i) y) := by ext y; simp [G.adj_comm]
            rw [hsym]
            exact (hA_star_bounds (I i) (hI_star i)).2
        _ = 2 * S₁ := by rw [← Finset.mul_sum]
    have hS₁_large : 4 * (d₀ - 1) ^ 2 * r * Δ ≤ S₁ := by
      have h2 : 2 * (4 * (d₀ - 1) ^ 2 * r * Δ) ≤ 2 * S₁ := by
        calc 2 * (4 * (d₀ - 1) ^ 2 * r * Δ)
            = (2 * (4 * (d₀ - 1) ^ 2 * r)) * Δ := by ring
          _ ≤ k * Δ := Nat.mul_le_mul_right Δ h4d2r_le_k
          _ ≤ 2 * S₁ := hkΔ_le_2S₁
      omega
    rcases uniformLayer_completeBlockade_or_deep_chainDrop_of_inducedFree_cycleGraph_six
      hfree (U := R) hnot_uv hd₀_ge2 hd₀_le_k hΔ_pos I hI_inj hI_A hI_ind hI_upper hS₁_large with
      ⟨d, X, _, _, hX_props, hX_blk⟩ | ⟨hS₁_le_Bge, hBge_drop⟩
    · left
      have hB_W : B ⊆ W := (Finset.filter_subset _ R).trans hRW
      refine ⟨r, X, hr_ge2, fun s => ⟨(hX_props s).1.trans hB_W,
        Finset.card_pos.mp (hΔ_pos.trans (hX_props s).2.1)⟩, hX_blk, ?_⟩
      have hΔ_rpow_pos : 0 < (Δ : ℝ) ^ c := Real.rpow_pos_of_pos hΔ_pos_r c
      have hW_rpow_le : (W.card : ℝ) ^ c ≤ (r : ℝ) * (Δ : ℝ) ^ c := by
        rw [← div_le_iff₀ hΔ_rpow_pos,
          ← Real.div_rpow (Nat.cast_nonneg W.card) hΔ_pos_r.le c]
        exact hratio_le_r
      calc (W.card : ℝ) ^ c
          ≤ (r : ℝ) * (Δ : ℝ) ^ c := hW_rpow_le
        _ = Finset.univ.sum (fun _s : Fin r => (Δ : ℝ) ^ c) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ Finset.univ.sum (fun s : Fin r => ((X s).card : ℝ) ^ c) := by
            refine Finset.sum_le_sum (fun s _ => ?_)
            exact Real.rpow_le_rpow hΔ_pos_r.le
              (by exact_mod_cast (hX_props s).2.1) hc_pos.le
    · right
      let B_ge := B.filter (fun b => d₀ ≤ (probeNonNbrs G I b).card)
      have hk_Δ_4 : k * Δ ≤ k * (4 * B_ge.card) := by
        calc k * Δ ≤ 2 * S₁ := hkΔ_le_2S₁
          _ ≤ 2 * (2 * k * B_ge.card) := Nat.mul_le_mul_left 2 hS₁_le_Bge
          _ = k * (4 * B_ge.card) := by ring
      have hΔ_le_4B : Δ ≤ 4 * B_ge.card := Nat.le_of_mul_le_mul_left hk_Δ_4 hk_pos
      have hBge_ne : B_ge.Nonempty := Finset.card_pos.mp (by omega)
      have hBge_R : B_ge ⊆ R := (Finset.filter_subset _ B).trans (Finset.filter_subset _ R)
      have hW_le_Bge : W.card ≤ 64 * 1024 ^ 3 * a ^ 3 * L_1024 * B_ge.card := by
        calc W.card ≤ 16 * 1024 ^ 3 * a ^ 3 * L_1024 * Δ := hW_le_Δ
          _ ≤ 16 * 1024 ^ 3 * a ^ 3 * L_1024 * (4 * B_ge.card) :=
              Nat.mul_le_mul_left _ hΔ_le_4B
          _ = 64 * 1024 ^ 3 * a ^ 3 * L_1024 * B_ge.card := by ring
      have hdrop_a : subIndepNum G B_ge + Nat.floor ((a : ℝ) ^ (1 / 16 : ℝ)) + 1 ≤ a := by
        have h1 : subIndepNum G B_ge + d₀ ≤ a := hBge_drop.trans hR_ind_a
        dsimp only [d₀] at h1
        omega
      refine ⟨B_ge, u, v, hBge_R, hBge_ne, huR, hvR, huv_ne, hnot_uv, ?_,
        hW_le_Bge, Or.inr hdrop_a⟩
      intro z hz
      have hzB := (Finset.mem_filter.mp ((Finset.filter_subset _ B) hz)).2
      exact ⟨hzB.1, hzB.2.1, hzB.2.2.1, hzB.2.2.2⟩

end ClassicalScaleFreeSpernerSection

/-! ## Part 2: Co-Degeneracy-Free `> |W| / 2048` Multi-Slice Packing & `(3 / 4)`-Drop Closure -/

section ClassicalMultiSlicePackingSection

open Classical

/-- **Automatic Residual-Peeling Thresholds on Active Nodes in `W.card < 512 * D_star`**:
Whenever `2097152 ≤ M₁` (`2097152 = 512 * 4096`), `0 < c`, `2 * c ≤ E`, and `W` is active
(`(M₁ : ℝ) ^ c * (a : ℝ) ^ E < (W.card : ℝ) ^ c`) with `W.card < 512 * D_star` and `S_star ⊆ W`,
we automatically obtain `4096 * a ^ 2 < D_star`, `8 * a < 3 * D_star`, and
`64 * a ^ 2 * S_star.card < 9 * D_star ^ 2` — ensuring every residual `R = S_star \ U_cov` with
`4 * U_cov.card ≤ D_star` (`3 * D_star ≤ 4 * D'`) satisfies `2 * a ≤ D'` and
`4 * a ^ 2 * R.card ≤ D' ^ 2` without re-running co-degeneracy peeling. -/
theorem activeNode_constDensity512_peeling_thresholds
    {V : Type*} {W S_star : Finset V} {M₁ a D_star : ℕ} {c E : ℝ}
    (hc_pos : 0 < c) (h2c_le_E : 2 * c ≤ E)
    (ha_pos : 1 ≤ a) (hM₁ : 2097152 ≤ M₁)
    (hW_act : (M₁ : ℝ) ^ c * (a : ℝ) ^ E < (W.card : ℝ) ^ c)
    (hSW : S_star ⊆ W) (h512 : W.card < 512 * D_star) :
    4096 * a ^ 2 < D_star ∧
    8 * a < 3 * D_star ∧
    64 * a ^ 2 * S_star.card < 9 * D_star ^ 2 := by
  have ha_ge1_r : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_pos
  have ha_rpow_le : (a : ℝ) ^ (2 * c) ≤ (a : ℝ) ^ E :=
    Real.rpow_le_rpow_of_exponent_le ha_ge1_r h2c_le_E
  have hprod_rpow : ((M₁ * a ^ 2 : ℕ) : ℝ) ^ c < (W.card : ℝ) ^ c := by
    have hcast : ((M₁ * a ^ 2 : ℕ) : ℝ) ^ c = (M₁ : ℝ) ^ c * (a : ℝ) ^ (2 * c) := by
      push_cast
      rw [Real.mul_rpow (Nat.cast_nonneg M₁) (by positivity),
        ← Real.rpow_natCast (a : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg a)]
      ring_nf
    rw [hcast]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ha_rpow_le (by positivity)) hW_act
  have hMa2_lt_W : M₁ * a ^ 2 < W.card := by
    have hlt_r : ((M₁ * a ^ 2 : ℕ) : ℝ) < (W.card : ℝ) :=
      (Real.rpow_lt_rpow_iff (Nat.cast_nonneg _) (Nat.cast_nonneg _) hc_pos).mp hprod_rpow
    exact_mod_cast hlt_r
  have h2097_lt : 2097152 * a ^ 2 < 512 * D_star :=
    lt_trans (lt_of_le_of_lt (Nat.mul_le_mul_right (a ^ 2) hM₁) hMa2_lt_W) h512
  have h4096 : 4096 * a ^ 2 < D_star := by omega
  have ha_le_a2 : a ≤ a ^ 2 := Nat.le_self_pow (by decide) a
  have h8a : 8 * a < 3 * D_star := by omega
  have hS_lt : S_star.card < 512 * D_star := lt_of_le_of_lt (Finset.card_le_card hSW) h512
  have h64 : 64 * a ^ 2 * S_star.card < 9 * D_star ^ 2 := by
    have ha2_pos : 1 ≤ a ^ 2 := Nat.one_le_pow 2 a ha_pos
    have hD_pos : 1 ≤ D_star := by omega
    calc 64 * a ^ 2 * S_star.card
        ≤ 64 * a ^ 2 * (512 * D_star) := Nat.mul_le_mul_left _ hS_lt.le
      _ = 8 * (4096 * a ^ 2) * D_star := by ring
      _ < 8 * D_star * D_star :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left h4096 (by decide)) hD_pos
      _ < 9 * D_star ^ 2 := by
          have : 8 * D_star * D_star = 8 * D_star ^ 2 := by ring
          have : 1 ≤ D_star ^ 2 := Nat.one_le_pow 2 D_star hD_pos
          omega
  exact ⟨h4096, h8a, h64⟩

/-- **`1 / 8192`-Linear `(3 / 4)`-Drop Potential Closure Under Existing `hE_pivot`**:
Because `(3 / 4 : ℝ) ^ 7 < (15 / 16 : ℝ) ^ 13` (`13 * log 2 / (- log (3 / 4)) < 7 * log 2 / (- log (15 / 16))`),
any subset `U'' ⊆ W` (`U''.Nonempty`) with `W.card ≤ 8192 * U''.card` and
`4 * subIndepNum G U'' ≤ 3 * subIndepNum G W` closes the decoupled active-node potential
`(W.card : ℝ) ^ c * (subIndepNum G U'' : ℝ) ^ E ≤ (U''.card : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E`
under the existing `1 / 128`-pivot threshold `(c * Real.log 128) / (- Real.log (15 / 16)) ≤ E`. -/
theorem threeQuarterDrop_8192_closes_scaleFree_potential
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W U'' : Finset V} {c E : ℝ}
    (hc_pos : 0 < c)
    (hE_pivot : (c * Real.log 128) / (- Real.log (15 / 16)) ≤ E)
    (hW_8192 : W.card ≤ 8192 * U''.card)
    (hdrop_34 : 4 * subIndepNum G U'' ≤ 3 * subIndepNum G W) :
    (W.card : ℝ) ^ c * (subIndepNum G U'' : ℝ) ^ E ≤
      (U''.card : ℝ) ^ c * (subIndepNum G W : ℝ) ^ E := by
  have hlog34_neg : Real.log (3 / 4 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hlog15_neg : Real.log (15 / 16 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow_cmp : ((3 / 4 : ℝ) ^ (7 : ℕ)) ≤ ((15 / 16 : ℝ) ^ (13 : ℕ)) := by norm_num
  have hlog_cmp : 13 * (- Real.log (15 / 16 : ℝ)) ≤ 7 * (- Real.log (3 / 4 : ℝ)) := by
    have h1 := Real.log_le_log (by positivity) hpow_cmp
    rw [Real.log_pow, Real.log_pow] at h1
    norm_num at h1
    linarith
  have hlog8192 : Real.log (1 / (1 / 8192 : ℝ)) = 13 * Real.log 2 := by
    have heq : (1 / (1 / 8192 : ℝ)) = (2 : ℝ) ^ (13 : ℕ) := by norm_num
    rw [heq, Real.log_pow]; norm_num
  have hlog128 : Real.log (128 : ℝ) = 7 * Real.log 2 := by
    have heq : (128 : ℝ) = (2 : ℝ) ^ (7 : ℕ) := by norm_num
    rw [heq, Real.log_pow]; norm_num
  have hE_8192 : (c * Real.log (1 / (1 / 8192 : ℝ))) / (- Real.log (3 / 4)) ≤ E := by
    have hle : (c * Real.log (1 / (1 / 8192 : ℝ))) / (- Real.log (3 / 4)) ≤
        (c * Real.log 128) / (- Real.log (15 / 16)) := by
      rw [hlog8192, hlog128,
        div_le_div_iff₀ (neg_pos.mpr hlog34_neg) (neg_pos.mpr hlog15_neg)]
      have h1 : (c * Real.log 2) * (13 * (- Real.log (15 / 16 : ℝ))) ≤
          (c * Real.log 2) * (7 * (- Real.log (3 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_left hlog_cmp (mul_nonneg hc_pos.le hlog2_pos.le)
      linarith
    exact hle.trans hE_pivot
  have hbig_r : (1 / 8192 : ℝ) * (W.card : ℝ) ≤ (U''.card : ℝ) := by
    have : (W.card : ℝ) ≤ 8192 * (U''.card : ℝ) := by exact_mod_cast hW_8192
    linarith
  have hdrop_r : (subIndepNum G U'' : ℝ) ≤ (3 / 4 : ℝ) * (subIndepNum G W : ℝ) := by
    have : (4 : ℝ) * (subIndepNum G U'' : ℝ) ≤ 3 * (subIndepNum G W : ℝ) := by
      exact_mod_cast hdrop_34
    linarith
  exact linearSlice_mulIndepDrop_closes_scaleFree_potential G hc_pos
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hE_8192 hbig_r hdrop_r

/-- **Co-Degeneracy-Free `> |W| / 2048` Disjoint Anchored Multi-Slice Packing or Scale-Free Closure**:
In the constant-density regime `W.card < 512 * D_star` (`S_star ⊆ W`, `W.card < 2 * S_star.card`,
`∀ u ∈ S_star, D_star ≤ nondeg_{S_star}(u)`, `8 * a ≤ 3 * D_star`,
`64 * a ^ 2 * S_star.card ≤ 9 * D_star ^ 2`, `(4 * 2 ^ 256) ^ 2 ≤ W.card`,
`0 < c ≤ 1 / 512`), iteratively peeling disjoint anchored slices from
`R = S_star \ U_cov` while `4 * U_cov.card ≤ D_star` terminates **either** in:
1. **Polynomial Clique Closure**: `(W.card : ℝ) ^ c ≤ (subCliqueNum G W : ℝ)`,
2. **Scale-Free `r`-Block Sperner Complete Blockade Closure**:
   `∃ (r : ℕ) (X : Fin r → Finset V), 2 ≤ r ∧ (∀ s : Fin r, X s ⊆ W ∧ (X s).Nonempty) ∧ IsCompleteBlockade G X ∧ (W.card : ℝ) ^ c ≤ ∑ s : Fin r, ((X s).card : ℝ) ^ c`, **or**
3. **Linear-Covering (`> |W| / 2048`) Disjoint Anchored Multi-Slice Packing in `S_star`**:
   `256 ≤ a` together with `M ≥ 1` pairwise-disjoint nonempty anchored slices
   `Z : Fin M → Finset V` (`p, q : Fin M → V`) inside `S_star` covering
   `D_star < 4 * (Finset.univ.biUnion Z).card` and `W.card < 2048 * (Finset.univ.biUnion Z).card`,
   each enjoying either `2 * subIndepNum G (Z j) ≤ a` or
   `subIndepNum G (Z j) + Nat.floor ((a : ℝ) ^ (1 / 16 : ℝ)) + 1 ≤ a`. -/
theorem constDensity_multiSlice_packing_or_scaleFree_closure_of_inducedFree_cycleGraph_six
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W S_star : Finset V} {a D_star : ℕ} {c : ℝ}
    (ha_pos : 1 ≤ a) (hW_ind : subIndepNum G W = a)
    (hc_pos : 0 < c) (hc_le : c ≤ 1 / 512)
    (hW_big : (4 * 2 ^ 256) ^ 2 ≤ W.card)
    (hSW : S_star ⊆ W) (hS_half : W.card < 2 * S_star.card)
    (hS_minD : ∀ u ∈ S_star, D_star ≤ (S_star.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card)
    (h8a_le_3D : 8 * a ≤ 3 * D_star)
    (h64a2S_le_9D2 : 64 * a ^ 2 * S_star.card ≤ 9 * D_star ^ 2)
    (hconst512 : W.card < 512 * D_star) :
    (W.card : ℝ) ^ c ≤ (subCliqueNum G W : ℝ) ∨
    (∃ (r : ℕ) (X : Fin r → Finset V),
      2 ≤ r ∧ (∀ s : Fin r, X s ⊆ W ∧ (X s).Nonempty) ∧
      IsCompleteBlockade G X ∧
      (W.card : ℝ) ^ c ≤ Finset.univ.sum (fun s : Fin r => ((X s).card : ℝ) ^ c)) ∨
    (256 ≤ a ∧
     ∃ (M : ℕ) (Z : Fin M → Finset V) (p q : Fin M → V),
       1 ≤ M ∧
       ((Finset.univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint Z ∧
       (∀ j : Fin M,
         Z j ⊆ S_star ∧ (Z j).Nonempty ∧
         p j ∈ S_star ∧ q j ∈ S_star ∧ p j ≠ q j ∧ ¬ G.Adj (p j) (q j) ∧
         (∀ z ∈ Z j, z ≠ p j ∧ z ≠ q j ∧ G.Adj (p j) z ∧ ¬ G.Adj (q j) z) ∧
         (2 * subIndepNum G (Z j) ≤ a ∨
          subIndepNum G (Z j) + Nat.floor ((a : ℝ) ^ (1 / 16 : ℝ)) + 1 ≤ a)) ∧
       D_star < 4 * (Finset.univ.biUnion Z).card ∧
       W.card < 2048 * (Finset.univ.biUnion Z).card) := by
  have hc_le_256 : c ≤ 1 / (2 * ((256 : ℕ) : ℝ)) := hc_le.trans (by norm_num)
  have hc_le96 : c ≤ 1 / 96 := by linarith
  by_cases ha_small : a < 256
  · left
    have hW_le256 : subIndepNum G W ≤ 256 := by rw [hW_ind]; omega
    exact (boundedIndep_closes_activeClique_rpow G (by decide : 1 ≤ 256) hc_pos hc_le_256
      (Finset.Subset.refl W) (by omega) hW_big hW_le256).2
  · have ha_big : 256 ≤ a := not_lt.mp ha_small
    have hW_pos : 1 ≤ W.card := by
      have h2_pos : 1 ≤ 2 ^ 256 := Nat.one_le_pow 256 2 (by decide)
      exact le_trans (Nat.one_le_pow 2 (4 * 2 ^ 256) (by omega)) hW_big
    have hD_pos : 1 ≤ D_star := by omega
    have hS_ne : S_star.Nonempty := Finset.card_pos.mp (by omega)
    have hD_le_S : D_star ≤ S_star.card := by
      obtain ⟨u₀, hu₀⟩ := hS_ne
      exact (hS_minD u₀ hu₀).trans (Finset.card_le_card (Finset.filter_subset _ S_star))
    -- Fuel recursion over `fuel := S_star.card - (Finset.univ.biUnion Z).card`
    have hloop : ∀ (fuel : ℕ) (M : ℕ) (Z : Fin M → Finset V) (p q : Fin M → V),
        ((Finset.univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint Z →
        (∀ j : Fin M,
          Z j ⊆ S_star ∧ (Z j).Nonempty ∧
          p j ∈ S_star ∧ q j ∈ S_star ∧ p j ≠ q j ∧ ¬ G.Adj (p j) (q j) ∧
          (∀ z ∈ Z j, z ≠ p j ∧ z ≠ q j ∧ G.Adj (p j) z ∧ ¬ G.Adj (q j) z) ∧
          (2 * subIndepNum G (Z j) ≤ a ∨
           subIndepNum G (Z j) + Nat.floor ((a : ℝ) ^ (1 / 16 : ℝ)) + 1 ≤ a)) →
        S_star.card - (Finset.univ.biUnion Z).card ≤ fuel →
        (W.card : ℝ) ^ c ≤ (subCliqueNum G W : ℝ) ∨
        (∃ (r : ℕ) (X : Fin r → Finset V),
          2 ≤ r ∧ (∀ s : Fin r, X s ⊆ W ∧ (X s).Nonempty) ∧
          IsCompleteBlockade G X ∧
          (W.card : ℝ) ^ c ≤ Finset.univ.sum (fun s : Fin r => ((X s).card : ℝ) ^ c)) ∨
        (256 ≤ a ∧
         ∃ (M' : ℕ) (Z' : Fin M' → Finset V) (p' q' : Fin M' → V),
           1 ≤ M' ∧
           ((Finset.univ : Finset (Fin M')) : Set (Fin M')).PairwiseDisjoint Z' ∧
           (∀ j : Fin M',
             Z' j ⊆ S_star ∧ (Z' j).Nonempty ∧
             p' j ∈ S_star ∧ q' j ∈ S_star ∧ p' j ≠ q' j ∧ ¬ G.Adj (p' j) (q' j) ∧
             (∀ z ∈ Z' j, z ≠ p' j ∧ z ≠ q' j ∧ G.Adj (p' j) z ∧ ¬ G.Adj (q' j) z) ∧
             (2 * subIndepNum G (Z' j) ≤ a ∨
              subIndepNum G (Z' j) + Nat.floor ((a : ℝ) ^ (1 / 16 : ℝ)) + 1 ≤ a)) ∧
           D_star < 4 * (Finset.univ.biUnion Z').card ∧
           W.card < 2048 * (Finset.univ.biUnion Z').card) := by
      intro fuel
      induction fuel with
      | zero =>
        intro M Z p q hdisj hprops hfuel
        set U_cov := Finset.univ.biUnion Z
        have hU_sub : U_cov ⊆ S_star := Finset.biUnion_subset.mpr (fun j _ => (hprops j).1)
        have hU_eq_S : U_cov.card = S_star.card :=
          le_antisymm (Finset.card_le_card hU_sub) (by omega)
        have hD_lt_4U : D_star < 4 * U_cov.card := by omega
        have hW_2048 : W.card < 2048 * U_cov.card := by omega
        have hM_pos : 1 ≤ M := by
          by_contra hM0
          have hm : M = 0 := by omega
          obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < U_cov.card)
          obtain ⟨j, _, _⟩ := Finset.mem_biUnion.mp hx
          exact Fin.elim0 (hm ▸ j)
        exact Or.inr (Or.inr ⟨ha_big, M, Z, p, q, hM_pos, hdisj, hprops, hD_lt_4U, hW_2048⟩)
      | succ fuel ih =>
        intro M Z p q hdisj hprops hfuel
        set U_cov := Finset.univ.biUnion Z
        have hU_sub : U_cov ⊆ S_star := Finset.biUnion_subset.mpr (fun j _ => (hprops j).1)
        by_cases hdone : D_star < 4 * U_cov.card
        · have hW_2048 : W.card < 2048 * U_cov.card := by omega
          have hM_pos : 1 ≤ M := by
            by_contra hM0
            have hm : M = 0 := by omega
            obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < U_cov.card)
            obtain ⟨j, _, _⟩ := Finset.mem_biUnion.mp hx
            exact Fin.elim0 (hm ▸ j)
          exact Or.inr (Or.inr ⟨ha_big, M, Z, p, q, hM_pos, hdisj, hprops, hdone, hW_2048⟩)
        · have h4U_le_D : 4 * U_cov.card ≤ D_star := not_lt.mp hdone
          let R := S_star \ U_cov
          let D' := D_star - U_cov.card
          have hR_sub_S : R ⊆ S_star := Finset.sdiff_subset
          have hRW : R ⊆ W := hR_sub_S.trans hSW
          have hcard_split : R.card + U_cov.card = S_star.card :=
            Finset.card_sdiff_add_card_eq_card hU_sub
          have hW_le_4R : W.card ≤ 4 * R.card := by omega
          have h3D_le_4D' : 3 * D_star ≤ 4 * D' := by dsimp only [D']; omega
          have hconst1024 : W.card < 1024 * D' := by omega
          have h2a_le_D' : 2 * a ≤ D' := by omega
          have h4a2R_le_D'2 : 4 * a ^ 2 * R.card ≤ D' ^ 2 := by
            have h16 : 16 * (4 * a ^ 2 * R.card) ≤ 16 * D' ^ 2 := by
              calc 16 * (4 * a ^ 2 * R.card)
                  = 64 * a ^ 2 * R.card := by ring
                _ ≤ 64 * a ^ 2 * S_star.card :=
                    Nat.mul_le_mul_left _ (Finset.card_le_card hR_sub_S)
                _ ≤ 9 * D_star ^ 2 := h64a2S_le_9D2
                _ = (3 * D_star) ^ 2 := by ring
                _ ≤ (4 * D') ^ 2 := Nat.pow_le_pow_left h3D_le_4D' 2
                _ = 16 * D' ^ 2 := by ring
            omega
          have hR_minD : ∀ u ∈ R, D' ≤ (R.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card := by
            intro u huR
            have huS : u ∈ S_star := hR_sub_S huR
            have hsub_u : S_star.filter (fun w => u ≠ w ∧ ¬ G.Adj u w) ⊆
                R.filter (fun w => u ≠ w ∧ ¬ G.Adj u w) ∪ U_cov := by
              intro w hw
              obtain ⟨hwS, hwP⟩ := Finset.mem_filter.mp hw
              by_cases hwU : w ∈ U_cov
              · exact Finset.mem_union_right _ hwU
              · exact Finset.mem_union_left _
                  (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hwS, hwU⟩, hwP⟩)
            have hle_sum : D_star ≤
                (R.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card + U_cov.card :=
              (hS_minD u huS).trans ((Finset.card_le_card hsub_u).trans (Finset.card_union_le _ _))
            dsimp only [D']
            omega
          by_cases hR_small : subIndepNum G R < 256
          · left
            exact (boundedIndep_closes_activeClique_rpow G (by decide : 1 ≤ 256) hc_pos hc_le_256
              hRW hW_le_4R hW_big hR_small.le).2
          · have hR_bigInd : 256 ≤ subIndepNum G R := not_lt.mp hR_small
            rcases scaleFree_spernerBlockade_or_drop_of_minNondeg_subset_of_inducedFree_cycleGraph_six
                hfree ha_pos hW_ind.le hc_pos hc_le96 hRW hR_minD
                h2a_le_D' h4a2R_le_D'2 hconst1024 hR_bigInd with
              hblk | ⟨Z_new, p_new, q_new, hZ_R, hZ_ne, hp_R, hq_R, hpq_ne, hnot_pq,
                hZ_anc, _, hZ_drop⟩
            · exact Or.inr (Or.inl hblk)
            · let Z' : Fin (M + 1) → Finset V := Fin.cases Z_new Z
              let p' : Fin (M + 1) → V := Fin.cases p_new p
              let q' : Fin (M + 1) → V := Fin.cases q_new q
              have hdisj_new : Disjoint Z_new U_cov := by
                rw [Finset.disjoint_left]
                intro x hxZ hxU
                exact (Finset.mem_sdiff.mp (hZ_R hxZ)).2 hxU
              have hdisj' :
                  ((Finset.univ : Finset (Fin (M + 1))) : Set (Fin (M + 1))).PairwiseDisjoint Z' := by
                have hpair : ∀ i₁ i₂ : Fin (M + 1), i₁ ≠ i₂ → Disjoint (Z' i₁) (Z' i₂) := by
                  refine Fin.cases ?_ ?_
                  · refine Fin.cases (fun h => (h rfl).elim) (fun j₂ _ => ?_)
                    simp only [Z', Fin.cases_zero, Fin.cases_succ]
                    exact hdisj_new.mono_right
                      (Finset.subset_biUnion_of_mem Z (Finset.mem_univ j₂))
                  · intro j₁
                    refine Fin.cases (fun _ => ?_) (fun j₂ hne' => ?_)
                    · simp only [Z', Fin.cases_zero, Fin.cases_succ]
                      exact (hdisj_new.mono_right
                        (Finset.subset_biUnion_of_mem Z (Finset.mem_univ j₁))).symm
                    · simp only [Z', Fin.cases_succ]
                      exact hdisj (Finset.mem_univ j₁) (Finset.mem_univ j₂)
                        (fun h => hne' (congr_arg Fin.succ h))
                intro i₁ _ i₂ _ hne
                exact hpair i₁ i₂ hne
              have hprops' : ∀ j : Fin (M + 1),
                  Z' j ⊆ S_star ∧ (Z' j).Nonempty ∧
                  p' j ∈ S_star ∧ q' j ∈ S_star ∧ p' j ≠ q' j ∧ ¬ G.Adj (p' j) (q' j) ∧
                  (∀ z ∈ Z' j, z ≠ p' j ∧ z ≠ q' j ∧ G.Adj (p' j) z ∧ ¬ G.Adj (q' j) z) ∧
                  (2 * subIndepNum G (Z' j) ≤ a ∨
                   subIndepNum G (Z' j) + Nat.floor ((a : ℝ) ^ (1 / 16 : ℝ)) + 1 ≤ a) := by
                intro j
                refine Fin.cases ?_ (fun i => hprops i) j
                exact ⟨hZ_R.trans hR_sub_S, hZ_ne, hR_sub_S hp_R, hR_sub_S hq_R,
                  hpq_ne, hnot_pq, hZ_anc, hZ_drop⟩
              have hbi_eq : Finset.univ.biUnion Z' = Z_new ∪ U_cov := by
                ext x
                simp only [Finset.mem_biUnion, Finset.mem_univ, true_and,
                  Finset.mem_union, Fin.exists_fin_succ, Z', U_cov,
                  Fin.cases_zero, Fin.cases_succ]
              have hcard_inc : (Finset.univ.biUnion Z').card = Z_new.card + U_cov.card := by
                rw [hbi_eq, Finset.card_union_of_disjoint hdisj_new]
              have hZ_pos : 1 ≤ Z_new.card := hZ_ne.card_pos
              have hZU_le : Z_new.card + U_cov.card ≤ S_star.card := by
                have hZU_sub : Z_new ∪ U_cov ⊆ S_star :=
                  Finset.union_subset (hZ_R.trans hR_sub_S) hU_sub
                have hle := Finset.card_le_card hZU_sub
                rwa [Finset.card_union_of_disjoint hdisj_new] at hle
              have hfuel' : S_star.card - (Finset.univ.biUnion Z').card ≤ fuel := by
                rw [hcard_inc]; omega
              exact ih (M + 1) Z' p' q' hdisj' hprops' hfuel'
    exact hloop S_star.card 0 Fin.elim0 Fin.elim0 Fin.elim0
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (by simp)

/-- **Multi-Slice Union Dichotomy: `(3 / 4)`-Drop vs. Cross-Slice `(1 / 2)`-Rebuilding vs.
Heavy `⌊a^{1 / 16}⌋`-Chain-Drop Anchored Packing**:
Splits any `W.card < 2048 * |⋃ Z_j|` pairwise-disjoint anchored packing `(M, Z, p, q)` inside
`S_star ⊆ W` (`8192 ≤ W.card`, `4 ≤ a`, `subIndepNum G W = a`) into `(1 / 2)`-drop slices vs.
`⌊a^{1 / 16}⌋`-chain-drop slices, proving **at least one** of:
1. **`1 / 8192`-Linear `(3 / 4)`-Multiplicative `α`-Drop**:
   `∃ U'' ⊆ S_star, U''.Nonempty ∧ U''.card < W.card ∧ W.card < 8192 * U''.card ∧ 4 * subIndepNum G U'' ≤ 3 * a`,
2. **Cross-Anchored-Slice `((3 * a) / 4 + 1)`-Independent Packing (`> |W| / 16384`)**:
   a `> |W| / 4096` disjoint subfamily `(M_h, Z_h, p_h, q_h)` of `(1 / 2)`-drop anchored slices
   together with `T_h ≥ 1` pairwise-disjoint `((3 * a) / 4 + 1)`-independent sets `J_h` inside
   `⋃ Z_h` covering `W.card < 16384 * |⋃ J_h|` such that every `J_h t` satisfies
   `∀ j, ((3 * a) / 4 + 1) - (a / 2) ≤ (J_h t \ Z_h j).card`, **or**
3. **Heavy `> |W| / 4096` Disjoint Packing of `(⌊a^{1 / 16}⌋ + 1)`-Chain-Drop Anchored Slices**:
   a `> |W| / 4096` disjoint subfamily `(M_c, Z_c, p_c, q_c)` where **every** slice satisfies
   `subIndepNum G (Z_c j) + Nat.floor ((a : ℝ) ^ (1 / 16 : ℝ)) + 1 ≤ a`. -/
theorem multiSlice_threeQuarterDrop_or_crossSlice_rebuilding
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W S_star : Finset V} {a M : ℕ}
    {Z : Fin M → Finset V} {p q : Fin M → V}
    (hW_8192 : 8192 ≤ W.card) (ha_ge4 : 4 ≤ a)
    (hW_ind : subIndepNum G W = a) (hSW : S_star ⊆ W)
    (hdisj : ((Finset.univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint Z)
    (hprops : ∀ j : Fin M,
      Z j ⊆ S_star ∧ (Z j).Nonempty ∧
      p j ∈ S_star ∧ q j ∈ S_star ∧ p j ≠ q j ∧ ¬ G.Adj (p j) (q j) ∧
      (∀ z ∈ Z j, z ≠ p j ∧ z ≠ q j ∧ G.Adj (p j) z ∧ ¬ G.Adj (q j) z) ∧
      (2 * subIndepNum G (Z j) ≤ a ∨
       subIndepNum G (Z j) + Nat.floor ((a : ℝ) ^ (1 / 16 : ℝ)) + 1 ≤ a))
    (hcov2048 : W.card < 2048 * (Finset.univ.biUnion Z).card) :
    (∃ U'' ⊆ S_star, U''.Nonempty ∧ U''.card < W.card ∧
      W.card < 8192 * U''.card ∧ 4 * subIndepNum G U'' ≤ 3 * a) ∨
    (∃ (M_h : ℕ) (Z_h : Fin M_h → Finset V) (p_h q_h : Fin M_h → V)
       (T_h : ℕ) (J_h : Fin T_h → Finset V),
      1 ≤ M_h ∧ 1 ≤ T_h ∧
      ((Finset.univ : Finset (Fin M_h)) : Set (Fin M_h)).PairwiseDisjoint Z_h ∧
      W.card < 4096 * (Finset.univ.biUnion Z_h).card ∧
      (∀ j : Fin M_h,
        Z_h j ⊆ S_star ∧ (Z_h j).Nonempty ∧
        p_h j ∈ S_star ∧ q_h j ∈ S_star ∧ p_h j ≠ q_h j ∧ ¬ G.Adj (p_h j) (q_h j) ∧
        (∀ z ∈ Z_h j, z ≠ p_h j ∧ z ≠ q_h j ∧ G.Adj (p_h j) z ∧ ¬ G.Adj (q_h j) z) ∧
        2 * subIndepNum G (Z_h j) ≤ a) ∧
      ((Finset.univ : Finset (Fin T_h)) : Set (Fin T_h)).PairwiseDisjoint J_h ∧
      W.card < 16384 * (Finset.univ.biUnion J_h).card ∧
      ∀ t : Fin T_h,
        J_h t ⊆ Finset.univ.biUnion Z_h ∧
        G.IsIndepSet ((J_h t) : Set V) ∧
        (J_h t).card = (3 * a) / 4 + 1 ∧
        ∀ j : Fin M_h, ((3 * a) / 4 + 1) - (a / 2) ≤ (J_h t \ Z_h j).card) ∨
    (∃ (M_c : ℕ) (Z_c : Fin M_c → Finset V) (p_c q_c : Fin M_c → V),
      1 ≤ M_c ∧
      ((Finset.univ : Finset (Fin M_c)) : Set (Fin M_c)).PairwiseDisjoint Z_c ∧
      W.card < 4096 * (Finset.univ.biUnion Z_c).card ∧
      ∀ j : Fin M_c,
        Z_c j ⊆ S_star ∧ (Z_c j).Nonempty ∧
        p_c j ∈ S_star ∧ q_c j ∈ S_star ∧ p_c j ≠ q_c j ∧ ¬ G.Adj (p_c j) (q_c j) ∧
        (∀ z ∈ Z_c j, z ≠ p_c j ∧ z ≠ q_c j ∧ G.Adj (p_c j) z ∧ ¬ G.Adj (q_c j) z) ∧
        subIndepNum G (Z_c j) + Nat.floor ((a : ℝ) ^ (1 / 16 : ℝ)) + 1 ≤ a) := by
  let Idx_h := (Finset.univ : Finset (Fin M)).filter (fun j => 2 * subIndepNum G (Z j) ≤ a)
  let Idx_c := (Finset.univ : Finset (Fin M)).filter (fun j => ¬ (2 * subIndepNum G (Z j) ≤ a))
  have hunion_split : Finset.univ.biUnion Z = Idx_h.biUnion Z ∪ Idx_c.biUnion Z := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_filter, Idx_h, Idx_c]
    constructor
    · rintro ⟨j, hxj⟩
      by_cases hj : 2 * subIndepNum G (Z j) ≤ a
      · exact Or.inl ⟨j, hj, hxj⟩
      · exact Or.inr ⟨j, hj, hxj⟩
    · rintro (⟨j, _, hxj⟩ | ⟨j, _, hxj⟩) <;> exact ⟨j, hxj⟩
  have hcard_split : (Finset.univ.biUnion Z).card ≤
      (Idx_h.biUnion Z).card + (Idx_c.biUnion Z).card := by
    rw [hunion_split]
    exact Finset.card_union_le _ _
  by_cases hheavy_h : W.card < 4096 * (Idx_h.biUnion Z).card
  · -- Heavy `(1 / 2)`-drop union: apply `halfCovering_indepDrop_or_crossSlice_indepPacking`!
    let M_h := Idx_h.card
    have hcard_Ih : Fintype.card {j // j ∈ Idx_h} = M_h := Fintype.card_coe Idx_h
    let eH : Fin M_h ≃ {j // j ∈ Idx_h} :=
      (finCongr hcard_Ih.symm).trans (Fintype.equivFin {j // j ∈ Idx_h}).symm
    let Z_h : Fin M_h → Finset V := fun i => Z (eH i).1
    let p_h : Fin M_h → V := fun i => p (eH i).1
    let q_h : Fin M_h → V := fun i => q (eH i).1
    let U_h := Finset.univ.biUnion Z_h
    have hUh_eq : U_h = Idx_h.biUnion Z := by
      ext x
      simp only [U_h, Z_h, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hxi⟩
        exact ⟨(eH i).1, (eH i).2, hxi⟩
      · rintro ⟨j, hj, hxj⟩
        refine ⟨eH.symm ⟨j, hj⟩, ?_⟩
        simpa using hxj
    have hW_lt_4096Uh : W.card < 4096 * U_h.card := by rwa [hUh_eq]
    have hUh_ge2 : 2 ≤ U_h.card := by omega
    have hMh_pos : 1 ≤ M_h := by
      by_contra h0
      have hm0 : M_h = 0 := by omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < U_h.card)
      obtain ⟨i, _, _⟩ := Finset.mem_biUnion.mp hx
      exact Fin.elim0 (hm0 ▸ i)
    have hZh_disj : ((Finset.univ : Finset (Fin M_h)) : Set (Fin M_h)).PairwiseDisjoint Z_h := by
      intro i₁ _ i₂ _ hne
      exact hdisj (Finset.mem_univ _) (Finset.mem_univ _)
        (fun h => hne (eH.injective (Subtype.ext h)))
    have hZh_sub_Uh : ∀ i : Fin M_h, Z_h i ⊆ U_h :=
      fun i => Finset.subset_biUnion_of_mem Z_h (Finset.mem_univ i)
    have hUh_sub_S : U_h ⊆ S_star :=
      Finset.biUnion_subset.mpr (fun i _ => (hprops (eH i).1).1)
    have hZh_le_b : ∀ i : Fin M_h, subIndepNum G (Z_h i) ≤ a / 2 := by
      intro i
      have h2 := (Finset.mem_filter.mp (eH i).2).2
      change 2 * subIndepNum G (Z_h i) ≤ a at h2
      omega
    have hb_lt_k : a / 2 < (3 * a) / 4 + 1 := by omega
    have hcov34 : 3 * U_h.card < 4 * (Finset.univ.biUnion Z_h).card := by
      change 3 * U_h.card < 4 * U_h.card; omega
    rcases halfCovering_indepDrop_or_crossSlice_indepPacking G
        hUh_ge2 hZh_sub_Uh hcov34 hZh_le_b hb_lt_k with
      ⟨U'', _, hU''_Uh, _, hUh_le_2U'', hU''_ind⟩ |
      ⟨T_h, J_h, hTh_pos, hJh_disj, hUh_lt_4Jh, hJh_props⟩
    · left
      have hU''_S : U'' ⊆ S_star := hU''_Uh.trans hUh_sub_S
      have hU''_W : U'' ⊆ W := hU''_S.trans hSW
      have hW_8192_U'' : W.card < 8192 * U''.card := by omega
      have h4_drop : 4 * subIndepNum G U'' ≤ 3 * a := by omega
      have hU''_lt_W : U''.card < W.card := by
        refine lt_of_le_of_ne (Finset.card_le_card hU''_W) (fun heq => ?_)
        have h_eq : U'' = W := Finset.eq_of_subset_of_card_le hU''_W heq.ge
        rw [h_eq, hW_ind] at h4_drop
        omega
      exact ⟨U'', hU''_S, Finset.card_pos.mp (by omega), hU''_lt_W, hW_8192_U'', h4_drop⟩
    · right; left
      refine ⟨M_h, Z_h, p_h, q_h, T_h, J_h, hMh_pos, hTh_pos, hZh_disj, hW_lt_4096Uh,
        fun i => ?_, hJh_disj, by omega, hJh_props⟩
      have hp_i := hprops (eH i).1
      have h2_i := (Finset.mem_filter.mp (eH i).2).2
      exact ⟨hp_i.1, hp_i.2.1, hp_i.2.2.1, hp_i.2.2.2.1, hp_i.2.2.2.2.1,
        hp_i.2.2.2.2.2.1, hp_i.2.2.2.2.2.2.1, h2_i⟩
  · -- Otherwise `W.card < 4096 * (Idx_c.biUnion Z).card`!
    right; right
    have hheavy_c : W.card < 4096 * (Idx_c.biUnion Z).card := by omega
    let M_c := Idx_c.card
    have hcard_Ic : Fintype.card {j // j ∈ Idx_c} = M_c := Fintype.card_coe Idx_c
    let eC : Fin M_c ≃ {j // j ∈ Idx_c} :=
      (finCongr hcard_Ic.symm).trans (Fintype.equivFin {j // j ∈ Idx_c}).symm
    let Z_c : Fin M_c → Finset V := fun i => Z (eC i).1
    let p_c : Fin M_c → V := fun i => p (eC i).1
    let q_c : Fin M_c → V := fun i => q (eC i).1
    let U_c := Finset.univ.biUnion Z_c
    have hUc_eq : U_c = Idx_c.biUnion Z := by
      ext x
      simp only [U_c, Z_c, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hxi⟩
        exact ⟨(eC i).1, (eC i).2, hxi⟩
      · rintro ⟨j, hj, hxj⟩
        refine ⟨eC.symm ⟨j, hj⟩, ?_⟩
        simpa using hxj
    have hW_lt_4096Uc : W.card < 4096 * U_c.card := by rwa [hUc_eq]
    have hMc_pos : 1 ≤ M_c := by
      by_contra h0
      have hm0 : M_c = 0 := by omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < U_c.card)
      obtain ⟨i, _, _⟩ := Finset.mem_biUnion.mp hx
      exact Fin.elim0 (hm0 ▸ i)
    have hZc_disj : ((Finset.univ : Finset (Fin M_c)) : Set (Fin M_c)).PairwiseDisjoint Z_c := by
      intro i₁ _ i₂ _ hne
      exact hdisj (Finset.mem_univ _) (Finset.mem_univ _)
        (fun h => hne (eC.injective (Subtype.ext h)))
    refine ⟨M_c, Z_c, p_c, q_c, hMc_pos, hZc_disj, hW_lt_4096Uc, fun i => ?_⟩
    have hp_i := hprops (eC i).1
    have hnot_2 := (Finset.mem_filter.mp (eC i).2).2
    have hchain_i :
        subIndepNum G (Z_c i) + Nat.floor ((a : ℝ) ^ (1 / 16 : ℝ)) + 1 ≤ a := by
      rcases hp_i.2.2.2.2.2.2.2 with h2 | hch
      · exact (hnot_2 h2).elim
      · exact hch
    exact ⟨hp_i.1, hp_i.2.1, hp_i.2.2.1, hp_i.2.2.2.1, hp_i.2.2.2.2.1,
      hp_i.2.2.2.2.2.1, hp_i.2.2.2.2.2.2.1, hchain_i⟩

end ClassicalMultiSlicePackingSection

/-! ## Part 3: Primal & Dual Single-Layer Distance-`2` BFS Collapse (`t = 2`, `3 |U| < 4 |L_2|`) -/

section ClassicalSingleLayerCollapseSection

open Classical

/-- **Pure-Combinatorial Single-Layer `L_2` vs. Heavy Outer-`2`-Ball Dichotomy**:
For any subset `U : Finset V` with `8 * (iteratedBall G U {u₀} 1).card < U.card`, partitioning `U`
into `iteratedBall G U {u₀} 1`, `bfsLayer G U {u₀} 2`, and `U \ iteratedBall G U {u₀} 2` forces
**either** `U.card ≤ 8 * (U \ iteratedBall G U {u₀} 2).card` **or** single-layer concentration
`8 * (U \ iteratedBall G U {u₀} 2).card < U.card ∧ 3 * U.card < 4 * (bfsLayer G U {u₀} 2).card`. -/
theorem bfs_singleLayerTwo_or_heavyOuterTwo
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} {u₀ : V}
    (h8B1 : 8 * (iteratedBall G U {u₀} 1).card < U.card) :
    U.card ≤ 8 * (U \ iteratedBall G U {u₀} 2).card ∨
    (8 * (U \ iteratedBall G U {u₀} 2).card < U.card ∧
     3 * U.card < 4 * (bfsLayer G U {u₀} 2).card) := by
  by_cases h8out : U.card ≤ 8 * (U \ iteratedBall G U {u₀} 2).card
  · exact Or.inl h8out
  · right
    push Not at h8out
    have hL2_add : (bfsLayer G U {u₀} 2).card + (iteratedBall G U {u₀} 1).card =
        (iteratedBall G U {u₀} 2).card :=
      Finset.card_sdiff_add_card_eq_card (iteratedBall_succ_superset G U {u₀} 1)
    have hout_add : (U \ iteratedBall G U {u₀} 2).card + (iteratedBall G U {u₀} 2).card =
        U.card :=
      Finset.card_sdiff_add_card_eq_card (iteratedBall_subset G U {u₀} 2)
    refine ⟨h8out, by omega⟩

/-- **Primal `1`-Ball Bound from `< 1 / 32` Maximum Degree**:
If `u₀ ∈ U'`, `16 ≤ U'.card`, and `32 * (U'.filter (fun w => G.Adj u₀ w)).card < U'.card`, then
`8 * (iteratedBall G U' {u₀} 1).card < U'.card`. -/
theorem card_ballOne_mul_eight_lt_of_boundedDeg
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U' : Finset V} {u₀ : V}
    (hu₀ : u₀ ∈ U') (hU16 : 16 ≤ U'.card)
    (hdeg32 : 32 * (U'.filter (fun w => G.Adj u₀ w)).card < U'.card) :
    8 * (iteratedBall G U' {u₀} 1).card < U'.card := by
  have hsub : iteratedBall G U' {u₀} 1 ⊆ insert u₀ (U'.filter (fun w => G.Adj u₀ w)) := by
    intro y hy
    obtain ⟨hyU, rfl | hadj⟩ := (mem_iteratedBall_one_singleton_iff G hu₀).mp hy
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hyU, hadj⟩)
  have hle : (iteratedBall G U' {u₀} 1).card ≤ 1 + (U'.filter (fun w => G.Adj u₀ w)).card :=
    (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))
  omega

/-- **Dual Co-`1`-Ball Bound from `< 1 / 32` Maximum Co-Degree**:
If `r_star ∈ U_co`, `16 ≤ U_co.card`, and
`32 * (U_co.filter (fun w => r_star ≠ w ∧ ¬ G.Adj r_star w)).card < U_co.card`, then
`8 * (iteratedBall Gᶜ U_co {r_star} 1).card < U_co.card`. -/
theorem card_coBallOne_mul_eight_lt_of_coBoundedDeg
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U_co : Finset V} {r_star : V}
    (hr : r_star ∈ U_co) (hU16 : 16 ≤ U_co.card)
    (hcodeg32 : 32 * (U_co.filter (fun w => r_star ≠ w ∧ ¬ G.Adj r_star w)).card < U_co.card) :
    8 * (iteratedBall Gᶜ U_co {r_star} 1).card < U_co.card := by
  have hsub : iteratedBall Gᶜ U_co {r_star} 1 ⊆
      insert r_star (U_co.filter (fun w => r_star ≠ w ∧ ¬ G.Adj r_star w)) := by
    intro y hy
    obtain ⟨hyU, rfl | hadj_co⟩ := (mem_iteratedBall_one_singleton_iff Gᶜ hr).mp hy
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hyU, hadj_co.1, hadj_co.2⟩)
  have hle : (iteratedBall Gᶜ U_co {r_star} 1).card ≤
      1 + (U_co.filter (fun w => r_star ≠ w ∧ ¬ G.Adj r_star w)).card :=
    (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))
  omega

/-- **Primal Single-Layer Distance-`2` BFS Collapse (`3 |U'| < 4 |L_2(u₀)|` vs. Outer Split)**:
For any primal half-core `U' ⊆ W` (`1 ≤ W.card`, `W.card < 2 * U'.card`) and root `u₀ ∈ U'` with
`8 * (iteratedBall G U' {u₀} 1).card < U'.card`, **at least one** of the following holds:
1. **`> |W| / 16` `(15 / 16)`-Multiplicative `α`-Drop**:
   `∃ Y ⊆ W, Y.Nonempty ∧ W.card < 16 * Y.card ∧ 16 * subIndepNum G Y ≤ 15 * subIndepNum G W`,
2. **`> |W| / 16` `B_1({u₀})`-Anticomplete Outer Core with `< α(W) / 16` `B_1`-Independence**:
   `W.card < 16 * (U' \ iteratedBall G U' {u₀} 2).card ∧ IsAnticompletePair G (iteratedBall G U' {u₀} 1) (U' \ iteratedBall G U' {u₀} 2) ∧ 16 * subIndepNum G (iteratedBall G U' {u₀} 1) < subIndepNum G W ∧ 15 * subIndepNum G W < 16 * subIndepNum G (U' \ iteratedBall G U' {u₀} 2)`, **or**
3. **Exact Single-Layer Distance-`2` Concentration (`t = 2`)**:
   `8 * (U' \ iteratedBall G U' {u₀} 2).card < U'.card ∧ 3 * U'.card < 4 * (bfsLayer G U' {u₀} 2).card`. -/
theorem bfs_radiusThree_collapses_to_singleLayerTwo_or_outerDrop
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W U' : Finset V} {u₀ : V}
    (hW_pos : 1 ≤ W.card) (hU'_W : U' ⊆ W) (hW_lt_2U : W.card < 2 * U'.card)
    (h8B1 : 8 * (iteratedBall G U' {u₀} 1).card < U'.card) :
    (∃ Y ⊆ W, Y.Nonempty ∧ W.card < 16 * Y.card ∧
      16 * subIndepNum G Y ≤ 15 * subIndepNum G W) ∨
    (W.card < 16 * (U' \ iteratedBall G U' {u₀} 2).card ∧
      IsAnticompletePair G (iteratedBall G U' {u₀} 1) (U' \ iteratedBall G U' {u₀} 2) ∧
      16 * subIndepNum G (iteratedBall G U' {u₀} 1) < subIndepNum G W ∧
      15 * subIndepNum G W < 16 * subIndepNum G (U' \ iteratedBall G U' {u₀} 2)) ∨
    (8 * (U' \ iteratedBall G U' {u₀} 2).card < U'.card ∧
      3 * U'.card < 4 * (bfsLayer G U' {u₀} 2).card) := by
  rcases bfs_singleLayerTwo_or_heavyOuterTwo G h8B1 with h8out_ge | hL2
  · set Out₂ := U' \ iteratedBall G U' {u₀} 2
    have hOut_W : Out₂ ⊆ W := Finset.sdiff_subset.trans hU'_W
    have hW16 : W.card < 16 * Out₂.card := by omega
    by_cases hdrop16 : 16 * subIndepNum G Out₂ ≤ 15 * subIndepNum G W
    · left
      exact ⟨Out₂, hOut_W, Finset.card_pos.mp (by omega), hW16, hdrop16⟩
    · right; left
      push Not at hdrop16
      have hanti : IsAnticompletePair G (iteratedBall G U' {u₀} 1) Out₂ :=
        isAnticompletePair_iteratedBall_sdiff_succ G U' {u₀} 1
      have hadd : subIndepNum G (iteratedBall G U' {u₀} 1) + subIndepNum G Out₂ ≤
          subIndepNum G W :=
        (subIndepNum_add_le_of_isAnticompletePair G
          (iteratedBall_subset G U' {u₀} 1) Finset.sdiff_subset hanti).trans
          (subIndepNum_mono hU'_W)
      exact ⟨hW16, hanti, by omega, hdrop16⟩
  · exact Or.inr (Or.inr hL2)

/-- **Dual Co-BFS Single-Co-Layer Distance-`2` Collapse (`3 |U_co| < 4 |L_2^{Gᶜ}(r_star)|` vs.
`B_1^{Gᶜ}`-Complete Outer Split)**:
For any dual quarter-core `U_co ⊆ W` (`1 ≤ W.card`, `W.card < 4 * U_co.card`) and root
`r_star ∈ U_co` with `8 * (iteratedBall Gᶜ U_co {r_star} 1).card < U_co.card`, **at least one** of
the following holds:
1. **`> |W| / 32` `(15 / 16)`-Multiplicative `α`-Drop**:
   `∃ Y ⊆ W, Y.Nonempty ∧ W.card < 32 * Y.card ∧ 16 * subIndepNum G Y ≤ 15 * subIndepNum G W`,
2. **`> |W| / 32` `B_1^{Gᶜ}({r_star})`-Complete Subcore with Superadditive Clique Split**:
   `W.card < 32 * (U_co \ iteratedBall Gᶜ U_co {r_star} 2).card ∧ IsCompletePair G (iteratedBall Gᶜ U_co {r_star} 1) (U_co \ iteratedBall Gᶜ U_co {r_star} 2) ∧ subCliqueNum G (iteratedBall Gᶜ U_co {r_star} 1) + subCliqueNum G (U_co \ iteratedBall Gᶜ U_co {r_star} 2) ≤ subCliqueNum G W ∧ 1 + subCliqueNum G (U_co \ iteratedBall Gᶜ U_co {r_star} 2) ≤ subCliqueNum G W ∧ 15 * subIndepNum G W < 16 * subIndepNum G (U_co \ iteratedBall Gᶜ U_co {r_star} 2)`, **or**
3. **Exact Single-Co-Layer Distance-`2` Concentration (`t_co = 2`)**:
   `8 * (U_co \ iteratedBall Gᶜ U_co {r_star} 2).card < U_co.card ∧ 3 * U_co.card < 4 * (bfsLayer Gᶜ U_co {r_star} 2).card`. -/
theorem coBfs_coRadiusThree_collapses_to_singleCoLayerTwo_or_outerCompleteSplit
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W U_co : Finset V} {r_star : V}
    (hW_pos : 1 ≤ W.card) (hU_W : U_co ⊆ W) (hW_lt_4U : W.card < 4 * U_co.card)
    (hr_U : r_star ∈ U_co)
    (h8B1 : 8 * (iteratedBall Gᶜ U_co {r_star} 1).card < U_co.card) :
    (∃ Y ⊆ W, Y.Nonempty ∧ W.card < 32 * Y.card ∧
      16 * subIndepNum G Y ≤ 15 * subIndepNum G W) ∨
    (W.card < 32 * (U_co \ iteratedBall Gᶜ U_co {r_star} 2).card ∧
      IsCompletePair G (iteratedBall Gᶜ U_co {r_star} 1)
        (U_co \ iteratedBall Gᶜ U_co {r_star} 2) ∧
      subCliqueNum G (iteratedBall Gᶜ U_co {r_star} 1) +
        subCliqueNum G (U_co \ iteratedBall Gᶜ U_co {r_star} 2) ≤ subCliqueNum G W ∧
      1 + subCliqueNum G (U_co \ iteratedBall Gᶜ U_co {r_star} 2) ≤ subCliqueNum G W ∧
      15 * subIndepNum G W < 16 * subIndepNum G (U_co \ iteratedBall Gᶜ U_co {r_star} 2)) ∨
    (8 * (U_co \ iteratedBall Gᶜ U_co {r_star} 2).card < U_co.card ∧
      3 * U_co.card < 4 * (bfsLayer Gᶜ U_co {r_star} 2).card) := by
  rcases bfs_singleLayerTwo_or_heavyOuterTwo Gᶜ h8B1 with h8out_ge | hL2
  · obtain ⟨hcomp_raw, hcl_U_raw, _⟩ := coBfs_layerOne_outerTwo_cliqueSplit G hr_U
    set Out₂ := U_co \ iteratedBall Gᶜ U_co {r_star} 2
    have hOut_W : Out₂ ⊆ W := Finset.sdiff_subset.trans hU_W
    have hW32 : W.card < 32 * Out₂.card := by omega
    by_cases hdrop16 : 16 * subIndepNum G Out₂ ≤ 15 * subIndepNum G W
    · left
      exact ⟨Out₂, hOut_W, Finset.card_pos.mp (by omega), hW32, hdrop16⟩
    · right; left
      push Not at hdrop16
      have hcl_W : subCliqueNum G (iteratedBall Gᶜ U_co {r_star} 1) +
          subCliqueNum G Out₂ ≤ subCliqueNum G W :=
        hcl_U_raw.trans (subCliqueNum_mono hU_W)
      have hr_B0 : r_star ∈ iteratedBall Gᶜ U_co {r_star} 0 :=
        (mem_iteratedBall_zero_singleton_iff Gᶜ hr_U).mpr rfl
      have hr_B1 : r_star ∈ iteratedBall Gᶜ U_co {r_star} 1 :=
        iteratedBall_mono Gᶜ U_co {r_star} (by decide : 0 ≤ 1) hr_B0
      have h1_cl : 1 ≤ subCliqueNum G (iteratedBall Gᶜ U_co {r_star} 1) :=
        one_le_subCliqueNum ⟨r_star, hr_B1⟩
      exact ⟨hW32, hcomp_raw, hcl_W, by omega, hdrop16⟩
  · exact Or.inr (Or.inr hL2)

/-! ## Part 4: Master Single-Layer `L_2` & Multi-Slice Closure Theorem and `Fin 25` Witness -/

/-- **Master Single-Layer `L_2` & Scale-Free Multi-Slice Closure for
`HasErdosHajnalProperty (cycleGraph 6)`**:
Combines `hasErdosHajnalProperty_cycleGraph_six_of_c4Free_coSparse_and_radiusThree_closure` with
bounded-`α ≤ 256` clique closure, scale-free `r`-block Sperner complete-blockade closure,
co-degeneracy-free `> |W| / 2048` multi-slice anchored packing, `(3 / 4)`-drop `1 / 8192` potential
closure (under the **unchanged** `hE_pivot : (c * Real.log 128) / (- Real.log (15 / 16)) ≤ E`), and
primal/dual single-layer distance-`2` BFS collapse (`3 |U| < 4 |L_2|`):
* Every surviving active node `W` automatically satisfies `256 ≤ a := subIndepNum H W`.
* **Regime I (`512 * D_star ≤ W.card`)**: either `7 < subCliqueNum H W`, or `U_co \ B_2^{Hᶜ}({r_star})`
  is a `> |W| / 32` `B_1^{Hᶜ}({r_star})`-complete subcore with `1 + ω(Out₂) ≤ ω(W)` and `(15 / 16)`-
  persistent `α`, or **`3 * U_co.card < 4 * (bfsLayer Hᶜ U_co {r_star} 2).card`**!
* **Regime II (`W.card < 512 * D_star`)**: supplies **both**
  (a) a `> |W| / 16384` cross-anchored-slice `((3 * a) / 4 + 1)`-independent packing across `(1 / 2)`-
      drop anchored slices **or** a `> |W| / 4096` disjoint packing of `(⌊a^{1 / 16}⌋ + 1)`-chain-drop
      anchored slices inside `S_star` (with Mirsky `a ≤ 32 ω^2` and `(3 / 4)`-drop completely closed),
  **and**
  (b) in sparse `H[W]` (`128 E_H(W) ≤ |W|^2`), either `> |W| / 16` `B_1({u₀})`-anticomplete outer
      split (`16 * α(B_1({u₀})) < a`), **or** exact single-layer concentration
      **`3 * U'.card < 4 * (bfsLayer H U' {u₀} 2).card`**, **or** cross-`2`-ball `(⌊a / 2⌋ + 1)`-
      rebuilding; in dense `H[W]`, a `> 1 / 128` degree pivot `x₀ ∈ W` with `(15 / 16)`-persistence! -/
theorem hasErdosHajnalProperty_cycleGraph_six_of_singleLayerTwo_and_multiSlice_closure
    {K K₀ M₁ : ℕ} (hK : 2 ≤ K) (hK₀ : 32 ≤ K₀)
    (hM₁ : (4 * 2 ^ 256) ^ 2 ≤ M₁)
    {c E : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ 1 / 512)
    (hKc_le2 : (K₀ : ℝ) ^ c ≤ 2)
    (hE_pivot : (c * Real.log 128) / (- Real.log (15 / 16)) ≤ E)
    (hE_pure : (c * Real.log (K₀ : ℝ)) / Real.log 2 ≤ E)
    (hclose :
      let δ : ℝ := min (1 / 4) (c / (2 * E))
      ∀ (m : ℕ), 1 ≤ m → ∀ (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
        InducedFree (cycleGraph 6) H →
        (H.indepNum : ℝ) ≤ (m : ℝ) ^ δ →
        (¬ ∃ A B : Finset (Fin m),
          m ≤ K * A.card ∧ m ≤ K * B.card ∧ IsPurePair H A B) →
        HasInducedP4 H (Finset.univ : Finset (Fin m)) →
        HasInducedTwoK2 H (Finset.univ : Finset (Fin m)) →
        ¬ InducedFree (cycleGraph 4) H →
        ∀ W : Finset (Fin m), M₁ ≤ W.card →
          let a := subIndepNum H W
          256 ≤ a →
          (M₁ : ℝ) ^ c * (a : ℝ) ^ E < (W.card : ℝ) ^ c →
          (¬ ∃ A B : Finset (Fin m), A ⊆ W ∧ B ⊆ W ∧
            W.card ≤ K₀ * A.card ∧ W.card ≤ K₀ * B.card ∧ IsPurePair H A B) →
          let k := Nat.floor ((15 / 16 : ℝ) * (a : ℝ)) + 1
          ∀ (D_star T : ℕ) (P_star S_star : Finset (Fin m)) (J : Fin T → Finset (Fin m)),
            1 ≤ D_star → 1 ≤ T →
            P_star ⊆ W → W.card ≤ 2 * P_star.card →
            W.card ≤ 2 * (D_star + 1) * subCliqueNum H W →
            (P_star.sum (fun u => (P_star.filter (fun w => u ≠ w ∧ ¬ H.Adj u w)).card)) ≤
              2 * D_star * P_star.card →
            S_star ⊆ W → W.card < 2 * S_star.card →
            (∀ u ∈ S_star, D_star ≤ (S_star.filter (fun w => u ≠ w ∧ ¬ H.Adj u w)).card) →
            ((Finset.univ : Finset (Fin T)) : Set (Fin T)).PairwiseDisjoint J →
            W.card < 4 * (Finset.univ.biUnion J).card →
            (∀ t : Fin T, J t ⊆ P_star ∧ H.IsIndepSet ((J t) : Set (Fin m)) ∧ (J t).card = k) →
            (Finset.univ.offDiag.sum (fun p => bipNonedges H (J p.1) (J p.2))) +
              T * (k * (k - 1)) ≤ 2 * D_star * P_star.card →
            (∀ u₀ u₁ u₂ u₃ : Fin T, u₀ ≠ u₂ → u₁ ≠ u₃ →
              (hardConflictGraph H k J).Adj u₀ u₁ →
              (hardConflictGraph H k J).Adj u₁ u₂ →
              (hardConflictGraph H k J).Adj u₂ u₃ →
              (hardConflictGraph H k J).Adj u₀ u₃ →
              (modConflictGraph H k J).Adj u₀ u₂ ∨ (modConflictGraph H k J).Adj u₁ u₃) →
            (∀ u : Fin 6 → Fin T, Function.Injective u →
              ¬ ((∀ i j : Fin 6, (cycleGraph 6).Adj i j →
                    ¬ (modConflictGraph H k J).Adj (u i) (u j)) ∧
                 (∀ i j : Fin 6, i ≠ j → ¬ (cycleGraph 6).Adj i j →
                    (hardConflictGraph H k J).Adj (u i) (u j)))) →
            ((512 * D_star ≤ W.card ∧
              ∃ (U_co C_co P_clq : Finset (Fin m)) (r_star : Fin m),
                C_co ⊆ U_co ∧ U_co ⊆ P_star ∧
                W.card < 4 * U_co.card ∧ 7 * U_co.card < 8 * C_co.card ∧
                (∀ u ∈ U_co,
                  32 * (U_co.filter (fun w => u ≠ w ∧ ¬ H.Adj u w)).card < U_co.card) ∧
                IsCompletePair H C_co (U_co \ C_co) ∧
                P_clq ⊆ C_co ∧ r_star ∈ P_clq ∧
                1 ≤ P_clq.card ∧ P_clq.card ≤ subCliqueNum H W ∧
                H.IsClique (P_clq : Set (Fin m)) ∧
                ((P_clq : Set (Fin m)).PairwiseDisjoint
                  (fun u => iteratedBall Hᶜ U_co {u} 1)) ∧
                C_co ⊆ P_clq.biUnion (fun u => iteratedBall Hᶜ U_co {u} 2) ∧
                C_co.card ≤ subCliqueNum H W * (iteratedBall Hᶜ U_co {r_star} 2).card ∧
                (7 < subCliqueNum H W ∨
                 (W.card < 32 * (U_co \ iteratedBall Hᶜ U_co {r_star} 2).card ∧
                  IsCompletePair H (iteratedBall Hᶜ U_co {r_star} 1)
                    (U_co \ iteratedBall Hᶜ U_co {r_star} 2) ∧
                  subCliqueNum H (iteratedBall Hᶜ U_co {r_star} 1) +
                    subCliqueNum H (U_co \ iteratedBall Hᶜ U_co {r_star} 2) ≤ subCliqueNum H W ∧
                  1 + subCliqueNum H (U_co \ iteratedBall Hᶜ U_co {r_star} 2) ≤
                    subCliqueNum H W ∧
                  15 * a < 16 * subIndepNum H (U_co \ iteratedBall Hᶜ U_co {r_star} 2)) ∨
                 (7 * U_co.card < 8 * (iteratedBall Hᶜ U_co {r_star} 3).card ∧
                  8 * (iteratedBall Hᶜ U_co {r_star} 1).card < U_co.card ∧
                  8 * (U_co \ iteratedBall Hᶜ U_co {r_star} 2).card < U_co.card ∧
                  3 * U_co.card < 4 * (bfsLayer Hᶜ U_co {r_star} 2).card))) ∨
             (W.card < 512 * D_star ∧
              4096 * a ^ 2 < D_star ∧
              ((∃ (M_h : ℕ) (Z_h : Fin M_h → Finset (Fin m)) (p_h q_h : Fin M_h → Fin m)
                  (T_h : ℕ) (J_h : Fin T_h → Finset (Fin m)),
                  1 ≤ M_h ∧ 1 ≤ T_h ∧
                  ((Finset.univ : Finset (Fin M_h)) : Set (Fin M_h)).PairwiseDisjoint Z_h ∧
                  W.card < 4096 * (Finset.univ.biUnion Z_h).card ∧
                  (∀ j : Fin M_h,
                    Z_h j ⊆ S_star ∧ (Z_h j).Nonempty ∧
                    p_h j ∈ S_star ∧ q_h j ∈ S_star ∧ p_h j ≠ q_h j ∧
                    ¬ H.Adj (p_h j) (q_h j) ∧
                    (∀ z ∈ Z_h j, z ≠ p_h j ∧ z ≠ q_h j ∧
                      H.Adj (p_h j) z ∧ ¬ H.Adj (q_h j) z) ∧
                    2 * subIndepNum H (Z_h j) ≤ a) ∧
                  ((Finset.univ : Finset (Fin T_h)) : Set (Fin T_h)).PairwiseDisjoint J_h ∧
                  W.card < 16384 * (Finset.univ.biUnion J_h).card ∧
                  ∀ t : Fin T_h,
                    J_h t ⊆ Finset.univ.biUnion Z_h ∧
                    H.IsIndepSet ((J_h t) : Set (Fin m)) ∧
                    (J_h t).card = (3 * a) / 4 + 1 ∧
                    ∀ j : Fin M_h, ((3 * a) / 4 + 1) - (a / 2) ≤ (J_h t \ Z_h j).card) ∨
               (∃ (M_c : ℕ) (Z_c : Fin M_c → Finset (Fin m)) (p_c q_c : Fin M_c → Fin m),
                  1 ≤ M_c ∧
                  ((Finset.univ : Finset (Fin M_c)) : Set (Fin M_c)).PairwiseDisjoint Z_c ∧
                  W.card < 4096 * (Finset.univ.biUnion Z_c).card ∧
                  ∀ j : Fin M_c,
                    Z_c j ⊆ S_star ∧ (Z_c j).Nonempty ∧
                    p_c j ∈ S_star ∧ q_c j ∈ S_star ∧ p_c j ≠ q_c j ∧
                    ¬ H.Adj (p_c j) (q_c j) ∧
                    (∀ z ∈ Z_c j, z ≠ p_c j ∧ z ≠ q_c j ∧
                      H.Adj (p_c j) z ∧ ¬ H.Adj (q_c j) z) ∧
                    subIndepNum H (Z_c j) + Nat.floor ((a : ℝ) ^ (1 / 16 : ℝ)) + 1 ≤ a)) ∧
              ((128 * (∑ u ∈ W, (W.filter (fun w => H.Adj u w)).card) ≤ W.card ^ 2 ∧
                ∃ (U' C_star P_dom : Finset (Fin m)) (r_star : Fin m),
                  C_star ⊆ U' ∧ U' ⊆ W ∧
                  W.card < 2 * U'.card ∧ 7 * U'.card < 8 * C_star.card ∧
                  (∀ u ∈ U', 32 * (U'.filter (fun w => H.Adj u w)).card < U'.card) ∧
                  IsAnticompletePair H C_star (U' \ C_star) ∧
                  P_dom ⊆ C_star ∧ r_star ∈ P_dom ∧
                  1 ≤ P_dom.card ∧ P_dom.card ≤ a ∧
                  H.IsIndepSet (P_dom : Set (Fin m)) ∧
                  ((P_dom : Set (Fin m)).PairwiseDisjoint (fun u => iteratedBall H U' {u} 1)) ∧
                  C_star ⊆ P_dom.biUnion (fun u => iteratedBall H U' {u} 2) ∧
                  C_star.card ≤ a * (iteratedBall H U' {r_star} 2).card ∧
                  ((∃ u₀ ∈ P_dom, 7 * U'.card < 8 * (iteratedBall H U' {u₀} 3).card ∧
                      ((W.card < 16 * (U' \ iteratedBall H U' {u₀} 2).card ∧
                        IsAnticompletePair H (iteratedBall H U' {u₀} 1)
                          (U' \ iteratedBall H U' {u₀} 2) ∧
                        16 * subIndepNum H (iteratedBall H U' {u₀} 1) < a ∧
                        15 * a < 16 * subIndepNum H (U' \ iteratedBall H U' {u₀} 2)) ∨
                       (8 * (iteratedBall H U' {u₀} 1).card < U'.card ∧
                        8 * (U' \ iteratedBall H U' {u₀} 2).card < U'.card ∧
                        3 * U'.card < 4 * (bfsLayer H U' {u₀} 2).card))) ∨
                   (∃ (Z : Fin P_dom.card → Finset (Fin m)) (T_new : ℕ)
                      (J_new : Fin T_new → Finset (Fin m)),
                      ((Finset.univ : Finset (Fin P_dom.card)) :
                        Set (Fin P_dom.card)).PairwiseDisjoint Z ∧
                      Finset.univ.biUnion Z = C_star ∧
                      (∀ j : Fin P_dom.card, ∃ u ∈ P_dom, Z j ⊆ iteratedBall H U' {u} 2) ∧
                      (∀ j : Fin P_dom.card, 16 * subIndepNum H (Z j) < a) ∧
                      1 ≤ T_new ∧
                      ((Finset.univ : Finset (Fin T_new)) :
                        Set (Fin T_new)).PairwiseDisjoint J_new ∧
                      7 * W.card < 64 * (Finset.univ.biUnion J_new).card ∧
                      ∀ t : Fin T_new,
                        J_new t ⊆ C_star ∧ H.IsIndepSet ((J_new t) : Set (Fin m)) ∧
                        (J_new t).card = a / 2 + 1 ∧
                        ∀ j : Fin P_dom.card,
                          (a / 2 + 1) - ((a - 1) / 16) ≤ (J_new t \ Z j).card))) ∨
               (W.card ^ 2 < 128 * (∑ u ∈ W, (W.filter (fun w => H.Adj u w)).card) ∧
                ∃ x₀ ∈ W,
                  W.card < 128 * (W.filter (fun w => H.Adj x₀ w)).card ∧
                  1 + subCliqueNum H (W.filter (fun w => H.Adj x₀ w)) ≤ subCliqueNum H W ∧
                  15 * a < 16 * subIndepNum H (W.filter (fun w => H.Adj x₀ w)))))) →
            (W.card : ℝ) ^ c ≤ (subCliqueNum H W : ℝ) ∨
            (∃ r : ℕ, ∃ D' : Fin r → Finset (Fin m),
              2 ≤ r ∧ (∀ s : Fin r, D' s ⊆ W ∧ (D' s).Nonempty) ∧
              IsCompleteBlockade H D' ∧
              (W.card : ℝ) ^ c ≤ Finset.univ.sum (fun s : Fin r => ((D' s).card : ℝ) ^ c)) ∨
            (∃ Z ⊆ W, Z.Nonempty ∧ Z.card < W.card ∧
              (W.card : ℝ) ^ c * (subIndepNum H Z : ℝ) ^ E ≤
                (Z.card : ℝ) ^ c * (a : ℝ) ^ E)) :
    HasErdosHajnalProperty (cycleGraph 6) := by
  have hM₁_2M : 2097152 ≤ M₁ := by
    have h10 : 2 ^ 10 ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by decide : 10 ≤ 256)
    have hsq : (4 * 2 ^ 10) ^ 2 ≤ (4 * 2 ^ 256) ^ 2 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left 4 h10) 2
    exact le_trans (by decide : 2097152 ≤ (4 * 2 ^ 10) ^ 2) (hsq.trans hM₁)
  have hM₁_1M : 1048576 ≤ M₁ := le_trans (by decide : 1048576 ≤ 2097152) hM₁_2M
  have hc_le3 : c ≤ 1 / 3 := by linarith
  have hc_le_256 : c ≤ 1 / (2 * ((256 : ℕ) : ℝ)) := hc_le.trans (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Helper closing any `W.card ≤ 128 * Y.card` subset `Y ⊆ W` (`Y.Nonempty`) with `(15 / 16)`-drop
  have hclose_drop128 : ∀ {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
      {W Y : Finset (Fin m)},
      Y ⊆ W → Y.Nonempty → W.card ≤ 128 * Y.card →
      16 * subIndepNum H Y ≤ 15 * subIndepNum H W →
      1 ≤ subIndepNum H W →
      ∃ Z ⊆ W, Z.Nonempty ∧ Z.card < W.card ∧
        (W.card : ℝ) ^ c * (subIndepNum H Z : ℝ) ^ E ≤
          (Z.card : ℝ) ^ c * (subIndepNum H W : ℝ) ^ E := by
    intro m H _ W Y hYW hY_ne hW128 hdrop16 ha_pos
    have hY_lt_W : Y.card < W.card := by
      refine lt_of_le_of_ne (Finset.card_le_card hYW) (fun heq => ?_)
      have h_eq : Y = W := Finset.eq_of_subset_of_card_le hYW heq.ge
      rw [h_eq] at hdrop16; omega
    have hE_128 : (c * Real.log (1 / (1 / 128 : ℝ))) / (- Real.log (15 / 16)) ≤ E := by
      have heq : (1 / (1 / 128 : ℝ)) = 128 := by norm_num
      rwa [heq]
    have hbig_r : (1 / 128 : ℝ) * (W.card : ℝ) ≤ (Y.card : ℝ) := by
      have : (W.card : ℝ) ≤ 128 * (Y.card : ℝ) := by exact_mod_cast hW128
      linarith
    have hdrop_r : (subIndepNum H Y : ℝ) ≤ (15 / 16 : ℝ) * (subIndepNum H W : ℝ) := by
      have : (16 : ℝ) * (subIndepNum H Y : ℝ) ≤ 15 * (subIndepNum H W : ℝ) := by
        exact_mod_cast hdrop16
      linarith
    exact ⟨Y, hYW, hY_ne, hY_lt_W,
      linearSlice_mulIndepDrop_closes_scaleFree_potential H hc_pos
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hE_128 hbig_r hdrop_r⟩
  refine hasErdosHajnalProperty_cycleGraph_six_of_c4Free_coSparse_and_radiusThree_closure
    (K := K) (K₀ := K₀) (M₁ := M₁) hK hK₀ hM₁_1M hc_pos hc_le3 hKc_le2 hE_pivot hE_pure ?_
  intro _δ m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
    W hW_M₁ hW_ind3 hW_act hloc_pure _a _k _L_512 D_star T P_star S_star J
    hD_pos hT_pos hPW hP_half hW_cl hEnon_P hSW hS_half hS_min
    hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6 hbranches
  let a := subIndepNum H W
  have ha_pos : 1 ≤ a := by dsimp only [a]; omega
  have hW_big : (4 * 2 ^ 256) ^ 2 ≤ W.card := hM₁.trans hW_M₁
  have hW_8192 : 8192 ≤ W.card := le_trans (by decide : 8192 ≤ 1048576) (hM₁_1M.trans hW_M₁)
  by_cases ha_small : a < 256
  · left
    have hW_le256 : subIndepNum H W ≤ 256 := ha_small.le
    exact (boundedIndep_closes_activeClique_rpow H (by decide : 1 ≤ 256) hc_pos hc_le_256
      (Finset.Subset.refl W) (by omega) hW_big hW_le256).2
  · have ha_big : 256 ≤ a := not_lt.mp ha_small
    have ha_ge4 : 4 ≤ a := by omega
    have h2c_le_E : 2 * c ≤ E := by
      have h4_le_K₀ : (4 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast (by omega : 4 ≤ K₀)
      have hlog4 : 2 * Real.log 2 ≤ Real.log (K₀ : ℝ) := by
        have heq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        have h1 : Real.log 4 = 2 * Real.log 2 := by rw [heq, Real.log_pow]; norm_num
        rw [← h1]; exact Real.log_le_log (by norm_num) h4_le_K₀
      calc 2 * c = (c * (2 * Real.log 2)) / Real.log 2 := by field_simp [hlog2_pos.ne']
        _ ≤ (c * Real.log (K₀ : ℝ)) / Real.log 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog4 hc_pos.le) hlog2_pos.le
        _ ≤ E := hE_pure
    rcases hbranches with
      ⟨h512, U_co, C_co, P_clq, r_star, hC_U, hU_P, hW_lt_4U, h7_8, hU_codeg,
        hC_comp, hP_C, hr_P, hP_ge1, hP_le_cl, hP_clq, hP_disj1, hC_cov2, hC_le_cl,
        h7_or_rad3⟩ |
      ⟨h512_lt, _, _, _, _, hsp_or_dense⟩
    · -- Regime I (`512 * D_star ≤ W.card`): collapse `t_co ∈ {2, 3}` to `L_2^{Hᶜ}` or `B_1`-complete split!
      rcases h7_or_rad3 with h7_cl | ⟨h7_8_B3, _⟩
      · exact @hclose m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
          W hW_M₁ ha_big hW_act hloc_pure D_star T P_star S_star J
          hD_pos hT_pos hPW hP_half hW_cl hEnon_P hSW hS_half hS_min
          hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6
          (Or.inl ⟨h512, U_co, C_co, P_clq, r_star, hC_U, hU_P, hW_lt_4U, h7_8, hU_codeg,
            hC_comp, hP_C, hr_P, hP_ge1, hP_le_cl, hP_clq, hP_disj1, hC_cov2, hC_le_cl,
            Or.inl h7_cl⟩)
      · have hr_U : r_star ∈ U_co := hC_U (hP_C hr_P)
        have hU_W : U_co ⊆ W := hU_P.trans hPW
        have h8B1_co : 8 * (iteratedBall Hᶜ U_co {r_star} 1).card < U_co.card :=
          card_coBallOne_mul_eight_lt_of_coBoundedDeg H hr_U (by omega) (hU_codeg r_star hr_U)
        rcases coBfs_coRadiusThree_collapses_to_singleCoLayerTwo_or_outerCompleteSplit
            H (by omega) hU_W hW_lt_4U hr_U h8B1_co with
          ⟨Y, hYW, hY_ne, hW32Y, hY_drop16⟩ | hsplit_co | ⟨h8out_co, h3_4_L2co⟩
        · right; right
          exact hclose_drop128 H hYW hY_ne (by omega) hY_drop16 ha_pos
        · exact @hclose m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
            W hW_M₁ ha_big hW_act hloc_pure D_star T P_star S_star J
            hD_pos hT_pos hPW hP_half hW_cl hEnon_P hSW hS_half hS_min
            hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6
            (Or.inl ⟨h512, U_co, C_co, P_clq, r_star, hC_U, hU_P, hW_lt_4U, h7_8, hU_codeg,
              hC_comp, hP_C, hr_P, hP_ge1, hP_le_cl, hP_clq, hP_disj1, hC_cov2, hC_le_cl,
              Or.inr (Or.inl hsplit_co)⟩)
        · exact @hclose m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
            W hW_M₁ ha_big hW_act hloc_pure D_star T P_star S_star J
            hD_pos hT_pos hPW hP_half hW_cl hEnon_P hSW hS_half hS_min
            hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6
            (Or.inl ⟨h512, U_co, C_co, P_clq, r_star, hC_U, hU_P, hW_lt_4U, h7_8, hU_codeg,
              hC_comp, hP_C, hr_P, hP_ge1, hP_le_cl, hP_clq, hP_disj1, hC_cov2, hC_le_cl,
              Or.inr (Or.inr ⟨h7_8_B3, h8B1_co, h8out_co, h3_4_L2co⟩)⟩)
    · -- Regime II (`W.card < 512 * D_star`): run `> |W| / 2048` multi-slice packing + single-layer `L_2`!
      obtain ⟨h4096_D, h8a_3D, h64a2S_9D2⟩ :=
        activeNode_constDensity512_peeling_thresholds hc_pos h2c_le_E ha_pos hM₁_2M hW_act hSW h512_lt
      rcases constDensity_multiSlice_packing_or_scaleFree_closure_of_inducedFree_cycleGraph_six
          hfree ha_pos rfl hc_pos hc_le hW_big hSW hS_half hS_min
          h8a_3D.le h64a2S_9D2.le h512_lt with
        hclq | hblk | ⟨_, M_s, Z_s, p_s, q_s, _, hZs_disj, hZs_props, _, hW_2048⟩
      · exact Or.inl hclq
      · exact Or.inr (Or.inl hblk)
      · rcases multiSlice_threeQuarterDrop_or_crossSlice_rebuilding H
            hW_8192 ha_ge4 rfl hSW hZs_disj hZs_props hW_2048 with
          ⟨U'', hU''_S, hU''_ne, hU''_lt_W, hW_8192_U'', h4_drop⟩ | hmulti
        · right; right
          exact ⟨U'', hU''_S.trans hSW, hU''_ne, hU''_lt_W,
            threeQuarterDrop_8192_closes_scaleFree_potential H hc_pos hE_pivot
              hW_8192_U''.le h4_drop⟩
        · rcases hsp_or_dense with
            ⟨hsp_W, U', C_star, P_dom, r_star, hC_U', hU'_W, hW_lt_2U, h7_8, hU'_deg,
              hC_anti, hP_C, hr_P, hP_ge1, hP_le_a, hP_ind, hP_disj1, hC_cov2, hC_le_a,
              hrad3_or_reb⟩ |
            hdense_W
          · rcases hrad3_or_reb with ⟨u₀, hu₀P, h7_8_B3, _⟩ | hreb
            · have hu₀U : u₀ ∈ U' := hC_U' (hP_C hu₀P)
              have h8B1 : 8 * (iteratedBall H U' {u₀} 1).card < U'.card :=
                card_ballOne_mul_eight_lt_of_boundedDeg H hu₀U (by omega) (hU'_deg u₀ hu₀U)
              rcases bfs_radiusThree_collapses_to_singleLayerTwo_or_outerDrop
                  H (by omega) hU'_W hW_lt_2U h8B1 with
                ⟨Y, hYW, hY_ne, hW16Y, hY_drop16⟩ | hsplit_pr | ⟨h8out_pr, h3_4_L2⟩
              · right; right
                exact hclose_drop128 H hYW hY_ne (by omega) hY_drop16 ha_pos
              · exact @hclose m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
                  W hW_M₁ ha_big hW_act hloc_pure D_star T P_star S_star J
                  hD_pos hT_pos hPW hP_half hW_cl hEnon_P hSW hS_half hS_min
                  hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6
                  (Or.inr ⟨h512_lt, h4096_D, hmulti,
                    Or.inl ⟨hsp_W, U', C_star, P_dom, r_star, hC_U', hU'_W, hW_lt_2U, h7_8,
                      hU'_deg, hC_anti, hP_C, hr_P, hP_ge1, hP_le_a, hP_ind, hP_disj1,
                      hC_cov2, hC_le_a, Or.inl ⟨u₀, hu₀P, h7_8_B3, Or.inl hsplit_pr⟩⟩⟩)
              · exact @hclose m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
                  W hW_M₁ ha_big hW_act hloc_pure D_star T P_star S_star J
                  hD_pos hT_pos hPW hP_half hW_cl hEnon_P hSW hS_half hS_min
                  hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6
                  (Or.inr ⟨h512_lt, h4096_D, hmulti,
                    Or.inl ⟨hsp_W, U', C_star, P_dom, r_star, hC_U', hU'_W, hW_lt_2U, h7_8,
                      hU'_deg, hC_anti, hP_C, hr_P, hP_ge1, hP_le_a, hP_ind, hP_disj1,
                      hC_cov2, hC_le_a,
                      Or.inl ⟨u₀, hu₀P, h7_8_B3, Or.inr ⟨h8B1, h8out_pr, h3_4_L2⟩⟩⟩⟩)
            · exact @hclose m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
                W hW_M₁ ha_big hW_act hloc_pure D_star T P_star S_star J
                hD_pos hT_pos hPW hP_half hW_cl hEnon_P hSW hS_half hS_min
                hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6
                (Or.inr ⟨h512_lt, h4096_D, hmulti,
                  Or.inl ⟨hsp_W, U', C_star, P_dom, r_star, hC_U', hU'_W, hW_lt_2U, h7_8,
                    hU'_deg, hC_anti, hP_C, hr_P, hP_ge1, hP_le_a, hP_ind, hP_disj1,
                    hC_cov2, hC_le_a, Or.inr hreb⟩⟩)
          · exact @hclose m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
              W hW_M₁ ha_big hW_act hloc_pure D_star T P_star S_star J
              hD_pos hT_pos hPW hP_half hW_cl hEnon_P hSW hS_half hS_min
              hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6
              (Or.inr ⟨h512_lt, h4096_D, hmulti, Or.inr hdense_W⟩)

end ClassicalSingleLayerCollapseSection

/-! ### Concrete Non-Vacuity Witness on `Fin 25`: Unbalanced `C_5`-Blowup Single-Layer `L_2` Shell -/

private def partOf25 (x : Fin 25) : Fin 5 :=
  if x.1 = 0 then 0
  else if x.1 = 1 then 1
  else if x.1 = 2 then 4
  else if x.1 < 14 then 2
  else 3

private def c5Unbalanced25Adj (u v : Fin 25) : Bool :=
  decide ((cycleGraph 5).Adj (partOf25 u) (partOf25 v))

private def c5Unbalanced25Graph : SimpleGraph (Fin 25) where
  Adj u v := c5Unbalanced25Adj u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance instDecidableC5Unbalanced25Adj : DecidableRel c5Unbalanced25Graph.Adj :=
  fun u v => by change Decidable (c5Unbalanced25Adj u v = true); infer_instance

private theorem c5Unbalanced25_inducedFree_cycleGraph_six :
    InducedFree (cycleGraph 6) c5Unbalanced25Graph := by
  refine ⟨fun emb => ?_⟩
  have hc6_dist : ∀ i j : Fin 6, i ≠ j →
      ∃ k : Fin 6, (cycleGraph 6).Adj i k ∧ ¬ (cycleGraph 6).Adj j k := by
    decide
  obtain ⟨i, j, hij, hpart_eq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin 6 => partOf25 (emb i)) (by decide)
  obtain ⟨k, hadj_ik, hnot_jk⟩ := hc6_dist i j hij
  have hadj_G_ik : c5Unbalanced25Graph.Adj (emb i) (emb k) := emb.map_rel_iff.mpr hadj_ik
  have hadj_c5_ik : (cycleGraph 5).Adj (partOf25 (emb i)) (partOf25 (emb k)) :=
    of_decide_eq_true hadj_G_ik
  have hadj_c5_jk : (cycleGraph 5).Adj (partOf25 (emb j)) (partOf25 (emb k)) := by
    rwa [← hpart_eq]
  have hadj_G_jk : c5Unbalanced25Graph.Adj (emb j) (emb k) := decide_eq_true hadj_c5_jk
  exact hnot_jk (emb.map_rel_iff.mp hadj_G_jk)

/-- **Single-Layer Distance-`2` BFS Concentration Non-Vacuity Witness on `Fin 25`**:
Certifies a `25`-vertex `InducedFree (cycleGraph 6)` unbalanced `C_5`-blowup
(`|V_0| = |V_1| = |V_4| = 1`, `|V_2| = |V_3| = 11`) satisfying
`8 * |iteratedBall G univ {0} 1| = 24 < 25`, `|bfsLayer G univ {0} 2| = 22`,
`3 * |univ| = 75 < 88 = 4 * |bfsLayer G univ {0} 2|`, and `univ \ iteratedBall G univ {0} 2 = ∅`. -/
theorem c5Unbalanced25_singleLayerTwo_satisfiability_witness :
    ∃ (G : SimpleGraph (Fin 25)) (_ : DecidableRel G.Adj),
      InducedFree (cycleGraph 6) G ∧
      8 * (iteratedBall G Finset.univ {0} 1).card < (Finset.univ : Finset (Fin 25)).card ∧
      (bfsLayer G Finset.univ {0} 2).card = 22 ∧
      3 * (Finset.univ : Finset (Fin 25)).card < 4 * (bfsLayer G Finset.univ {0} 2).card ∧
      Finset.univ \ iteratedBall G Finset.univ {0} 2 = ∅ := by
  exact ⟨c5Unbalanced25Graph, instDecidableC5Unbalanced25Adj,
    c5Unbalanced25_inducedFree_cycleGraph_six, by decide, by decide, by decide, by decide⟩

end TruthMines.ErdosHajnal
