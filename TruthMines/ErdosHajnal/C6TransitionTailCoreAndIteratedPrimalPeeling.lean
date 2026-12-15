/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.ErdosHajnal.C6MaxCoDegPeelingAndL2AnticompleteSplit

/-!
# Two-Sided Regularized Dual Core on the Regime-I Transition Tail, `3 a / 8` Near-Maximum Complete-Pair Dichotomy, and Iterated Primal Anticomplete Peeling for Single-Forbidden `C_6`

This module sharpens both regimes on top of `C6MaxCoDegPeelingAndL2AnticompleteSplit.lean`:

1. **Two-Sided Non-Degree-Bounded Median Dual Core Inside the Regime-I Transition Tail `U_last`**
   (`transitionTail_cliqueClosure_or_regularizedDualCore`):
   * Applies median co-degeneracy decomposition (`exists_median_coDegeneracy_dualCore`) directly to
     the constant-co-density tail block `U_last = B_blk (Fin.last s)`
     (`10 * D_star < U_last.card < 8 * (4 * D_star + 1)`,
     `(5 / 2 : ℝ) * (W.card : ℝ) ^ (1 - c) < (U_last.card : ℝ)`), proving that **either**
     `(W.card : ℝ) ^ c ≤ (subCliqueNum G W : ℝ)` closes directly, **or** `U_last` admits an internal
     dual core `(D_last, P_last, S_last)` (`D_last ≤ 4 * D_star`) satisfying
     `(5 / 8 : ℝ) * (W.card : ℝ) ^ (1 - 2 * c) < (D_last : ℝ)`,
     `(U_last.card : ℝ) < 4 * (D_last : ℝ) * (W.card : ℝ) ^ c`,
     `256 * a ^ 2 * W.card < D_last ^ 2`, `8192 * a ^ 2 < D_last`, and two-sided non-degree bounds
     `D_last ≤ nondeg_{S_last}(u)` and `nondeg_{U_last}(u) ≤ 4 * D_star` for every `u ∈ S_last`.
2. **`> 3 a / 8` Complete-Pair vs. Two-Vertex `> a / 2` Non-Edge Cover on `((7 * a) / 8 + 1)`-Blocks
   & `t`-Step Iterated Primal Sparse-`G` Anticomplete-Blockade Peeling**
   (`nearMaxSevenEighths_threeEighthsCompletePair_or_twoVertexCover`,
   `iterated_primalSparse_drop_or_dense_or_rebuilding_or_anticompleteBlockade`):
   * Applies chain-graph complete-pair forcing and `3`-crown residual extraction to any disjoint pair
     of rebuilt `((7 * a) / 8 + 1)`-independent sets `J₁, J₂ ⊆ W` (`subIndepNum G W ≤ a`, `8 ≤ a`),
     yielding either an exact `((3 * a) / 8 + 1) × ((3 * a) / 8 + 1)` complete pair or an induced
     `2K_2` of non-edges whose `A₀₀ × B₀₀` residual is a complete pair and where `2` vertices cover
     `> a / 2` non-neighbors (`a / 2 < bipNonedges G J₁ J₂`).
   * Iterates primal sparse-`G` BFS + single-layer `L_2` midpoint anticomplete-pair peeling for `t`
     steps (`64 * 16 ^ t ≤ W₀.card`), terminating in a `(15 / 16)`-independence-drop slice, a
     `> 1 / 128` dense pivot subcore, multi-ball cross-`2`-ball rebuilding, or an exact
     **`(t + 1)`-block anticomplete blockade** `A_blk : Fin (t + 1) → Finset V`
     (`subIndepNum G (A_blk (Fin.last t)) + t ≤ subIndepNum G W₀`).
3. **Master Transition-Dual-Core & Depth-`2` Primal-`U_right` Closure + `Fin 15` Witness**
   (`hasErdosHajnalProperty_cycleGraph_six_of_transitionDualCore_and_iteratedPrimal_closure`,
   `twoStep_primalAnticomplete_blockade_witness`):
   * Integrates `transitionTail_cliqueClosure_or_regularizedDualCore` in Regime I and executes a
     **second-level** primal sparse/dense + single-layer `L_2` midpoint split **inside `U_right`**
     in Regime II (`11 * W.card < 64 * U_right.card`, so every depth-`2` `(1 / 16)`-slice inside
     `U_right` has `W.card < 96 * Z.card ≤ 128 * Z.card` and closes `(15 / 16)`-drops directly under
     unchanged `hE_pivot`!).
-/

@[expose] public section

set_option autoImplicit false

open Finset SimpleGraph

namespace TruthMines.ErdosHajnal

/-! ## Part 1: Two-Sided Non-Degree-Bounded Median Dual Core on the Regime-I Transition Tail -/

section ClassicalTransitionTailDualCoreSection

open Classical

/-- **Two-Sided Regularized Median Dual Core Inside the Regime-I Transition Tail `U_last`**:
Suppose `U_last ⊆ W` (`32 ≤ K₀`, `2097152 ≤ M₁`, `0 < c ≤ 1 / 8`,
`(c * Real.log (K₀ : ℝ)) / Real.log 2 ≤ E`, `M₁ ≤ W.card`, `256 ≤ a`,
`(M₁ : ℝ) ^ c * (a : ℝ) ^ E < (W.card : ℝ) ^ c`, `1 ≤ D_star`) satisfies
`10 * D_star < U_last.card`, `(5 / 2 : ℝ) * (W.card : ℝ) ^ (1 - c) < (U_last.card : ℝ)`, and
`∀ u ∈ U_last, (U_last.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card ≤ 4 * D_star`.
Then **either**:
1. **Immediate Polynomial Clique Closure**: `(W.card : ℝ) ^ c ≤ (subCliqueNum G W : ℝ)`, **or**
2. **Internal Two-Sided Regularized Dual Core `(D_last, P_last, S_last)` in `U_last`**:
   * `1 ≤ D_last ∧ D_last ≤ 4 * D_star`,
   * `P_last ⊆ U_last ∧ U_last.card ≤ 2 * P_last.card ∧ IsCoDegenerate G D_last P_last`,
   * `(∑ u ∈ P_last, nondeg_{P_last}(u)) ≤ 2 * D_last * P_last.card`,
   * `S_last ⊆ U_last ∧ U_last.card < 2 * S_last.card`,
   * `∀ u ∈ S_last, D_last ≤ (S_last.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card ∧ (U_last.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card ≤ 4 * D_star`,
   * `(5 / 8 : ℝ) * (W.card : ℝ) ^ (1 - 2 * c) < (D_last : ℝ)`,
   * `(U_last.card : ℝ) < 4 * (D_last : ℝ) * (W.card : ℝ) ^ c`,
   * `W.card ^ 3 < 16 * D_last ^ 4`, `256 * a ^ 2 * W.card < D_last ^ 2`, and `8192 * a ^ 2 < D_last`. -/
theorem transitionTail_cliqueClosure_or_regularizedDualCore
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W U_last : Finset V} {K₀ M₁ a D_star : ℕ} {c E : ℝ}
    (hK₀ : 32 ≤ K₀) (hM₁ : 2097152 ≤ M₁)
    (hc_pos : 0 < c) (hc_le8 : c ≤ 1 / 8)
    (hE_pure : (c * Real.log (K₀ : ℝ)) / Real.log 2 ≤ E)
    (hW_M₁ : M₁ ≤ W.card) (ha_256 : 256 ≤ a)
    (hW_act : (M₁ : ℝ) ^ c * (a : ℝ) ^ E < (W.card : ℝ) ^ c)
    (hD_pos : 1 ≤ D_star)
    (hUl_W : U_last ⊆ W)
    (h10_Ul : 10 * D_star < U_last.card)
    (h52_Ul : (5 / 2 : ℝ) * (W.card : ℝ) ^ (1 - c) < (U_last.card : ℝ))
    (hUl_4D : ∀ u ∈ U_last, (U_last.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card ≤ 4 * D_star) :
    (W.card : ℝ) ^ c ≤ (subCliqueNum G W : ℝ) ∨
    (∃ (D_last : ℕ) (P_last S_last : Finset V),
      1 ≤ D_last ∧ D_last ≤ 4 * D_star ∧
      P_last ⊆ U_last ∧ U_last.card ≤ 2 * P_last.card ∧
      IsCoDegenerate G D_last P_last ∧
      (∑ u ∈ P_last, (P_last.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card) ≤
        2 * D_last * P_last.card ∧
      S_last ⊆ U_last ∧ U_last.card < 2 * S_last.card ∧
      (∀ u ∈ S_last,
        D_last ≤ (S_last.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card ∧
        (U_last.filter (fun w => u ≠ w ∧ ¬ G.Adj u w)).card ≤ 4 * D_star) ∧
      (5 / 8 : ℝ) * (W.card : ℝ) ^ (1 - 2 * c) < (D_last : ℝ) ∧
      (U_last.card : ℝ) < 4 * (D_last : ℝ) * (W.card : ℝ) ^ c ∧
      W.card ^ 3 < 16 * D_last ^ 4 ∧
      256 * a ^ 2 * W.card < D_last ^ 2 ∧
      8192 * a ^ 2 < D_last) := by
  have hW_2M : 2097152 ≤ W.card := hM₁.trans hW_M₁
  have hW_pos : 1 ≤ W.card := by omega
  have hW_pos_r : (0 : ℝ) < (W.card : ℝ) := by exact_mod_cast hW_pos
  have hW_ge1_r : (1 : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hW_pos
  rcases exists_median_coDegeneracy_dualCore G U_last with
    ⟨_, _, _, _, hUl_2cl⟩ |
    ⟨D_last, P_last, S_last, hDl_pos, hPl_Ul, hUl_2Pl, hPl_codeg, hUl_cl, hEnon_Pl,
      hSl_Ul, hUl_2Sl, hSl_min⟩
  · left
    have hWc_le : (W.card : ℝ) ^ c ≤ (W.card : ℝ) ^ (1 - c) :=
      Real.rpow_le_rpow_of_exponent_le hW_ge1_r (by linarith)
    have hUl_cl_r : (U_last.card : ℝ) ≤ 2 * (subCliqueNum G U_last : ℝ) := by
      exact_mod_cast hUl_2cl
    have hcl_mono : (subCliqueNum G U_last : ℝ) ≤ (subCliqueNum G W : ℝ) := by
      exact_mod_cast subCliqueNum_mono hUl_W
    have hpos_pow : 0 < (W.card : ℝ) ^ (1 - c) := Real.rpow_pos_of_pos hW_pos_r (1 - c)
    linarith
  · by_cases hDl_small : (2 * ((D_last + 1 : ℕ) : ℝ)) * (W.card : ℝ) ^ c ≤ (U_last.card : ℝ)
    · left
      have hUl_cl_r : (U_last.card : ℝ) ≤
          (2 * ((D_last + 1 : ℕ) : ℝ)) * (subCliqueNum G U_last : ℝ) := by
        exact_mod_cast hUl_cl
      have hpos : (0 : ℝ) < 2 * ((D_last + 1 : ℕ) : ℝ) := by positivity
      have h1 : (2 * ((D_last + 1 : ℕ) : ℝ)) * (W.card : ℝ) ^ c ≤
          (2 * ((D_last + 1 : ℕ) : ℝ)) * (subCliqueNum G U_last : ℝ) :=
        hDl_small.trans hUl_cl_r
      have hle_Ul : (W.card : ℝ) ^ c ≤ (subCliqueNum G U_last : ℝ) :=
        le_of_mul_le_mul_left h1 hpos
      exact hle_Ul.trans (by exact_mod_cast subCliqueNum_mono hUl_W)
    · right
      have hDl_gt : (U_last.card : ℝ) < (2 * ((D_last + 1 : ℕ) : ℝ)) * (W.card : ℝ) ^ c :=
        not_le.mp hDl_small
      have hSl_ne : S_last.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨u_s, hu_s⟩ := hSl_ne
      have hDl_le_4D : D_last ≤ 4 * D_star := by
        have hsub : S_last.filter (fun w => u_s ≠ w ∧ ¬ G.Adj u_s w) ⊆
            U_last.filter (fun w => u_s ≠ w ∧ ¬ G.Adj u_s w) :=
          Finset.filter_subset_filter _ hSl_Ul
        exact (hSl_min u_s hu_s).trans
          ((Finset.card_le_card hsub).trans (hUl_4D u_s (hSl_Ul hu_s)))
      have h2Dl_le_4Dl : 2 * ((D_last + 1 : ℕ) : ℝ) ≤ 4 * (D_last : ℝ) := by
        have : 2 * (D_last + 1) ≤ 4 * D_last := by omega
        exact_mod_cast this
      have hUl_lt_4Dl : (U_last.card : ℝ) < 4 * (D_last : ℝ) * (W.card : ℝ) ^ c :=
        lt_of_lt_of_le hDl_gt (mul_le_mul_of_nonneg_right h2Dl_le_4Dl (by positivity))
      have h58_Dl : (5 / 8 : ℝ) * (W.card : ℝ) ^ (1 - 2 * c) < (D_last : ℝ) := by
        have hsplit : (W.card : ℝ) ^ (1 - c) =
            (W.card : ℝ) ^ (1 - 2 * c) * (W.card : ℝ) ^ c := by
          rw [← Real.rpow_add hW_pos_r]
          ring_nf
        have hWc_pos : 0 < (W.card : ℝ) ^ c := Real.rpow_pos_of_pos hW_pos_r c
        have h1 : (W.card : ℝ) ^ c * ((5 / 2 : ℝ) * (W.card : ℝ) ^ (1 - 2 * c)) <
            (W.card : ℝ) ^ c * (4 * (D_last : ℝ)) := by
          calc (W.card : ℝ) ^ c * ((5 / 2 : ℝ) * (W.card : ℝ) ^ (1 - 2 * c))
              = (5 / 2 : ℝ) * ((W.card : ℝ) ^ (1 - 2 * c) * (W.card : ℝ) ^ c) := by ring
            _ = (5 / 2 : ℝ) * (W.card : ℝ) ^ (1 - c) := by rw [← hsplit]
            _ < (U_last.card : ℝ) := h52_Ul
            _ < 4 * (D_last : ℝ) * (W.card : ℝ) ^ c := hUl_lt_4Dl
            _ = (W.card : ℝ) ^ c * (4 * (D_last : ℝ)) := by ring
        have h2 : (5 / 2 : ℝ) * (W.card : ℝ) ^ (1 - 2 * c) < 4 * (D_last : ℝ) :=
          lt_of_mul_lt_mul_left h1 hWc_pos.le
        linarith
      have h34_lt : (W.card : ℝ) ^ (3 / 4 : ℝ) < 2 * (D_last : ℝ) := by
        have hle : (W.card : ℝ) ^ (3 / 4 : ℝ) ≤ (W.card : ℝ) ^ (1 - 2 * c) :=
          Real.rpow_le_rpow_of_exponent_le hW_ge1_r (by linarith)
        have hpos34 : 0 < (W.card : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hW_pos_r (3 / 4)
        linarith
      have hW3_lt_16Dl4 : W.card ^ 3 < 16 * D_last ^ 4 := by
        have hpow4 : ((W.card : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) < (2 * (D_last : ℝ)) ^ (4 : ℕ) :=
          pow_lt_pow_left₀ h34_lt (by positivity) (by decide)
        have hlhs : ((W.card : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) = ((W.card ^ 3 : ℕ) : ℝ) := by
          rw [← Real.rpow_natCast ((W.card : ℝ) ^ (3 / 4 : ℝ)) 4,
            ← Real.rpow_mul (Nat.cast_nonneg W.card)]
          have hexp : (3 / 4 : ℝ) * ((4 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
          rw [hexp, Real.rpow_natCast]
          push_cast; rfl
        have hrhs : (2 * (D_last : ℝ)) ^ (4 : ℕ) = ((16 * D_last ^ 4 : ℕ) : ℝ) := by
          push_cast; ring
        rw [hlhs, hrhs] at hpow4
        exact_mod_cast hpow4
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h5c_le_E : 5 * c ≤ E := by
        have h32_le_K₀ : (32 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hK₀
        have hlog32 : 5 * Real.log 2 ≤ Real.log (K₀ : ℝ) := by
          have heq : (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
          have h1 : Real.log 32 = 5 * Real.log 2 := by rw [heq, Real.log_pow]; norm_num
          rw [← h1]; exact Real.log_le_log (by norm_num) h32_le_K₀
        calc 5 * c = (c * (5 * Real.log 2)) / Real.log 2 := by field_simp [hlog2_pos.ne']
          _ ≤ (c * Real.log (K₀ : ℝ)) / Real.log 2 :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog32 hc_pos.le) hlog2_pos.le
          _ ≤ E := hE_pure
      have ha_ge1_r : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 1 ≤ a)
      have ha_rpow_le : (a : ℝ) ^ (5 * c) ≤ (a : ℝ) ^ E :=
        Real.rpow_le_rpow_of_exponent_le ha_ge1_r h5c_le_E
      have hMa5_lt_W : M₁ * a ^ 5 < W.card := by
        have hprod_rpow : ((M₁ * a ^ 5 : ℕ) : ℝ) ^ c < (W.card : ℝ) ^ c := by
          have hcast : ((M₁ * a ^ 5 : ℕ) : ℝ) ^ c = (M₁ : ℝ) ^ c * (a : ℝ) ^ (5 * c) := by
            push_cast
            rw [Real.mul_rpow (Nat.cast_nonneg M₁) (by positivity),
              ← Real.rpow_natCast (a : ℝ) 5, ← Real.rpow_mul (Nat.cast_nonneg a)]
            ring_nf
          rw [hcast]
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ha_rpow_le (by positivity)) hW_act
        have hlt_r : ((M₁ * a ^ 5 : ℕ) : ℝ) < (W.card : ℝ) :=
          (Real.rpow_lt_rpow_iff (Nat.cast_nonneg _) (Nat.cast_nonneg _) hc_pos).mp hprod_rpow
        exact_mod_cast hlt_r
      have h16384_sq_lt_W : (16384 * a ^ 2) ^ 2 < W.card := by
        have h1 : (16384 * a ^ 2) ^ 2 < (2097152 * 256) * a ^ 4 := by
          have ha4_pos : 1 ≤ a ^ 4 := Nat.one_le_pow 4 a (by omega)
          have hstep : (16384 * a ^ 2) ^ 2 = 268435456 * a ^ 4 := by ring
          rw [hstep]; omega
        have h2 : (2097152 * 256) * a ^ 4 ≤ M₁ * a ^ 5 := by
          calc (2097152 * 256) * a ^ 4
              ≤ (M₁ * a) * a ^ 4 := Nat.mul_le_mul_right (a ^ 4) (Nat.mul_le_mul hM₁ ha_256)
            _ = M₁ * a ^ 5 := by ring
        exact lt_trans (lt_of_lt_of_le h1 h2) hMa5_lt_W
      have h256_W_lt_Dl2 : 256 * a ^ 2 * W.card < D_last ^ 2 := by
        have h1024_sq_lt : (1024 * a ^ 2) ^ 2 < W.card :=
          lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by decide)) 2)
            h16384_sq_lt_W
        have hW2_pos : 1 ≤ W.card ^ 2 := Nat.one_le_pow 2 W.card hW_pos
        have hsq_lt : (1024 * a ^ 2 * W.card) ^ 2 < (4 * D_last ^ 2) ^ 2 := by
          calc (1024 * a ^ 2 * W.card) ^ 2
              = (1024 * a ^ 2) ^ 2 * W.card ^ 2 := by ring
            _ < W.card * W.card ^ 2 := Nat.mul_lt_mul_of_pos_right h1024_sq_lt hW2_pos
            _ = W.card ^ 3 := by ring
            _ < 16 * D_last ^ 4 := hW3_lt_16Dl4
            _ = (4 * D_last ^ 2) ^ 2 := by ring
        have hlt4 : 4 * (256 * a ^ 2 * W.card) < 4 * D_last ^ 2 := by
          have hraw : 1024 * a ^ 2 * W.card < 4 * D_last ^ 2 := by nlinarith
          linarith
        exact Nat.lt_of_mul_lt_mul_left hlt4
      have h8192_lt_Dl : 8192 * a ^ 2 < D_last := by
        have hpow4_lt : ((16384 * a ^ 2) ^ 2) ^ 2 < ((2 * D_last) ^ 2) ^ 2 := by
          calc ((16384 * a ^ 2) ^ 2) ^ 2
              < W.card ^ 2 := Nat.pow_lt_pow_left h16384_sq_lt_W (by decide)
            _ ≤ W.card ^ 3 := Nat.pow_le_pow_right hW_pos (by decide)
            _ < 16 * D_last ^ 4 := hW3_lt_16Dl4
            _ = ((2 * D_last) ^ 2) ^ 2 := by ring
        have hsq_lt2 : (16384 * a ^ 2) ^ 2 < (2 * D_last) ^ 2 := by nlinarith
        have hlt2 : 2 * (8192 * a ^ 2) < 2 * D_last := by
          have hraw : 16384 * a ^ 2 < 2 * D_last := by nlinarith
          linarith
        exact Nat.lt_of_mul_lt_mul_left hlt2
      exact ⟨D_last, P_last, S_last, hDl_pos, hDl_le_4D, hPl_Ul, hUl_2Pl, hPl_codeg, hEnon_Pl,
        hSl_Ul, hUl_2Sl, fun u hu => ⟨hSl_min u hu, hUl_4D u (hSl_Ul hu)⟩,
        h58_Dl, hUl_lt_4Dl, hW3_lt_16Dl4, h256_W_lt_Dl2, h8192_lt_Dl⟩

end ClassicalTransitionTailDualCoreSection

/-! ## Part 2: `> 3 a / 8` Near-Max Complete-Pair Dichotomy & `t`-Step Iterated Primal Anticomplete Peeling -/

section ClassicalNearMaxAndIteratedPrimalSection

open Classical

/-- **`((3 * a) / 8 + 1)` Complete-Pair vs. Two-Vertex `> a / 2` Non-Edge Cover Between
`((7 * a) / 8 + 1)`-Independent Blocks**:
For any disjoint `((7 * a) / 8 + 1)`-independent sets `J₁, J₂ ⊆ W` (`8 ≤ a`,
`subIndepNum G W ≤ a`) in an `InducedFree (cycleGraph 6)` graph `G`, **either**:
1. `J₁, J₂` contain an exact `((3 * a) / 8 + 1) × ((3 * a) / 8 + 1)` complete pair
   `IsCompletePair G A' B'`, **or**
2. There is an induced `2K_2` of non-edges `(u₁, v₁), (u₂, v₂) ∈ J₁ × J₂` (`u₁ ~ v₂`, `u₂ ~ v₁`)
   whose common-neighbor residual satisfies
   `IsCompletePair G (J₁.filter (fun x => G.Adj x v₁ ∧ G.Adj x v₂)) (J₂.filter (fun y => G.Adj u₁ y ∧ G.Adj u₂ y))`,
   at least one side has `> a / 2` vertices non-adjacent to `{v₁, v₂}` or `{u₁, u₂}`, and
   `a / 2 < bipNonedges G J₁ J₂`. -/
theorem nearMaxSevenEighths_threeEighthsCompletePair_or_twoVertexCover
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : InducedFree (cycleGraph 6) G)
    {W J₁ J₂ : Finset V} {a : ℕ}
    (_ha_ge8 : 8 ≤ a)
    (hJ₁_W : J₁ ⊆ W) (hJ₂_W : J₂ ⊆ W) (hdisj : Disjoint J₁ J₂)
    (hJ₁_ind : G.IsIndepSet (J₁ : Set V)) (hJ₂_ind : G.IsIndepSet (J₂ : Set V))
    (hW_ind : subIndepNum G W ≤ a)
    (hJ₁_card : J₁.card = (7 * a) / 8 + 1)
    (hJ₂_card : J₂.card = (7 * a) / 8 + 1) :
    (∃ A' ⊆ J₁, ∃ B' ⊆ J₂,
      (3 * a) / 8 + 1 ≤ A'.card ∧ (3 * a) / 8 + 1 ≤ B'.card ∧ IsCompletePair G A' B') ∨
    (∃ u₁ ∈ J₁, ∃ u₂ ∈ J₁, ∃ v₁ ∈ J₂, ∃ v₂ ∈ J₂,
      ¬ G.Adj u₁ v₁ ∧ ¬ G.Adj u₂ v₂ ∧ G.Adj u₁ v₂ ∧ G.Adj u₂ v₁ ∧
      IsCompletePair G
        (J₁.filter (fun x => G.Adj x v₁ ∧ G.Adj x v₂))
        (J₂.filter (fun y => G.Adj u₁ y ∧ G.Adj u₂ y)) ∧
      (a / 2 < (J₁.filter (fun x => ¬ G.Adj x v₁ ∨ ¬ G.Adj x v₂)).card ∨
       a / 2 < (J₂.filter (fun y => ¬ G.Adj u₁ y ∨ ¬ G.Adj u₂ y)).card) ∧
      a / 2 < bipNonedges G J₁ J₂) := by
  let s := (3 * a) / 8 + 1
  have hs_pos : 1 ≤ s := by dsimp only [s]; omega
  have hsum_ge : subIndepNum G W + 2 * s ≤ J₁.card + J₂.card + 1 := by
    dsimp only [s]; omega
  rcases completePair_or_twoVertex_nondegCover_of_nearMax_indepSets_of_inducedFree_cycleGraph_six
      hfree hs_pos hJ₁_W hJ₂_W hdisj hJ₁_ind hJ₂_ind hsum_ge with
    ⟨A', hA'J₁, B', hB'J₂, hA's, hB's, hcomp⟩ |
    ⟨u₁, hu₁, u₂, hu₂, v₁, hv₁, v₂, hv₂, hnot11, hnot22, hadj12, hadj21, hcov⟩
  · exact Or.inl ⟨A', hA'J₁, B', hB'J₂, hA's, hB's, hcomp⟩
  · right
    -- `3`-crown exclusion makes `A₀₀ × B₀₀` an exact complete pair!
    let A₀₀ := J₁.filter (fun x => G.Adj x v₁ ∧ G.Adj x v₂)
    let B₀₀ := J₂.filter (fun y => G.Adj u₁ y ∧ G.Adj u₂ y)
    have hcomp_00 : IsCompletePair G A₀₀ B₀₀ := by
      refine ⟨hdisj.mono (Finset.filter_subset _ J₁) (Finset.filter_subset _ J₂),
        fun x hx y hy => ?_⟩
      by_contra hnot_xy
      obtain ⟨hxJ₁, hxv₁, hxv₂⟩ := Finset.mem_filter.mp hx
      obtain ⟨hyJ₂, hu₁y, hu₂y⟩ := Finset.mem_filter.mp hy
      let a_vec : Fin 3 → V := ![u₁, u₂, x]
      let b_vec : Fin 3 → V := ![v₁, v₂, y]
      have ha_mem : ∀ i : Fin 3, a_vec i ∈ (J₁ : Set V) := by
        intro i; fin_cases i
        · exact hu₁
        · exact hu₂
        · exact hxJ₁
      have hb_mem : ∀ j : Fin 3, b_vec j ∈ (J₂ : Set V) := by
        intro j; fin_cases j
        · exact hv₁
        · exact hv₂
        · exact hyJ₂
      have hcrown : ∀ i j : Fin 3, G.Adj (a_vec i) (b_vec j) ↔ i ≠ j := by
        intro i j
        fin_cases i <;> fin_cases j <;>
          simp [a_vec, b_vec, hnot11, hnot22, hadj12, hadj21, hxv₁, hxv₂, hu₁y, hu₂y, hnot_xy]
      exact no_three_crown_of_inducedFree_cycleGraph_six hfree hJ₁_ind hJ₂_ind
        a_vec b_vec ha_mem hb_mem hcrown
    have hcov_half :
        a / 2 < (J₁.filter (fun x => ¬ G.Adj x v₁ ∨ ¬ G.Adj x v₂)).card ∨
        a / 2 < (J₂.filter (fun y => ¬ G.Adj u₁ y ∨ ¬ G.Adj u₂ y)).card := by
      rcases hcov with h1 | h2
      · left; dsimp only [s] at h1; omega
      · right; dsimp only [s] at h2; omega
    have hnon_gt : a / 2 < bipNonedges G J₁ J₂ := by
      rcases hcov_half with h1 | h2
      · refine lt_of_lt_of_le h1 ?_
        calc (J₁.filter (fun x => ¬ G.Adj x v₁ ∨ ¬ G.Adj x v₂)).card
            = ∑ _x ∈ J₁.filter (fun x => ¬ G.Adj x v₁ ∨ ¬ G.Adj x v₂), 1 := by
                rw [Finset.sum_const, smul_eq_mul, mul_one]
          _ ≤ ∑ x ∈ J₁.filter (fun x => ¬ G.Adj x v₁ ∨ ¬ G.Adj x v₂),
                (J₂.filter (fun y => ¬ G.Adj x y)).card := by
                refine Finset.sum_le_sum (fun x hx => ?_)
                rcases (Finset.mem_filter.mp hx).2 with hxv₁ | hxv₂
                · exact Finset.card_pos.mpr ⟨v₁, Finset.mem_filter.mpr ⟨hv₁, hxv₁⟩⟩
                · exact Finset.card_pos.mpr ⟨v₂, Finset.mem_filter.mpr ⟨hv₂, hxv₂⟩⟩
          _ ≤ ∑ x ∈ J₁, (J₂.filter (fun y => ¬ G.Adj x y)).card :=
                Finset.sum_le_sum_of_subset (Finset.filter_subset _ J₁)
      · rw [bipNonedges_comm]
        refine lt_of_lt_of_le h2 ?_
        calc (J₂.filter (fun y => ¬ G.Adj u₁ y ∨ ¬ G.Adj u₂ y)).card
            = ∑ _y ∈ J₂.filter (fun y => ¬ G.Adj u₁ y ∨ ¬ G.Adj u₂ y), 1 := by
                rw [Finset.sum_const, smul_eq_mul, mul_one]
          _ ≤ ∑ y ∈ J₂.filter (fun y => ¬ G.Adj u₁ y ∨ ¬ G.Adj u₂ y),
                (J₁.filter (fun x => ¬ G.Adj y x)).card := by
                refine Finset.sum_le_sum (fun y hy => ?_)
                rcases (Finset.mem_filter.mp hy).2 with hu₁y | hu₂y
                · exact Finset.card_pos.mpr ⟨u₁, Finset.mem_filter.mpr ⟨hu₁, fun h => hu₁y h.symm⟩⟩
                · exact Finset.card_pos.mpr ⟨u₂, Finset.mem_filter.mpr ⟨hu₂, fun h => hu₂y h.symm⟩⟩
          _ ≤ ∑ y ∈ J₂, (J₁.filter (fun x => ¬ G.Adj y x)).card :=
                Finset.sum_le_sum_of_subset (Finset.filter_subset _ J₂)
    exact ⟨u₁, hu₁, u₂, hu₂, v₁, hv₁, v₂, hv₂, hnot11, hnot22, hadj12, hadj21,
      hcomp_00, hcov_half, hnon_gt⟩

/-- **Single-Step Primal Sparse-`G` Drop / Rebuilding / Anticomplete-Split Step**:
On any subset `U₀` with `64 ≤ U₀.card`, `1 ≤ subIndepNum G U₀`, and
`128 * (∑ u ∈ U₀, deg_{U₀}(u)) ≤ U₀.card ^ 2`, combining
`direct_sparseGraph_anticompletePair_or_radiusThreeLock_or_rebuilding`,
`bfs_radiusThree_collapses_to_singleLayerTwo_or_outerDrop`, and
`bfs_layerTwo_midpoint_anticompleteSplit` yields **either**:
1. **Linear `(15 / 16)`-Multiplicative Independence Drop**:
   `Z ⊆ U₀` (`Z.Nonempty`, `U₀.card ≤ 16 * Z.card`, `16 * subIndepNum G Z ≤ 15 * subIndepNum G U₀`),
2. **Multi-Ball Cross-`2`-Ball Rebuilt Independent Packing**:
   `U' ⊆ U₀`, `C_star ⊆ U'`, `P_dom ⊆ C_star` (`7 * U₀.card < 16 * C_star.card`) with disjoint
   `2`-ball slices `Z : Fin P_dom.card → Finset V` (`Finset.univ.biUnion Z = C_star`,
   `∀ j, 16 * subIndepNum G (Z j) < subIndepNum G U₀`), **or**
3. **Anticomplete Split `(X_step, U_next)`**:
   `X_step ⊆ U₀`, `U_next ⊆ U₀`, `X_step.Nonempty`, `U₀.card < 16 * U_next.card`,
   `IsAnticompletePair G X_step U_next`, and
   `subIndepNum G X_step + subIndepNum G U_next ≤ subIndepNum G U₀`. -/
theorem primalSparse_singleStep_drop_or_rebuilding_or_anticompleteSplit
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U₀ : Finset V}
    (hU₀_64 : 64 ≤ U₀.card)
    (hU₀_ind : 1 ≤ subIndepNum G U₀)
    (hsp : 128 * (∑ u ∈ U₀, (U₀.filter (fun w => G.Adj u w)).card) ≤ U₀.card ^ 2) :
    (∃ Z ⊆ U₀, Z.Nonempty ∧ U₀.card ≤ 16 * Z.card ∧
      16 * subIndepNum G Z ≤ 15 * subIndepNum G U₀) ∨
    (∃ (U' C_star P_dom : Finset V) (Z : Fin P_dom.card → Finset V),
      C_star ⊆ U' ∧ U' ⊆ U₀ ∧ 7 * U₀.card < 16 * C_star.card ∧
      1 ≤ P_dom.card ∧ P_dom.card ≤ subIndepNum G U₀ ∧
      ((Finset.univ : Finset (Fin P_dom.card)) : Set (Fin P_dom.card)).PairwiseDisjoint Z ∧
      Finset.univ.biUnion Z = C_star ∧
      (∀ j : Fin P_dom.card, ∃ u ∈ P_dom, Z j ⊆ iteratedBall G U' {u} 2) ∧
      (∀ j : Fin P_dom.card, 16 * subIndepNum G (Z j) < subIndepNum G U₀)) ∨
    (∃ X_step U_next : Finset V,
      X_step ⊆ U₀ ∧ U_next ⊆ U₀ ∧ X_step.Nonempty ∧
      U₀.card < 16 * U_next.card ∧
      IsAnticompletePair G X_step U_next ∧
      subIndepNum G X_step + subIndepNum G U_next ≤ subIndepNum G U₀) := by
  rcases direct_sparseGraph_anticompletePair_or_radiusThreeLock_or_rebuilding G
      hU₀_64 hU₀_ind hsp with
    ⟨A, B, hAU₀, hBU₀, hA16, hB16, hantiAB⟩ |
    ⟨Y, hYU₀, hY_ne, hU16Y, hY_drop16⟩ |
    ⟨U'', hU''U₀, hU''_ne, h7U_32, hU''_drop2⟩ |
    ⟨U', C_star, P_dom, _, hC_U', hU'_U₀, hU₀_lt_2U', h7_8, hU'_deg, _,
      hP_C, _, hP_ge1, hP_le_a, _, _, _, _, hrad3_or_reb⟩
  · -- `(1 / 16)`-anticomplete pure pair `(A, B)`: smaller-`α` half has `2 * α ≤ α(U₀)`!
    left
    have hsum : subIndepNum G A + subIndepNum G B ≤ subIndepNum G U₀ :=
      subIndepNum_add_le_of_isAnticompletePair G hAU₀ hBU₀ hantiAB
    by_cases hAB : subIndepNum G A ≤ subIndepNum G B
    · exact ⟨A, hAU₀, Finset.card_pos.mp (by omega), hA16, by omega⟩
    · exact ⟨B, hBU₀, Finset.card_pos.mp (by omega), hB16, by omega⟩
  · left
    exact ⟨Y, hYU₀, hY_ne, hU16Y.le, hY_drop16⟩
  · left
    exact ⟨U'', hU''U₀, hU''_ne, by omega, by omega⟩
  · rcases hrad3_or_reb with
      ⟨u₀, hu₀P, _, _⟩ |
      ⟨Z, _, _, hZ_disj, hZ_covC, hZ_B2, hZ_16a, _, _, _, _⟩
    · have hu₀U' : u₀ ∈ U' := hC_U' (hP_C hu₀P)
      have h8B1 : 8 * (iteratedBall G U' {u₀} 1).card < U'.card :=
        card_ballOne_mul_eight_lt_of_boundedDeg G hu₀U' (by omega) (hU'_deg u₀ hu₀U')
      rcases bfs_radiusThree_collapses_to_singleLayerTwo_or_outerDrop G
          (by omega) hU'_U₀ hU₀_lt_2U' h8B1 with
        ⟨Y, hYU₀, hY_ne, hU16Y, hY_drop16⟩ |
        ⟨hU16_out, hanti_out, _, _⟩ |
        ⟨_, h3_4_L2⟩
      · left
        exact ⟨Y, hYU₀, hY_ne, hU16Y.le, hY_drop16⟩
      · right; right
        have hB1_U' : iteratedBall G U' {u₀} 1 ⊆ U' := iteratedBall_subset G U' {u₀} 1
        have hOut_U' : U' \ iteratedBall G U' {u₀} 2 ⊆ U' := Finset.sdiff_subset
        have hu₀_B1 : u₀ ∈ iteratedBall G U' {u₀} 1 :=
          (mem_iteratedBall_one_singleton_iff G hu₀U').mpr ⟨hu₀U', Or.inl rfl⟩
        exact ⟨iteratedBall G U' {u₀} 1, U' \ iteratedBall G U' {u₀} 2,
          hB1_U'.trans hU'_U₀, hOut_U'.trans hU'_U₀, ⟨u₀, hu₀_B1⟩, hU16_out, hanti_out,
          (subIndepNum_add_le_of_isAnticompletePair G hB1_U' hOut_U' hanti_out).trans
            (subIndepNum_mono hU'_U₀)⟩
      · right; right
        obtain ⟨Y_left, _, U_right, hYL₁, _, hUr_L₂, _, _, _, h11_64, h13_Y, hanti_YU, hind_sum⟩ :=
          bfs_layerTwo_midpoint_anticompleteSplit G hU₀_64 hU₀_lt_2U' hu₀U' hU'_deg h3_4_L2
        exact ⟨Y_left, U_right,
          (hYL₁.trans (bfsLayer_subset G U' {u₀} 1)).trans hU'_U₀,
          (hUr_L₂.trans (bfsLayer_subset G U' {u₀} 2)).trans hU'_U₀,
          Finset.card_pos.mp (by omega), by omega, hanti_YU,
          hind_sum.trans (subIndepNum_mono hU'_U₀)⟩
    · right; left
      exact ⟨U', C_star, P_dom, Z, hC_U', hU'_U₀, by omega, hP_ge1, hP_le_a,
        hZ_disj, hZ_covC, hZ_B2, hZ_16a⟩

/-- **`t`-Step Iterated Primal Sparse-`G` Anticomplete-Blockade Peeling**:
For any `t : ℕ` (`64 * 16 ^ t ≤ W₀.card`), iterating sparse-vs-dense testing and
`primalSparse_singleStep_drop_or_rebuilding_or_anticompleteSplit` up to depth `t` yields **either**:
1. **Depth-`i` (`i < t`) Linear `(15 / 16)`-Multiplicative Independence Drop**:
   `Z ⊆ W₀` (`Z.Nonempty`, `W₀.card ≤ 16 ^ (i + 1) * Z.card`,
   `16 * subIndepNum G Z ≤ 15 * subIndepNum G W₀`),
2. **Depth-`i` (`i < t`) Dense `> 1 / 128` Pivot Subcore**:
   `W_i ⊆ W₀` and `x_i ∈ W_i` (`W₀.card ≤ 16 ^ i * W_i.card`,
   `W_i.card < 128 * (W_i.filter (fun w => G.Adj x_i w)).card`,
   `1 + subCliqueNum G (W_i.filter (fun w => G.Adj x_i w)) ≤ subCliqueNum G W₀`),
3. **Depth-`i` (`i < t`) Multi-Ball Cross-`2`-Ball Rebuilt Subcore**:
   `W_i ⊆ W₀`, `C_star ⊆ U' ⊆ W_i`, `P_dom ⊆ C_star`, and `Z : Fin P_dom.card → Finset V`
   (`W₀.card ≤ 16 ^ i * W_i.card`, `7 * W_i.card < 16 * C_star.card`,
   `Finset.univ.biUnion Z = C_star`, `∀ j, 16 * subIndepNum G (Z j) < subIndepNum G W_i`), **or**
4. **Exact `(t + 1)`-Block Anticomplete Blockade Inside `W₀`**:
   `A_blk : Fin (t + 1) → Finset V` (`∀ j, A_blk j ⊆ W₀ ∧ (A_blk j).Nonempty`,
   `IsAnticompleteBlockade G A_blk`, `W₀.card ≤ 16 ^ t * (A_blk (Fin.last t)).card`,
   `(∑ j, subIndepNum G (A_blk j)) ≤ subIndepNum G W₀`, and
   `subIndepNum G (A_blk (Fin.last t)) + t ≤ subIndepNum G W₀`). -/
theorem iterated_primalSparse_drop_or_dense_or_rebuilding_or_anticompleteBlockade
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) {W₀ : Finset V}
    (hW₀_big : 64 * 16 ^ t ≤ W₀.card) :
    (∃ (i : ℕ) (Z : Finset V), i < t ∧ Z ⊆ W₀ ∧ Z.Nonempty ∧
      W₀.card ≤ 16 ^ (i + 1) * Z.card ∧
      16 * subIndepNum G Z ≤ 15 * subIndepNum G W₀) ∨
    (∃ (i : ℕ) (W_i : Finset V) (x_i : V), i < t ∧ W_i ⊆ W₀ ∧ x_i ∈ W_i ∧
      W₀.card ≤ 16 ^ i * W_i.card ∧
      W_i.card ^ 2 < 128 * (∑ u ∈ W_i, (W_i.filter (fun w => G.Adj u w)).card) ∧
      W_i.card < 128 * (W_i.filter (fun w => G.Adj x_i w)).card ∧
      1 + subCliqueNum G (W_i.filter (fun w => G.Adj x_i w)) ≤ subCliqueNum G W₀) ∨
    (∃ (i : ℕ) (W_i U' C_star P_dom : Finset V) (Z : Fin P_dom.card → Finset V),
      i < t ∧ C_star ⊆ U' ∧ U' ⊆ W_i ∧ W_i ⊆ W₀ ∧
      W₀.card ≤ 16 ^ i * W_i.card ∧ 7 * W_i.card < 16 * C_star.card ∧
      1 ≤ P_dom.card ∧ P_dom.card ≤ subIndepNum G W_i ∧
      ((Finset.univ : Finset (Fin P_dom.card)) : Set (Fin P_dom.card)).PairwiseDisjoint Z ∧
      Finset.univ.biUnion Z = C_star ∧
      (∀ j : Fin P_dom.card, ∃ u ∈ P_dom, Z j ⊆ iteratedBall G U' {u} 2) ∧
      (∀ j : Fin P_dom.card, 16 * subIndepNum G (Z j) < subIndepNum G W_i)) ∨
    (∃ A_blk : Fin (t + 1) → Finset V,
      (∀ j : Fin (t + 1), A_blk j ⊆ W₀ ∧ (A_blk j).Nonempty) ∧
      IsAnticompleteBlockade G A_blk ∧
      W₀.card ≤ 16 ^ t * (A_blk (Fin.last t)).card ∧
      (∑ j : Fin (t + 1), subIndepNum G (A_blk j)) ≤ subIndepNum G W₀ ∧
      subIndepNum G (A_blk (Fin.last t)) + t ≤ subIndepNum G W₀) := by
  have hanti_mono : ∀ {A B A' B' : Finset V},
      A' ⊆ A → B' ⊆ B → IsAnticompletePair G A B → IsAnticompletePair G A' B' := by
    intro A B A' B' hA hB ⟨hdisj, hnadj⟩
    exact ⟨hdisj.mono hA hB, fun x hx y hy => hnadj x (hA hx) y (hB hy)⟩
  have hanti_symm : ∀ {A B : Finset V}, IsAnticompletePair G A B → IsAnticompletePair G B A := by
    intro A B ⟨hdisj, hnadj⟩
    exact ⟨hdisj.symm, fun x hx y hy h => hnadj y hy x hx h.symm⟩
  induction t generalizing W₀ with
  | zero =>
    right; right; right
    let A_blk : Fin 1 → Finset V := fun _ => W₀
    have h64 : 64 ≤ W₀.card := by simpa using hW₀_big
    have hW₀_ne : W₀.Nonempty := Finset.card_pos.mp (by omega)
    have hblk : IsAnticompleteBlockade G A_blk := fun i j hij =>
      (hij (Subsingleton.elim i j)).elim
    refine ⟨A_blk, fun _ => ⟨Finset.Subset.refl W₀, hW₀_ne⟩, hblk, by simp [A_blk],
      by simp [A_blk], by simp [A_blk]⟩
  | succ t ih =>
    have h16t_pos : 1 ≤ 16 ^ t := Nat.one_le_pow t 16 (by decide)
    have hW₀_64 : 64 ≤ W₀.card := by
      have : 64 * 1 ≤ 64 * (16 ^ t * 16) := Nat.mul_le_mul_left 64 (by omega)
      rw [pow_succ] at hW₀_big; omega
    have hW₀_ind : 1 ≤ subIndepNum G W₀ := one_le_subIndepNum (Finset.card_pos.mp (by omega))
    by_cases hsp : 128 * (∑ u ∈ W₀, (W₀.filter (fun w => G.Adj u w)).card) ≤ W₀.card ^ 2
    · rcases primalSparse_singleStep_drop_or_rebuilding_or_anticompleteSplit G
          hW₀_64 hW₀_ind hsp with
        ⟨Z, hZW₀, hZ_ne, hW16Z, hZ_drop⟩ |
        ⟨U', C_star, P_dom, Z, hC_U', hU'_W₀, h7_16C, hP_ge1, hP_le_a, hZ_disj,
          hZ_covC, hZ_B2, hZ_16a⟩ |
        ⟨X_step, U_next, hXW₀, hUnW₀, hX_ne, hW16_Un, hanti_XU, _⟩
      · left
        exact ⟨0, Z, Nat.zero_lt_succ t, hZW₀, hZ_ne, by simpa using hW16Z, hZ_drop⟩
      · right; right; left
        exact ⟨0, W₀, U', C_star, P_dom, Z, Nat.zero_lt_succ t, hC_U', hU'_W₀,
          Finset.Subset.refl W₀, by simp, h7_16C, hP_ge1, hP_le_a, hZ_disj,
          hZ_covC, hZ_B2, hZ_16a⟩
      · have hUn_big : 64 * 16 ^ t ≤ U_next.card := by
          have h1 : 16 * (64 * 16 ^ t) ≤ W₀.card := by
            calc 16 * (64 * 16 ^ t) = 64 * 16 ^ (t + 1) := by rw [pow_succ]; ring
              _ ≤ W₀.card := hW₀_big
          omega
        rcases ih hUn_big with
          ⟨i, Z, hi_t, hZ_Un, hZ_ne, hUn_Z, hZ_drop⟩ |
          ⟨i, W_i, x_i, hi_t, hWi_Un, hx_Wi, hUn_Wi, hdense_i, hdeg_i, hcl_i⟩ |
          ⟨i, W_i, U', C_star, P_dom, Z, hi_t, hC_U', hU'_Wi, hWi_Un, hUn_Wi, h7_16C,
            hP_ge1, hP_le_a, hZ_disj, hZ_covC, hZ_B2, hZ_16a⟩ |
          ⟨A_tail, htail_props, htail_blk, hUn_last, _, _⟩
        · left
          refine ⟨i + 1, Z, Nat.succ_lt_succ hi_t, hZ_Un.trans hUnW₀, hZ_ne, ?_,
            hZ_drop.trans (Nat.mul_le_mul_left 15 (subIndepNum_mono hUnW₀))⟩
          calc W₀.card ≤ 16 * U_next.card := hW16_Un.le
            _ ≤ 16 * (16 ^ (i + 1) * Z.card) := Nat.mul_le_mul_left 16 hUn_Z
            _ = 16 ^ (i + 2) * Z.card := by rw [pow_succ']; ring
        · right; left
          refine ⟨i + 1, W_i, x_i, Nat.succ_lt_succ hi_t, hWi_Un.trans hUnW₀, hx_Wi, ?_,
            hdense_i, hdeg_i, hcl_i.trans (subCliqueNum_mono hUnW₀)⟩
          calc W₀.card ≤ 16 * U_next.card := hW16_Un.le
            _ ≤ 16 * (16 ^ i * W_i.card) := Nat.mul_le_mul_left 16 hUn_Wi
            _ = 16 ^ (i + 1) * W_i.card := by rw [pow_succ']; ring
        · right; right; left
          refine ⟨i + 1, W_i, U', C_star, P_dom, Z, Nat.succ_lt_succ hi_t,
            hC_U', hU'_Wi, hWi_Un.trans hUnW₀, ?_, h7_16C, hP_ge1, hP_le_a,
            hZ_disj, hZ_covC, hZ_B2, hZ_16a⟩
          calc W₀.card ≤ 16 * U_next.card := hW16_Un.le
            _ ≤ 16 * (16 ^ i * W_i.card) := Nat.mul_le_mul_left 16 hUn_Wi
            _ = 16 ^ (i + 1) * W_i.card := by rw [pow_succ']; ring
        · right; right; right
          let A_blk : Fin ((t + 1) + 1) → Finset V := Fin.cases X_step A_tail
          have hprops : ∀ j : Fin ((t + 1) + 1), A_blk j ⊆ W₀ ∧ (A_blk j).Nonempty := by
            refine Fin.cases ⟨hXW₀, hX_ne⟩ (fun j =>
              ⟨(htail_props j).1.trans hUnW₀, (htail_props j).2⟩)
          have hblk : IsAnticompleteBlockade G A_blk := by
            refine Fin.cases ?_ ?_
            · refine Fin.cases (fun h => (h rfl).elim) (fun j _ => ?_)
              exact hanti_mono (Finset.Subset.refl X_step) (htail_props j).1 hanti_XU
            · intro i
              refine Fin.cases (fun _ => ?_) (fun j hij => ?_)
              · exact hanti_symm
                  (hanti_mono (Finset.Subset.refl X_step) (htail_props i).1 hanti_XU)
              · exact htail_blk i j (fun h => hij (congrArg Fin.succ h))
          have hlast_eq : A_blk (Fin.last (t + 1)) = A_tail (Fin.last t) := by
            have hl : Fin.last (t + 1) = (Fin.last t).succ := by ext; simp [Fin.last]
            rw [hl]; rfl
          have hcard_last : W₀.card ≤ 16 ^ (t + 1) * (A_blk (Fin.last (t + 1))).card := by
            rw [hlast_eq]
            calc W₀.card ≤ 16 * U_next.card := hW16_Un.le
              _ ≤ 16 * (16 ^ t * (A_tail (Fin.last t)).card) := Nat.mul_le_mul_left 16 hUn_last
              _ = 16 ^ (t + 1) * (A_tail (Fin.last t)).card := by rw [pow_succ']; ring
          have hsum_ind : (∑ j : Fin ((t + 1) + 1), subIndepNum G (A_blk j)) ≤ subIndepNum G W₀ :=
            subIndepNum_sum_le_of_isAnticompleteBlockade G (fun j => (hprops j).1) hblk
          have ht_ind : subIndepNum G (A_blk (Fin.last (t + 1))) + (t + 1) ≤ subIndepNum G W₀ := by
            have hsplit : (∑ j : Fin ((t + 1) + 1), subIndepNum G (A_blk j)) =
                (∑ j : Fin (t + 1), subIndepNum G (A_blk j.castSucc)) +
                  subIndepNum G (A_blk (Fin.last (t + 1))) := Fin.sum_univ_castSucc _
            have hpref : t + 1 ≤ ∑ j : Fin (t + 1), subIndepNum G (A_blk j.castSucc) := by
              calc t + 1 = ∑ _j : Fin (t + 1), 1 := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
                _ ≤ ∑ j : Fin (t + 1), subIndepNum G (A_blk j.castSucc) :=
                    Finset.sum_le_sum (fun j _ => one_le_subIndepNum (hprops j.castSucc).2)
            omega
          exact ⟨A_blk, hprops, hblk, hcard_last, hsum_ind, ht_ind⟩
    · right; left
      push Not at hsp
      obtain ⟨x₀, hx₀, hdeg128, hcl_step⟩ := exists_highDeg_pivot_of_dense_orderedEdges G hsp
      exact ⟨0, W₀, x₀, Nat.zero_lt_succ t, Finset.Subset.refl W₀, hx₀, by simp,
        hsp, hdeg128, hcl_step⟩

end ClassicalNearMaxAndIteratedPrimalSection


/-! ## Part 3: Master Transition-Dual-Core & Depth-`2` Primal-`U_right` Closure and `Fin 15` Witness -/

section ClassicalTransitionAndDepthTwoMasterSection

open Classical

/-- **Master Transition-Tail Dual-Core & Depth-`2` Primal-`U_right` Closure for
`HasErdosHajnalProperty (cycleGraph 6)`**:
Upgrades `hasErdosHajnalProperty_cycleGraph_six_of_maxCoDegBridge_and_primalMidpoint_closure` across
every surviving active node `W` (`32 ≤ K₀`, `(4 * 2 ^ 256) ^ 2 ≤ M₁`, `0 < c ≤ 1 / 512`,
`(c * Real.log 128) / (- Real.log (15 / 16)) ≤ E`, `(c * Real.log (K₀ : ℝ)) / Real.log 2 ≤ E`):
* **Regime I (`512 * D_star ≤ W.card`)**: equips the transition tail block
  `U_last = B_blk (Fin.last s)` with a two-sided regularized median dual core
  `(D_last, P_last, S_last)` (`1 ≤ D_last ≤ 4 * D_star`, `IsCoDegenerate H D_last P_last`,
  `(5 / 8 : ℝ) * (W.card : ℝ) ^ (1 - 2 * c) < (D_last : ℝ)`,
  `(U_last.card : ℝ) < 4 * (D_last : ℝ) * (W.card : ℝ) ^ c`, `W.card ^ 3 < 16 * D_last ^ 4`,
  `256 * a ^ 2 * W.card < D_last ^ 2`, `8192 * a ^ 2 < D_last`, and
  `∀ u ∈ S_last, D_last ≤ nondeg_{S_last}(u) ∧ nondeg_{U_last}(u) ≤ 4 * D_star`).
* **Regime II (`W.card < 512 * D_star`)**: executes a full second-level sparse/dense + BFS/midpoint
  dichotomy **inside `U_right ⊆ bfsLayer H U' {u₀} 2`** (`11 * W.card < 64 * U_right.card`, so every
  depth-`2` `(1 / 16)`-slice has `W.card < 96 * Z.card ≤ 128 * Z.card` and closes `(15 / 16)`-drops
  directly under unchanged `hE_pivot`!), leaving inside `U_right` only:
  1. a `3`-block anticomplete chain `(Y_left, X₂, U_next₂)` with `W.card < 96 * U_next₂.card`,
     `subIndepNum H Y_left + subIndepNum H X₂ + subIndepNum H U_next₂ ≤ a`,
     `16 * (subIndepNum H Y_left + subIndepNum H X₂) < a`, and
     `15 * a < 16 * subIndepNum H U_next₂`,
  2. multi-ball cross-`2`-ball `((7 * a) / 8 + 1)`-rebuilding on `C_star₂ ⊆ U_right`
     (`W.card < 28 * (biUnion J_new₂).card`), or
  3. a `> 1 / 128` dense pivot `x₁ ∈ U_right` (`W.card < 768 * |N_{U_right}(x₁)|`,
     `1 + subCliqueNum H (N_{U_right}(x₁)) ≤ subCliqueNum H W`, and
     `7 * a < 8 * subIndepNum H (N_{U_right}(x₁))` via `sevenEighthsDrop_8192_closes_scaleFree_potential`). -/
theorem hasErdosHajnalProperty_cycleGraph_six_of_transitionDualCore_and_iteratedPrimal_closure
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
          let r_T := max 2 (Nat.ceil ((4 : ℝ) ^ c * ((W.card : ℝ) / (k : ℝ)) ^ c))
          ∀ (D_star T : ℕ) (P_star S_star : Finset (Fin m)) (J : Fin T → Finset (Fin m)),
            1 ≤ D_star → 2 * r_T ≤ T →
            P_star ⊆ W → W.card ≤ 2 * P_star.card →
            W.card ≤ 2 * (D_star + 1) * subCliqueNum H W →
            (P_star.sum (fun u => (P_star.filter (fun w => u ≠ w ∧ ¬ H.Adj u w)).card)) ≤
              2 * D_star * P_star.card →
            (W.card : ℝ) ^ (1 - c) < 4 * (D_star : ℝ) →
            W.card ^ 3 < 256 * D_star ^ 4 →
            64 * a ^ 2 * W.card < D_star ^ 2 →
            4096 * a ^ 2 < D_star →
            T ^ 2 * (k ^ 2 + 1) <
              32 * r_T ^ 3 * (2 * D_star * P_star.card - T * (k * (k - 1))) →
            W.card < 1024 * r_T ^ 3 * D_star →
            (W.card : ℝ) ^ (1 - 3 * c) * (k : ℝ) ^ (3 * c) < 128000 * (D_star : ℝ) →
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
              ∃ (P_good : Finset (Fin m)) (r₀ : Fin m) (Δ₀ : ℕ)
                (s : ℕ) (B_blk : Fin (s + 1) → Finset (Fin m))
                (D_last : ℕ) (P_last S_last : Finset (Fin m)),
                P_good ⊆ P_star ∧ W.card < 4 * P_good.card ∧
                (∀ U ⊆ P_good, ∀ u ∈ U,
                  (U.filter (fun w => u ≠ w ∧ ¬ H.Adj u w)).card ≤ 4 * D_star) ∧
                r₀ ∈ P_good ∧ Δ₀ ≤ 4 * D_star ∧
                (P_good.filter (fun w => r₀ ≠ w ∧ ¬ H.Adj r₀ w)).card = Δ₀ ∧
                (∀ u ∈ P_good,
                  (P_good.filter (fun w => u ≠ w ∧ ¬ H.Adj u w)).card ≤ Δ₀) ∧
                (W.card : ℝ) ^ (1 - c) < 4 * ((Δ₀ + 1 : ℕ) : ℝ) ∧
                1 ≤ s ∧
                (∀ j : Fin (s + 1), B_blk j ⊆ P_good ∧ (B_blk j).Nonempty) ∧
                IsCompleteBlockade H B_blk ∧
                (∑ j : Fin (s + 1), subCliqueNum H (B_blk j)) ≤ subCliqueNum H W ∧
                s + subCliqueNum H (B_blk (Fin.last s)) ≤ subCliqueNum H W ∧
                10 * D_star < (B_blk (Fin.last s)).card ∧
                (B_blk (Fin.last s)).card < 8 * (4 * D_star + 1) ∧
                (5 / 2 : ℝ) * (W.card : ℝ) ^ (1 - c) < ((B_blk (Fin.last s)).card : ℝ) ∧
                1 ≤ D_last ∧ D_last ≤ 4 * D_star ∧
                P_last ⊆ B_blk (Fin.last s) ∧
                (B_blk (Fin.last s)).card ≤ 2 * P_last.card ∧
                IsCoDegenerate H D_last P_last ∧
                (∑ u ∈ P_last, (P_last.filter (fun w => u ≠ w ∧ ¬ H.Adj u w)).card) ≤
                  2 * D_last * P_last.card ∧
                S_last ⊆ B_blk (Fin.last s) ∧
                (B_blk (Fin.last s)).card < 2 * S_last.card ∧
                (∀ u ∈ S_last,
                  D_last ≤ (S_last.filter (fun w => u ≠ w ∧ ¬ H.Adj u w)).card ∧
                  ((B_blk (Fin.last s)).filter (fun w => u ≠ w ∧ ¬ H.Adj u w)).card ≤
                    4 * D_star) ∧
                (5 / 8 : ℝ) * (W.card : ℝ) ^ (1 - 2 * c) < (D_last : ℝ) ∧
                ((B_blk (Fin.last s)).card : ℝ) < 4 * (D_last : ℝ) * (W.card : ℝ) ^ c ∧
                W.card ^ 3 < 16 * D_last ^ 4 ∧
                256 * a ^ 2 * W.card < D_last ^ 2 ∧
                8192 * a ^ 2 < D_last ∧
                ((∃ (B₁ Out₂ : Finset (Fin m)),
                    B₁ = insert r₀ (P_good.filter (fun w => r₀ ≠ w ∧ ¬ H.Adj r₀ w)) ∧
                    Out₂ ⊆ P_good ∧
                    B₁.card = Δ₀ + 1 ∧
                    (W.card : ℝ) ^ (1 - c) < 4 * (B₁.card : ℝ) ∧
                    K₀ * B₁.card < W.card ∧
                    7 * W.card < 64 * Out₂.card ∧
                    IsCompletePair H B₁ Out₂ ∧
                    subCliqueNum H B₁ + subCliqueNum H Out₂ ≤ subCliqueNum H W ∧
                    15 * a < 16 * subIndepNum H Out₂) ∨
                 (∃ (Y₀ U_left₀ U_right₀ : Finset (Fin m)),
                    Y₀ ⊆ P_good.filter (fun w => r₀ ≠ w ∧ ¬ H.Adj r₀ w) ∧
                    U_left₀ ⊆ P_good ∧ U_right₀ ⊆ P_good ∧
                    Disjoint U_left₀ U_right₀ ∧
                    5 * W.card < 64 * U_right₀.card ∧
                    7 * W.card < 64 * Δ₀ * Y₀.card ∧
                    1 ≤ Y₀.card ∧
                    K₀ * Y₀.card < W.card ∧
                    subIndepNum H Y₀ + 1 ≤ a ∧
                    IsCompletePair H Y₀ U_right₀ ∧
                    subCliqueNum H Y₀ + subCliqueNum H U_right₀ ≤ subCliqueNum H W ∧
                    15 * a < 16 * subIndepNum H U_right₀))) ∨
             (W.card < 512 * D_star ∧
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
                  W.card < 8192 * (Finset.univ.biUnion J_h).card ∧
                  ∀ t : Fin T_h,
                    J_h t ⊆ Finset.univ.biUnion Z_h ∧
                    H.IsIndepSet ((J_h t) : Set (Fin m)) ∧
                    (J_h t).card = (7 * a) / 8 + 1 ∧
                    ∀ j : Fin M_h, ((7 * a) / 8 + 1) - (a / 2) ≤ (J_h t \ Z_h j).card) ∨
               (∃ (M_c : ℕ) (Z_c : Fin M_c → Finset (Fin m)) (p_c q_c : Fin M_c → Fin m)
                  (T_c : ℕ) (J_c : Fin T_c → Finset (Fin m)),
                  1 ≤ M_c ∧ 1 ≤ T_c ∧
                  ((Finset.univ : Finset (Fin M_c)) : Set (Fin M_c)).PairwiseDisjoint Z_c ∧
                  W.card < 4096 * (Finset.univ.biUnion Z_c).card ∧
                  (∀ j : Fin M_c,
                    Z_c j ⊆ S_star ∧ (Z_c j).Nonempty ∧
                    p_c j ∈ S_star ∧ q_c j ∈ S_star ∧ p_c j ≠ q_c j ∧
                    ¬ H.Adj (p_c j) (q_c j) ∧
                    (∀ z ∈ Z_c j, z ≠ p_c j ∧ z ≠ q_c j ∧
                      H.Adj (p_c j) z ∧ ¬ H.Adj (q_c j) z) ∧
                    subIndepNum H (Z_c j) + Nat.floor ((a : ℝ) ^ (1 / 16 : ℝ)) + 1 ≤ a) ∧
                  ((Finset.univ : Finset (Fin T_c)) : Set (Fin T_c)).PairwiseDisjoint J_c ∧
                  W.card < 8192 * (Finset.univ.biUnion J_c).card ∧
                  ∀ t : Fin T_c,
                    J_c t ⊆ Finset.univ.biUnion Z_c ∧
                    H.IsIndepSet ((J_c t) : Set (Fin m)) ∧
                    (J_c t).card = (7 * a) / 8 + 1)) ∧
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
                        K₀ * (iteratedBall H U' {u₀} 1).card < W.card ∧
                        IsAnticompletePair H (iteratedBall H U' {u₀} 1)
                          (U' \ iteratedBall H U' {u₀} 2) ∧
                        16 * subIndepNum H (iteratedBall H U' {u₀} 1) < a ∧
                        15 * a < 16 * subIndepNum H (U' \ iteratedBall H U' {u₀} 2)) ∨
                       (8 * (iteratedBall H U' {u₀} 1).card < U'.card ∧
                        8 * (U' \ iteratedBall H U' {u₀} 2).card < U'.card ∧
                        3 * U'.card < 4 * (bfsLayer H U' {u₀} 2).card ∧
                        subIndepNum H (bfsLayer H U' {u₀} 2) + 1 ≤ a ∧
                        15 * a < 16 * subIndepNum H (bfsLayer H U' {u₀} 2) ∧
                        ∃ (Y_left U_left U_right : Finset (Fin m)),
                          Y_left ⊆ bfsLayer H U' {u₀} 1 ∧
                          U_left ⊆ bfsLayer H U' {u₀} 2 ∧
                          U_right ⊆ bfsLayer H U' {u₀} 2 ∧
                          Disjoint U_left U_right ∧
                          U_left ∪ U_right = bfsLayer H U' {u₀} 2 ∧
                          3 * W.card < 16 * U_left.card ∧
                          11 * W.card < 64 * U_right.card ∧
                          13 ≤ Y_left.card ∧
                          K₀ * Y_left.card < W.card ∧
                          IsAnticompletePair H Y_left U_right ∧
                          subIndepNum H Y_left + subIndepNum H U_right ≤ a ∧
                          16 * subIndepNum H Y_left < a ∧
                          15 * a < 16 * subIndepNum H U_right ∧
                          ((∃ (X₂ U_next₂ : Finset (Fin m)),
                              X₂ ⊆ U_right ∧ U_next₂ ⊆ U_right ∧ X₂.Nonempty ∧
                              W.card < 96 * U_next₂.card ∧
                              IsAnticompletePair H X₂ U_next₂ ∧
                              IsAnticompletePair H Y_left X₂ ∧
                              IsAnticompletePair H Y_left U_next₂ ∧
                              subIndepNum H Y_left + subIndepNum H X₂ +
                                subIndepNum H U_next₂ ≤ a ∧
                              16 * (subIndepNum H Y_left + subIndepNum H X₂) < a ∧
                              15 * a < 16 * subIndepNum H U_next₂) ∨
                           (∃ (U'₂ C_star₂ P_dom₂ : Finset (Fin m))
                              (Z₂ : Fin P_dom₂.card → Finset (Fin m))
                              (T_new₂ : ℕ) (J_new₂ : Fin T_new₂ → Finset (Fin m)),
                              C_star₂ ⊆ U'₂ ∧ U'₂ ⊆ U_right ∧
                              1 ≤ P_dom₂.card ∧ P_dom₂.card ≤ a ∧
                              ((Finset.univ : Finset (Fin P_dom₂.card)) :
                                Set (Fin P_dom₂.card)).PairwiseDisjoint Z₂ ∧
                              Finset.univ.biUnion Z₂ = C_star₂ ∧
                              (∀ j : Fin P_dom₂.card,
                                ∃ u ∈ P_dom₂, Z₂ j ⊆ iteratedBall H U'₂ {u} 2) ∧
                              (∀ j : Fin P_dom₂.card, 16 * subIndepNum H (Z₂ j) < a) ∧
                              1 ≤ T_new₂ ∧
                              ((Finset.univ : Finset (Fin T_new₂)) :
                                Set (Fin T_new₂)).PairwiseDisjoint J_new₂ ∧
                              W.card < 28 * (Finset.univ.biUnion J_new₂).card ∧
                              ∀ t : Fin T_new₂,
                                J_new₂ t ⊆ C_star₂ ∧
                                H.IsIndepSet ((J_new₂ t) : Set (Fin m)) ∧
                                (J_new₂ t).card = (7 * a) / 8 + 1) ∨
                           (U_right.card ^ 2 <
                              128 * (∑ u ∈ U_right, (U_right.filter (fun w => H.Adj u w)).card) ∧
                            ∃ x₁ ∈ U_right,
                              U_right.card < 128 * (U_right.filter (fun w => H.Adj x₁ w)).card ∧
                              W.card < 768 * (U_right.filter (fun w => H.Adj x₁ w)).card ∧
                              1 + subCliqueNum H (U_right.filter (fun w => H.Adj x₁ w)) ≤
                                subCliqueNum H W ∧
                              7 * a < 8 * subIndepNum H (U_right.filter (fun w => H.Adj x₁ w))))))) ∨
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
                      7 * W.card < 32 * (Finset.univ.biUnion J_new).card ∧
                      ∀ t : Fin T_new,
                        J_new t ⊆ C_star ∧ H.IsIndepSet ((J_new t) : Set (Fin m)) ∧
                        (J_new t).card = (7 * a) / 8 + 1 ∧
                        ∀ j : Fin P_dom.card,
                          ((7 * a) / 8 + 1) - ((a - 1) / 16) ≤ (J_new t \ Z j).card))) ∨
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
  have hc_le8 : c ≤ 1 / 8 := by linarith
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
  refine hasErdosHajnalProperty_cycleGraph_six_of_maxCoDegBridge_and_primalMidpoint_closure
    hK hK₀ hM₁ hc_pos hc_le hKc_le2 hE_pivot hE_pure ?_
  intro _δ m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
    W hW_M₁ a ha_big hW_act hloc_pure _k _r_T D_star T P_star S_star J
    hD_pos h2r_T hPW hP_half hW_cl hEnon_P
    hD_large hW3_lt_256D4 h64_W_lt_D2 h4096_lt_D
    hT2_sliver hW_1024_r3 hsliver_rpow
    hSW hS_half hS_min hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6 hregimes
  have ha_pos : 1 ≤ a := by omega
  have hW_2M : 2097152 ≤ W.card := hM₁_2M.trans hW_M₁
  rcases hregimes with
    ⟨h512, P_good, r₀, Δ₀, s, B_blk, hPg_P, hW_lt_4Pg, hPg_4D, hr₀_Pg, hΔ₀_le_4D, hr₀_deg,
      hmax₀, hΔ₀_large, hs_pos, hB_props, hB_blk, hsum_cl, hs_cl, h10_last, hlt_last,
      h52_last, hstep₀⟩ |
    ⟨hlt512, hmulti78, hprimal_or_dense⟩
  · -- Regime I (`512 * D_star ≤ W.card`): extract regularized dual core inside `B_blk (Fin.last s)`!
    let U_last := B_blk (Fin.last s)
    have hUl_Pg : U_last ⊆ P_good := (hB_props (Fin.last s)).1
    have hUl_W : U_last ⊆ W := (hUl_Pg.trans hPg_P).trans hPW
    have hUl_4D : ∀ u ∈ U_last,
        (U_last.filter (fun w => u ≠ w ∧ ¬ H.Adj u w)).card ≤ 4 * D_star :=
      hPg_4D U_last hUl_Pg
    rcases transitionTail_cliqueClosure_or_regularizedDualCore H hK₀ hM₁_2M hc_pos hc_le8
        hE_pure hW_M₁ ha_big hW_act hD_pos hUl_W h10_last h52_last hUl_4D with
      hclq_tail |
      ⟨D_last, P_last, S_last, hDl_pos, hDl_4D, hPl_Ul, hUl_2Pl, hPl_codeg, hEnon_Pl,
        hSl_Ul, hUl_2Sl, hSl_bounds, h58_Dl, hUl_4Dl, hW3_16Dl4, h256_Dl2, h8192_Dl⟩
    · exact Or.inl hclq_tail
    · exact @hclose m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
        W hW_M₁ ha_big hW_act hloc_pure D_star T P_star S_star J
        hD_pos h2r_T hPW hP_half hW_cl hEnon_P
        hD_large hW3_lt_256D4 h64_W_lt_D2 h4096_lt_D
        hT2_sliver hW_1024_r3 hsliver_rpow
        hSW hS_half hS_min hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6
        (Or.inl ⟨h512, P_good, r₀, Δ₀, s, B_blk, D_last, P_last, S_last,
          hPg_P, hW_lt_4Pg, hPg_4D, hr₀_Pg, hΔ₀_le_4D, hr₀_deg, hmax₀, hΔ₀_large,
          hs_pos, hB_props, hB_blk, hsum_cl, hs_cl, h10_last, hlt_last, h52_last,
          hDl_pos, hDl_4D, hPl_Ul, hUl_2Pl, hPl_codeg, hEnon_Pl, hSl_Ul, hUl_2Sl,
          hSl_bounds, h58_Dl, hUl_4Dl, hW3_16Dl4, h256_Dl2, h8192_Dl, hstep₀⟩)
  · -- Regime II (`W.card < 512 * D_star`): execute depth-`2` dichotomy inside `U_right`!
    rcases hprimal_or_dense with
      ⟨hsp_W, U', C_star, P_dom, r_star, hC_U', hU'_W, hW_lt_2U, h7_8, hU'_deg, hC_anti,
        hP_C, hr_P, hP_ge1, hP_le_a, hP_ind, hP_disj1, hC_cov2, hC_le_a, hrad3_or_reb⟩ |
      hdense_W
    · rcases hrad3_or_reb with
        ⟨u₀, hu₀P, h7_8_B3,
          hout_pr |
          ⟨h8B1, h8out_pr, h3_4_L2, hind_L2_W, h15_L2,
            Y_left, U_left, U_right, hYL₁, hUl_L₂, hUr_L₂, hdisj_lr, hunion_lr,
            h3W_16Ul, h11W_64Ur, h13_Y, hKY_lt, hanti_YU, hind_sum_a, h16_Y, hUr_drop⟩⟩ |
        hreb_pr
      · exact @hclose m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
          W hW_M₁ ha_big hW_act hloc_pure D_star T P_star S_star J
          hD_pos h2r_T hPW hP_half hW_cl hEnon_P
          hD_large hW3_lt_256D4 h64_W_lt_D2 h4096_lt_D
          hT2_sliver hW_1024_r3 hsliver_rpow
          hSW hS_half hS_min hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6
          (Or.inr ⟨hlt512, hmulti78,
            Or.inl ⟨hsp_W, U', C_star, P_dom, r_star, hC_U', hU'_W, hW_lt_2U, h7_8,
              hU'_deg, hC_anti, hP_C, hr_P, hP_ge1, hP_le_a, hP_ind, hP_disj1,
              hC_cov2, hC_le_a, Or.inl ⟨u₀, hu₀P, h7_8_B3, Or.inl hout_pr⟩⟩⟩)
      · -- Inside `U_right` (`11 * W.card < 64 * U_right.card`, `W.card < 6 * U_right.card`)!
        have hUr_W : U_right ⊆ W :=
          (hUr_L₂.trans (bfsLayer_subset H U' {u₀} 2)).trans hU'_W
        have hUr_64 : 64 ≤ U_right.card := by omega
        have hUr_ind1 : 1 ≤ subIndepNum H U_right := by omega
        by_cases hsp_Ur :
            128 * (∑ u ∈ U_right, (U_right.filter (fun w => H.Adj u w)).card) ≤ U_right.card ^ 2
        · rcases primalSparse_singleStep_drop_or_rebuilding_or_anticompleteSplit H
              hUr_64 hUr_ind1 hsp_Ur with
            ⟨Z, hZ_Ur, hZ_ne, hUr_16Z, hZ_dropUr⟩ |
            ⟨U'₂, C_star₂, P_dom₂, Z₂, hC₂_U'₂, hU'₂_Ur, h7Ur_16C₂, hP₂_ge1, hP₂_le,
              hZ₂_disj, hZ₂_cov, hZ₂_B2, hZ₂_16⟩ |
            ⟨X₂, U_next₂, hX₂_Ur, hUn₂_Ur, hX₂_ne, hUr_16Un₂, hanti_X₂_Un₂, hind_sum₂⟩
          · -- Depth-`2` `(15 / 16)`-drop (`W.card < 96 * Z.card ≤ 128 * Z.card`): closes directly!
            right; right
            have hZ_W : Z ⊆ W := hZ_Ur.trans hUr_W
            have hZ_dropW : 16 * subIndepNum H Z ≤ 15 * subIndepNum H W :=
              hZ_dropUr.trans (Nat.mul_le_mul_left 15 (subIndepNum_mono hUr_W))
            exact hclose_drop128 H hZ_W hZ_ne (by omega) hZ_dropW ha_pos
          · -- Depth-`2` cross-`2`-ball rebuilding on `C_star₂ ⊆ U_right`!
            have hC₂_W : C_star₂ ⊆ W := (hC₂_U'₂.trans hU'₂_Ur).trans hUr_W
            have hC₂_pos : 1 ≤ C_star₂.card := by omega
            let k_78 := (7 * a) / 8 + 1
            rcases greedy_halfCovering_indepDrop_or_disjoint_indepPacking H hC₂_pos
                (k := k_78) (by omega) with
              ⟨U'', hU''_C₂, hC₂_2U'', hU''_ind⟩ |
              ⟨T_new₂, J_new₂, hTn₂_pos, hJn₂_disj, hC₂_lt_2Jn₂, hJn₂_props⟩
            · right; right
              have hU''_W : U'' ⊆ W := hU''_C₂.trans hC₂_W
              have h8_7 : 8 * subIndepNum H U'' ≤ 7 * subIndepNum H W := by
                change subIndepNum H U'' ≤ (7 * a) / 8 + 1 - 1 at hU''_ind
                change 8 * subIndepNum H U'' ≤ 7 * a; omega
              have hU''_lt_W : U''.card < W.card := by
                refine lt_of_le_of_ne (Finset.card_le_card hU''_W) (fun heq => ?_)
                have h_eq : U'' = W := Finset.eq_of_subset_of_card_le hU''_W heq.ge
                rw [h_eq] at h8_7; change 8 * a ≤ 7 * a at h8_7; omega
              exact ⟨U'', hU''_W, Finset.card_pos.mp (by omega), hU''_lt_W,
                sevenEighthsDrop_8192_closes_scaleFree_potential H hc_pos hE_pivot
                  (by omega) h8_7⟩
            · exact @hclose m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
                W hW_M₁ ha_big hW_act hloc_pure D_star T P_star S_star J
                hD_pos h2r_T hPW hP_half hW_cl hEnon_P
                hD_large hW3_lt_256D4 h64_W_lt_D2 h4096_lt_D
                hT2_sliver hW_1024_r3 hsliver_rpow
                hSW hS_half hS_min hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6
                (Or.inr ⟨hlt512, hmulti78,
                  Or.inl ⟨hsp_W, U', C_star, P_dom, r_star, hC_U', hU'_W, hW_lt_2U, h7_8,
                    hU'_deg, hC_anti, hP_C, hr_P, hP_ge1, hP_le_a, hP_ind, hP_disj1,
                    hC_cov2, hC_le_a,
                    Or.inl ⟨u₀, hu₀P, h7_8_B3,
                      Or.inr ⟨h8B1, h8out_pr, h3_4_L2, hind_L2_W, h15_L2,
                        Y_left, U_left, U_right, hYL₁, hUl_L₂, hUr_L₂, hdisj_lr, hunion_lr,
                        h3W_16Ul, h11W_64Ur, h13_Y, hKY_lt, hanti_YU, hind_sum_a, h16_Y,
                        hUr_drop,
                        Or.inr (Or.inl ⟨U'₂, C_star₂, P_dom₂, Z₂, T_new₂, J_new₂,
                          hC₂_U'₂, hU'₂_Ur, hP₂_ge1,
                          hP₂_le.trans (subIndepNum_mono hUr_W),
                          hZ₂_disj, hZ₂_cov, hZ₂_B2,
                          fun j => lt_of_lt_of_le (hZ₂_16 j) (subIndepNum_mono hUr_W),
                          hTn₂_pos, hJn₂_disj, by omega, hJn₂_props⟩)⟩⟩⟩⟩)
          · -- Depth-`2` anticomplete split `(X₂, U_next₂)` (`W.card < 96 * U_next₂.card`)!
            have hUn₂_W : U_next₂ ⊆ W := hUn₂_Ur.trans hUr_W
            have hW_96_Un₂ : W.card < 96 * U_next₂.card := by omega
            by_cases hUn₂_drop : 16 * subIndepNum H U_next₂ ≤ 15 * a
            · right; right
              exact hclose_drop128 H hUn₂_W (Finset.card_pos.mp (by omega)) (by omega)
                hUn₂_drop ha_pos
            · push Not at hUn₂_drop
              have hanti_Y_X₂ : IsAnticompletePair H Y_left X₂ :=
                ⟨hanti_YU.1.mono_right hX₂_Ur,
                 fun x hx y hy => hanti_YU.2 x hx y (hX₂_Ur hy)⟩
              have hanti_Y_Un₂ : IsAnticompletePair H Y_left U_next₂ :=
                ⟨hanti_YU.1.mono_right hUn₂_Ur,
                 fun x hx y hy => hanti_YU.2 x hx y (hUn₂_Ur hy)⟩
              have hsum3 : subIndepNum H Y_left + subIndepNum H X₂ + subIndepNum H U_next₂ ≤ a := by
                calc subIndepNum H Y_left + subIndepNum H X₂ + subIndepNum H U_next₂
                    = subIndepNum H Y_left + (subIndepNum H X₂ + subIndepNum H U_next₂) := by ring
                  _ ≤ subIndepNum H Y_left + subIndepNum H U_right :=
                      Nat.add_le_add_left hind_sum₂ _
                  _ ≤ a := hind_sum_a
              have h16_YX₂ : 16 * (subIndepNum H Y_left + subIndepNum H X₂) < a := by omega
              exact @hclose m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
                W hW_M₁ ha_big hW_act hloc_pure D_star T P_star S_star J
                hD_pos h2r_T hPW hP_half hW_cl hEnon_P
                hD_large hW3_lt_256D4 h64_W_lt_D2 h4096_lt_D
                hT2_sliver hW_1024_r3 hsliver_rpow
                hSW hS_half hS_min hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6
                (Or.inr ⟨hlt512, hmulti78,
                  Or.inl ⟨hsp_W, U', C_star, P_dom, r_star, hC_U', hU'_W, hW_lt_2U, h7_8,
                    hU'_deg, hC_anti, hP_C, hr_P, hP_ge1, hP_le_a, hP_ind, hP_disj1,
                    hC_cov2, hC_le_a,
                    Or.inl ⟨u₀, hu₀P, h7_8_B3,
                      Or.inr ⟨h8B1, h8out_pr, h3_4_L2, hind_L2_W, h15_L2,
                        Y_left, U_left, U_right, hYL₁, hUl_L₂, hUr_L₂, hdisj_lr, hunion_lr,
                        h3W_16Ul, h11W_64Ur, h13_Y, hKY_lt, hanti_YU, hind_sum_a, h16_Y,
                        hUr_drop,
                        Or.inl ⟨X₂, U_next₂, hX₂_Ur, hUn₂_Ur, hX₂_ne, hW_96_Un₂,
                          hanti_X₂_Un₂, hanti_Y_X₂, hanti_Y_Un₂, hsum3, h16_YX₂,
                          hUn₂_drop⟩⟩⟩⟩⟩)
        · -- `U_right` is `> 1 / 128` dense (`W.card < 768 * |N_{U_right}(x₁)|`)!
          push Not at hsp_Ur
          obtain ⟨x₁, hx₁Ur, hdeg128_Ur, hcl_step_Ur⟩ :=
            exists_highDeg_pivot_of_dense_orderedEdges H hsp_Ur
          set N₁ := U_right.filter (fun w => H.Adj x₁ w)
          have hN₁_W : N₁ ⊆ W := (Finset.filter_subset _ U_right).trans hUr_W
          have hW_768_N₁ : W.card < 768 * N₁.card := by omega
          by_cases hN₁_drop78 : 8 * subIndepNum H N₁ ≤ 7 * a
          · right; right
            have hN₁_lt_W : N₁.card < W.card := by
              refine lt_of_le_of_ne (Finset.card_le_card hN₁_W) (fun heq => ?_)
              have h_eq : N₁ = W := Finset.eq_of_subset_of_card_le hN₁_W heq.ge
              change 8 * subIndepNum H N₁ ≤ 7 * subIndepNum H W at hN₁_drop78
              rw [h_eq] at hN₁_drop78; change 8 * a ≤ 7 * a at hN₁_drop78; omega
            exact ⟨N₁, hN₁_W, Finset.card_pos.mp (by omega), hN₁_lt_W,
              sevenEighthsDrop_8192_closes_scaleFree_potential H hc_pos hE_pivot
                (by omega) hN₁_drop78⟩
          · push Not at hN₁_drop78
            exact @hclose m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
              W hW_M₁ ha_big hW_act hloc_pure D_star T P_star S_star J
              hD_pos h2r_T hPW hP_half hW_cl hEnon_P
              hD_large hW3_lt_256D4 h64_W_lt_D2 h4096_lt_D
              hT2_sliver hW_1024_r3 hsliver_rpow
              hSW hS_half hS_min hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6
              (Or.inr ⟨hlt512, hmulti78,
                Or.inl ⟨hsp_W, U', C_star, P_dom, r_star, hC_U', hU'_W, hW_lt_2U, h7_8,
                  hU'_deg, hC_anti, hP_C, hr_P, hP_ge1, hP_le_a, hP_ind, hP_disj1,
                  hC_cov2, hC_le_a,
                  Or.inl ⟨u₀, hu₀P, h7_8_B3,
                    Or.inr ⟨h8B1, h8out_pr, h3_4_L2, hind_L2_W, h15_L2,
                      Y_left, U_left, U_right, hYL₁, hUl_L₂, hUr_L₂, hdisj_lr, hunion_lr,
                      h3W_16Ul, h11W_64Ur, h13_Y, hKY_lt, hanti_YU, hind_sum_a, h16_Y,
                      hUr_drop,
                      Or.inr (Or.inr ⟨hsp_Ur, x₁, hx₁Ur, hdeg128_Ur, hW_768_N₁,
                        hcl_step_Ur.trans (subCliqueNum_mono hUr_W), hN₁_drop78⟩)⟩⟩⟩⟩)
      · exact @hclose m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
          W hW_M₁ ha_big hW_act hloc_pure D_star T P_star S_star J
          hD_pos h2r_T hPW hP_half hW_cl hEnon_P
          hD_large hW3_lt_256D4 h64_W_lt_D2 h4096_lt_D
          hT2_sliver hW_1024_r3 hsliver_rpow
          hSW hS_half hS_min hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6
          (Or.inr ⟨hlt512, hmulti78,
            Or.inl ⟨hsp_W, U', C_star, P_dom, r_star, hC_U', hU'_W, hW_lt_2U, h7_8,
              hU'_deg, hC_anti, hP_C, hr_P, hP_ge1, hP_le_a, hP_ind, hP_disj1,
              hC_cov2, hC_le_a, Or.inr hreb_pr⟩⟩)
    · exact @hclose m hm H hdec_H hfree hα hno_pure hp4 h2k2 hc4
        W hW_M₁ ha_big hW_act hloc_pure D_star T P_star S_star J
        hD_pos h2r_T hPW hP_half hW_cl hEnon_P
        hD_large hW3_lt_256D4 h64_W_lt_D2 h4096_lt_D
        hT2_sliver hW_1024_r3 hsliver_rpow
        hSW hS_half hS_min hdisj hW_cov hJ_props hEnon_cross hno_c4 hno_c6
        (Or.inr ⟨hlt512, hmulti78, Or.inr hdense_W⟩)

end ClassicalTransitionAndDepthTwoMasterSection

/-! ### Concrete Non-Vacuity Witness on `Fin 15`: Near-Maximum `(7 / 8)` Pair & `3`-Block Anticomplete Chain -/

private def threeCliques15Adj (u v : Fin 15) : Bool :=
  (u != v) && (u.1 / 5 == v.1 / 5)

private def threeCliques15Graph : SimpleGraph (Fin 15) where
  Adj u v := threeCliques15Adj u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance instDecidableThreeCliques15Adj : DecidableRel threeCliques15Graph.Adj :=
  fun u v => by change Decidable (threeCliques15Adj u v = true); infer_instance

private theorem threeCliques15_trans :
    ∀ a b c : Fin 15, a ≠ c →
      threeCliques15Graph.Adj a b → threeCliques15Graph.Adj b c →
      threeCliques15Graph.Adj a c := by
  decide

private theorem threeCliques15_inducedFree_cycleGraph_six :
    InducedFree (cycleGraph 6) threeCliques15Graph := by
  refine ⟨fun emb => ?_⟩
  have hnot02 : ¬ (cycleGraph 6).Adj 0 2 := by decide
  exact hnot02 (emb.map_rel_iff.mp (threeCliques15_trans
    (emb 0) (emb 1) (emb 2)
    (fun h => (by decide : (0 : Fin 6) ≠ 2) (emb.injective h))
    (emb.map_rel_iff.mpr (by decide))
    (emb.map_rel_iff.mpr (by decide))))

/-- **`3`-Block Anticomplete Chain Non-Vacuity Witness on `Fin 15` (`3 · K_5`)**:
Certifies a `15`-vertex `InducedFree (cycleGraph 6)` cluster graph `G = 3 · K_5` with a `3`-block
anticomplete decomposition `A_blk : Fin 3 → Finset (Fin 15)` (`|A_blk j| = 5`,
`IsAnticompleteBlockade G A_blk`) attaining exact additive independence equality
`(∑ j : Fin 3, subIndepNum G (A_blk j)) = 3 = subIndepNum G univ`. -/
theorem twoStep_primalAnticomplete_blockade_witness :
    ∃ (G : SimpleGraph (Fin 15)) (_ : DecidableRel G.Adj)
      (A_blk : Fin 3 → Finset (Fin 15)),
      InducedFree (cycleGraph 6) G ∧
      (∀ j : Fin 3, (A_blk j).card = 5) ∧
      IsAnticompleteBlockade G A_blk ∧
      (∑ j : Fin 3, subIndepNum G (A_blk j)) = subIndepNum G Finset.univ ∧
      subIndepNum G (A_blk (Fin.last 2)) + 2 = subIndepNum G Finset.univ := by
  let A_blk : Fin 3 → Finset (Fin 15) := fun j =>
    Finset.univ.filter (fun u : Fin 15 => u.1 / 5 = j.1)
  have hcards : ∀ j : Fin 3, (A_blk j).card = 5 := by decide
  have hblk : IsAnticompleteBlockade threeCliques15Graph A_blk := by
    intro i j hij
    refine ⟨Finset.disjoint_left.mpr (fun u hui huj => ?_), fun u hui v hvj hadj => ?_⟩
    · have hi := (Finset.mem_filter.mp hui).2
      have hj := (Finset.mem_filter.mp huj).2
      exact hij (Fin.ext (hi.symm.trans hj))
    · revert i j u v hij hui hvj hadj; decide
  have hind_one : ∀ j : Fin 3, subIndepNum threeCliques15Graph (A_blk j) = 1 := by
    intro j
    have hge1 : 1 ≤ subIndepNum threeCliques15Graph (A_blk j) :=
      one_le_subIndepNum (Finset.card_pos.mp (by rw [hcards j]; decide))
    obtain ⟨I, hIA, hI_ind, hI_eq⟩ :=
      exists_isIndepSet_card_eq_subIndepNum threeCliques15Graph (A_blk j)
    have hle1 : I.card ≤ 1 := Finset.card_le_one.mpr (fun x hx y hy => by
      by_contra hne
      have hadj : ∀ (k : Fin 3) (a b : Fin 15), a ∈ A_blk k → b ∈ A_blk k → a ≠ b →
          threeCliques15Graph.Adj a b := by decide
      exact hI_ind hx hy hne (hadj j x y (hIA hx) (hIA hy) hne))
    omega
  have hind_univ : subIndepNum threeCliques15Graph Finset.univ = 3 := by
    have hle3 : subIndepNum threeCliques15Graph Finset.univ ≤ 3 := by
      have hcov : Finset.univ ⊆ Finset.univ.biUnion A_blk := by decide
      have hI0 : ({0, 5, 10} : Finset (Fin 15)).card = 3 := by decide
      obtain ⟨I, _, hI_ind, hI_eq⟩ :=
        exists_isIndepSet_card_eq_subIndepNum threeCliques15Graph Finset.univ
      have hsum_I : I.card ≤ ∑ j : Fin 3, (I ∩ A_blk j).card := by
        calc I.card ≤ ((Finset.univ : Finset (Fin 3)).biUnion (fun j => I ∩ A_blk j)).card := by
              refine Finset.card_le_card (fun x hx => ?_)
              obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp (hcov (Finset.mem_univ x))
              exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_inter.mpr ⟨hx, hxj⟩⟩
          _ ≤ ∑ j : Fin 3, (I ∩ A_blk j).card := Finset.card_biUnion_le
      have hper_j : ∀ j : Fin 3, (I ∩ A_blk j).card ≤ 1 := by
        intro j
        have h_ind_j : threeCliques15Graph.IsIndepSet ((I ∩ A_blk j : Finset (Fin 15)) : Set (Fin 15)) :=
          hI_ind.mono (Finset.coe_subset.mpr Finset.inter_subset_left)
        exact (card_le_subIndepNum_of_subset Finset.inter_subset_right h_ind_j).trans
          (hind_one j).le
      have hle_sum : (∑ j : Fin 3, (I ∩ A_blk j).card) ≤ 3 := by
        calc (∑ j : Fin 3, (I ∩ A_blk j).card) ≤ ∑ _j : Fin 3, 1 :=
              Finset.sum_le_sum (fun j _ => hper_j j)
          _ = 3 := by decide
      omega
    have hge3 : 3 ≤ subIndepNum threeCliques15Graph Finset.univ := by
      let I₃ : Finset (Fin 15) := {0, 5, 10}
      have hI₃_ind : threeCliques15Graph.IsIndepSet (I₃ : Set (Fin 15)) := by
        intro x hx y hy hne
        have hcheck : ∀ a ∈ I₃, ∀ b ∈ I₃, a ≠ b → ¬ threeCliques15Graph.Adj a b := by decide
        exact hcheck x hx y hy hne
      have hI₃_card : I₃.card = 3 := by decide
      rw [← hI₃_card]
      exact card_le_subIndepNum_of_subset (Finset.subset_univ I₃) hI₃_ind
    omega
  refine ⟨threeCliques15Graph, instDecidableThreeCliques15Adj, A_blk,
    threeCliques15_inducedFree_cycleGraph_six, hcards, hblk, ?_, ?_⟩
  · rw [hind_univ]
    calc (∑ j : Fin 3, subIndepNum threeCliques15Graph (A_blk j))
        = ∑ _j : Fin 3, 1 := Finset.sum_congr rfl (fun j _ => hind_one j)
      _ = 3 := by decide
  · rw [hind_one (Fin.last 2), hind_univ]

end TruthMines.ErdosHajnal
