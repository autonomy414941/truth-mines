/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Truth Mines contributors
-/
import TruthMines.UndirectedShapleyPoSAsymptotics.StoppedRootTrajectory

/-!
# Harmonic-Ball Two-Sided Symmetry, Core-256 Witness Shared Payment, and Chronological Ball Exclusion

1. **`twoSidedHarmonicBall_mem_of_rightBall` & `exists_twoWingAnchor_of_mem_rightBall_ne`**:
   Any two tour indices `j₁, j₂ ∈ [j₀, rightHarmonicEnd m Ref cls α j₀]` (`j₀ ≤ m`) mutually belong
   to each other's two-sided harmonic balls `[leftHarmonicStart Ref cls α j₂, rightHarmonicEnd m Ref cls α j₂]`
   with zero scale loss, and whenever `j₁ ≠ j₂`, `a (j₁ % n)` appears explicitly among `j₂`'s wing
   anchors `twoWingAnchor q_L q_R K_L t` (`t < K_L + K_R`).
2. **`core256_closeWitness_walkSharedPay_lt_one_div_32`**:
   For any active-tree-close super-edge `W_w : w → parent_w` (`walkCost W_w > 0`) with at least
   `257` visitors (`257 ≤ (visitors w).card`), unshared prefix `walkCost (takeUntil w) ≤ 2 * walkCost W_w`,
   and `128 * playerBoundedLoadCost 256 σ p < walkCost W_w`, the shared payment `walkSharedPay σ`
   all the way through `parent_w` is strictly less than `(1 / 32) * walkCost W_w`.
3. **`stoppedRoot_latest_step_anchor_deletion`**:
   In any nonempty set `B` of scale-`α` residual steps inside `[j₀, rightHarmonicEnd m Ref cls α j₀]`,
   taking the chronologically latest step `t_max = B.max'` places every other distinct-index step
   `t₁ ∈ B` (`j_step t₁ ≠ j_step t_max`) inside `t_max`'s stopped-root direct-anchor deletion ball.
-/

set_option autoImplicit false

namespace TruthMines.ShapleyNetworkDesignPoS

open Finset SimpleGraph Classical

namespace ShapleyNetworkGame

section StoppedRootHarmonicSymmetry

/-- **Harmonic-Ball Two-Sided Symmetry**:
Whenever `j₁` and `j₂` both belong to `[j₀, rightHarmonicEnd m Ref cls α j₀]` (`j₀ ≤ m`), `j₁` lies
inside the two-sided scale-`α` harmonic ball around `j₂`. -/
theorem twoSidedHarmonicBall_mem_of_rightBall
    (m : ℕ) (Ref : Finset ℕ) (cls : ℕ → ℕ) (α : ℕ) {j₀ j₁ j₂ : ℕ}
    (hj₀_le : j₀ ≤ m)
    (hj₁ : j₀ ≤ j₁ ∧ j₁ ≤ rightHarmonicEnd m Ref cls α j₀)
    (hj₂ : j₀ ≤ j₂ ∧ j₂ ≤ rightHarmonicEnd m Ref cls α j₀) :
    leftHarmonicStart Ref cls α j₂ ≤ j₁ ∧ j₁ ≤ rightHarmonicEnd m Ref cls α j₂ := by
  have ⟨_, hr_le_m, hval_R0⟩ := rightHarmonicEnd_mem_and_valid m Ref cls α hj₀_le
  rcases le_total j₁ j₂ with h12 | h21
  · have hsub : IsValidHarmonicRange Ref cls α j₁ j₂ :=
      isValidHarmonicRange_sub Ref cls α hj₁.1 h12 hj₂.2 hval_R0
    exact ⟨leftHarmonicStart_le_of_valid Ref cls α hsub,
      le_trans h12 (rightHarmonicEnd_mem_and_valid m Ref cls α (le_trans hj₂.2 hr_le_m)).1⟩
  · have hsub : IsValidHarmonicRange Ref cls α j₂ j₁ :=
      isValidHarmonicRange_sub Ref cls α hj₂.1 h21 hj₁.2 hval_R0
    exact ⟨le_trans (leftHarmonicStart_le_and_valid Ref cls α j₂).1 h21,
      le_rightHarmonicEnd_of_valid m Ref cls α (le_trans hj₂.2 hr_le_m)
        (le_trans hj₁.2 hr_le_m) hsub⟩

/-- Explicit wing-anchor extraction for any distinct index `j₁ ≠ j₂` inside the same right harmonic
ball `[j₀, rightHarmonicEnd m Ref cls α j₀]`. -/
theorem exists_twoWingAnchor_of_mem_rightBall_ne
    {Player : Type*} (n m : ℕ) (Ref : Finset ℕ) (cls : ℕ → ℕ) (α : ℕ)
    (a : ℕ → Player) {j₀ j₁ j₂ : ℕ}
    (hj₀_le : j₀ ≤ m)
    (hj₁ : j₀ ≤ j₁ ∧ j₁ ≤ rightHarmonicEnd m Ref cls α j₀)
    (hj₂ : j₀ ≤ j₂ ∧ j₂ ≤ rightHarmonicEnd m Ref cls α j₀)
    (hne : j₁ ≠ j₂) :
    let K_L := j₂ - leftHarmonicStart Ref cls α j₂
    let K_R := rightHarmonicEnd m Ref cls α j₂ - j₂
    let q_L : ℕ → Player := fun t ↦ a (((j₂ - 1) - t) % n)
    let q_R : ℕ → Player := fun u ↦ a (((j₂ + u) + 1) % n)
    1 ≤ K_L + K_R ∧
    ∃ t < K_L + K_R, twoWingAnchor q_L q_R K_L t = a (j₁ % n) := by
  intro K_L K_R q_L q_R
  obtain ⟨hlo, hhi⟩ := twoSidedHarmonicBall_mem_of_rightBall m Ref cls α hj₀_le hj₁ hj₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let t := (j₂ - 1) - j₁
    have ht_lt : t < K_L := by dsimp only [t, K_L]; omega
    refine ⟨by omega, t, lt_of_lt_of_le ht_lt (Nat.le_add_right _ _), ?_⟩
    unfold twoWingAnchor
    rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ht_lt)]
    dsimp only [q_L, t]; congr 2; omega
  · let u := (j₁ - j₂) - 1
    have hu_lt : u < K_R := by dsimp only [u, K_R]; omega
    refine ⟨by omega, K_L + u, Nat.add_lt_add_left hu_lt K_L, ?_⟩
    unfold twoWingAnchor
    rw [ite_eq_right_iff.mpr fun hlt' ↦ False.elim (by omega)]
    rw [Nat.add_sub_cancel_left]
    dsimp only [q_R, u]; congr 2; omega

section GameBounds

variable {V : Type*} {Player : Type*} [Fintype V] [DecidableEq V]
  [Fintype Player] [DecidableEq Player]
variable (G : ShapleyNetworkGame V Player)

/-- **Core-256 Close-Witness Shared-Payment Bound (`< (1 / 32) * walkCost W_w`)**:
Whenever player `p` traverses an active-tree-close super-edge `W_w : w → parent_w`
(`((σ p).1).dropUntil w hw = W_w.append (((σ p).1).dropUntil parent_w hpw)`), every edge of `W_w`
has load at least `257`, `walkCost (((σ p).1).takeUntil w hw) ≤ 2 * walkCost W_w`, and
`128 * playerBoundedLoadCost 256 σ p < walkCost W_w`, `p`'s shared payment up to `parent_w`
satisfies `walkSharedPay σ (((σ p).1).takeUntil parent_w hpw) < (1 / 32) * walkCost W_w`. -/
theorem core256_closeWitness_walkSharedPay_lt_one_div_32
    (σ : G.Profile) (p : Player) {w parent_w : V}
    (W_w : G.graph.Walk w parent_w)
    (hw : w ∈ (σ p).1.support) (hpw : parent_w ∈ (σ p).1.support)
    (hfactor : ((σ p).1).dropUntil w hw = W_w.append (((σ p).1).dropUntil parent_w hpw))
    (hload_W : ∀ e ∈ W_w.edges.toFinset, 257 ≤ G.edgeLoad σ e)
    (hclose : G.walkCost (((σ p).1).takeUntil w hw) ≤ 2 * G.walkCost W_w)
    (hcore : 128 * G.playerBoundedLoadCost 256 σ p < G.walkCost W_w) :
    G.walkSharedPay σ (((σ p).1).takeUntil parent_w hpw) <
      (1 / 32 : ℝ) * G.walkCost W_w := by
  let P_pre := ((σ p).1).takeUntil parent_w hpw
  have hCw_pos : 0 < G.walkCost W_w :=
    lt_of_le_of_lt (mul_nonneg (by norm_num) (G.playerBoundedLoadCost_nonneg 256 σ p)) hcore
  have happ_full :
      ((((σ p).1).takeUntil w hw).append W_w).append (((σ p).1).dropUntil parent_w hpw) =
        (σ p).1 := by
    rw [← Walk.append_assoc, ← hfactor, Walk.take_spec (σ p).1 hw]
  have hP_pre_eq : P_pre = (((σ p).1).takeUntil w hw).append W_w := by
    let suf := ((σ p).1).dropUntil parent_w hpw
    have heq_app : P_pre.append suf = ((((σ p).1).takeUntil w hw).append W_w).append suf :=
      (Walk.take_spec (σ p).1 hpw).trans happ_full.symm
    have hrev : suf.reverse.append P_pre.reverse =
        suf.reverse.append ((((σ p).1).takeUntil w hw).append W_w).reverse := by
      simpa only [Walk.reverse_append] using congrArg Walk.reverse heq_app
    have hrev_eq := walk_append_left_cancel_aet suf.reverse hrev
    simpa only [Walk.reverse_reverse] using congrArg Walk.reverse hrev_eq
  have hP_sub : P_pre.edges.toFinset ⊆ G.pathEdgeFinset (σ p) := fun e he ↦
    (G.mem_pathEdgeFinset (σ p) e).mpr
      (Walk.edges_takeUntil_subset_edges (σ p).1 hpw (List.mem_toFinset.mp he))
  have hP_cost : G.walkEdgeCost P_pre ≤ 3 * G.walkCost W_w := by
    calc G.walkEdgeCost P_pre
        ≤ G.walkCost P_pre := G.walkEdgeCost_le_walkCost P_pre
      _ = G.walkCost (((σ p).1).takeUntil w hw) + G.walkCost W_w := by
          rw [hP_pre_eq]; unfold walkCost; rw [Walk.edges_append, List.map_append, List.sum_append]
      _ ≤ 3 * G.walkCost W_w := by linarith
  let E_lo := P_pre.edges.toFinset.filter fun e ↦ G.edgeLoad σ e ≤ 256
  let E_hi := P_pre.edges.toFinset.filter fun e ↦ ¬ (G.edgeLoad σ e ≤ 256)
  have hsplit :
      G.walkSharedPay σ P_pre =
        (∑ e ∈ E_lo, G.cost e / (G.edgeLoad σ e : ℝ)) +
          ∑ e ∈ E_hi, G.cost e / (G.edgeLoad σ e : ℝ) := by
    unfold walkSharedPay
    exact (sum_filter_add_sum_filter_not P_pre.edges.toFinset (fun e ↦ G.edgeLoad σ e ≤ 256) _).symm
  have hlo_le : (∑ e ∈ E_lo, G.cost e / (G.edgeLoad σ e : ℝ)) ≤ G.playerBoundedLoadCost 256 σ p := by
    calc (∑ e ∈ E_lo, G.cost e / (G.edgeLoad σ e : ℝ))
        ≤ ∑ e ∈ E_lo, G.cost e := sum_le_sum fun e he ↦ by
          have hpos_l : (1 : ℝ) ≤ (G.edgeLoad σ e : ℝ) := by
            exact_mod_cast G.edgeLoad_pos_of_mem (hP_sub (mem_filter.mp he).1)
          exact div_le_self (G.cost_nonneg e) hpos_l
      _ ≤ G.playerBoundedLoadCost 256 σ p := by
          unfold playerBoundedLoadCost
          refine sum_le_sum_of_subset_of_nonneg (fun e he ↦ ?_) (fun e _ _ ↦ G.cost_nonneg e)
          rcases mem_filter.mp he with ⟨heP, hle256⟩
          exact mem_filter.mpr ⟨hP_sub heP, hle256⟩
  have hhi_le :
      (∑ e ∈ E_hi, G.cost e / (G.edgeLoad σ e : ℝ)) ≤ (3 / 257 : ℝ) * G.walkCost W_w := by
    calc (∑ e ∈ E_hi, G.cost e / (G.edgeLoad σ e : ℝ))
        ≤ ∑ e ∈ E_hi, G.cost e / (257 : ℝ) := sum_le_sum fun e he ↦ by
          have h257 : (257 : ℝ) ≤ (G.edgeLoad σ e : ℝ) := by
            have hgt : 257 ≤ G.edgeLoad σ e := by have := (mem_filter.mp he).2; omega
            exact_mod_cast hgt
          exact div_le_div_of_nonneg_left (G.cost_nonneg e) (by norm_num) h257
      _ = (∑ e ∈ E_hi, G.cost e) / (257 : ℝ) := by
          simp_rw [div_eq_mul_inv]; exact (sum_mul E_hi G.cost (257 : ℝ)⁻¹).symm
      _ ≤ (G.walkEdgeCost P_pre) / (257 : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ (by norm_num)
          exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun e _ _ ↦ G.cost_nonneg e)
      _ ≤ (3 * G.walkCost W_w) / (257 : ℝ) := div_le_div_of_nonneg_right hP_cost (by norm_num)
      _ = (3 / 257 : ℝ) * G.walkCost W_w := by ring
  have _ := hload_W
  linarith

/-- **Chronological Latest-Step Right-Ball Stopped-Root Anchor Deletion**:
Given any residual proper-interior step `t_max` of scale `α` inside
`[j₀, rightHarmonicEnd m Ref cls α j₀]` (`j₀ ≤ m`) whose external ear survives into `σ (t_max + 1)`,
every distinct tour index `j₁ ∈ [j₀, rightHarmonicEnd m Ref cls α j₀]` (`j₁ ≠ j_step t_max`)
automatically triggers `1 ≤ K_L + K_R` and appears as a wing anchor `q s = a (j₁ % n)` (`s < K_L + K_R`)
inside `HasPostRelaxationStoppedRootDeletion` at step `t_max`. -/
theorem stoppedRoot_latest_step_anchor_deletion
    {r : V} (E_opt : Set (Sym2 V)) (a : ℕ → Player)
    (m : ℕ) (c_step : ℕ → ℝ)
    {T : ℕ} (σ : ℕ → G.Profile) (j_step L_step M_step : ℕ → ℕ)
    (E_ext_step : ℕ → Finset (Sym2 V))
    (isHighEar isWrap isHighMult : ℕ → Bool)
    (hres : ∀ t < T, isHighEar t = false → isWrap t = false → isHighMult t = false →
      (256 : ℝ) ^ 2 ≤ (∑ e ∈ E_ext_step t, G.cost e) →
      (∃ e ∈ E_ext_step t, 0 < G.edgeLoad (σ (t + 1)) e) →
      let Ref := (range m).filter fun s ↦ 0 < c_step s
      let cls := fun s ↦ dyadicClass256 (c_step s)
      let C_ext := ∑ e ∈ E_ext_step t, G.cost e
      let α := dyadicClass256 C_ext
      let K_L := j_step t - leftHarmonicStart Ref cls α (j_step t)
      let K_R := rightHarmonicEnd m Ref cls α (j_step t) - j_step t
      1 ≤ t ∧
      ¬ (5 ≤ L_step t ∧ 2 * harmonicSum (Fintype.card Player) ≤ (L_step t : ℝ)) ∧
      K_L + K_R < Fintype.card Player ∧
      (1 ≤ K_L + K_R →
        G.HasPostRelaxationStoppedRootDeletion (r := r) E_opt a
          (σ t) (σ (t + 1)) (j_step t) K_L K_R (M_step t) C_ext))
    {α j₀ j₁ t_max : ℕ}
    (hj₀_le : j₀ ≤ m)
    (ht_lt : t_max < T)
    (hhe : isHighEar t_max = false) (hhw : isWrap t_max = false) (hhm : isHighMult t_max = false)
    (h256 : (256 : ℝ) ^ 2 ≤ ∑ e ∈ E_ext_step t_max, G.cost e)
    (hsurv1 : ∃ e ∈ E_ext_step t_max, 0 < G.edgeLoad (σ (t_max + 1)) e)
    (hα_eq : dyadicClass256 (∑ e ∈ E_ext_step t_max, G.cost e) = α)
    (hj₁ : j₀ ≤ j₁ ∧ j₁ ≤ rightHarmonicEnd m ((range m).filter fun s ↦ 0 < c_step s)
      (fun s ↦ dyadicClass256 (c_step s)) α j₀)
    (hj_max : j₀ ≤ j_step t_max ∧
      j_step t_max ≤ rightHarmonicEnd m ((range m).filter fun s ↦ 0 < c_step s)
        (fun s ↦ dyadicClass256 (c_step s)) α j₀)
    (hne : j₁ ≠ j_step t_max) :
    let n := Fintype.card Player
    let Ref := (range m).filter fun s ↦ 0 < c_step s
    let cls := fun s ↦ dyadicClass256 (c_step s)
    let C_ext := ∑ e ∈ E_ext_step t_max, G.cost e
    let K_L := j_step t_max - leftHarmonicStart Ref cls α (j_step t_max)
    let K_R := rightHarmonicEnd m Ref cls α (j_step t_max) - j_step t_max
    let q_L : ℕ → Player := fun t ↦ a (((j_step t_max - 1) - t) % n)
    let q_R : ℕ → Player := fun u ↦ a (((j_step t_max + u) + 1) % n)
    1 ≤ K_L + K_R ∧ K_L + K_R < n ∧
    (∃ s < K_L + K_R, twoWingAnchor q_L q_R K_L s = a (j₁ % n)) ∧
    G.HasPostRelaxationStoppedRootDeletion (r := r) E_opt a
      (σ t_max) (σ (t_max + 1)) (j_step t_max) K_L K_R (M_step t_max) C_ext := by
  intro n Ref cls C_ext K_L K_R q_L q_R
  obtain ⟨hK1, s, hs_lt, hs_eq⟩ :=
    exists_twoWingAnchor_of_mem_rightBall_ne n m Ref cls α a hj₀_le hj₁ hj_max hne
  have hres_max := hres t_max ht_lt hhe hhw hhm h256 hsurv1
  rcases hres_max with ⟨_, _, hK_lt, hdel_fn⟩
  have hK_lt' : K_L + K_R < n := by dsimp only [K_L, K_R, Ref, cls, n]; rw [← hα_eq]; exact hK_lt
  have hdel' : G.HasPostRelaxationStoppedRootDeletion (r := r) E_opt a
      (σ t_max) (σ (t_max + 1)) (j_step t_max) K_L K_R (M_step t_max) C_ext := by
    dsimp only [K_L, K_R, Ref, cls, C_ext]
    rw [← hα_eq]
    exact hdel_fn (by rw [hα_eq]; exact hK1)
  exact ⟨hK1, hK_lt', ⟨s, hs_lt, hs_eq⟩, hdel'⟩

end GameBounds

end StoppedRootHarmonicSymmetry

end ShapleyNetworkGame

end TruthMines.ShapleyNetworkDesignPoS
