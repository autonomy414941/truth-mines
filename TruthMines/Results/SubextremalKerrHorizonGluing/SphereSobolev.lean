module

public import TruthMines.Results.SubextremalKerrHorizonGluing.SphereAlgebra

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped BoundedContinuousFunction ContDiff Topology

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-! #### 1. Exponential `sphereExp` and Quadratic Taylor Remainder `sphereExpRem` -/

/-- Global exponential `exp_H(u) = ∑_{n=0}^∞ (n!)⁻¹ • u^n` in `SphereH s` (`s ≥ 3`). -/
noncomputable def sphereExp (s : ℕ) (hs : 3 ≤ s) (u : SphereH s) : SphereH s :=
  ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • spherePow s hs u n

/-- Quadratic Taylor remainder `exp_H(u) - 1 - u = ∑_{n=0}^∞ ((n+2)!)⁻¹ • u^{n+2}` in `SphereH s`. -/
noncomputable def sphereExpRem (s : ℕ) (hs : 3 ≤ s) (u : SphereH s) : SphereH s :=
  ∑' n : ℕ, (((n + 2).factorial : ℝ)⁻¹) • spherePow s hs u (n + 2)

lemma sphereExp_term_norm_le {s : ℕ} (hs : 3 ≤ s) (u : SphereH s) :
    ∃ g : ℕ → ℝ, Summable g ∧
      ∀ n : ℕ, ‖((n.factorial : ℝ)⁻¹) • spherePow s hs u n‖ ≤ g n := by
  let B := sphereAlgConst s
  refine ⟨fun n => ‖sphereOneH s‖ / (n.factorial : ℝ) + (B * ‖u‖) ^ n / (n.factorial : ℝ), ?_, ?_⟩
  · have h1 : Summable (fun n : ℕ => ‖sphereOneH s‖ * ((1 : ℝ) ^ n / (n.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial 1).mul_left ‖sphereOneH s‖
    simp only [one_pow, mul_div_assoc', mul_one] at h1
    exact h1.add (Real.summable_pow_div_factorial (B * ‖u‖))
  · intro n
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    cases n with
    | zero =>
      simp [spherePow]
    | succ m =>
      have h1 := norm_spherePow_succ_le hs u m
      have hB1 : 1 ≤ B := one_le_sphereAlgConst s
      have hpow : B ^ m * ‖u‖ ^ (m + 1) ≤ (B * ‖u‖) ^ (m + 1) := by
        rw [mul_pow, pow_succ B]
        exact mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right (pow_nonneg (le_of_lt (sphereAlgConst_pos s)) m) hB1)
          (pow_nonneg (norm_nonneg u) _)
      have hnn : 0 ≤ ‖sphereOneH s‖ / ((m + 1).factorial : ℝ) := by positivity
      calc ((m + 1).factorial : ℝ)⁻¹ * ‖spherePow s hs u (m + 1)‖
          ≤ ((m + 1).factorial : ℝ)⁻¹ * (B * ‖u‖) ^ (m + 1) :=
            mul_le_mul_of_nonneg_left (h1.trans hpow) (by positivity)
        _ = (B * ‖u‖) ^ (m + 1) / ((m + 1).factorial : ℝ) := by rw [div_eq_inv_mul]
        _ ≤ ‖sphereOneH s‖ / ((m + 1).factorial : ℝ) +
              (B * ‖u‖) ^ (m + 1) / ((m + 1).factorial : ℝ) := by linarith

theorem evalChartH_sphereExp {s : ℕ} (hs : 3 ≤ s) (u : SphereH s) (b : Bool) (p : Pt2) :
    evalChartH s (by omega) (sphereExp s hs u) b p =
      Real.exp (evalChartH s (by omega) u b p) := by
  have hs_nil : ([] : List Bool).length + 2 ≤ s := by simp; omega
  obtain ⟨g, hg_sum, hg_bd⟩ := sphereExp_term_norm_le hs u
  have hbox_case : ∀ (c : Bool) (q : Pt2) (hq : q ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2),
      evalIterPDerivCLM s [] hs_nil c q hq (sphereExp s hs u) =
        Real.exp (evalIterPDerivCLM s [] hs_nil c q hq u) := by
    intro c q hq
    unfold sphereExp
    rw [banach_map_tsum hg_sum hg_bd (evalIterPDerivCLM s [] hs_nil c q hq),
        Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    congr 1; ext n
    rw [map_smul, smul_eq_mul, ← evalChartH_eq_box s _ _ c hq,
        evalChartH_spherePow hs u n c q, evalChartH_eq_box s _ u c hq, div_eq_inv_mul]
  unfold evalChartH
  split_ifs with hp
  · exact hbox_case b p hp
  · exact hbox_case (!b) (stereoTransition2 p) _

theorem sphereExp_eq_one_add_add_rem {s : ℕ} (hs : 3 ≤ s) (u : SphereH s) :
    sphereExp s hs u = sphereOneH s + u + sphereExpRem s hs u := by
  obtain ⟨g, hg_sum, hg_bd⟩ := sphereExp_term_norm_le hs u
  have hsum : Summable (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • spherePow s hs u n) :=
    Summable.of_norm_bounded hg_sum hg_bd
  unfold sphereExp sphereExpRem
  rw [hsum.tsum_eq_zero_add, (summable_nat_add_iff 1).mpr hsum |>.tsum_eq_zero_add]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, spherePow,
    zero_add, Nat.factorial_one, sphereMulCLM_one_right]
  abel

theorem norm_sphereExpRem_sub_le {s : ℕ} (hs : 3 ≤ s) {u v : SphereH s} {R : ℝ}
    (hR : 0 ≤ R) (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    ‖sphereExpRem s hs u - sphereExpRem s hs v‖ ≤
      sphereAlgConst s * Real.exp (sphereAlgConst s * R) *
        (‖u‖ + ‖v‖) * ‖u - v‖ := by
  let B := sphereAlgConst s
  obtain ⟨gu, hgu_sum, hgu_bd⟩ := sphereExp_term_norm_le hs u
  obtain ⟨gv, hgv_sum, hgv_bd⟩ := sphereExp_term_norm_le hs v
  have hgu2 : Summable (fun n : ℕ => gu (n + 2)) := (summable_nat_add_iff 2).mpr hgu_sum
  have hgv2 : Summable (fun n : ℕ => gv (n + 2)) := (summable_nat_add_iff 2).mpr hgv_sum
  unfold sphereExpRem
  rw [banach_tsum_sub hgu2 (fun n => hgu_bd (n + 2)) hgv2 (fun n => hgv_bd (n + 2))]
  let maj : ℕ → ℝ := fun n =>
    (B * (‖u‖ + ‖v‖) * ‖u - v‖) * ((B * R) ^ n / (n.factorial : ℝ))
  have hmaj_sum : Summable maj :=
    (Real.summable_pow_div_factorial (B * R)).mul_left (B * (‖u‖ + ‖v‖) * ‖u - v‖)
  have hterm : ∀ n : ℕ,
      ‖(((n + 2).factorial : ℝ)⁻¹) • spherePow s hs u (n + 2) -
       (((n + 2).factorial : ℝ)⁻¹) • spherePow s hs v (n + 2)‖ ≤ maj n := by
    intro n
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hpow := norm_spherePow_add_two_sub_le hs hR hu hv n
    have hfac : (((n + 2).factorial : ℝ)⁻¹) * ((n : ℝ) + 2) ≤ (n.factorial : ℝ)⁻¹ := by
      have h1 : ((n + 2).factorial : ℝ) = ((n : ℝ) + 2) * ((n : ℝ) + 1) * (n.factorial : ℝ) := by
        rw [Nat.factorial_succ (n + 1), Nat.factorial_succ n]
        push_cast; ring
      have hn2_pos : 0 < (n : ℝ) + 2 := by positivity
      have hn1_ge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hfac_pos : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
      rw [h1, _root_.mul_inv_rev, _root_.mul_inv_rev]
      calc (n.factorial : ℝ)⁻¹ * (((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 2)⁻¹) * ((n : ℝ) + 2)
          = (n.factorial : ℝ)⁻¹ * ((n : ℝ) + 1)⁻¹ := by
            field_simp [ne_of_gt hn2_pos]
        _ ≤ (n.factorial : ℝ)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hn1_ge1) (by positivity)
        _ = (n.factorial : ℝ)⁻¹ := mul_one _
    calc (((n + 2).factorial : ℝ)⁻¹) * ‖spherePow s hs u (n + 2) - spherePow s hs v (n + 2)‖
        ≤ (((n + 2).factorial : ℝ)⁻¹) *
            (((n : ℝ) + 2) * B ^ (n + 1) * R ^ n * (‖u‖ + ‖v‖) * ‖u - v‖) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = ((((n + 2).factorial : ℝ)⁻¹) * ((n : ℝ) + 2)) *
            (B * (B * R) ^ n * (‖u‖ + ‖v‖) * ‖u - v‖) := by
          rw [pow_succ', mul_pow]; ring
      _ ≤ (n.factorial : ℝ)⁻¹ * (B * (B * R) ^ n * (‖u‖ + ‖v‖) * ‖u - v‖) :=
          mul_le_mul_of_nonneg_right hfac
            (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt (sphereAlgConst_pos s))
              (pow_nonneg (mul_nonneg (le_of_lt (sphereAlgConst_pos s)) hR) n))
              (add_nonneg (norm_nonneg u) (norm_nonneg v))) (norm_nonneg _))
      _ = maj n := by dsimp [maj]; rw [div_eq_inv_mul]; ring
  calc ‖∑' n : ℕ, ((((n + 2).factorial : ℝ)⁻¹) • spherePow s hs u (n + 2) -
          (((n + 2).factorial : ℝ)⁻¹) • spherePow s hs v (n + 2))‖
      ≤ ∑' n : ℕ, maj n := banach_norm_tsum_le hmaj_sum hterm
    _ = (B * (‖u‖ + ‖v‖) * ‖u - v‖) * Real.exp (B * R) := by
        dsimp [maj]
        rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    _ = B * Real.exp (B * R) * (‖u‖ + ‖v‖) * ‖u - v‖ := by ring

/-! #### 2. Reciprocal `sphereInvOneAdd` and Quadratic Taylor Remainder `sphereInvOneAddRem` -/

/-- Radius constant `sphereSmallDenom s ≥ 1` simultaneously controlling the `SphereH s`
Banach-algebra norm and the global `L^∞(S²)` norm. -/
noncomputable def sphereSmallDenom (s : ℕ) : ℝ :=
  max (sphereAlgConst s) sphereSupConst

lemma sphereAlgConst_le_sphereSmallDenom (s : ℕ) :
    sphereAlgConst s ≤ sphereSmallDenom s := le_max_left _ _

lemma sphereSupConst_le_sphereSmallDenom (s : ℕ) :
    sphereSupConst ≤ sphereSmallDenom s := le_max_right _ _

lemma one_le_sphereSmallDenom (s : ℕ) : 1 ≤ sphereSmallDenom s :=
  (one_le_sphereAlgConst s).trans (sphereAlgConst_le_sphereSmallDenom s)

lemma sphereSmallDenom_pos (s : ℕ) : 0 < sphereSmallDenom s :=
  lt_of_lt_of_le zero_lt_one (one_le_sphereSmallDenom s)

/-- Neumann reciprocal `(1_H + u)⁻¹ = ∑_{n=0}^∞ (-1)^n • u^n` in `SphereH s` (`s ≥ 3`). -/
noncomputable def sphereInvOneAdd (s : ℕ) (hs : 3 ≤ s) (u : SphereH s) : SphereH s :=
  ∑' n : ℕ, ((-1 : ℝ) ^ n) • spherePow s hs u n

/-- Quadratic Taylor remainder `(1_H + u)⁻¹ - 1_H + u = u *ₕ u *ₕ (1_H + u)⁻¹` in `SphereH s`. -/
noncomputable def sphereInvOneAddRem (s : ℕ) (hs : 3 ≤ s) (u : SphereH s) : SphereH s :=
  sphereMulCLM s hs (sphereMulCLM s hs u u) (sphereInvOneAdd s hs u)

lemma sphereInvOneAdd_term_norm_le {s : ℕ} (hs : 3 ≤ s) {u : SphereH s}
    (hu : ‖u‖ ≤ 1 / (2 * sphereSmallDenom s)) :
    ∃ g : ℕ → ℝ, Summable g ∧ (∑' n : ℕ, g n = ‖sphereOneH s‖ + 1) ∧
      ∀ n : ℕ, ‖((-1 : ℝ) ^ n) • spherePow s hs u n‖ ≤ g n := by
  let g : ℕ → ℝ := fun n => if n = 0 then ‖sphereOneH s‖ else (1 / 2 : ℝ) ^ n
  have hg_sum : Summable g := by
    refine Summable.of_norm_bounded_eventually_nat summable_geometric_two ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hne : n ≠ 0 := by omega
    simp only [g, hne, ↓reduceIte, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n), le_rfl]
  refine ⟨g, hg_sum, ?_, ?_⟩
  · rw [hg_sum.tsum_eq_zero_add]
    have hshift : (∑' n : ℕ, g (n + 1)) = ∑' n : ℕ, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
      congr 1; ext n
      simp only [g, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, pow_succ']
    rw [hshift, tsum_mul_left, tsum_geometric_two]
    simp [g]
  · intro n
    rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    cases n with
    | zero => simp [g, spherePow]
    | succ m =>
      simp only [g, Nat.succ_ne_zero, ↓reduceIte]
      have hBu : sphereAlgConst s * ‖u‖ ≤ 1 / 2 := by
        have hD := sphereSmallDenom_pos s
        calc sphereAlgConst s * ‖u‖
            ≤ sphereSmallDenom s * (1 / (2 * sphereSmallDenom s)) :=
              mul_le_mul (sphereAlgConst_le_sphereSmallDenom s) hu (norm_nonneg u) (le_of_lt hD)
          _ = 1 / 2 := by field_simp [ne_of_gt hD]
      have h1 := norm_spherePow_succ_le hs u m
      have hB1 : 1 ≤ sphereAlgConst s := one_le_sphereAlgConst s
      calc ‖spherePow s hs u (m + 1)‖
          ≤ (sphereAlgConst s) ^ m * ‖u‖ ^ (m + 1) := h1
        _ ≤ (sphereAlgConst s * ‖u‖) ^ (m + 1) := by
            rw [mul_pow, pow_succ (sphereAlgConst s)]
            exact mul_le_mul_of_nonneg_right
              (le_mul_of_one_le_right (pow_nonneg (le_of_lt (sphereAlgConst_pos s)) m) hB1)
              (pow_nonneg (norm_nonneg u) _)
        _ ≤ (1 / 2 : ℝ) ^ (m + 1) :=
            pow_le_pow_left₀ (mul_nonneg (le_of_lt (sphereAlgConst_pos s)) (norm_nonneg u)) hBu _

lemma norm_sphereInvOneAdd_le {s : ℕ} (hs : 3 ≤ s) {u : SphereH s}
    (hu : ‖u‖ ≤ 1 / (2 * sphereSmallDenom s)) :
    ‖sphereInvOneAdd s hs u‖ ≤ ‖sphereOneH s‖ + 1 := by
  obtain ⟨g, hg_sum, hg_tsum, hg_bd⟩ := sphereInvOneAdd_term_norm_le hs hu
  unfold sphereInvOneAdd
  exact (banach_norm_tsum_le hg_sum hg_bd).trans (le_of_eq hg_tsum)

theorem mul_sphereInvOneAdd {s : ℕ} (hs : 3 ≤ s) {u : SphereH s}
    (hu : ‖u‖ ≤ 1 / (2 * sphereSmallDenom s)) :
    sphereMulCLM s hs (sphereOneH s + u) (sphereInvOneAdd s hs u) = sphereOneH s := by
  obtain ⟨g, hg_sum, _, hg_bd⟩ := sphereInvOneAdd_term_norm_le hs hu
  have hsum : Summable (fun n : ℕ => ((-1 : ℝ) ^ n) • spherePow s hs u n) :=
    Summable.of_norm_bounded hg_sum hg_bd
  unfold sphereInvOneAdd
  rw [sphereMulCLM_add_left, sphereMulCLM_one_left]
  rw [banach_map_tsum hg_sum hg_bd (sphereMulCLM s hs u)]
  conv_lhs => arg 1; rw [hsum.tsum_eq_zero_add]
  have hcancel :
      (∑' n : ℕ, ((-1 : ℝ) ^ (n + 1)) • spherePow s hs u (n + 1)) +
      (∑' n : ℕ, sphereMulCLM s hs u (((-1 : ℝ) ^ n) • spherePow s hs u n)) = 0 := by
    have heq : (fun n : ℕ => sphereMulCLM s hs u (((-1 : ℝ) ^ n) • spherePow s hs u n)) =
        fun n : ℕ => -(((-1 : ℝ) ^ (n + 1)) • spherePow s hs u (n + 1)) := by
      ext n
      rw [map_smul, pow_succ', neg_one_mul, neg_smul, neg_neg]
      rfl
    rw [heq, tsum_neg, add_neg_cancel]
  rw [add_assoc, hcancel, add_zero]
  simp [spherePow]

lemma evalChartH_add {s : ℕ} (hs : 2 ≤ s) (w₁ w₂ : SphereH s) (b : Bool) (p : Pt2) :
    evalChartH s hs (w₁ + w₂) b p = evalChartH s hs w₁ b p + evalChartH s hs w₂ b p := by
  unfold evalChartH
  split_ifs with hp <;> exact map_add _ w₁ w₂

lemma evalChartH_one_add {s : ℕ} (hs : 2 ≤ s) (w : SphereH s) (b : Bool) (p : Pt2) :
    evalChartH s hs (sphereOneH s + w) b p = 1 + evalChartH s hs w b p := by
  rw [evalChartH_add, evalChartH_sphereOneH]

theorem evalChartH_sphereInvOneAdd {s : ℕ} (hs : 3 ≤ s) {u : SphereH s}
    (hu : ‖u‖ ≤ 1 / (2 * sphereSmallDenom s)) (b : Bool) (p : Pt2) :
    evalChartH s (by omega) (sphereInvOneAdd s hs u) b p =
      (1 + evalChartH s (by omega) u b p)⁻¹ := by
  have hmul := congrArg (fun w => evalChartH s (by omega) w b p) (mul_sphereInvOneAdd hs hu)
  rw [evalChartH_sphereMulCLM, evalChartH_one_add (by omega) u b p, evalChartH_sphereOneH] at hmul
  exact eq_inv_of_mul_eq_one_right hmul

theorem sphereInvOneAdd_eq_one_sub_add_rem {s : ℕ} (hs : 3 ≤ s) {u : SphereH s}
    (hu : ‖u‖ ≤ 1 / (2 * sphereSmallDenom s)) :
    sphereInvOneAdd s hs u = sphereOneH s - u + sphereInvOneAddRem s hs u := by
  have h1 := mul_sphereInvOneAdd hs hu
  rw [sphereMulCLM_add_left, sphereMulCLM_one_left] at h1
  have hu_inv : sphereMulCLM s hs u (sphereInvOneAdd s hs u) =
      sphereOneH s - sphereInvOneAdd s hs u := eq_sub_of_add_eq' h1
  unfold sphereInvOneAddRem
  rw [sphereMulCLM_assoc, hu_inv, map_sub, sphereMulCLM_one_right, hu_inv]
  abel

lemma sphereInvOneAdd_sub_eq {s : ℕ} (hs : 3 ≤ s) {u v : SphereH s}
    (hu : ‖u‖ ≤ 1 / (2 * sphereSmallDenom s))
    (hv : ‖v‖ ≤ 1 / (2 * sphereSmallDenom s)) :
    sphereInvOneAdd s hs u - sphereInvOneAdd s hs v =
      -(sphereMulCLM s hs (u - v)
          (sphereMulCLM s hs (sphereInvOneAdd s hs u) (sphereInvOneAdd s hs v))) := by
  let iu := sphereInvOneAdd s hs u
  let iv := sphereInvOneAdd s hs v
  have hu_inv : sphereMulCLM s hs u iu = sphereOneH s - iu := by
    have h1 := mul_sphereInvOneAdd hs hu
    rw [sphereMulCLM_add_left, sphereMulCLM_one_left] at h1
    exact eq_sub_of_add_eq' h1
  have hv_inv : sphereMulCLM s hs v iv = sphereOneH s - iv := by
    have h1 := mul_sphereInvOneAdd hs hv
    rw [sphereMulCLM_add_left, sphereMulCLM_one_left] at h1
    exact eq_sub_of_add_eq' h1
  have h_uiv : sphereMulCLM s hs u (sphereMulCLM s hs iu iv) =
      iv - sphereMulCLM s hs iu iv := by
    rw [← sphereMulCLM_assoc, hu_inv, sphereMulCLM_sub_left, sphereMulCLM_one_left]
  have h_viu : sphereMulCLM s hs v (sphereMulCLM s hs iu iv) =
      iu - sphereMulCLM s hs iu iv := by
    rw [sphereMulCLM_comm hs iu iv, ← sphereMulCLM_assoc, hv_inv,
        sphereMulCLM_sub_left, sphereMulCLM_one_left, sphereMulCLM_comm hs iv iu]
  rw [sphereMulCLM_sub_left, h_uiv, h_viu]
  abel

theorem norm_sphereInvOneAdd_sub_le {s : ℕ} (hs : 3 ≤ s) {u v : SphereH s}
    (hu : ‖u‖ ≤ 1 / (2 * sphereSmallDenom s))
    (hv : ‖v‖ ≤ 1 / (2 * sphereSmallDenom s)) :
    ‖sphereInvOneAdd s hs u - sphereInvOneAdd s hs v‖ ≤
      (sphereAlgConst s) ^ 2 * (‖sphereOneH s‖ + 1) ^ 2 * ‖u - v‖ := by
  let B := sphereAlgConst s
  have hB_pos : 0 < B := sphereAlgConst_pos s
  let iu := sphereInvOneAdd s hs u
  let iv := sphereInvOneAdd s hs v
  have hiu : ‖iu‖ ≤ ‖sphereOneH s‖ + 1 := norm_sphereInvOneAdd_le hs hu
  have hiv : ‖iv‖ ≤ ‖sphereOneH s‖ + 1 := norm_sphereInvOneAdd_le hs hv
  rw [sphereInvOneAdd_sub_eq hs hu hv, norm_neg]
  calc ‖sphereMulCLM s hs (u - v) (sphereMulCLM s hs iu iv)‖
      ≤ B * ‖u - v‖ * ‖sphereMulCLM s hs iu iv‖ := norm_sphereMulCLM_le hs _ _
    _ ≤ B * ‖u - v‖ * (B * ‖iu‖ * ‖iv‖) :=
        mul_le_mul_of_nonneg_left (norm_sphereMulCLM_le hs iu iv)
          (mul_nonneg (le_of_lt hB_pos) (norm_nonneg _))
    _ ≤ B * ‖u - v‖ * (B * (‖sphereOneH s‖ + 1) * (‖sphereOneH s‖ + 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (le_of_lt hB_pos) (norm_nonneg _))
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hiu (le_of_lt hB_pos))
          hiv (norm_nonneg iv) (by positivity)
    _ = B ^ 2 * (‖sphereOneH s‖ + 1) ^ 2 * ‖u - v‖ := by ring

theorem norm_sphereInvOneAddRem_sub_le {s : ℕ} (hs : 3 ≤ s) {u v : SphereH s}
    (hu : ‖u‖ ≤ 1 / (2 * sphereSmallDenom s))
    (hv : ‖v‖ ≤ 1 / (2 * sphereSmallDenom s)) :
    ‖sphereInvOneAddRem s hs u - sphereInvOneAddRem s hs v‖ ≤
      2 * (sphereAlgConst s) ^ 3 * (‖sphereOneH s‖ + 1) ^ 2 *
        (‖u‖ + ‖v‖) * ‖u - v‖ := by
  let B := sphereAlgConst s
  have hB1 : 1 ≤ B := one_le_sphereAlgConst s
  have hB_pos : 0 < B := sphereAlgConst_pos s
  let iu := sphereInvOneAdd s hs u
  let iv := sphereInvOneAdd s hs v
  have hiu : ‖iu‖ ≤ ‖sphereOneH s‖ + 1 := norm_sphereInvOneAdd_le hs hu
  have hsplit :
      sphereInvOneAddRem s hs u - sphereInvOneAddRem s hs v =
        sphereMulCLM s hs (sphereMulCLM s hs (u + v) (u - v)) iu +
        sphereMulCLM s hs (sphereMulCLM s hs v v) (iu - iv) := by
    unfold sphereInvOneAddRem
    have h1 : sphereMulCLM s hs (sphereMulCLM s hs u u) iu -
        sphereMulCLM s hs (sphereMulCLM s hs v v) iv =
        sphereMulCLM s hs (sphereMulCLM s hs u u - sphereMulCLM s hs v v) iu +
        sphereMulCLM s hs (sphereMulCLM s hs v v) (iu - iv) := by
      rw [sphereMulCLM_sub_left, map_sub]
      abel
    rw [h1, sphereMulCLM_sq_sub_sq]
  rw [hsplit]
  have hBv : B * ‖v‖ ≤ 1 / 2 := by
    have hD := sphereSmallDenom_pos s
    calc B * ‖v‖
        ≤ sphereSmallDenom s * (1 / (2 * sphereSmallDenom s)) :=
          mul_le_mul (sphereAlgConst_le_sphereSmallDenom s) hv (norm_nonneg v) (le_of_lt hD)
      _ = 1 / 2 := by field_simp [ne_of_gt hD]
  have hterm1 :
      ‖sphereMulCLM s hs (sphereMulCLM s hs (u + v) (u - v)) iu‖ ≤
        B ^ 3 * (‖sphereOneH s‖ + 1) ^ 2 * (‖u‖ + ‖v‖) * ‖u - v‖ := by
    calc ‖sphereMulCLM s hs (sphereMulCLM s hs (u + v) (u - v)) iu‖
        ≤ B * ‖sphereMulCLM s hs (u + v) (u - v)‖ * ‖iu‖ := norm_sphereMulCLM_le hs _ _
      _ ≤ B * (B * ‖u + v‖ * ‖u - v‖) * (‖sphereOneH s‖ + 1) := by
          refine mul_le_mul
            (mul_le_mul_of_nonneg_left (norm_sphereMulCLM_le hs _ _) (le_of_lt hB_pos))
            hiu (norm_nonneg iu) (by positivity)
      _ ≤ B * (B * (‖u‖ + ‖v‖) * ‖u - v‖) * (‖sphereOneH s‖ + 1) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (norm_add_le u v) (le_of_lt hB_pos))
                (norm_nonneg _))
              (le_of_lt hB_pos))
            (by positivity)
      _ = B ^ 2 * (‖sphereOneH s‖ + 1) * ((‖u‖ + ‖v‖) * ‖u - v‖) := by ring
      _ ≤ (B ^ 2 * B) * ((‖sphereOneH s‖ + 1) * (‖sphereOneH s‖ + 1)) *
            ((‖u‖ + ‖v‖) * ‖u - v‖) := by
          refine mul_le_mul_of_nonneg_right ?_
            (mul_nonneg (add_nonneg (norm_nonneg u) (norm_nonneg v)) (norm_nonneg _))
          refine mul_le_mul
            (le_mul_of_one_le_right (sq_nonneg B) hB1)
            (le_mul_of_one_le_right (by positivity) (by linarith [norm_nonneg (sphereOneH s)]))
            (by positivity) (by positivity)
      _ = B ^ 3 * (‖sphereOneH s‖ + 1) ^ 2 * (‖u‖ + ‖v‖) * ‖u - v‖ := by ring
  have hterm2 :
      ‖sphereMulCLM s hs (sphereMulCLM s hs v v) (iu - iv)‖ ≤
        B ^ 3 * (‖sphereOneH s‖ + 1) ^ 2 * (‖u‖ + ‖v‖) * ‖u - v‖ := by
    have hiv_diff := norm_sphereInvOneAdd_sub_le hs hu hv
    calc ‖sphereMulCLM s hs (sphereMulCLM s hs v v) (iu - iv)‖
        ≤ B * ‖sphereMulCLM s hs v v‖ * ‖iu - iv‖ := norm_sphereMulCLM_le hs _ _
      _ ≤ B * (B * ‖v‖ * ‖v‖) * (B ^ 2 * (‖sphereOneH s‖ + 1) ^ 2 * ‖u - v‖) := by
          refine mul_le_mul
            (mul_le_mul_of_nonneg_left (norm_sphereMulCLM_le hs v v) (le_of_lt hB_pos))
            hiv_diff (norm_nonneg _) (by positivity)
      _ = (B * ‖v‖) * ‖v‖ * (B ^ 3 * (‖sphereOneH s‖ + 1) ^ 2 * ‖u - v‖) := by ring
      _ ≤ 1 * (‖u‖ + ‖v‖) * (B ^ 3 * (‖sphereOneH s‖ + 1) ^ 2 * ‖u - v‖) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul (by linarith) (by linarith [norm_nonneg u])
            (norm_nonneg v) zero_le_one
      _ = B ^ 3 * (‖sphereOneH s‖ + 1) ^ 2 * (‖u‖ + ‖v‖) * ‖u - v‖ := by ring
  calc ‖sphereMulCLM s hs (sphereMulCLM s hs (u + v) (u - v)) iu +
        sphereMulCLM s hs (sphereMulCLM s hs v v) (iu - iv)‖
      ≤ ‖sphereMulCLM s hs (sphereMulCLM s hs (u + v) (u - v)) iu‖ +
        ‖sphereMulCLM s hs (sphereMulCLM s hs v v) (iu - iv)‖ := norm_add_le _ _
    _ ≤ B ^ 3 * (‖sphereOneH s‖ + 1) ^ 2 * (‖u‖ + ‖v‖) * ‖u - v‖ +
        B ^ 3 * (‖sphereOneH s‖ + 1) ^ 2 * (‖u‖ + ‖v‖) * ‖u - v‖ :=
        add_le_add hterm1 hterm2
    _ = 2 * B ^ 3 * (‖sphereOneH s‖ + 1) ^ 2 * (‖u‖ + ‖v‖) * ‖u - v‖ := by ring

/-! #### 3. Square Root `sphereSqrtOneAdd` and Quadratic Taylor Remainder `sphereSqrtOneAddRem` -/

lemma exists_sphereSqrtZ {s : ℕ} (hs : 3 ≤ s) {u : SphereH s}
    (hu : ‖u‖ ≤ 1 / (8 * (sphereSmallDenom s) ^ 2)) :
    ∃ z : SphereH s, ‖z‖ ≤ ‖u‖ ∧
      (1 / 2 : ℝ) • (u - sphereMulCLM s hs z z) = z := by
  let T : SphereH s → SphereH s := fun z => (1 / 2 : ℝ) • (u - sphereMulCLM s hs z z)
  have h0 : ‖T 0‖ ≤ ((1 / 2 : ℝ) * ‖u‖) := by
    dsimp [T]
    rw [map_zero, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  have hdiv : ((1 / 2 : ℝ) * ‖u‖) / (1 - (1 / 2 : ℝ)) = ‖u‖ := by ring
  have hBu : sphereAlgConst s * ‖u‖ ≤ 1 / 8 := by
    have hD1 : 1 ≤ sphereSmallDenom s := one_le_sphereSmallDenom s
    have hD_pos : 0 < sphereSmallDenom s := sphereSmallDenom_pos s
    calc sphereAlgConst s * ‖u‖
        ≤ sphereSmallDenom s * (1 / (8 * (sphereSmallDenom s) ^ 2)) :=
          mul_le_mul (sphereAlgConst_le_sphereSmallDenom s) hu (norm_nonneg u) (le_of_lt hD_pos)
      _ = 1 / (8 * sphereSmallDenom s) := by field_simp [ne_of_gt hD_pos]
      _ ≤ 1 / (8 * 1) :=
          one_div_le_one_div_of_le (by norm_num) (by linarith)
      _ = 1 / 8 := by norm_num
  have hlip : ∀ x y : SphereH s,
      ‖x‖ ≤ ((1 / 2 : ℝ) * ‖u‖) / (1 - (1 / 2 : ℝ)) →
      ‖y‖ ≤ ((1 / 2 : ℝ) * ‖u‖) / (1 - (1 / 2 : ℝ)) →
      ‖T x - T y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
    intro x y hx hy
    rw [hdiv] at hx hy
    have hdiff : T x - T y =
        (-(1 / 2 : ℝ)) • sphereMulCLM s hs (x + y) (x - y) := by
      dsimp [T]
      rw [← sphereMulCLM_sq_sub_sq]
      module
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num)]
    calc (1 / 2 : ℝ) * ‖sphereMulCLM s hs (x + y) (x - y)‖
        ≤ (1 / 2 : ℝ) * (sphereAlgConst s * ‖x + y‖ * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (norm_sphereMulCLM_le hs _ _) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * (sphereAlgConst s * (2 * ‖u‖) * ‖x - y‖) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left ((norm_add_le x y).trans (by linarith))
                (le_of_lt (sphereAlgConst_pos s)))
              (norm_nonneg _))
            (by norm_num)
      _ = (sphereAlgConst s * ‖u‖) * ‖x - y‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  obtain ⟨z, hz_norm, hz_fp⟩ :=
    banach_fixed_point_of_iter T (C := (1 / 2 : ℝ) * ‖u‖) (r := 1 / 2)
      (by norm_num) (by norm_num) h0 hlip
  rw [hdiv] at hz_norm
  exact ⟨z, hz_norm, hz_fp⟩

/-- Contraction fixed point `z(u) ∈ SphereH s` solving `2 z + z² = u` for small `u`. -/
noncomputable def sphereSqrtZ (s : ℕ) (hs : 3 ≤ s) (u : SphereH s) : SphereH s :=
  by
    classical
    exact if hu : ‖u‖ ≤ 1 / (8 * (sphereSmallDenom s) ^ 2) then
      (exists_sphereSqrtZ hs hu).choose
    else 0

/-- Banach-algebra square root `√(1_H + u) = 1_H + z(u)` in `SphereH s` (`s ≥ 3`). -/
noncomputable def sphereSqrtOneAdd (s : ℕ) (hs : 3 ≤ s) (u : SphereH s) : SphereH s :=
  sphereOneH s + sphereSqrtZ s hs u

/-- Quadratic Taylor remainder `√(1_H + u) - 1_H - (1/2) u = -(1/2) z(u)²` in `SphereH s`. -/
noncomputable def sphereSqrtOneAddRem (s : ℕ) (hs : 3 ≤ s) (u : SphereH s) : SphereH s :=
  (-(1 / 2 : ℝ)) • sphereMulCLM s hs (sphereSqrtZ s hs u) (sphereSqrtZ s hs u)

lemma sphereSqrtZ_spec {s : ℕ} (hs : 3 ≤ s) {u : SphereH s}
    (hu : ‖u‖ ≤ 1 / (8 * (sphereSmallDenom s) ^ 2)) :
    ‖sphereSqrtZ s hs u‖ ≤ ‖u‖ ∧
      (1 / 2 : ℝ) • (u - sphereMulCLM s hs (sphereSqrtZ s hs u) (sphereSqrtZ s hs u)) =
        sphereSqrtZ s hs u := by
  unfold sphereSqrtZ
  simp only [hu, ↓reduceDIte]
  exact (exists_sphereSqrtZ hs hu).choose_spec

theorem mul_self_sphereSqrtOneAdd {s : ℕ} (hs : 3 ≤ s) {u : SphereH s}
    (hu : ‖u‖ ≤ 1 / (8 * (sphereSmallDenom s) ^ 2)) :
    sphereMulCLM s hs (sphereSqrtOneAdd s hs u) (sphereSqrtOneAdd s hs u) =
      sphereOneH s + u := by
  have hz := (sphereSqrtZ_spec hs hu).2
  unfold sphereSqrtOneAdd
  rw [map_add, sphereMulCLM_add_left, sphereMulCLM_add_left,
      sphereMulCLM_one_left, sphereMulCLM_one_left, sphereMulCLM_one_right]
  have h2z : (2 : ℝ) • sphereSqrtZ s hs u +
      sphereMulCLM s hs (sphereSqrtZ s hs u) (sphereSqrtZ s hs u) = u := by
    have h1 := congrArg ((2 : ℝ) • ·) hz
    simp only [smul_smul] at h1
    norm_num at h1
    rw [← h1]
    abel
  have hlin : sphereOneH s + sphereSqrtZ s hs u +
      (sphereSqrtZ s hs u + sphereMulCLM s hs (sphereSqrtZ s hs u) (sphereSqrtZ s hs u)) =
      sphereOneH s + ((2 : ℝ) • sphereSqrtZ s hs u +
        sphereMulCLM s hs (sphereSqrtZ s hs u) (sphereSqrtZ s hs u)) := by
    module
  rw [hlin, h2z]

theorem sphereSqrtOneAdd_eq_one_add_half_add_rem {s : ℕ} (hs : 3 ≤ s) {u : SphereH s}
    (hu : ‖u‖ ≤ 1 / (8 * (sphereSmallDenom s) ^ 2)) :
    sphereSqrtOneAdd s hs u =
      sphereOneH s + (1 / 2 : ℝ) • u + sphereSqrtOneAddRem s hs u := by
  have hz := (sphereSqrtZ_spec hs hu).2
  conv_lhs => unfold sphereSqrtOneAdd; rw [← hz]
  unfold sphereSqrtOneAddRem
  module

theorem evalChartH_sphereSqrtOneAdd {s : ℕ} (hs : 3 ≤ s) {u : SphereH s}
    (hu : ‖u‖ ≤ 1 / (8 * (sphereSmallDenom s) ^ 2)) (b : Bool) (p : Pt2) :
    evalChartH s (by omega) (sphereSqrtOneAdd s hs u) b p =
      Real.sqrt (1 + evalChartH s (by omega) u b p) := by
  have hmul := congrArg (fun w => evalChartH s (by omega) w b p) (mul_self_sphereSqrtOneAdd hs hu)
  rw [evalChartH_sphereMulCLM, ← sq, evalChartH_one_add (by omega) u b p] at hmul
  have hz_norm := (sphereSqrtZ_spec hs hu).1
  have habs_z : |evalChartH s (by omega) (sphereSqrtZ s hs u) b p| ≤ 1 / 8 := by
    have hD1 : 1 ≤ sphereSmallDenom s := one_le_sphereSmallDenom s
    have hD_pos : 0 < sphereSmallDenom s := sphereSmallDenom_pos s
    calc |evalChartH s (by omega) (sphereSqrtZ s hs u) b p|
        ≤ sphereSupConst * ‖sphereSqrtZ s hs u‖ :=
          abs_evalChartH_le_sphereSupConst (by omega) _ b p
      _ ≤ sphereSmallDenom s * (1 / (8 * (sphereSmallDenom s) ^ 2)) :=
          mul_le_mul (sphereSupConst_le_sphereSmallDenom s) (hz_norm.trans hu)
            (norm_nonneg _) (le_of_lt hD_pos)
      _ = 1 / (8 * sphereSmallDenom s) := by field_simp [ne_of_gt hD_pos]
      _ ≤ 1 / (8 * 1) := one_div_le_one_div_of_le (by norm_num) (by linarith)
      _ = 1 / 8 := by norm_num
  have hnonneg : 0 ≤ evalChartH s (by omega) (sphereSqrtOneAdd s hs u) b p := by
    unfold sphereSqrtOneAdd
    rw [evalChartH_one_add (by omega) _ b p]
    linarith [(abs_le.mp habs_z).1]
  rw [← hmul, Real.sqrt_sq hnonneg]

theorem norm_sphereSqrtOneAddRem_sub_le {s : ℕ} (hs : 3 ≤ s) {u v : SphereH s}
    (hu : ‖u‖ ≤ 1 / (8 * (sphereSmallDenom s) ^ 2))
    (hv : ‖v‖ ≤ 1 / (8 * (sphereSmallDenom s) ^ 2)) :
    ‖sphereSqrtOneAddRem s hs u - sphereSqrtOneAddRem s hs v‖ ≤
      sphereAlgConst s * (‖u‖ + ‖v‖) * ‖u - v‖ := by
  let B := sphereAlgConst s
  have hB_pos : 0 < B := sphereAlgConst_pos s
  let zu := sphereSqrtZ s hs u
  let zv := sphereSqrtZ s hs v
  obtain ⟨hzu_norm, hzu_eq⟩ := sphereSqrtZ_spec hs hu
  obtain ⟨hzv_norm, hzv_eq⟩ := sphereSqrtZ_spec hs hv
  have hB_uv : B * (‖u‖ + ‖v‖) ≤ 1 / 4 := by
    have hD1 : 1 ≤ sphereSmallDenom s := one_le_sphereSmallDenom s
    have hD_pos : 0 < sphereSmallDenom s := sphereSmallDenom_pos s
    calc B * (‖u‖ + ‖v‖)
        ≤ sphereSmallDenom s * (2 * (1 / (8 * (sphereSmallDenom s) ^ 2))) :=
          mul_le_mul (sphereAlgConst_le_sphereSmallDenom s) (by linarith)
            (add_nonneg (norm_nonneg u) (norm_nonneg v)) (le_of_lt hD_pos)
      _ = 1 / (4 * sphereSmallDenom s) := by field_simp [ne_of_gt hD_pos]; ring
      _ ≤ 1 / (4 * 1) := one_div_le_one_div_of_le (by norm_num) (by linarith)
      _ = 1 / 4 := by norm_num
  have hz_diff_eq :
      zu - zv = (1 / 2 : ℝ) • ((u - v) - sphereMulCLM s hs (zu + zv) (zu - zv)) := by
    have hlhs : zu - zv =
        (1 / 2 : ℝ) • (u - sphereMulCLM s hs zu zu) -
        (1 / 2 : ℝ) • (v - sphereMulCLM s hs zv zv) := by
      dsimp [zu, zv]
      exact congrArg₂ (· - ·) hzu_eq.symm hzv_eq.symm
    conv_lhs => rw [hlhs]
    rw [← sphereMulCLM_sq_sub_sq]
    module
  have hz_diff_le : ‖zu - zv‖ ≤ ‖u - v‖ := by
    have h1 : ‖zu - zv‖ ≤ (1 / 2 : ℝ) * ‖u - v‖ + (1 / 8 : ℝ) * ‖zu - zv‖ := by
      conv_lhs => rw [hz_diff_eq]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
      have hsub_le : ‖(u - v) - sphereMulCLM s hs (zu + zv) (zu - zv)‖ ≤
          ‖u - v‖ + B * (‖u‖ + ‖v‖) * ‖zu - zv‖ := by
        calc ‖(u - v) - sphereMulCLM s hs (zu + zv) (zu - zv)‖
            ≤ ‖u - v‖ + ‖sphereMulCLM s hs (zu + zv) (zu - zv)‖ := norm_sub_le _ _
          _ ≤ ‖u - v‖ + B * ‖zu + zv‖ * ‖zu - zv‖ :=
              add_le_add le_rfl (norm_sphereMulCLM_le hs _ _)
          _ ≤ ‖u - v‖ + B * (‖u‖ + ‖v‖) * ‖zu - zv‖ := by
              refine add_le_add le_rfl
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left
                    ((norm_add_le zu zv).trans (add_le_add hzu_norm hzv_norm))
                    (le_of_lt hB_pos))
                  (norm_nonneg _))
      have hmul_quarter : B * (‖u‖ + ‖v‖) * ‖zu - zv‖ ≤ (1 / 4 : ℝ) * ‖zu - zv‖ :=
        mul_le_mul_of_nonneg_right hB_uv (norm_nonneg _)
      linarith
    linarith [norm_nonneg (u - v)]
  have hrem_eq :
      sphereSqrtOneAddRem s hs u - sphereSqrtOneAddRem s hs v =
        (-(1 / 2 : ℝ)) • sphereMulCLM s hs (zu + zv) (zu - zv) := by
    change (-(1 / 2 : ℝ)) • sphereMulCLM s hs zu zu -
        (-(1 / 2 : ℝ)) • sphereMulCLM s hs zv zv = _
    rw [← sphereMulCLM_sq_sub_sq]
    module
  rw [hrem_eq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num)]
  calc (1 / 2 : ℝ) * ‖sphereMulCLM s hs (zu + zv) (zu - zv)‖
      ≤ (1 / 2 : ℝ) * (B * ‖zu + zv‖ * ‖zu - zv‖) :=
        mul_le_mul_of_nonneg_left (norm_sphereMulCLM_le hs _ _) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * (B * (‖u‖ + ‖v‖) * ‖u - v‖) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul
            (mul_le_mul_of_nonneg_left
              ((norm_add_le zu zv).trans (add_le_add hzu_norm hzv_norm))
              (le_of_lt hB_pos))
            hz_diff_le (norm_nonneg _)
            (mul_nonneg (le_of_lt hB_pos) (add_nonneg (norm_nonneg u) (norm_nonneg v))))
          (by norm_num)
    _ ≤ B * (‖u‖ + ‖v‖) * ‖u - v‖ := by
        nlinarith [mul_nonneg (mul_nonneg (le_of_lt hB_pos)
          (add_nonneg (norm_nonneg u) (norm_nonneg v))) (norm_nonneg (u - v))]

end TruthMines.SubextremalKerrHorizonGluing
