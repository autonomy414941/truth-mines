module

public import TruthMines.Results.DegenerateErgoregionKillingExtension.ErgoregionMaximalReach4

/-!
# Linear charts and positive local reach for maximal Killing extensions
-/

@[expose] public section

noncomputable section

open Filter Finset Function Matrix Metric Set Topology
open scoped ContDiff

namespace TruthMines.DegenerateErgoregionKillingExtension

open RotatingDegenerateVacuumExterior4

/-! ### 1. Linear-chart frontier invariance and Radu Lemma 4.3 (positive local Euclidean reach) -/

/-- Homeomorphism `x ↦ q₀ + L *ᵥ x` on `ℝ³` associated to an invertible `3 × 3` matrix `L`. -/
def linearChartHomeomorph3 (q₀ : Vec3) (L : Matrix (Fin 3) (Fin 3) ℝ) (hL : IsUnit L.det) :
    Vec3 ≃ₜ Vec3 where
  toFun x := q₀ + L.mulVec x
  invFun y := L⁻¹.mulVec (y - q₀)
  left_inv x := by
    simp only [add_sub_cancel_left, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul L hL,
      Matrix.one_mulVec]
  right_inv y := by
    simp only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv L hL, Matrix.one_mulVec,
      add_sub_cancel]
  continuous_toFun :=
    continuous_const.add (continuous_pi fun i => by
      have hfn : (fun x : Vec3 => (L.mulVec x) i) =
          fun x : Vec3 => ∑ j : Fin 3, L i j * x j := by
        ext x; simp [Matrix.mulVec, dotProduct]
      rw [hfn]
      exact continuous_finsetSum univ fun j _ => continuous_const.mul (continuous_apply j))
  continuous_invFun :=
    continuous_pi fun i => by
      have hfn : (fun y : Vec3 => (L⁻¹.mulVec (y - q₀)) i) =
          fun y : Vec3 => ∑ j : Fin 3, L⁻¹ i j * (y j - q₀ j) := by
        ext y; simp [Matrix.mulVec, dotProduct]
      rw [hfn]
      exact continuous_finsetSum univ fun j _ =>
        continuous_const.mul ((continuous_apply j).sub continuous_const)

lemma mem_frontier_linearChart_iff
    {H : Set Vec3} {q₀ : Vec3} {L : Matrix (Fin 3) (Fin 3) ℝ} (hL : IsUnit L.det) (x : Vec3) :
    x ∈ frontier {y : Vec3 | q₀ + L.mulVec y ∈ H} ↔ q₀ + L.mulVec x ∈ frontier H := by
  let e := linearChartHomeomorph3 q₀ L hL
  change x ∈ frontier (e ⁻¹' H) ↔ e x ∈ frontier H
  rw [← e.preimage_frontier H]
  rfl

/-- `2D` Minkowski-orthogonal spacelike coercion `(4.22)`: if `V_p : Vec3` satisfies
`-(V_p 0)^2 + (V_p 1)^2 + (V_p 2)^2 ≤ -7 / 8` and `euclidSqFin 3 V_p ≤ C₁ ^ 2` (`1 ≤ C₁`),
then `1 / 2 ≤ euclidSqFin 3 V_p` and every Euclidean-orthogonal vector `w` (`euclidDot3 w V_p = 0`)
satisfies `-(w 0)^2 + (w 1)^2 + (w 2)^2 ≥ (1 / (4 * C₁ ^ 2)) * euclidSqFin 3 w`. -/
lemma minkowski3_spacelike_of_euclid_orth_timelike
    {C₁ : ℝ} (_hC₁ : 1 ≤ C₁) {V_p : Vec3}
    (hV_eta : quadForm3 (Matrix.diagonal ![-1, 1, 1]) V_p ≤ -7 / 8)
    (hV_sq : euclidSqFin 3 V_p ≤ C₁ ^ 2) :
    (1 / 2 : ℝ) ≤ euclidSqFin 3 V_p ∧
    ∀ w : Vec3, euclidDot3 w V_p = 0 →
      (1 / (4 * C₁ ^ 2)) * euclidSqFin 3 w ≤
        quadForm3 (Matrix.diagonal ![-1, 1, 1]) w := by
  have hV_eta_exp :
      quadForm3 (Matrix.diagonal ![-1, 1, 1]) V_p =
        -(V_p 0) ^ 2 + (V_p 1) ^ 2 + (V_p 2) ^ 2 := by
    unfold quadForm3 bilinForm3
    simp only [Fin.sum_univ_three, Matrix.diagonal_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Fin.isValue, Fin.reduceEq, ↓reduceIte]
    ring
  rw [hV_eta_exp] at hV_eta
  have hV0_ge : (7 / 8 : ℝ) + ((V_p 1) ^ 2 + (V_p 2) ^ 2) ≤ (V_p 0) ^ 2 := by linarith
  have hV0_pos : (0 : ℝ) < (V_p 0) ^ 2 := by
    have : 0 ≤ (V_p 1) ^ 2 + (V_p 2) ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith
  have hV_sq_exp : euclidSqFin 3 V_p = (V_p 0) ^ 2 + (V_p 1) ^ 2 + (V_p 2) ^ 2 := by
    unfold euclidSqFin; simp only [Fin.sum_univ_three]
  have hV_half : (1 / 2 : ℝ) ≤ euclidSqFin 3 V_p := by
    rw [hV_sq_exp]
    have : 0 ≤ (V_p 1) ^ 2 + (V_p 2) ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith
  refine ⟨hV_half, fun w hw_orth => ?_⟩
  have hw_eta_exp :
      quadForm3 (Matrix.diagonal ![-1, 1, 1]) w =
        -(w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 := by
    unfold quadForm3 bilinForm3
    simp only [Fin.sum_univ_three, Matrix.diagonal_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Fin.isValue, Fin.reduceEq, ↓reduceIte]
    ring
  have hw_sq_exp : euclidSqFin 3 w = (w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 := by
    unfold euclidSqFin; simp only [Fin.sum_univ_three]
  have hw0_eq : w 0 * V_p 0 = -(w 1 * V_p 1 + w 2 * V_p 2) := by
    unfold euclidDot3 at hw_orth
    simp only [Fin.sum_univ_three] at hw_orth
    linarith
  have hcs2 : (w 0) ^ 2 * (V_p 0) ^ 2 ≤
      ((w 1) ^ 2 + (w 2) ^ 2) * ((V_p 1) ^ 2 + (V_p 2) ^ 2) := by
    have hsq : (w 0) ^ 2 * (V_p 0) ^ 2 = (w 1 * V_p 1 + w 2 * V_p 2) ^ 2 := by
      calc (w 0) ^ 2 * (V_p 0) ^ 2 = (w 0 * V_p 0) ^ 2 := by ring
        _ = (-(w 1 * V_p 1 + w 2 * V_p 2)) ^ 2 := by rw [hw0_eq]
        _ = (w 1 * V_p 1 + w 2 * V_p 2) ^ 2 := by ring
    rw [hsq]
    nlinarith [sq_nonneg (w 1 * V_p 2 - w 2 * V_p 1)]
  have hw0_le_perp : (w 0) ^ 2 ≤ (w 1) ^ 2 + (w 2) ^ 2 := by
    have h1 : (w 0) ^ 2 * (V_p 0) ^ 2 ≤ ((w 1) ^ 2 + (w 2) ^ 2) * (V_p 0) ^ 2 :=
      hcs2.trans (mul_le_mul_of_nonneg_left (by linarith [hV0_ge])
        (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    exact le_of_mul_le_mul_right h1 hV0_pos
  have hw_sq_le2 : euclidSqFin 3 w ≤ 2 * ((w 1) ^ 2 + (w 2) ^ 2) := by
    rw [hw_sq_exp]; linarith
  have heta_mul : (7 / 8 : ℝ) * ((w 1) ^ 2 + (w 2) ^ 2) ≤
      (V_p 0) ^ 2 * quadForm3 (Matrix.diagonal ![-1, 1, 1]) w := by
    rw [hw_eta_exp]
    have h1 : ((V_p 0) ^ 2 - ((V_p 1) ^ 2 + (V_p 2) ^ 2)) * ((w 1) ^ 2 + (w 2) ^ 2) ≤
        (V_p 0) ^ 2 * (-(w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2) := by
      nlinarith [hcs2]
    have h2 : (7 / 8 : ℝ) * ((w 1) ^ 2 + (w 2) ^ 2) ≤
        ((V_p 0) ^ 2 - ((V_p 1) ^ 2 + (V_p 2) ^ 2)) * ((w 1) ^ 2 + (w 2) ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith [hV0_ge]) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    exact h2.trans h1
  have heta_nn : 0 ≤ quadForm3 (Matrix.diagonal ![-1, 1, 1]) w := by
    rw [hw_eta_exp]; linarith [hw0_le_perp]
  have hV0_le_C : (V_p 0) ^ 2 ≤ C₁ ^ 2 := by
    rw [hV_sq_exp] at hV_sq
    have : 0 ≤ (V_p 1) ^ 2 + (V_p 2) ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith
  have hC_mul : (7 / 16 : ℝ) * euclidSqFin 3 w ≤
      C₁ ^ 2 * quadForm3 (Matrix.diagonal ![-1, 1, 1]) w := by
    have h1 : (7 / 16 : ℝ) * euclidSqFin 3 w ≤ (7 / 8 : ℝ) * ((w 1) ^ 2 + (w 2) ^ 2) := by
      linarith [hw_sq_le2]
    have h2 : (V_p 0) ^ 2 * quadForm3 (Matrix.diagonal ![-1, 1, 1]) w ≤
        C₁ ^ 2 * quadForm3 (Matrix.diagonal ![-1, 1, 1]) w :=
      mul_le_mul_of_nonneg_right hV0_le_C heta_nn
    exact (h1.trans heta_mul).trans h2
  have h4C_pos : 0 < 4 * C₁ ^ 2 := by linarith only [hV0_pos, hV0_le_C]
  rw [div_mul_eq_mul_div, div_le_iff₀ h4C_pos]
  nlinarith only [euclidSqFin_nonneg 3 w, hC_mul]

private lemma mul_lt_of_le_div_of_lt_two {R R₀ A B : ℝ}
    (hR : R < 2 * R₀) (hA : 0 < A) (hR₀ : R₀ ≤ B / A) :
    A * R < 2 * B := by
  have h1 : R₀ * A ≤ B := (le_div_iff₀ hA).mp hR₀
  have h2 : R * A < 2 * R₀ * A := mul_lt_mul_of_pos_right hR hA
  linarith only [h1, h2]

private lemma exists_reach_scale_constants
    {ε₀ r₀ C₁ L_h C_bvp C_lift : ℝ}
    (hε₀ : 0 < ε₀) (hr₀ : 0 < r₀) (hC₁ : 1 ≤ C₁) (hL_h : 1 ≤ L_h)
    (hC_bvp : 1 ≤ C_bvp) (hC_lift : 1 ≤ C_lift) :
    ∃ (c₀ M K_err K_Δ K_vel K_mid R₀ : ℝ),
      0 < c₀ ∧ 3 ≤ M ∧ 0 < K_err ∧ 2 ≤ K_Δ ∧ 0 < K_vel ∧ 0 < K_mid ∧
      0 < R₀ ∧ 4 * R₀ < r₀ ∧
      ((1 / (4 * C₁ ^ 2) : ℝ) - 1 / (8 * C₁ ^ 2) = 2 * c₀) ∧
      (K_err = 6 * C₁ * M + 12 * C₁ ^ 2 * M ^ 2) ∧
      (K_Δ = 2 * M * C₁ + 2) ∧
      (K_vel = K_err + C_bvp * K_Δ ^ 2) ∧
      (K_mid = 3 * C₁ * M + 6 * C₁ ^ 2 * M ^ 2 + C_bvp * K_Δ ^ 2) ∧
      (L_h + 4 * L_h * C₁ * M - 4 * M ^ 2 ≤ -2) ∧
      (∀ R : ℝ, 0 < R → R < 2 * R₀ →
        (12 * C₁ ^ 2 * R ≤ 1 / 4) ∧
        (36 * L_h * C₁ ^ 2 * R ≤ (1 / 8 : ℝ) * c₀) ∧
        (2 * M * R ≤ r₀ / (4 * C₁)) ∧
        (K_err * (2 * R) ≤ 1) ∧
        ((5 / 4 : ℝ) * K_vel * (2 * R) ≤ 1 / 4) ∧
        (2 * K_vel * R ≤ 1) ∧
        (L_h * R + 6 * L_h * K_vel * R ≤ c₀ / 2) ∧
        (4 * L_h * C₁ * M * K_Δ ^ 2 * R ≤ 1 / 2) ∧
        (2 * L_h * (2 * K_Δ + 1) * K_vel * R ≤ 1 / 2) ∧
        (C_lift * (C_bvp * (K_Δ * (2 * R))) < ε₀) ∧
        (2 * K_mid * R + 4 * K_mid ^ 2 * R ^ 2 < 1 / 4)) := by
  have hC₁_pos : 0 < C₁ := by linarith only [hC₁]
  have hL_h_pos : 0 < L_h := by linarith only [hL_h]
  have hC_bvp_pos : 0 < C_bvp := by linarith only [hC_bvp]
  have hC_lift_pos : 0 < C_lift := by linarith only [hC_lift]
  let c₀ : ℝ := 1 / (16 * C₁ ^ 2)
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  let M : ℝ := L_h * C₁ + L_h + 2
  have hM_ge : 3 ≤ M := by
    show 3 ≤ L_h * C₁ + L_h + 2
    nlinarith only [hL_h, hC₁]
  let K_err : ℝ := 6 * C₁ * M + 12 * C₁ ^ 2 * M ^ 2
  have hK_err_pos : 0 < K_err := by dsimp [K_err]; positivity
  let K_Δ : ℝ := 2 * M * C₁ + 2
  have hK_Δ_ge : 2 ≤ K_Δ := by
    show 2 ≤ 2 * M * C₁ + 2
    nlinarith only [hM_ge, hC₁]
  let K_vel : ℝ := K_err + C_bvp * K_Δ ^ 2
  have hK_vel_pos : 0 < K_vel := by dsimp [K_vel]; positivity
  have hK_vel_ge : 4 ≤ K_vel := by
    show 4 ≤ K_err + C_bvp * K_Δ ^ 2
    nlinarith only [hK_err_pos, hC_bvp, hK_Δ_ge]
  let K_mid : ℝ := 3 * C₁ * M + 6 * C₁ ^ 2 * M ^ 2 + C_bvp * K_Δ ^ 2
  have hK_mid_pos : 0 < K_mid := by dsimp [K_mid]; positivity
  let R₁ : ℝ := min (r₀ / 5) (r₀ / (32 * M * C₁))
  let R₂ : ℝ := min (1 / (200 * C₁ ^ 2)) (c₀ / (600 * L_h * C₁ ^ 2))
  let R₃ : ℝ := min (1 / (8 * K_err)) (1 / (24 * K_vel))
  let R₄ : ℝ := min (c₀ / (16 * L_h * (1 + 6 * K_vel)))
    (min (1 / (16 * L_h * C₁ * M * K_Δ ^ 2)) (1 / (8 * L_h * (2 * K_Δ + 1) * K_vel)))
  let R₅ : ℝ := min (ε₀ / (8 * C_lift * C_bvp * K_Δ)) (1 / (32 * K_mid + 64 * K_mid ^ 2))
  let R₀ : ℝ := min (min (min R₁ R₂) (min R₃ R₄)) R₅
  have hR₁_pos : 0 < R₁ := lt_min (by positivity) (by positivity)
  have hR₂_pos : 0 < R₂ := lt_min (by positivity) (by positivity)
  have hR₃_pos : 0 < R₃ := lt_min (by positivity) (by positivity)
  have hR₄_pos : 0 < R₄ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hR₅_pos : 0 < R₅ := lt_min (by positivity) (by positivity)
  have hR₀_pos : 0 < R₀ :=
    lt_min (lt_min (lt_min hR₁_pos hR₂_pos) (lt_min hR₃_pos hR₄_pos)) hR₅_pos
  have hR₀_le_R₁ : R₀ ≤ R₁ :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hR₀_le_R₂ : R₀ ≤ R₂ :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hR₀_le_R₃ : R₀ ≤ R₃ :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hR₀_le_R₄ : R₀ ≤ R₄ :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hR₀_le_R₅ : R₀ ≤ R₅ := min_le_right _ _
  have h4R₀_lt : 4 * R₀ < r₀ := by
    have h1 : R₀ ≤ r₀ / 5 := hR₀_le_R₁.trans (min_le_left _ _)
    linarith only [h1, hr₀]
  have hM_quad : L_h + 4 * L_h * C₁ * M - 4 * M ^ 2 ≤ -2 := by
    show L_h + 4 * L_h * C₁ * (L_h * C₁ + L_h + 2) - 4 * (L_h * C₁ + L_h + 2) ^ 2 ≤ -2
    have halg : L_h + 4 * L_h * C₁ * (L_h * C₁ + L_h + 2) - 4 * (L_h * C₁ + L_h + 2) ^ 2 =
        -16 - (15 * L_h + 8 * (L_h * C₁) + 4 * L_h ^ 2 + 4 * L_h * (L_h * C₁)) := by ring
    have hLC_nn : 0 ≤ L_h * C₁ := mul_nonneg hL_h_pos.le hC₁_pos.le
    have hL2_nn : 0 ≤ L_h ^ 2 := sq_nonneg L_h
    have hL2C_nn : 0 ≤ L_h * (L_h * C₁) := mul_nonneg hL_h_pos.le hLC_nn
    linarith only [halg, hL_h, hLC_nn, hL2_nn, hL2C_nn]
  refine ⟨c₀, M, K_err, K_Δ, K_vel, K_mid, R₀, hc₀_pos, hM_ge, hK_err_pos, hK_Δ_ge,
    hK_vel_pos, hK_mid_pos, hR₀_pos, h4R₀_lt,
    by dsimp [c₀]; ring, rfl, rfl, rfl, rfl,
    hM_quad, fun R hR_pos hR_lt => ?_⟩
  have hb1 : (200 * C₁ ^ 2) * R < 2 * 1 :=
    mul_lt_of_le_div_of_lt_two hR_lt (by positivity) (hR₀_le_R₂.trans (min_le_left _ _))
  have hb2 : (600 * L_h * C₁ ^ 2) * R < 2 * c₀ :=
    mul_lt_of_le_div_of_lt_two hR_lt (by positivity) (hR₀_le_R₂.trans (min_le_right _ _))
  have hb3_raw : (32 * M * C₁) * R < 2 * r₀ :=
    mul_lt_of_le_div_of_lt_two hR_lt (by positivity) (hR₀_le_R₁.trans (min_le_right _ _))
  have hb3 : 2 * M * R ≤ r₀ / (4 * C₁) :=
    (le_div_iff₀ (by positivity : 0 < 4 * C₁)).mpr (by linarith only [hb3_raw, hr₀])
  have hb4 : (8 * K_err) * R < 2 * 1 :=
    mul_lt_of_le_div_of_lt_two hR_lt (by positivity) (hR₀_le_R₃.trans (min_le_left _ _))
  have hb5 : (24 * K_vel) * R < 2 * 1 :=
    mul_lt_of_le_div_of_lt_two hR_lt (by positivity) (hR₀_le_R₃.trans (min_le_right _ _))
  have hb6 : (16 * L_h * (1 + 6 * K_vel)) * R < 2 * c₀ :=
    mul_lt_of_le_div_of_lt_two hR_lt (by positivity) (hR₀_le_R₄.trans (min_le_left _ _))
  have hb7 : (16 * L_h * C₁ * M * K_Δ ^ 2) * R < 2 * 1 :=
    mul_lt_of_le_div_of_lt_two hR_lt (by positivity)
      (hR₀_le_R₄.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hb8 : (8 * L_h * (2 * K_Δ + 1) * K_vel) * R < 2 * 1 :=
    mul_lt_of_le_div_of_lt_two hR_lt (by positivity)
      (hR₀_le_R₄.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hb9 : (8 * C_lift * C_bvp * K_Δ) * R < 2 * ε₀ :=
    mul_lt_of_le_div_of_lt_two hR_lt (by positivity) (hR₀_le_R₅.trans (min_le_left _ _))
  have hb10 : (32 * K_mid + 64 * K_mid ^ 2) * R < 2 * 1 :=
    mul_lt_of_le_div_of_lt_two hR_lt (by positivity) (hR₀_le_R₅.trans (min_le_right _ _))
  have hR_le_one : R ≤ 1 := by nlinarith only [hK_vel_ge, hb5, hR_pos]
  have hR2_le_R : R ^ 2 ≤ R := by nlinarith only [hR_pos, hR_le_one]
  have hKmid_R2 : 4 * K_mid ^ 2 * R ^ 2 ≤ 4 * K_mid ^ 2 * R :=
    mul_le_mul_of_nonneg_left hR2_le_R (by positivity)
  refine ⟨by linarith only [hb1], by linarith only [hb2, hc₀_pos], hb3,
    by linarith only [hb4], by linarith only [hb5], by linarith only [hb5],
    by linarith only [hb6, hc₀_pos], by linarith only [hb7], by linarith only [hb8],
    by linarith only [hb9, hε₀], by linarith only [hb10, hKmid_R2]⟩

private lemma abs_row3_le (a u : Vec3) {b : ℝ} (hu : ∀ j, |u j| ≤ b) :
    |∑ j, a j * u j| ≤ (∑ j, |a j|) * b := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hu j) (abs_nonneg _)

lemma abs_mulVec3_le_of_entry_sum {L : Matrix (Fin 3) (Fin 3) ℝ} {v : Vec3} {J B : ℝ}
    (hJ : (∑ i : Fin 3, ∑ j : Fin 3, |L i j|) ≤ J)
    (hB : 0 ≤ B) (hv : ∀ j, |v j| ≤ B) (i : Fin 3) :
    |L.mulVec v i| ≤ J * B := by
  have hr : (∑ j, |L i j|) ≤ ∑ a, ∑ j, |L a j| :=
    Finset.single_le_sum (f := fun a => ∑ j, |L a j|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i)
  exact (abs_row3_le (L i) v hv).trans (mul_le_mul_of_nonneg_right (hr.trans hJ) hB)

/-- A uniform bound on the components of the chart velocity controls the length
of its horizontal lift. Use the same estimate for linear and optical flow charts. -/
lemma horLift4_mulVec_bound
    {S : RotatingDegenerateVacuumExterior4} {q : Vec3}
    {L : Matrix (Fin 3) (Fin 3) ℝ} {v : Vec3} {G J B : ℝ}
    (hg : 0 < S.g (spacetimePoint4 0 q) 0 0)
    (hG : 1 ≤ G)
    (hratio : (∑ i : Fin 3, |S.g (spacetimePoint4 0 q) 0 i.succ|) /
      S.g (spacetimePoint4 0 q) 0 0 ≤ G)
    (hJ : (∑ i : Fin 3, ∑ j : Fin 3, |L i j|) ≤ J)
    (hB : 0 ≤ B) (hv : ∀ j, |v j| ≤ B) :
    Real.sqrt (euclidSq4 (horLift4 S q (L.mulVec v))) ≤ 2 * G * J * B := by
  let w := L.mulVec v
  have hw (i) : |w i| ≤ J * B := abs_mulVec3_le_of_entry_sum hJ hB hv i
  have hJB : 0 ≤ J * B := (abs_nonneg _).trans (hw 0)
  have hle : J * B ≤ G * (J * B) := le_mul_of_one_le_left hJB hG
  have hX (i : Fin 4) : |horLift4 S q w i| ≤ G * (J * B) := by
    induction i using Fin.cases with
    | zero =>
      unfold horLift4
      simp only [spacetimePoint4, Fin.cases_zero, abs_div, abs_neg, abs_of_pos hg]
      refine (div_le_div_of_nonneg_right (abs_row3_le
        (fun j => S.g (spacetimePoint4 0 q) 0 j.succ) w hw) hg.le).trans ?_
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right hratio hJB
    | succ j => exact (hw j).trans hle
  rw [mul_assoc (2 * G) J B, mul_assoc 2 G (J * B)]
  refine (Real.sqrt_le_iff).mpr ⟨mul_nonneg (by norm_num) (hJB.trans hle), ?_⟩
  calc
    euclidSq4 (horLift4 S q w) ≤ ∑ _ : Fin 4, (G * (J * B)) ^ 2 :=
      Finset.sum_le_sum fun i _ => sq_le_sq.mpr ((hX i).trans (le_abs_self _))
    _ = (2 * (G * (J * B))) ^ 2 := by rw [Fin.sum_univ_four]; ring

private lemma local_metric_estimates
    {r₀ : ℝ} (hr₀_pos : 0 < r₀) {U_L : Set Vec3} (hU_L_open : IsOpen U_L)
    {h_L : Sym2Field3} (hhL_cd : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => h_L x i j) U_L)
    (hK_4r_sub_UL : euclidClosedBall3 0 (4 * r₀) ⊆ U_L) :
    let K_4r := euclidClosedBall3 0 (4 * r₀)
    ∃ L_h : ℝ, 1 ≤ L_h ∧
      (∀ x ∈ K_4r, ∀ u v : Vec3,
        |bilinForm3 (h_L x) u v| ≤ L_h * euclidNorm3 u * euclidNorm3 v) ∧
      (∀ x ∈ K_4r, ∀ y ∈ K_4r, ∀ u : Vec3,
        |quadForm3 (h_L y) u - quadForm3 (h_L x) u| ≤
          L_h * euclidNorm3 (y - x) * euclidSqFin 3 u) ∧
      (∀ x ∈ K_4r, ∀ u e : Vec3,
        |quadForm3 (h_L x) (u + e) - quadForm3 (h_L x) u| ≤
          L_h * (2 * euclidNorm3 u + euclidNorm3 e) * euclidNorm3 e) := by
  intro K_4r
  have hK_4r_cpt : IsCompact K_4r := isCompact_euclidClosedBall3 0 (4 * r₀)
  have h0_K4r : (0 : Vec3) ∈ K_4r :=
    (mem_euclidClosedBall3_iff_norm (by positivity)).mpr
      (by rw [sub_zero, (euclidNorm3_eq_zero_iff 0).mpr rfl]; positivity)
  let norm_hL : Vec3 → ℝ := fun x =>
    ∑ i : Fin 3, ∑ j : Fin 3,
      (|h_L x i j| + ∑ k : Fin 3, |pderiv3 k (fun z => h_L z i j) x|)
  have hnorm_cont : ContinuousOn norm_hL K_4r :=
    continuousOn_finsetSum univ fun i _ =>
      continuousOn_finsetSum univ fun j _ =>
        (continuous_abs.comp_continuousOn ((hhL_cd i j).continuousOn.mono hK_4r_sub_UL)).add
          (continuousOn_finsetSum univ fun k _ =>
            continuous_abs.comp_continuousOn
              ((contDiffOn_pderiv3_top k hU_L_open (hhL_cd i j)).continuousOn.mono hK_4r_sub_UL))
  obtain ⟨x_m, _, hxm_max⟩ := hK_4r_cpt.exists_isMaxOn ⟨0, h0_K4r⟩ hnorm_cont
  let L_h : ℝ := 3 * (norm_hL x_m + 1)
  have hnorm_nn : 0 ≤ norm_hL x_m :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hL_h_ge : 1 ≤ L_h := by dsimp [L_h]; linarith
  have hsum_ij_le : ∀ x ∈ K_4r,
      (∑ i : Fin 3, ∑ j : Fin 3, |h_L x i j|) ≤ norm_hL x_m := fun x hx => by
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_).trans (hxm_max hx)
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hsum_ijk_le : ∀ x ∈ K_4r,
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, |pderiv3 k (fun z => h_L z i j) x|) ≤
        norm_hL x_m := fun x hx => by
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_).trans (hxm_max hx)
    exact le_add_of_nonneg_left (abs_nonneg _)
  have hbilin : ∀ x ∈ K_4r, ∀ u v : Vec3,
      |bilinForm3 (h_L x) u v| ≤ L_h * euclidNorm3 u * euclidNorm3 v := by
    intro x hx u v
    unfold bilinForm3
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hi : ∀ i : Fin 3,
        |∑ j : Fin 3, u i * h_L x i j * v j| ≤
          (∑ j : Fin 3, |h_L x i j|) * (euclidNorm3 u * euclidNorm3 v) := by
      intro i
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul, abs_mul]
      have hui : |u i| ≤ euclidNorm3 u := by
        simpa [Real.norm_eq_abs] using (norm_le_pi_norm u i).trans (norm_pi_le_euclidNorm3 u)
      have hvj : |v j| ≤ euclidNorm3 v := by
        simpa [Real.norm_eq_abs] using (norm_le_pi_norm v j).trans (norm_pi_le_euclidNorm3 v)
      calc |u i| * |h_L x i j| * |v j|
          = |h_L x i j| * (|u i| * |v j|) := by ring
        _ ≤ |h_L x i j| * (euclidNorm3 u * euclidNorm3 v) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hui hvj (abs_nonneg _) (euclidNorm3_nonneg _)) (abs_nonneg _)
    have hsum := Finset.sum_le_sum (s := univ) fun i _ => hi i
    rw [← Finset.sum_mul] at hsum
    have h1 := hsum.trans (mul_le_mul_of_nonneg_right (hsum_ij_le x hx)
      (mul_nonneg (euclidNorm3_nonneg u) (euclidNorm3_nonneg v)))
    have h2 : norm_hL x_m ≤ L_h := by dsimp [L_h]; linarith
    exact h1.trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right h2
        (mul_nonneg (euclidNorm3_nonneg u) (euclidNorm3_nonneg v)))
  have hK_4r_conv : Convex ℝ K_4r := by
    intro x hx y hy a b ha hb hab
    rw [mem_euclidClosedBall3_iff_norm (by positivity), sub_zero] at hx hy ⊢
    calc euclidNorm3 (a • x + b • y)
        ≤ euclidNorm3 (a • x) + euclidNorm3 (b • y) := euclidNorm3_add_le _ _
      _ = a * euclidNorm3 x + b * euclidNorm3 y := by
          rw [euclidNorm3_smul, euclidNorm3_smul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * (4 * r₀) + b * (4 * r₀) :=
          add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = 4 * r₀ := by rw [← add_mul, hab, one_mul]
  have hqlip : ∀ x ∈ K_4r, ∀ y ∈ K_4r, ∀ u : Vec3,
      |quadForm3 (h_L y) u - quadForm3 (h_L x) u| ≤
        L_h * euclidNorm3 (y - x) * euclidSqFin 3 u := by
    intro x hx y hy u
    let seg : ℝ → Vec3 := fun s => x + s • (y - x)
    have hseg_K : ∀ s ∈ Icc (0 : ℝ) 1, seg s ∈ K_4r := by
      intro s hs
      have hrew : seg s = (1 - s) • x + s • y := by dsimp [seg]; ext k; simp; ring
      rw [hrew]
      exact hK_4r_conv hx hy (by linarith [hs.2]) hs.1 (by ring)
    let g_s : ℝ → ℝ := fun s => quadForm3 (h_L (seg s)) u
    let dg_s : ℝ → ℝ := fun s =>
      ∑ i : Fin 3, ∑ j : Fin 3, u i *
        (∑ k : Fin 3, (y - x) k * pderiv3 k (fun z => h_L z i j) (seg s)) * u j
    have hg_hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt g_s (dg_s s) s := by
      intro s hs
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hzU : seg s ∈ U_L := hK_4r_sub_UL (hseg_K s hs)
      dsimp [g_s, dg_s]; unfold quadForm3 bilinForm3
      refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
      have hdiff_ij : DifferentiableAt ℝ (fun z => h_L z i j) (seg s) :=
        (((hhL_cd i j).contDiffAt (hU_L_open.mem_nhds hzU)).of_le (by simp)).differentiableAt
          one_ne_zero
      have hcurve : ∀ k : Fin 3, HasDerivAt (fun r => seg r k) ((y - x) k) s := fun k => by
        dsimp [seg]; simpa using ((hasDerivAt_id s).mul_const ((y - x) k)).const_add (x k)
      have hd := hasDerivAt_comp_vec3 hdiff_ij hcurve
      exact ((hd.const_mul (u i)).mul_const (u j)).congr_deriv (by unfold dirDeriv3; rfl)
    have hg_bd : ∀ s ∈ uIcc (0 : ℝ) 1,
        |dg_s s| ≤ L_h * euclidNorm3 (y - x) * euclidSqFin 3 u := by
      intro s hs
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hzK : seg s ∈ K_4r := hseg_K s hs
      dsimp [dg_s]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hi : ∀ i : Fin 3,
          |∑ j : Fin 3, u i *
            (∑ k : Fin 3, (y - x) k * pderiv3 k (fun z => h_L z i j) (seg s)) * u j| ≤
            (∑ j : Fin 3, ∑ k : Fin 3, |pderiv3 k (fun z => h_L z i j) (seg s)|) *
              (euclidNorm3 (y - x) * euclidSqFin 3 u) := by
        intro i
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_mul]
        have hui : |u i| ≤ euclidNorm3 u := by
          simpa [Real.norm_eq_abs] using (norm_le_pi_norm u i).trans (norm_pi_le_euclidNorm3 u)
        have huj : |u j| ≤ euclidNorm3 u := by
          simpa [Real.norm_eq_abs] using (norm_le_pi_norm u j).trans (norm_pi_le_euclidNorm3 u)
        have huij : |u i| * |u j| ≤ euclidSqFin 3 u := by
          rw [← sq_euclidNorm3', sq]
          exact mul_le_mul hui huj (abs_nonneg _) (euclidNorm3_nonneg _)
        have hk_bd : |∑ k : Fin 3, (y - x) k * pderiv3 k (fun z => h_L z i j) (seg s)| ≤
            (∑ k : Fin 3, |pderiv3 k (fun z => h_L z i j) (seg s)|) * euclidNorm3 (y - x) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul, mul_comm |(y - x) k|]
          have hdxk : |(y - x) k| ≤ euclidNorm3 (y - x) := by
            simpa [Real.norm_eq_abs] using
              (norm_le_pi_norm (y - x) k).trans (norm_pi_le_euclidNorm3 (y - x))
          exact mul_le_mul_of_nonneg_left hdxk (abs_nonneg _)
        calc |u i| * |∑ k : Fin 3, (y - x) k * pderiv3 k (fun z => h_L z i j) (seg s)| * |u j|
            = |∑ k : Fin 3, (y - x) k * pderiv3 k (fun z => h_L z i j) (seg s)| *
                (|u i| * |u j|) := by ring
          _ ≤ ((∑ k : Fin 3, |pderiv3 k (fun z => h_L z i j) (seg s)|) * euclidNorm3 (y - x)) *
                euclidSqFin 3 u :=
              mul_le_mul hk_bd huij (mul_nonneg (abs_nonneg _) (abs_nonneg _))
                (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (euclidNorm3_nonneg _))
          _ = (∑ k : Fin 3, |pderiv3 k (fun z => h_L z i j) (seg s)|) *
                (euclidNorm3 (y - x) * euclidSqFin 3 u) := by ring
      have hsum := Finset.sum_le_sum (s := univ) fun i _ => hi i
      rw [← Finset.sum_mul] at hsum
      have h1 := hsum.trans (mul_le_mul_of_nonneg_right (hsum_ijk_le (seg s) hzK)
        (mul_nonneg (euclidNorm3_nonneg _) (euclidSqFin_nonneg 3 u)))
      have h2 : norm_hL x_m ≤ L_h := by dsimp [L_h]; linarith
      exact h1.trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right h2
          (mul_nonneg (euclidNorm3_nonneg _) (euclidSqFin_nonneg 3 u)))
    have hmvt := abs_sub_le_of_hasDerivAt_uIcc hg_hd hg_bd
    have hs0 : seg 0 = x := by dsimp [seg]; simp
    have hs1 : seg 1 = y := by dsimp [seg]; simp
    dsimp [g_s] at hmvt
    rw [hs0, hs1, sub_zero, abs_of_pos zero_lt_one, mul_one] at hmvt
    exact hmvt
  have hqpert : ∀ x ∈ K_4r, ∀ u e : Vec3,
      |quadForm3 (h_L x) (u + e) - quadForm3 (h_L x) u| ≤
        L_h * (2 * euclidNorm3 u + euclidNorm3 e) * euclidNorm3 e := by
    intro x hx u e
    have hdecomp : quadForm3 (h_L x) (u + e) - quadForm3 (h_L x) u =
        bilinForm3 (h_L x) u e + bilinForm3 (h_L x) e u + quadForm3 (h_L x) e := by
      unfold quadForm3 bilinForm3; simp only [Pi.add_apply, Fin.sum_univ_three]; ring
    rw [hdecomp]
    have h1 := abs_add_le (bilinForm3 (h_L x) u e + bilinForm3 (h_L x) e u) (quadForm3 (h_L x) e)
    have h2 := abs_add_le (bilinForm3 (h_L x) u e) (bilinForm3 (h_L x) e u)
    have hb1 := hbilin x hx u e
    have hb2 := hbilin x hx e u
    have hb3 : |quadForm3 (h_L x) e| ≤ L_h * euclidNorm3 e * euclidNorm3 e :=
      hbilin x hx e e
    linarith
  exact ⟨L_h, hL_h_ge, hbilin, hqlip, hqpert⟩

private lemma local_horizontal_lift_bound
    (S : RotatingDegenerateVacuumExterior4) (L : Matrix (Fin 3) (Fin 3) ℝ)
    {φ_L : Vec3 → Vec3} (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ_L)
    {r_bvp : ℝ} (hr_bvp_pos : 0 < r_bvp)
    (hsub : ∀ x ∈ euclidClosedBall3 0 (9 * r_bvp), φ_L x ∈ S.openErgoregion3) :
    ∃ C_lift : ℝ, 1 ≤ C_lift ∧
      ∀ x ∈ euclidClosedBall3 0 (9 * r_bvp), ∀ v : Vec3,
        Real.sqrt (euclidSq4 (horLift4 S (φ_L x) (L.mulVec v))) ≤
          C_lift * Real.sqrt (euclidSqFin 3 v) := by
  let K_bvp : Set Vec3 := euclidClosedBall3 0 (9 * r_bvp)
  have hK_bvp_cpt : IsCompact K_bvp := isCompact_euclidClosedBall3 0 (9 * r_bvp)
  have h0_Kbvp : (0 : Vec3) ∈ K_bvp :=
    (mem_euclidClosedBall3_iff_norm (by positivity)).mpr
      (by rw [sub_zero, (euclidNorm3_eq_zero_iff 0).mpr rfl]; positivity)
  let ratio_g : Vec3 → ℝ := fun x =>
    (∑ i : Fin 3, |S.g (spacetimePoint4 0 (φ_L x)) 0 i.succ|) /
      S.g (spacetimePoint4 0 (φ_L x)) 0 0
  have hpt_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec3 => spacetimePoint4 0 (φ_L x)) :=
    contDiff_spacetimePoint4.comp (contDiff_const.prodMk hφ_cd)
  have hratio_cont : ContinuousOn ratio_g K_bvp := by
    have hnum : ContinuousOn
        (fun x : Vec3 => ∑ i : Fin 3, |S.g (spacetimePoint4 0 (φ_L x)) 0 i.succ|) K_bvp :=
      continuousOn_finsetSum univ fun i _ =>
        continuous_abs.comp_continuousOn
          ((S.vacuum.smooth 0 i.succ).continuousOn.comp hpt_cd.continuous.continuousOn
            fun x hx => (mem_stationaryCylinder4_spacetimePoint4 S.Ω₃ 0 _).mpr
              (S.Q_sub_Ω₃ (hsub _ hx).1))
    have hden : ContinuousOn
        (fun x : Vec3 => S.g (spacetimePoint4 0 (φ_L x)) 0 0) K_bvp :=
      (S.vacuum.smooth 0 0).continuousOn.comp hpt_cd.continuous.continuousOn
        fun x hx => (mem_stationaryCylinder4_spacetimePoint4 S.Ω₃ 0 _).mpr
          (S.Q_sub_Ω₃ (hsub _ hx).1)
    exact hnum.div hden fun x hx => by
      have hpos := (hsub _ hx).2
      rw [S.killingNorm_stationary_eq_g00] at hpos
      exact ne_of_gt hpos
  obtain ⟨x_rg, hxrg_K, hxrg_max⟩ := hK_bvp_cpt.exists_isMaxOn ⟨0, h0_Kbvp⟩ hratio_cont
  let M_g0 : ℝ := ratio_g x_rg + 1
  have hratio_nn : 0 ≤ ratio_g x_rg := by
    dsimp [ratio_g]
    have hpos := (hsub _ hxrg_K).2
    rw [S.killingNorm_stationary_eq_g00] at hpos
    exact div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hpos.le
  have hM_g0_ge : 1 ≤ M_g0 := by dsimp [M_g0]; linarith
  let M_L_sum : ℝ := (∑ i : Fin 3, ∑ j : Fin 3, |L i j|) + 1
  have hML_ge : 1 ≤ M_L_sum := by
    dsimp [M_L_sum]
    have : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, |L i j| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  let C_lift : ℝ := 2 * M_g0 * M_L_sum
  have hC_lift_ge : 1 ≤ C_lift := by dsimp [C_lift]; nlinarith [hML_ge, hM_g0_ge]
  refine ⟨C_lift, hC_lift_ge, fun x hx v => ?_⟩
  have hg00_pos : 0 < S.g (spacetimePoint4 0 (φ_L x)) 0 0 := by
    have hpos := (hsub _ hx).2
    rwa [S.killingNorm_stationary_eq_g00] at hpos
  rw [← euclidNorm3_eq_sqrt]
  refine horLift4_mulVec_bound (L := L) (v := v) (J := M_L_sum)
    hg00_pos hM_g0_ge ?_ ?_ (euclidNorm3_nonneg v) ?_
  · exact (show ratio_g x ≤ ratio_g x_rg from hxrg_max hx).trans (le_add_of_nonneg_right zero_le_one)
  · exact le_add_of_nonneg_right zero_le_one
  · intro j
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm v j).trans (norm_pi_le_euclidNorm3 v)

/-- **Radu Lemma 4.3** (`arXiv:2609.23872v3`, pages 33–36, `(4.14)–(4.27)`):
around any boundary point `q₀ ∈ frontier H ∩ S.openErgoregion3` of `(H, Z, Φ) ∈ ℱ` (`0 < ε₀`),
in an `h(q₀)`-orthonormal linear chart `φ_L(x) = q₀ + L *ᵥ x` (`Lᵀ h(q₀) L = diag(-1, 1, 1)`),
the pulled-back obstruction set `H_L = {x | φ_L x ∈ H}` has positive local Euclidean reach
`2 * R₀` (`0 < R₀ < r₀ / 4`), so `extNormalCone3 H_L` satisfies Federer's global support bound,
unit-cone nonemptiness, and sequential closedness across `frontier H_L ∩ euclidBall3 0 (r₀ / 2)`. -/
theorem maximal_ext_positive_local_reach
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ)
    {q₀ : Vec3} (hq₀ : q₀ ∈ frontier H ∩ S.openErgoregion3) :
    ∃ (L : Matrix (Fin 3) (Fin 3) ℝ) (U_amb : Set Vec3) (r₀ R₀ C₁ : ℝ),
      IsUnit L.det ∧
      L.transpose * quotientMetric3 S q₀ * L = Matrix.diagonal ![-1, 1, 1] ∧
      IsOpen U_amb ∧ q₀ ∈ U_amb ∧ U_amb ⊆ S.openErgoregion3 ∧
      U_amb \ H = U_amb ∩ extDomain3 S P H ∧
      0 < r₀ ∧ 0 < R₀ ∧ 4 * R₀ < r₀ ∧ 1 ≤ C₁ ∧
      let φ_L : Vec3 → Vec3 := fun x => q₀ + L.mulVec x
      let H_L : Set Vec3 := {x : Vec3 | φ_L x ∈ H}
      let h_L : Sym2Field3 := fun x => L.transpose * quotientMetric3 S (φ_L x) * L
      let Z₃ : VecField3 := fun q => spatialProj4 (Z (spacetimePoint4 0 q))
      let ρ : Vec3 → ℝ := fun q =>
        Real.sqrt (orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q))
      let V_unit : VecField3 := fun q => (ρ q)⁻¹ • Z₃ q
      let V_L : VecField3 := fun x => L⁻¹.mulVec (V_unit (φ_L x))
      (0 : Vec3) ∈ H_L ∧
      (0 : Vec3) ∈ frontier H_L ∧
      (∀ x : Vec3, x ∈ frontier H_L ↔ φ_L x ∈ frontier H) ∧
      euclidClosedBall3 0 (4 * r₀) ⊆ {x : Vec3 | φ_L x ∈ U_amb} ∧
      (∀ x ∈ {y : Vec3 | φ_L y ∈ U_amb} \ H_L,
        euclidSqFin 3 (V_L x) ≤ C₁ ^ 2 ∧
        (∀ i j : Fin 3, |pderiv3 j (fun y => V_L y i) x| ≤ C₁) ∧
        (∀ j : Fin 3, |pderiv3 j ρ (φ_L x) / ρ (φ_L x)| ≤ C₁) ∧
        quadForm3 (h_L x) (V_L x) = -1) ∧
      (∀ {c : Vec3} {R : ℝ}, 0 < R →
        euclidBall3 c R ⊆ euclidBall3 0 (2 * r₀) \ H_L →
        ∀ p ∈ H_L, euclidNorm3 (p - c) = R →
          ∃ (V_p : Vec3) (p_flow : ℝ → Vec3),
            (∀ z_seq : ℕ → Vec3,
              (∀ k : ℕ, z_seq k ∈ euclidBall3 c R) →
              Tendsto z_seq atTop (𝓝 p) →
              Tendsto (fun k => V_L (z_seq k)) atTop (𝓝 V_p)) ∧
            euclidSqFin 3 V_p ≤ C₁ ^ 2 ∧
            quadForm3 (h_L p) V_p = -1 ∧
            p_flow 0 = p ∧
            (∀ t₁ t₂ : ℝ, euclidNorm3 (p_flow t₂ - p_flow t₁) ≤ 2 * C₁ * |t₂ - t₁|) ∧
            (∀ t : ℝ, |t| ≤ r₀ / (2 * C₁) →
              p_flow t ∈ H_L ∧
              euclidNorm3 (p_flow t - (p + t • V_p)) ≤ 6 * C₁ ^ 2 * t ^ 2) ∧
            euclidDot3 (c - p) V_p = 0) ∧
      (∀ p ∈ frontier H_L ∩ euclidBall3 0 (r₀ / 2), ∀ ν : Vec3,
        euclidSqFin 3 ν = 1 →
        (ν ∈ extNormalCone3 H_L p ↔
          ∀ y ∈ H_L, R₀ ^ 2 ≤ euclidSqFin 3 (y - (p + R₀ • ν))) ∧
        (ν ∈ extNormalCone3 H_L p →
          ∀ y ∈ H_L, euclidDot3 ν (y - p) ≤ (1 / (2 * R₀)) * euclidSqFin 3 (y - p))) ∧
      (∀ p ∈ frontier H_L ∩ euclidBall3 0 (r₀ / 2),
        ∃ ν ∈ extNormalCone3 H_L p, euclidSqFin 3 ν = 1) ∧
      (∀ {p : Vec3}, p ∈ frontier H_L ∩ euclidBall3 0 (r₀ / 2) →
        ∀ (p_seq α_seq : ℕ → Vec3) (α : Vec3),
          (∀ k : ℕ, p_seq k ∈ frontier H_L ∩ euclidBall3 0 (r₀ / 2) ∧
            α_seq k ∈ extNormalCone3 H_L (p_seq k)) →
          Tendsto p_seq atTop (𝓝 p) →
          Tendsto α_seq atTop (𝓝 α) →
          α ∈ extNormalCone3 H_L p) := by
  obtain ⟨L, hL, hLhL⟩ :=
    exists_lorentzian3_orthonormal_frame (isLorentzianMatrix3_quotientMetric3 S hq₀.2)
  obtain ⟨U_amb, r_amb, C₁, hU_amb_open, hq₀_Uamb, hU_amb_erg, hU_amb_sdiff,
    hr_amb_pos, hC₁_ge, h4r_amb_sub, hVL_amb_est, hball_lim_all⟩ :=
    maximal_ext_unit_flow_and_ball_limits hfam hq₀ hL
  let φ_L : Vec3 → Vec3 := fun x => q₀ + L.mulVec x
  let H_L : Set Vec3 := {x : Vec3 | φ_L x ∈ H}
  let h : Sym2Field3 := quotientMetric3 S
  let h_L : Sym2Field3 := fun x => L.transpose * h (φ_L x) * L
  let Z₃ : VecField3 := fun q => spatialProj4 (Z (spacetimePoint4 0 q))
  let ρ : Vec3 → ℝ := fun q =>
    Real.sqrt (orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q))
  let V_unit : VecField3 := fun q => (ρ q)⁻¹ • Z₃ q
  let V_L : VecField3 := fun x => L⁻¹.mulVec (V_unit (φ_L x))
  let η : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![-1, 1, 1]
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ_L := by
    refine contDiff_const.add (contDiff_pi.mpr fun i => ?_)
    have hfn : (fun y : Vec3 => (L.mulVec y) i) =
        fun y : Vec3 => ∑ j : Fin 3, L i j * coordCLM3 j y := by
      ext y; simp [Matrix.mulVec, dotProduct, coordCLM3]
    rw [hfn]
    exact ContDiff.sum fun j _ => contDiff_const.mul (coordCLM3 j).contDiff
  have hφ0 : φ_L 0 = q₀ := by dsimp [φ_L]; rw [Matrix.mulVec_zero, add_zero]
  have h0_HL : (0 : Vec3) ∈ H_L := by
    show φ_L 0 ∈ H; rw [hφ0, ← hfam.H_compact.isClosed.closure_eq]; exact hq₀.1.1
  have hfr_iff : ∀ x : Vec3, x ∈ frontier H_L ↔ φ_L x ∈ frontier H :=
    mem_frontier_linearChart_iff hL
  have h0_frHL : (0 : Vec3) ∈ frontier H_L := (hfr_iff 0).mpr (by rw [hφ0]; exact hq₀.1)
  have hHL_closed : IsClosed H_L := hfam.H_compact.isClosed.preimage hφ_cd.continuous
  let U_L : Set Vec3 := {x : Vec3 | φ_L x ∈ U_amb}
  have hU_L_open : IsOpen U_L := hU_amb_open.preimage hφ_cd.continuous
  have h0_UL : (0 : Vec3) ∈ U_L := by show φ_L 0 ∈ U_amb; rw [hφ0]; exact hq₀_Uamb
  -- Smoothness, symmetry, and nondegeneracy of `h_L` on `U_L`
  have hh_symm_Ω : ∀ q ∈ S.Ω₃, (h q).IsSymm := by
    intro q hq
    ext i j
    simp only [Matrix.transpose_apply, h, quotientMetric3, Matrix.of_apply]
    have hsym := (S.vacuum.lorentzian (spacetimePoint4 0 q) hq).symm
    have h1 : S.g (spacetimePoint4 0 q) j.succ i.succ = S.g (spacetimePoint4 0 q) i.succ j.succ := by
      have := congr_fun (congr_fun hsym i.succ) j.succ
      simpa [Matrix.transpose_apply] using this
    rw [h1]; ring
  have hhL_cd : ∀ i j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => h_L x i j) U_L := by
    intro i j
    have hfn : (fun x => h_L x i j) =
        fun x => ∑ a : Fin 3, ∑ b : Fin 3, L a i * h (φ_L x) a b * L b j := by
      ext x; dsimp [h_L]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]; ring
    rw [hfn]
    exact ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
      (contDiffOn_const.mul
        ((contDiffOn_quotientMetric3 S a b).comp hφ_cd.contDiffOn
          fun x (hx : φ_L x ∈ U_amb) => S.Q_sub_Ω₃ (hU_amb_erg hx).1)).mul contDiffOn_const
  have hhL_symm : ∀ x ∈ U_L, (h_L x).IsSymm := by
    intro x hx
    dsimp [h_L, Matrix.IsSymm]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      (hh_symm_Ω (φ_L x) (S.Q_sub_Ω₃ (hU_amb_erg hx).1)).eq, Matrix.mul_assoc]
  have hhL_det : ∀ x ∈ U_L, IsUnit (h_L x).det := by
    intro x hx
    dsimp [h_L]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    have hdet_h : IsUnit (h (φ_L x)).det :=
      isUnit_iff_ne_zero.mpr (ne_of_lt (isLorentzianMatrix3_quotientMetric3 S (hU_amb_erg hx)).det_neg)
    exact (hL.mul hdet_h).mul hL
  -- Geodesic BVP for `h_L` on `U_L`
  obtain ⟨r_bvp, C_bvp, γ_bvp, V_bvp, A_bvp, hr_bvp_pos, hC_bvp_ge, h9r_bvp_sub,
    hV0_bvp_cont, hgeo_bvp⟩ :=
    exists_short_metric3_geodesic_bvp hU_L_open h0_UL hhL_cd hhL_symm hhL_det
  -- Minkowski approximation radius `δ_η > 0` for `(4.17)` (`h_L 0 = η`)
  have hhL0 : h_L 0 = η := by dsimp [h_L]; rw [hφ0]; exact hLhL
  let err_η : Vec3 → ℝ := fun x => ∑ i : Fin 3, ∑ j : Fin 3, |h_L x i j - η i j|
  have herr_η0 : err_η 0 = 0 := by dsimp [err_η]; rw [hhL0]; simp
  have herr_ca0 : ContinuousAt err_η 0 := by
    dsimp [err_η]
    exact tendsto_finsetSum univ fun i _ => tendsto_finsetSum univ fun j _ =>
      continuous_abs.continuousAt.tendsto.comp
        ((((hhL_cd i j).continuousOn.continuousAt (hU_L_open.mem_nhds h0_UL)).sub
          continuousAt_const).tendsto)
  have h8C_pos : 0 < 1 / (8 * C₁ ^ 2) := by
    have : 0 < C₁ := by linarith [hC₁_ge]
    positivity
  obtain ⟨δ_η, hδ_η_pos, hδ_η_lt⟩ := Metric.continuousAt_iff.mp herr_ca0 (1 / (8 * C₁ ^ 2)) h8C_pos
  have heta_approx : ∀ x ∈ euclidBall3 0 δ_η, ∀ u : Vec3,
      |quadForm3 (h_L x) u - quadForm3 η u| ≤ (1 / (8 * C₁ ^ 2)) * euclidSqFin 3 u := by
    intro x hx u
    have hx_dist : dist x 0 < δ_η := by
      rw [dist_zero_right]
      exact (norm_pi_le_euclidNorm3 x).trans_lt
        (by simpa using (mem_euclidBall3_iff_norm hδ_η_pos).mp hx)
    have herr_lt : err_η x ≤ 1 / (8 * C₁ ^ 2) := by
      have h1 := hδ_η_lt hx_dist
      rw [herr_η0, Real.dist_eq, sub_zero,
        abs_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)] at h1
      exact le_of_lt h1
    have hdiff_qf : quadForm3 (h_L x) u - quadForm3 η u =
        ∑ i : Fin 3, ∑ j : Fin 3, (h_L x i j - η i j) * (u i * u j) := by
      unfold quadForm3 bilinForm3; simp only [Fin.sum_univ_three]; ring
    rw [hdiff_qf]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hi : ∀ i : Fin 3,
        |∑ j : Fin 3, (h_L x i j - η i j) * (u i * u j)| ≤
          (∑ j : Fin 3, |h_L x i j - η i j|) * euclidSqFin 3 u := by
      intro i
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul, abs_mul]
      have hui : |u i| ≤ euclidNorm3 u := by
        simpa [Real.norm_eq_abs] using (norm_le_pi_norm u i).trans (norm_pi_le_euclidNorm3 u)
      have huj : |u j| ≤ euclidNorm3 u := by
        simpa [Real.norm_eq_abs] using (norm_le_pi_norm u j).trans (norm_pi_le_euclidNorm3 u)
      have hprod : |u i| * |u j| ≤ euclidSqFin 3 u := by
        rw [← sq_euclidNorm3', sq]
        exact mul_le_mul hui huj (abs_nonneg _) (euclidNorm3_nonneg _)
      exact mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
    have hsum := Finset.sum_le_sum (s := univ) fun i _ => hi i
    rw [← Finset.sum_mul] at hsum
    exact hsum.trans (mul_le_mul_of_nonneg_right herr_lt (euclidSqFin_nonneg 3 u))
  -- Fix `r₀ > 0`
  let r₀ : ℝ := min (min r_amb (r_bvp / 4)) (δ_η / 5)
  have hr₀_pos : 0 < r₀ :=
    lt_min (lt_min hr_amb_pos (by positivity)) (by positivity)
  have hr₀_le_amb : r₀ ≤ r_amb := (min_le_left _ _).trans (min_le_left _ _)
  have h4r₀_le_bvp : 4 * r₀ ≤ r_bvp := by
    have : r₀ ≤ r_bvp / 4 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have h4r₀_lt_δη : 4 * r₀ < δ_η := by
    have : r₀ ≤ δ_η / 5 := min_le_right _ _
    linarith
  let K_4r : Set Vec3 := euclidClosedBall3 0 (4 * r₀)
  have hK_4r_sub_UL : K_4r ⊆ U_L := fun x hx =>
    h4r_amb_sub ((mem_euclidClosedBall3_iff_norm (by positivity)).mpr
      (((mem_euclidClosedBall3_iff_norm (by positivity)).mp hx).trans
        (by linarith [hr₀_le_amb])))
  have hK_4r_sub_δη : K_4r ⊆ euclidBall3 0 δ_η := fun x hx =>
    (mem_euclidBall3_iff_norm hδ_η_pos).mpr
      (lt_of_le_of_lt ((mem_euclidClosedBall3_iff_norm (by positivity)).mp hx) h4r₀_lt_δη)
  -- Uniform `C¹` / Lipschitz constant `L_h ≥ 1` for `h_L` on `K_4r`
  obtain ⟨L_h, hL_h_ge, hhL_bilin_bd, hhL_quad_lip, hhL_quad_pert⟩ :=
    local_metric_estimates hr₀_pos hU_L_open (h_L := h_L) hhL_cd hK_4r_sub_UL
  -- Horizontal-lift 4D length factor `C_lift ≥ 1` on `K_bvp = euclidClosedBall3 0 (9 * r_bvp) ⊆ U_L`
  obtain ⟨C_lift, hC_lift_ge, hhorLift_bd⟩ :=
    local_horizontal_lift_bound S L hφ_cd hr_bvp_pos (fun _ hx => hU_amb_erg (h9r_bvp_sub hx))
  -- Explicit scale constants `c₀, M, K_err, K_Δ, K_vel, K_mid` and positive reach `R₀`
  obtain ⟨c₀, M, K_err, K_Δ, K_vel, K_mid, R₀, hc₀_pos, hM_ge, hK_err_pos, hK_Δ_ge,
    hK_vel_pos, hK_mid_pos, hR₀_pos, h4R₀_lt, hc₀_alg, hK_err_eq, hK_Δ_eq, hK_vel_eq,
    hK_mid_eq, hM_quad, hR_bounds⟩ :=
    exists_reach_scale_constants hε₀ hr₀_pos hC₁_ge hL_h_ge hC_bvp_ge hC_lift_ge
  -- Key step `(4.18)–(4.25)`: no open Euclidean ball `euclidBall3 c R` (`c ∈ euclidBall3 0 r₀ \ H_L`,
  -- `0 < R < 2 * R₀`) disjoint from `H_L` can touch two distinct points `p, q ∈ H_L`.
  have h_unique_proj :
      ∀ c ∈ euclidBall3 0 r₀ \ H_L, ∀ R : ℝ, 0 < R → R < 2 * R₀ →
        (∀ y ∈ H_L, R ≤ euclidNorm3 (y - c)) →
        ∀ p ∈ H_L, ∀ q ∈ H_L,
          euclidNorm3 (p - c) = R → euclidNorm3 (q - c) = R → p = q := by
    intro c ⟨hc_r₀, _⟩ R hR_pos hR_lt hdist_ge p hpH q hqH hpc_R hqc_R
    obtain ⟨h12CR_le, hR_c0, h2MR_le, h2Kerr_R, h5Kvel_2R, h2Kvel_R, hR_small0,
      hR_m1, hR_m2, hR_len_lt, hR_mid⟩ := hR_bounds R hR_pos hR_lt
    by_contra hpq_ne
    let d : ℝ := euclidNorm3 (q - p)
    have hd_pos : 0 < d :=
      lt_of_le_of_ne (euclidNorm3_nonneg _) fun h0 =>
        hpq_ne (sub_eq_zero.mp ((euclidNorm3_eq_zero_iff _).mp h0.symm)).symm
    have hd_le_2R : d ≤ 2 * R := by
      have htri := euclidNorm3_triangle q c p
      rw [hqc_R, euclidNorm3_sub_comm c p, hpc_R] at htri
      change d ≤ 2 * R
      linarith only [htri]
    have hball_sub : euclidBall3 c R ⊆ euclidBall3 0 (2 * r₀) \ H_L := by
      intro x hx
      refine ⟨(mem_euclidBall3_iff_norm (by positivity)).mpr ?_, fun hxH => ?_⟩
      · rw [sub_zero]
        have htri := euclidNorm3_triangle x c 0
        simp only [sub_zero] at htri
        have h1 := (mem_euclidBall3_iff_norm hR_pos).mp hx
        have h2 := (mem_euclidBall3_iff_norm hr₀_pos).mp hc_r₀
        rw [sub_zero] at h2
        linarith only [htri, h1, h2, h4R₀_lt, hR_lt, hR₀_pos]
      · exact not_lt_of_ge (hdist_ge x hxH) ((mem_euclidBall3_iff_norm hR_pos).mp hx)
    obtain ⟨hVL_lip_B, hbdry_B⟩ := hball_lim_all hr₀_pos hr₀_le_amb hR_pos hball_sub
    obtain ⟨V_p, p_flow, hVp_seq, hVp_sq, hVp_quad, hp_flow0, hp_flow_lip, hp_flow_est,
      htang_p⟩ := hbdry_B p hpH hpc_R
    obtain ⟨V_q, q_flow, hVq_seq, hVq_sq, _, hq_flow0, hq_flow_lip, hq_flow_est,
      htang_q⟩ := hbdry_B q hqH hqc_R
    -- `(4.19)`: `euclidNorm3 (V_q - V_p) ≤ 6 * C₁ * d`
    have hVq_Vp_le : euclidNorm3 (V_q - V_p) ≤ 6 * C₁ * d := by
      let p_seq : ℕ → Vec3 := fun k => p + (1 / ((k : ℝ) + 2)) • (c - p)
      let q_seq : ℕ → Vec3 := fun k => q + (1 / ((k : ℝ) + 2)) • (c - q)
      have h_in : ∀ {z : Vec3}, euclidNorm3 (z - c) = R →
          ∀ k : ℕ, z + (1 / ((k : ℝ) + 2)) • (c - z) ∈ euclidBall3 c R := by
        intro z hzc k
        rw [mem_euclidBall3_iff_norm hR_pos]
        have hrew : z + (1 / ((k : ℝ) + 2)) • (c - z) - c =
            (1 - 1 / ((k : ℝ) + 2)) • (z - c) := by ext i; simp; ring
        have hpos1 : 0 < 1 - 1 / ((k : ℝ) + 2) := by
          have hk_lt : 1 / ((k : ℝ) + 2) < 1 :=
            (div_lt_one (by positivity)).mpr (by
              have hnn := Nat.cast_nonneg (α := ℝ) k
              linarith only [hnn])
          linarith only [hk_lt]
        have hlt1 : 1 - 1 / ((k : ℝ) + 2) < 1 := by
          have hk_pos : 0 < 1 / ((k : ℝ) + 2) := by positivity
          linarith only [hk_pos]
        rw [hrew, euclidNorm3_smul, abs_of_pos hpos1, hzc]
        nlinarith only [hlt1, hR_pos]
      have h_tend_z : ∀ z : Vec3,
          Tendsto (fun k : ℕ => z + (1 / ((k : ℝ) + 2)) • (c - z)) atTop (𝓝 z) := by
        intro z
        have hinv0 : Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℝ)) :=
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).inv_tendsto_atTop
        have hsm0 : Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 2)) • (c - z)) atTop (𝓝 (0 : Vec3)) := by
          simpa only [one_div, zero_smul] using hinv0.smul_const (c - z)
        simpa only [add_zero] using (tendsto_const_nhds (x := z)).add hsm0
      have hVp_t := hVp_seq p_seq (h_in hpc_R) (h_tend_z p)
      have hVq_t := hVq_seq q_seq (h_in hqc_R) (h_tend_z q)
      have hlhs_t : Tendsto (fun k => euclidNorm3 (V_L (q_seq k) - V_L (p_seq k)))
          atTop (𝓝 (euclidNorm3 (V_q - V_p))) :=
        (continuous_euclidNorm3.tendsto _).comp (hVq_t.sub hVp_t)
      have hrhs_t : Tendsto (fun k => 6 * C₁ * euclidNorm3 (q_seq k - p_seq k))
          atTop (𝓝 (6 * C₁ * d)) := by
        dsimp [d]
        exact (tendsto_const_nhds (x := 6 * C₁)).mul
          ((continuous_euclidNorm3.tendsto _).comp ((h_tend_z q).sub (h_tend_z p)))
      exact le_of_tendsto_of_tendsto hlhs_t hrhs_t
        (Filter.Eventually.of_forall fun k =>
          hVL_lip_B (p_seq k) (h_in hpc_R k) (q_seq k) (h_in hqc_R k))
    -- `(4.21)`: `|euclidDot3 (q - p) V_p| ≤ 6 * C₁ * R * d`
    have hqp_Vp_le : |euclidDot3 (q - p) V_p| ≤ 6 * C₁ * R * d := by
      have hid : euclidDot3 (q - p) V_p = euclidDot3 (c - q) (V_q - V_p) := by
        have : euclidDot3 (q - p) V_p =
            euclidDot3 (c - p) V_p - euclidDot3 (c - q) V_q + euclidDot3 (c - q) (V_q - V_p) := by
          unfold euclidDot3; simp only [Pi.sub_apply, Fin.sum_univ_three]; ring
        rw [this, htang_p, htang_q]; ring
      rw [hid]
      have hcs := abs_euclidDot3_le (c - q) (V_q - V_p)
      rw [← euclidNorm3_eq_sqrt, ← euclidNorm3_eq_sqrt, euclidNorm3_sub_comm c q, hqc_R] at hcs
      have hmul := mul_le_mul_of_nonneg_left hVq_Vp_le hR_pos.le
      linarith only [hcs, hmul]
    -- Membership of `c` and `p` in `K_4r ⊆ euclidBall3 0 δ_η`
    have hc_K4r : c ∈ K_4r := by
      refine (mem_euclidClosedBall3_iff_norm (by positivity)).mpr ?_
      have hc_lt := (mem_euclidBall3_iff_norm hr₀_pos).mp hc_r₀
      linarith only [hc_lt, hr₀_pos]
    have hp_K4r : p ∈ K_4r := by
      refine (mem_euclidClosedBall3_iff_norm (by positivity)).mpr ?_
      rw [sub_zero]
      have htri := euclidNorm3_triangle p c 0
      simp only [sub_zero] at htri
      have hc_lt := (mem_euclidBall3_iff_norm hr₀_pos).mp hc_r₀
      rw [sub_zero] at hc_lt
      linarith only [htri, hc_lt, hpc_R, hR_lt, h4R₀_lt, hr₀_pos]
    -- `(4.22)–(4.23)`: orthogonal projection `w` of `q - p` onto `V_p^⊥` and `quadForm3 (h_L c) (q - p) ≥ c₀ * d ^ 2`
    have hVp_eta : quadForm3 η V_p ≤ -7 / 8 := by
      have h1 := (abs_le.mp (heta_approx p (hK_4r_sub_δη hp_K4r) V_p)).1
      rw [hVp_quad] at h1
      have h2 : (1 / (8 * C₁ ^ 2)) * euclidSqFin 3 V_p ≤ 1 / 8 := by
        have hC_pos : 0 < C₁ ^ 2 := by nlinarith only [hC₁_ge]
        have h3 := mul_le_mul_of_nonneg_left hVp_sq (by positivity : 0 ≤ 1 / (8 * C₁ ^ 2))
        have hcanc : (1 / (8 * C₁ ^ 2)) * C₁ ^ 2 = (1 / 8 : ℝ) := by
          field_simp [ne_of_gt hC_pos]
        linarith only [h3, hcanc]
      linarith only [h1, h2]
    obtain ⟨hVp_sq_half, hw_eta_ge⟩ :=
      minkowski3_spacelike_of_euclid_orth_timelike hC₁_ge hVp_eta hVp_sq
    let α_par : ℝ := euclidDot3 (q - p) V_p / euclidSqFin 3 V_p
    let u_rem : Vec3 := α_par • V_p
    let w : Vec3 := (q - p) - u_rem
    have hw_orth_Vp : euclidDot3 w V_p = 0 := by
      dsimp [w, u_rem, α_par]
      have h1 : euclidDot3 ((q - p) - (euclidDot3 (q - p) V_p / euclidSqFin 3 V_p) • V_p) V_p =
          euclidDot3 (q - p) V_p -
            (euclidDot3 (q - p) V_p / euclidSqFin 3 V_p) * euclidSqFin 3 V_p := by
        unfold euclidDot3 euclidSqFin
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      rw [h1, div_mul_cancel₀ _ (by linarith only [hVp_sq_half]), sub_self]
    have hVp_norm_le : euclidNorm3 V_p ≤ C₁ := by
      rw [euclidNorm3_eq_sqrt]
      exact (Real.sqrt_le_sqrt hVp_sq).trans_eq (Real.sqrt_sq (by linarith only [hC₁_ge]))
    have hu_rem_le : euclidNorm3 u_rem ≤ 12 * C₁ ^ 2 * R * d := by
      have hsq_pos : 0 < euclidSqFin 3 V_p := by linarith only [hVp_sq_half]
      dsimp [u_rem, α_par]
      rw [euclidNorm3_smul, abs_div, abs_of_pos hsq_pos]
      have h1 : |euclidDot3 (q - p) V_p| / euclidSqFin 3 V_p ≤ 12 * C₁ * R * d := by
        rw [div_le_iff₀ hsq_pos]
        have hcrd_nn : 0 ≤ C₁ * R * d :=
          mul_nonneg (mul_nonneg (by linarith only [hC₁_ge]) hR_pos.le) hd_pos.le
        nlinarith only [hqp_Vp_le, hVp_sq_half, hcrd_nn]
      calc (|euclidDot3 (q - p) V_p| / euclidSqFin 3 V_p) * euclidNorm3 V_p
          ≤ (12 * C₁ * R * d) * C₁ :=
            mul_le_mul h1 hVp_norm_le (euclidNorm3_nonneg _) (by positivity)
        _ = 12 * C₁ ^ 2 * R * d := by ring
    have hu_rem_quarter : euclidNorm3 u_rem ≤ (1 / 4 : ℝ) * d :=
      hu_rem_le.trans (mul_le_mul_of_nonneg_right h12CR_le hd_pos.le)
    have hw_norm_ge : (3 / 4 : ℝ) * d ≤ euclidNorm3 w := by
      have htri : d ≤ euclidNorm3 w + euclidNorm3 u_rem := by
        have : q - p = w + u_rem := by dsimp [w]; abel
        dsimp [d]; rw [this]; exact euclidNorm3_add_le w u_rem
      linarith only [htri, hu_rem_quarter]
    have hw_norm_le : euclidNorm3 w ≤ (5 / 4 : ℝ) * d := by
      have : w = (q - p) + (-u_rem) := by dsimp [w]; abel
      have htri := euclidNorm3_add_le (q - p) (-u_rem)
      rw [← this, euclidNorm3_neg] at htri
      change euclidNorm3 w ≤ d + euclidNorm3 u_rem at htri
      linarith only [htri, hu_rem_quarter]
    have hw_hc_ge : 2 * c₀ * euclidSqFin 3 w ≤ quadForm3 (h_L c) w := by
      have h1 := hw_eta_ge w hw_orth_Vp
      have h2 := (abs_le.mp (heta_approx c (hK_4r_sub_δη hc_K4r) w)).1
      dsimp only [η] at h2
      have hnn := euclidSqFin_nonneg 3 w
      nlinarith only [h1, h2, hc₀_alg, hnn]
    have hqp_hc_ge : c₀ * d ^ 2 ≤ quadForm3 (h_L c) (q - p) := by
      have hqp_eq : q - p = w + u_rem := by dsimp [w]; abel
      rw [hqp_eq]
      have hpert := (abs_le.mp (hhL_quad_pert c hc_K4r w u_rem)).1
      have hw_sq_ge : (9 / 16 : ℝ) * d ^ 2 ≤ euclidSqFin 3 w := by
        rw [← sq_euclidNorm3']
        have hms := mul_self_le_mul_self (by positivity) hw_norm_ge
        nlinarith only [hms]
      have hwc_ge : (9 / 8 : ℝ) * c₀ * d ^ 2 ≤ quadForm3 (h_L c) w :=
        (by nlinarith only [hc₀_pos, hw_sq_ge] :
          (9 / 8 : ℝ) * c₀ * d ^ 2 ≤ 2 * c₀ * euclidSqFin 3 w).trans hw_hc_ge
      have hpert_le : L_h * (2 * euclidNorm3 w + euclidNorm3 u_rem) * euclidNorm3 u_rem ≤
          (1 / 8 : ℝ) * c₀ * d ^ 2 := by
        have hsum_w : 2 * euclidNorm3 w + euclidNorm3 u_rem ≤ 3 * d := by
          linarith only [hw_norm_le, hu_rem_quarter, hd_pos]
        have h1 : L_h * (2 * euclidNorm3 w + euclidNorm3 u_rem) * euclidNorm3 u_rem ≤
            (36 * L_h * C₁ ^ 2 * R) * d ^ 2 := by
          have hL_nn : 0 ≤ L_h := by linarith only [hL_h_ge]
          calc L_h * (2 * euclidNorm3 w + euclidNorm3 u_rem) * euclidNorm3 u_rem
              ≤ (L_h * (3 * d)) * (12 * C₁ ^ 2 * R * d) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hsum_w hL_nn) hu_rem_le
                  (euclidNorm3_nonneg _) (by positivity)
            _ = (36 * L_h * C₁ ^ 2 * R) * d ^ 2 := by ring
        exact h1.trans (mul_le_mul_of_nonneg_right hR_c0 (sq_nonneg d))
      linarith only [hpert, hwc_ge, hpert_le]
    -- Geodesic family `γ_t = γ_bvp (p_flow (-t)) (q_flow t)` for `t ∈ [0, M * d]`
    have hMd_pos : 0 < M * d := mul_pos (by linarith only [hM_ge]) hd_pos
    have ht_small_all : ∀ t ∈ Icc (0 : ℝ) (M * d),
        |t| ≤ r₀ / (4 * C₁) ∧ |-t| ≤ r₀ / (4 * C₁) := by
      intro t ht
      have ht_abs : |t| ≤ 2 * M * R := by
        rw [abs_of_nonneg ht.1]
        exact (ht.2.trans (mul_le_mul_of_nonneg_left hd_le_2R (by linarith only [hM_ge]))).trans_eq
          (by ring)
      exact ⟨ht_abs.trans h2MR_le, by rw [abs_neg]; exact ht_abs.trans h2MR_le⟩
    have hends_in_balls : ∀ t ∈ Icc (0 : ℝ) (M * d),
        p_flow (-t) ∈ euclidBall3 0 r_bvp ∧
        q_flow t ∈ euclidBall3 0 r_bvp ∧
        p_flow (-t) ∈ K_4r ∧
        p_flow (-t) ∈ H_L ∧
        q_flow t ∈ H_L := by
      intro t ht
      obtain ⟨ht_abs, hnt_abs⟩ := ht_small_all t ht
      have hC_pos : 0 < C₁ := by linarith only [hC₁_ge]
      have ht_half : |t| ≤ r₀ / (2 * C₁) :=
        ht_abs.trans (div_le_div_of_nonneg_left hr₀_pos.le (by positivity) (by linarith only [hC_pos]))
      have hnt_half : |-t| ≤ r₀ / (2 * C₁) := by rwa [abs_neg]
      have hp_H := (hp_flow_est (-t) hnt_half).1
      have hq_H := (hq_flow_est t ht_half).1
      have hc_lt := (mem_euclidBall3_iff_norm hr₀_pos).mp hc_r₀
      rw [sub_zero] at hc_lt
      have hp_disp : euclidNorm3 (p_flow (-t) - p) ≤ r₀ / 2 := by
        have h1 := hp_flow_lip 0 (-t)
        rw [hp_flow0, sub_zero] at h1
        have h2 : 2 * C₁ * |-t| ≤ r₀ / 2 := by
          have h3 := (le_div_iff₀ (by positivity : 0 < 4 * C₁)).mp hnt_abs
          linarith only [h3]
        exact h1.trans h2
      have hq_disp : euclidNorm3 (q_flow t - q) ≤ r₀ / 2 := by
        have h1 := hq_flow_lip 0 t
        rw [hq_flow0, sub_zero] at h1
        have h2 : 2 * C₁ * |t| ≤ r₀ / 2 := by
          have h3 := (le_div_iff₀ (by positivity : 0 < 4 * C₁)).mp ht_abs
          linarith only [h3]
        exact h1.trans h2
      have hp_norm_lt : euclidNorm3 (p_flow (-t)) < 3 * r₀ := by
        have h1 := euclidNorm3_triangle (p_flow (-t)) p 0
        have h2 := euclidNorm3_triangle p c 0
        simp only [sub_zero] at h1 h2
        linarith only [h1, h2, hp_disp, hpc_R, hc_lt, hR_lt, h4R₀_lt, hR₀_pos]
      have hq_norm_lt : euclidNorm3 (q_flow t) < 3 * r₀ := by
        have h1 := euclidNorm3_triangle (q_flow t) q 0
        have h2 := euclidNorm3_triangle q c 0
        simp only [sub_zero] at h1 h2
        linarith only [h1, h2, hq_disp, hqc_R, hc_lt, hR_lt, h4R₀_lt, hR₀_pos]
      refine ⟨(mem_euclidBall3_iff_norm hr_bvp_pos).mpr (by rw [sub_zero]; linarith only [hp_norm_lt, h4r₀_le_bvp, hr₀_pos]),
        (mem_euclidBall3_iff_norm hr_bvp_pos).mpr (by rw [sub_zero]; linarith only [hq_norm_lt, h4r₀_le_bvp, hr₀_pos]),
        (mem_euclidClosedBall3_iff_norm (by positivity)).mpr (by rw [sub_zero]; linarith only [hp_norm_lt, hr₀_pos]),
        hp_H, hq_H⟩
    -- Chord & velocity approximations on `t ∈ [0, M * d]`
    have hchord_and_vel : ∀ t ∈ Icc (0 : ℝ) (M * d),
        euclidNorm3 ((q_flow t - p_flow (-t)) - ((q - p) + (2 * t) • V_p)) ≤ K_err * d ^ 2 ∧
        euclidNorm3 (q_flow t - p_flow (-t)) ≤ K_Δ * d ∧
        (∀ s ∈ Icc (-1 / 4 : ℝ) (5 / 4),
          euclidNorm3 (V_bvp (p_flow (-t)) (q_flow t) s - ((q - p) + (2 * t) • V_p)) ≤
            K_vel * d ^ 2 ∧
          V_bvp (p_flow (-t)) (q_flow t) s ≠ 0) := by
      intro t ht
      obtain ⟨ht_abs, hnt_abs⟩ := ht_small_all t ht
      have hC_pos : 0 < C₁ := by linarith only [hC₁_ge]
      have ht_half : |t| ≤ r₀ / (2 * C₁) :=
        ht_abs.trans (div_le_div_of_nonneg_left hr₀_pos.le (by positivity) (by linarith only [hC_pos]))
      have hnt_half : |-t| ≤ r₀ / (2 * C₁) := by rwa [abs_neg]
      have hp_tay := (hp_flow_est (-t) hnt_half).2
      have hq_tay := (hq_flow_est t ht_half).2
      let rp : Vec3 := p_flow (-t) - (p + (-t) • V_p)
      let rq : Vec3 := q_flow t - (q + t • V_q)
      have hrew_Δ : (q_flow t - p_flow (-t)) - ((q - p) + (2 * t) • V_p) =
          (t • (V_q - V_p) + rq) + (-rp) := by
        dsimp [rp, rq]; ext i; simp; ring
      have ht_le_Md : t ≤ M * d := ht.2
      have ht2_le : t ^ 2 ≤ M ^ 2 * d ^ 2 := by
        have hms := mul_self_le_mul_self ht.1 ht_le_Md
        nlinarith only [hms]
      have herr1 : euclidNorm3 (t • (V_q - V_p)) ≤ 6 * C₁ * M * d ^ 2 := by
        rw [euclidNorm3_smul, abs_of_nonneg ht.1]
        calc t * euclidNorm3 (V_q - V_p)
            ≤ (M * d) * (6 * C₁ * d) :=
              mul_le_mul ht_le_Md hVq_Vp_le (euclidNorm3_nonneg _) (by positivity)
          _ = 6 * C₁ * M * d ^ 2 := by ring
      have hrp_le : euclidNorm3 rp ≤ 6 * C₁ ^ 2 * M ^ 2 * d ^ 2 := by
        dsimp [rp]
        rw [neg_sq] at hp_tay
        exact hp_tay.trans (by
          have h1 := mul_le_mul_of_nonneg_left ht2_le (by positivity : 0 ≤ 6 * C₁ ^ 2)
          linarith only [h1])
      have hrq_le : euclidNorm3 rq ≤ 6 * C₁ ^ 2 * M ^ 2 * d ^ 2 :=
        hq_tay.trans (by
          have h1 := mul_le_mul_of_nonneg_left ht2_le (by positivity : 0 ≤ 6 * C₁ ^ 2)
          linarith only [h1])
      have hΔ_err : euclidNorm3 ((q_flow t - p_flow (-t)) - ((q - p) + (2 * t) • V_p)) ≤
          K_err * d ^ 2 := by
        rw [hrew_Δ, hK_err_eq]
        have h1 := euclidNorm3_add_le (t • (V_q - V_p) + rq) (-rp)
        have h2 := euclidNorm3_add_le (t • (V_q - V_p)) rq
        rw [euclidNorm3_neg] at h1
        linarith only [h1, h2, herr1, hrp_le, hrq_le]
      have hKerr_d2_le_d : K_err * d ^ 2 ≤ d := by
        have h1 : K_err * d ≤ 1 :=
          (mul_le_mul_of_nonneg_left hd_le_2R hK_err_pos.le).trans h2Kerr_R
        nlinarith only [h1, hd_pos]
      have hlin_le : euclidNorm3 ((q - p) + (2 * t) • V_p) ≤ (2 * M * C₁ + 1) * d := by
        refine (euclidNorm3_add_le _ _).trans ?_
        have h2t_nn : 0 ≤ 2 * t := by
          have ht0 := ht.1
          linarith only [ht0]
        rw [euclidNorm3_smul, abs_of_nonneg h2t_nn]
        have h1 : (2 * t) * euclidNorm3 V_p ≤ (2 * M * C₁) * d := by
          have hm := mul_le_mul (by linarith only [ht_le_Md] : 2 * t ≤ 2 * (M * d)) hVp_norm_le
            (euclidNorm3_nonneg _) (by positivity)
          linarith only [hm]
        change euclidNorm3 (q - p) + 2 * t * euclidNorm3 V_p ≤ (2 * M * C₁ + 1) * euclidNorm3 (q - p)
        dsimp only [d] at h1
        linarith only [h1]
      have hΔ_le : euclidNorm3 (q_flow t - p_flow (-t)) ≤ K_Δ * d := by
        have htri := euclidNorm3_triangle (q_flow t - p_flow (-t)) ((q - p) + (2 * t) • V_p) 0
        simp only [sub_zero] at htri
        rw [hK_Δ_eq]
        linarith only [htri, hΔ_err, hKerr_d2_le_d, hlin_le]
      obtain ⟨hp_bvp, hq_bvp, _, _, _⟩ := hends_in_balls t ht
      have hbvp_t := hgeo_bvp (p_flow (-t)) hp_bvp (q_flow t) hq_bvp
      refine ⟨hΔ_err, hΔ_le, fun s hs => ?_⟩
      have hV_s_diff := hbvp_t.2.2.2.2.2.2.2.2.1 s hs
      have hΔ_sq_le : euclidSqFin 3 (q_flow t - p_flow (-t)) ≤ K_Δ ^ 2 * d ^ 2 := by
        rw [← sq_euclidNorm3']
        have hms := mul_self_le_mul_self (euclidNorm3_nonneg _) hΔ_le
        nlinarith only [hms]
      have hV_err : euclidNorm3 (V_bvp (p_flow (-t)) (q_flow t) s - ((q - p) + (2 * t) • V_p)) ≤
          K_vel * d ^ 2 := by
        have htri := euclidNorm3_triangle (V_bvp (p_flow (-t)) (q_flow t) s)
          (q_flow t - p_flow (-t)) ((q - p) + (2 * t) • V_p)
        have h1 : C_bvp * euclidSqFin 3 (q_flow t - p_flow (-t)) ≤ C_bvp * K_Δ ^ 2 * d ^ 2 := by
          have hm := mul_le_mul_of_nonneg_left hΔ_sq_le (by linarith only [hC_bvp_ge])
          linarith only [hm]
        rw [hK_vel_eq]
        linarith only [htri, hV_s_diff, h1, hΔ_err]
      -- Nonvanishing of `V_bvp` via projection onto `w ∈ V_p^⊥`
      refine ⟨hV_err, fun hV0 => ?_⟩
      let e_s : Vec3 := V_bvp (p_flow (-t)) (q_flow t) s - ((q - p) + (2 * t) • V_p)
      have hdot_w : euclidDot3 w (V_bvp (p_flow (-t)) (q_flow t) s) =
          euclidSqFin 3 w + euclidDot3 w e_s := by
        have h1 : V_bvp (p_flow (-t)) (q_flow t) s = (w + u_rem + (2 * t) • V_p) + e_s := by
          dsimp [e_s, w]; abel
        rw [h1]
        have h2 : euclidDot3 w ((w + u_rem + (2 * t) • V_p) + e_s) =
            euclidSqFin 3 w + (α_par + 2 * t) * euclidDot3 w V_p + euclidDot3 w e_s := by
          dsimp [u_rem]; unfold euclidDot3 euclidSqFin
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
        rw [h2, hw_orth_Vp]; ring
      rw [hV0] at hdot_w
      have hdot0 : euclidDot3 w 0 = 0 := by unfold euclidDot3; simp
      rw [hdot0] at hdot_w
      have hw_sq_ge : (9 / 16 : ℝ) * d ^ 2 ≤ euclidSqFin 3 w := by
        rw [← sq_euclidNorm3']
        have hms := mul_self_le_mul_self (by positivity) hw_norm_ge
        nlinarith only [hms]
      have hwe_abs : |euclidDot3 w e_s| ≤ (5 / 4 : ℝ) * K_vel * d ^ 3 := by
        have hcs := abs_euclidDot3_le w e_s
        rw [← euclidNorm3_eq_sqrt, ← euclidNorm3_eq_sqrt] at hcs
        have hm := mul_le_mul hw_norm_le hV_err (euclidNorm3_nonneg _) (by positivity)
        have halg : (5 / 4 : ℝ) * d * (K_vel * d ^ 2) = (5 / 4 : ℝ) * K_vel * d ^ 3 := by ring
        change euclidNorm3 e_s ≤ K_vel * d ^ 2 at hV_err
        linarith only [hcs, hm, halg]
      have h5K_le : (5 / 4 : ℝ) * K_vel * d ≤ 1 / 4 :=
        (mul_le_mul_of_nonneg_left hd_le_2R (by positivity : 0 ≤ (5 / 4 : ℝ) * K_vel)).trans
          h5Kvel_2R
      have hwe_le : |euclidDot3 w e_s| ≤ (1 / 4 : ℝ) * d ^ 2 :=
        hwe_abs.trans (by
          have hm := mul_le_mul_of_nonneg_right h5K_le (sq_nonneg d)
          have halg : (5 / 4 : ℝ) * K_vel * d * d ^ 2 = (5 / 4 : ℝ) * K_vel * d ^ 3 := by ring
          linarith only [hm, halg])
      have hwe_ge := (abs_le.mp hwe_le).1
      have hd2_pos := sq_pos_of_pos hd_pos
      linarith only [hdot_w, hw_sq_ge, hwe_ge, hd2_pos]
    -- Sign change of `Q_vel t = quadForm3 (h_L (p_flow (-t))) (V_bvp (p_flow (-t)) (q_flow t) 0)`
    -- between `t = 0` (`> 0`) and `t = M * d` (`< 0`)
    let Q_vel : ℝ → ℝ := fun t =>
      quadForm3 (h_L (p_flow (-t))) (V_bvp (p_flow (-t)) (q_flow t) 0)
    have hQ0_pos : 0 < Q_vel 0 := by
      dsimp [Q_vel]
      rw [neg_zero, hp_flow0, hq_flow0]
      have hlip_pc := (abs_le.mp (hhL_quad_lip c hc_K4r p hp_K4r (q - p))).1
      rw [hpc_R] at hlip_pc
      have he0_le : euclidNorm3 (V_bvp p q 0 - (q - p)) ≤ (2 * K_vel * R) * d := by
        have h1 := ((hchord_and_vel 0 ⟨le_rfl, hMd_pos.le⟩).2.2 0 (by constructor <;> norm_num)).1
        rw [neg_zero, hp_flow0, hq_flow0, two_mul, zero_add, zero_smul, add_zero] at h1
        exact h1.trans (by
          have hm := mul_le_mul_of_nonneg_left hd_le_2R (mul_nonneg hK_vel_pos.le hd_pos.le)
          have halg : K_vel * d * (2 * R) = (2 * K_vel * R) * d := by ring
          have halg0 : K_vel * d * d = K_vel * d ^ 2 := by ring
          linarith only [hm, halg, halg0])
      have hpert0 := (abs_le.mp (hhL_quad_pert p hp_K4r (q - p) (V_bvp p q 0 - (q - p)))).1
      rw [add_sub_cancel] at hpert0
      have hpert0_bd :
          L_h * (2 * euclidNorm3 (q - p) + euclidNorm3 (V_bvp p q 0 - (q - p))) *
              euclidNorm3 (V_bvp p q 0 - (q - p)) ≤
            (6 * L_h * K_vel * R) * d ^ 2 := by
        have hsum_le : 2 * euclidNorm3 (q - p) + euclidNorm3 (V_bvp p q 0 - (q - p)) ≤ 3 * d := by
          have hm := mul_le_mul_of_nonneg_right h2Kvel_R hd_pos.le
          change 2 * d + euclidNorm3 (V_bvp p q 0 - (q - p)) ≤ 3 * d
          linarith only [he0_le, hm]
        have hL_nn : 0 ≤ L_h := by linarith only [hL_h_ge]
        calc L_h * (2 * euclidNorm3 (q - p) + euclidNorm3 (V_bvp p q 0 - (q - p))) *
                euclidNorm3 (V_bvp p q 0 - (q - p))
            ≤ (L_h * (3 * d)) * ((2 * K_vel * R) * d) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hsum_le hL_nn) he0_le
                (euclidNorm3_nonneg _) (by positivity)
          _ = (6 * L_h * K_vel * R) * d ^ 2 := by ring
      have hqp_sq : euclidSqFin 3 (q - p) = d ^ 2 := by rw [← sq_euclidNorm3']
      rw [hqp_sq] at hlip_pc
      have hsum_err : (L_h * R + 6 * L_h * K_vel * R) * d ^ 2 ≤ (c₀ / 2) * d ^ 2 :=
        mul_le_mul_of_nonneg_right hR_small0 (sq_nonneg d)
      have hcd2_pos : 0 < (c₀ / 2) * d ^ 2 := mul_pos (half_pos hc₀_pos) (sq_pos_of_pos hd_pos)
      linarith only [hqp_hc_ge, hlip_pc, hpert0, hpert0_bd, hsum_err, hcd2_pos]
    have hQMd_neg : Q_vel (M * d) < 0 := by
      let t₁ : ℝ := M * d
      have ht₁_Icc : t₁ ∈ Icc (0 : ℝ) (M * d) := ⟨hMd_pos.le, le_rfl⟩
      let u_M : Vec3 := (q - p) + (2 * t₁) • V_p
      have hu_M_norm : euclidNorm3 u_M ≤ K_Δ * d := by
        refine (euclidNorm3_add_le _ _).trans ?_
        rw [euclidNorm3_smul, abs_of_nonneg (by dsimp [t₁]; positivity)]
        have h1 : (2 * t₁) * euclidNorm3 V_p ≤ (2 * M * C₁) * d := by
          dsimp [t₁]
          have hm := mul_le_mul_of_nonneg_left hVp_norm_le (by positivity : 0 ≤ 2 * (M * d))
          linarith only [hm]
        change d + 2 * t₁ * euclidNorm3 V_p ≤ K_Δ * d
        rw [hK_Δ_eq]
        linarith only [h1, hd_pos]
      have hu_M_sq : euclidSqFin 3 u_M ≤ K_Δ ^ 2 * d ^ 2 := by
        rw [← sq_euclidNorm3']
        have hms := mul_self_le_mul_self (euclidNorm3_nonneg u_M) hu_M_norm
        nlinarith only [hms]
      -- `quadForm3 (h_L p) u_M ≤ -2 * d ^ 2`
      have hq_uM_p : quadForm3 (h_L p) u_M ≤ -2 * d ^ 2 := by
        have hexp : quadForm3 (h_L p) u_M =
            quadForm3 (h_L p) (q - p) +
              (2 * t₁) * bilinForm3 (h_L p) (q - p) V_p +
              (2 * t₁) * bilinForm3 (h_L p) V_p (q - p) +
              (2 * t₁) ^ 2 * quadForm3 (h_L p) V_p := by
          dsimp [u_M]; unfold quadForm3 bilinForm3
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
        rw [hexp, hVp_quad]
        have hb0 : quadForm3 (h_L p) (q - p) ≤ L_h * d ^ 2 := by
          have h1 := (le_abs_self _).trans (hhL_bilin_bd p hp_K4r (q - p) (q - p))
          change quadForm3 (h_L p) (q - p) ≤ L_h * d * d at h1
          have halg : L_h * d * d = L_h * d ^ 2 := by ring
          linarith only [h1, halg]
        have hb1 : bilinForm3 (h_L p) (q - p) V_p ≤ L_h * C₁ * d := by
          have h1 := (le_abs_self _).trans (hhL_bilin_bd p hp_K4r (q - p) V_p)
          have h2 : L_h * d * euclidNorm3 V_p ≤ L_h * d * C₁ :=
            mul_le_mul_of_nonneg_left hVp_norm_le (mul_nonneg (by linarith only [hL_h_ge]) hd_pos.le)
          change bilinForm3 (h_L p) (q - p) V_p ≤ L_h * d * euclidNorm3 V_p at h1
          linarith only [h1, h2]
        have hb2 : bilinForm3 (h_L p) V_p (q - p) ≤ L_h * C₁ * d := by
          have h1 := (le_abs_self _).trans (hhL_bilin_bd p hp_K4r V_p (q - p))
          have h2 : L_h * euclidNorm3 V_p * d ≤ L_h * C₁ * d :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hVp_norm_le (by linarith only [hL_h_ge])) hd_pos.le
          change bilinForm3 (h_L p) V_p (q - p) ≤ L_h * euclidNorm3 V_p * d at h1
          linarith only [h1, h2]
        dsimp [t₁]
        have hd2_nn := sq_nonneg d
        nlinarith only [hb0, hb1, hb2, hM_quad, hd2_nn, hMd_pos]
      -- Shift metric from `p` to `p_flow (-t₁)` and velocity from `u_M` to `V_bvp ... 0`
      have hp1_K4r : p_flow (-t₁) ∈ K_4r := (hends_in_balls t₁ ht₁_Icc).2.2.1
      have hp1_disp : euclidNorm3 (p_flow (-t₁) - p) ≤ 4 * C₁ * M * R := by
        have h1 := hp_flow_lip 0 (-t₁)
        rw [hp_flow0, sub_zero, abs_neg, abs_of_pos hMd_pos] at h1
        have h2 : 2 * C₁ * (M * d) ≤ 2 * C₁ * (M * (2 * R)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hd_le_2R (by linarith only [hM_ge]))
            (by linarith only [hC₁_ge])
        dsimp [t₁] at h1
        linarith only [h1, h2]
      have hlip_M := (le_abs_self _).trans (hhL_quad_lip p hp_K4r (p_flow (-t₁)) hp1_K4r u_M)
      have hlip_M_bd : L_h * euclidNorm3 (p_flow (-t₁) - p) * euclidSqFin 3 u_M ≤
          (1 / 2 : ℝ) * d ^ 2 := by
        have h1 : L_h * euclidNorm3 (p_flow (-t₁) - p) * euclidSqFin 3 u_M ≤
            (4 * L_h * C₁ * M * K_Δ ^ 2 * R) * d ^ 2 := by
          have ha : L_h * euclidNorm3 (p_flow (-t₁) - p) ≤ 4 * L_h * C₁ * M * R := by
            have hm := mul_le_mul_of_nonneg_left hp1_disp (by linarith only [hL_h_ge] : 0 ≤ L_h)
            linarith only [hm]
          have hb := mul_le_mul ha hu_M_sq (euclidSqFin_nonneg 3 u_M) (by positivity)
          linarith only [hb]
        exact h1.trans (mul_le_mul_of_nonneg_right hR_m1 (sq_nonneg d))
      let e_M : Vec3 := V_bvp (p_flow (-t₁)) (q_flow t₁) 0 - u_M
      have he_M_le : euclidNorm3 e_M ≤ (2 * K_vel * R) * d := by
        have h1 := ((hchord_and_vel t₁ ht₁_Icc).2.2 0 (by constructor <;> norm_num)).1
        change euclidNorm3 e_M ≤ K_vel * d ^ 2 at h1
        exact h1.trans (by
          have hm := mul_le_mul_of_nonneg_left hd_le_2R (mul_nonneg hK_vel_pos.le hd_pos.le)
          have halg : K_vel * d * (2 * R) = (2 * K_vel * R) * d := by ring
          have halg0 : K_vel * d * d = K_vel * d ^ 2 := by ring
          linarith only [hm, halg, halg0])
      have hpert_M := (le_abs_self _).trans (hhL_quad_pert (p_flow (-t₁)) hp1_K4r u_M e_M)
      rw [add_sub_cancel] at hpert_M
      have hpert_M_bd : L_h * (2 * euclidNorm3 u_M + euclidNorm3 e_M) * euclidNorm3 e_M ≤
          (1 / 2 : ℝ) * d ^ 2 := by
        have hsum_u : 2 * euclidNorm3 u_M + euclidNorm3 e_M ≤ (2 * K_Δ + 1) * d := by
          have hm := mul_le_mul_of_nonneg_right h2Kvel_R hd_pos.le
          linarith only [hu_M_norm, he_M_le, hm]
        have h1 : L_h * (2 * euclidNorm3 u_M + euclidNorm3 e_M) * euclidNorm3 e_M ≤
            (2 * L_h * (2 * K_Δ + 1) * K_vel * R) * d ^ 2 := by
          have hL_nn : 0 ≤ L_h := by linarith only [hL_h_ge]
          calc L_h * (2 * euclidNorm3 u_M + euclidNorm3 e_M) * euclidNorm3 e_M
              ≤ (L_h * ((2 * K_Δ + 1) * d)) * ((2 * K_vel * R) * d) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hsum_u hL_nn) he_M_le
                  (euclidNorm3_nonneg _) (by positivity)
            _ = (2 * L_h * (2 * K_Δ + 1) * K_vel * R) * d ^ 2 := by ring
        exact h1.trans (mul_le_mul_of_nonneg_right hR_m2 (sq_nonneg d))
      dsimp [Q_vel]
      change quadForm3 (h_L (p_flow (-t₁))) (V_bvp (p_flow (-t₁)) (q_flow t₁) 0) < 0
      have hd2_pos := sq_pos_of_pos hd_pos
      linarith only [hq_uM_p, hlip_M, hlip_M_bd, hpert_M, hpert_M_bd, hd2_pos]
    -- Continuity of `Q_vel` on `[0, M * d]` and intermediate value `t_* ∈ [0, M * d]` with `Q_vel t_* = 0`
    have hp_flow_cont : Continuous p_flow := by
      rw [Metric.continuous_iff]
      intro t₁ ε hε
      have hC_pos : 0 < C₁ := by linarith only [hC₁_ge]
      refine ⟨ε / (4 * C₁), by positivity, fun t₂ ht₂ => ?_⟩
      rw [dist_eq_norm]
      refine lt_of_le_of_lt (norm_pi_le_euclidNorm3 _)
        (lt_of_le_of_lt (hp_flow_lip t₁ t₂) ?_)
      rw [Real.dist_eq] at ht₂
      have h1 := mul_lt_mul_of_pos_left ht₂ (by positivity : 0 < 2 * C₁)
      have h2 : 2 * C₁ * (ε / (4 * C₁)) = ε / 2 := by field_simp [ne_of_gt hC_pos]; ring
      linarith only [h1, h2, hε]
    have hq_flow_cont : Continuous q_flow := by
      rw [Metric.continuous_iff]
      intro t₁ ε hε
      have hC_pos : 0 < C₁ := by linarith only [hC₁_ge]
      refine ⟨ε / (4 * C₁), by positivity, fun t₂ ht₂ => ?_⟩
      rw [dist_eq_norm]
      refine lt_of_le_of_lt (norm_pi_le_euclidNorm3 _)
        (lt_of_le_of_lt (hq_flow_lip t₁ t₂) ?_)
      rw [Real.dist_eq] at ht₂
      have h1 := mul_lt_mul_of_pos_left ht₂ (by positivity : 0 < 2 * C₁)
      have h2 : 2 * C₁ * (ε / (4 * C₁)) = ε / 2 := by field_simp [ne_of_gt hC_pos]; ring
      linarith only [h1, h2, hε]
    have hQ_cont : ContinuousOn Q_vel (Icc (0 : ℝ) (M * d)) := by
      have hends_cont : Continuous (fun t : ℝ => (p_flow (-t), q_flow t)) :=
        (hp_flow_cont.comp continuous_neg).prodMk hq_flow_cont
      have hV0_t_cont : ContinuousOn
          (fun t : ℝ => V_bvp (p_flow (-t)) (q_flow t) 0) (Icc (0 : ℝ) (M * d)) :=
        hV0_bvp_cont.comp hends_cont.continuousOn fun t ht =>
          ⟨(hends_in_balls t ht).1, (hends_in_balls t ht).2.1⟩
      have hhL_t_cont : ∀ i j : Fin 3,
          ContinuousOn (fun t : ℝ => h_L (p_flow (-t)) i j) (Icc (0 : ℝ) (M * d)) :=
        fun i j => ((hhL_cd i j).continuousOn.mono hK_4r_sub_UL).comp
          (hp_flow_cont.comp continuous_neg).continuousOn fun t ht =>
            (hends_in_balls t ht).2.2.1
      dsimp [Q_vel]; unfold quadForm3 bilinForm3
      exact continuousOn_finsetSum univ fun i _ => continuousOn_finsetSum univ fun j _ =>
        ((((continuous_apply i).comp_continuousOn hV0_t_cont).mul (hhL_t_cont i j)).mul
          ((continuous_apply j).comp_continuousOn hV0_t_cont))
    obtain ⟨t_star, ht_star_Icc, hQ_zero⟩ :=
      intermediate_value_Icc' hMd_pos.le hQ_cont ⟨hQMd_neg.le, hQ0_pos.le⟩
    -- Lift the `h_L`-null geodesic `γ_x := γ_bvp (p_flow (-t_star)) (q_flow t_star)` to `S.openErgoregion3`
    obtain ⟨hp_s_bvp, hq_s_bvp, _, hp_s_HL, hq_s_HL⟩ := hends_in_balls t_star ht_star_Icc
    have hbvp_star := hgeo_bvp (p_flow (-t_star)) hp_s_bvp (q_flow t_star) hq_s_bvp
    obtain ⟨hγx_cd, hγx_in_9r, hγx0, hγx1, hγx_hd, hVx_hd, hAx_geo, hγx_qconst,
      _, hγx_mid, hγx_len⟩ := hbvp_star
    let γ_x : ℝ → Vec3 := γ_bvp (p_flow (-t_star)) (q_flow t_star)
    let V_x : ℝ → Vec3 := V_bvp (p_flow (-t_star)) (q_flow t_star)
    let A_x : ℝ → Vec3 := A_bvp (p_flow (-t_star)) (q_flow t_star)
    let γ_q : ℝ → Vec3 := fun s => φ_L (γ_x s)
    let V_q_curve : ℝ → Vec3 := fun s => L.mulVec (V_x s)
    let A_q_curve : ℝ → Vec3 := fun s => L.mulVec (A_x s)
    have hγq_cd : ContDiffOn ℝ (⊤ : ℕ∞) γ_q (Ioo (-1 / 4 : ℝ) (5 / 4)) :=
      hφ_cd.comp_contDiffOn hγx_cd
    have hγx_in_K9r : ∀ s ∈ Ioo (-1 / 4 : ℝ) (5 / 4),
        γ_x s ∈ euclidClosedBall3 0 (9 * r_bvp) := fun s hs =>
      (mem_euclidClosedBall3_iff_norm (by positivity)).mpr
        ((mem_euclidBall3_iff_norm (by positivity)).mp (hγx_in_9r s hs)).le
    have hγq_erg : ∀ s ∈ Ioo (-1 / 4 : ℝ) (5 / 4), γ_q s ∈ S.openErgoregion3 :=
      fun s hs => hU_amb_erg (h9r_bvp_sub (hγx_in_K9r s hs))
    have hγq_hd : ∀ s ∈ Ioo (-1 / 4 : ℝ) (5 / 4), ∀ i : Fin 3,
        HasDerivAt (fun r => γ_q r i) (V_q_curve s i) s := by
      intro s hs i
      have hfn : (fun r => γ_q r i) = fun r => q₀ i + ∑ j : Fin 3, L i j * γ_x r j := by
        ext r; dsimp [γ_q, φ_L]; simp [Matrix.mulVec, dotProduct]
      rw [hfn]
      have hsum := HasDerivAt.fun_sum fun j (_ : j ∈ (univ : Finset (Fin 3))) =>
        (hγx_hd s hs j).const_mul (L i j)
      simpa [V_q_curve, Matrix.mulVec, dotProduct] using hsum.const_add (q₀ i)
    have hVq_hd : ∀ s ∈ Ioo (-1 / 4 : ℝ) (5 / 4), ∀ i : Fin 3,
        HasDerivAt (fun r => V_q_curve r i) (A_q_curve s i) s := by
      intro s hs i
      have hfn : (fun r => V_q_curve r i) = fun r => ∑ j : Fin 3, L i j * V_x r j := by
        ext r; dsimp [V_q_curve]; simp [Matrix.mulVec, dotProduct]
      rw [hfn]
      have hsum := HasDerivAt.fun_sum fun j (_ : j ∈ (univ : Finset (Fin 3))) =>
        (hVx_hd s hs j).const_mul (L i j)
      simpa [A_q_curve, Matrix.mulVec, dotProduct] using hsum
    have hVq_ne : ∀ s ∈ Ioo (-1 / 4 : ℝ) (5 / 4), V_q_curve s ≠ 0 := by
      intro s hs hzero
      have hVx_ne := ((hchord_and_vel t_star ht_star_Icc).2.2 s ⟨hs.1.le, hs.2.le⟩).2
      apply hVx_ne
      have := congr_arg L⁻¹.mulVec hzero
      rwa [Matrix.mulVec_zero, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul L hL,
        Matrix.one_mulVec] at this
    have hVq_null : ∀ s ∈ Ioo (-1 / 4 : ℝ) (5 / 4),
        quadForm3 (quotientMetric3 S (γ_q s)) (V_q_curve s) = 0 := by
      intro s hs
      have hpull : quadForm3 (quotientMetric3 S (γ_q s)) (V_q_curve s) =
          quadForm3 (h_L (γ_x s)) (V_x s) := by
        dsimp [h_L, h, γ_q, V_q_curve]; unfold quadForm3 bilinForm3
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three]
        ring
      rw [hpull, hγx_qconst s hs]
      exact hQ_zero
    have hVq_pre : ∀ s ∈ Ioo (-1 / 4 : ℝ) (5 / 4), ∃ κ : ℝ, ∀ k : Fin 3,
        A_q_curve s k +
          ∑ i : Fin 3, ∑ j : Fin 3,
            christoffel3 (quotientMetric3 S) (γ_q s) k i j * V_q_curve s i * V_q_curve s j =
          κ * V_q_curve s k := by
      intro s hs
      refine ⟨0, fun k => ?_⟩
      rw [zero_mul]
      have hpush := christoffel3_linearChart_pushforward S.isOpen_openErgoregion3
        (fun i j => (contDiffOn_quotientMetric3 S i j).mono fun z hz => S.Q_sub_Ω₃ hz.1)
        (fun z hz => isUnit_iff_ne_zero.mpr (ne_of_lt (isLorentzianMatrix3_quotientMetric3 S hz).det_neg))
        hL (hγq_erg s hs) (V_x s) k
      dsimp [A_q_curve, V_q_curve, γ_q, φ_L]
      rw [← hpush]
      have hsum_zero : A_x s +
          (fun m => ∑ a : Fin 3, ∑ b : Fin 3, christoffel3 h_L (γ_x s) m a b * V_x s a * V_x s b) = 0 := by
        ext m; exact hAx_geo s hs m
      have hadd := congr_fun (Matrix.mulVec_add L (A_x s)
        (fun m => ∑ a : Fin 3, ∑ b : Fin 3, christoffel3 h_L (γ_x s) m a b * V_x s a * V_x s b)) k
      rw [hsum_zero, Matrix.mulVec_zero] at hadd
      exact hadd.symm
    obtain ⟨hS_nn, _, γ_euc, v_euc, heuc0, heuc1, heuc_sub, heuc_surj,
      heuc_pos_hd, heuc_vel_hd, heuc_props⟩ :=
      lift_quotientNullPregeodesic3_to_euclidUnitTOrthNullGeod4 S
        (by norm_num : (-1 / 4 : ℝ) < 0) (zero_le_one : (0 : ℝ) ≤ 1)
        (by norm_num : (1 : ℝ) < 5 / 4)
        hγq_cd hγq_erg hγq_hd hVq_hd hVq_ne hVq_null hVq_pre
    let S_len : ℝ := ∫ s in (0 : ℝ)..1, Real.sqrt (euclidSq4 (horLift4 S (γ_q s) (V_q_curve s)))
    -- Bound `S_len < ε₀`
    have hIcc_Ioo : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → s ∈ Ioo (-1 / 4 : ℝ) (5 / 4) :=
      fun ⟨h0, h1⟩ => ⟨by linarith only [h0], by linarith only [h1]⟩
    have hS_len_lt : S_len < ε₀ := by
      have hVx_cont : ContinuousOn (fun s : ℝ => Real.sqrt (euclidSqFin 3 (V_x s))) (Icc 0 1) := by
        have hpi : ContinuousOn V_x (Icc 0 1) :=
          continuousOn_pi.mpr fun i s hs =>
            (hVx_hd s (hIcc_Ioo hs) i).continuousAt.continuousWithinAt
        exact continuous_euclidNorm3.comp_continuousOn hpi
      have hhor_cont : ContinuousOn
          (fun s : ℝ => Real.sqrt (euclidSq4 (horLift4 S (γ_q s) (V_q_curve s)))) (Icc 0 1) := by
        have hpt_s : ContinuousOn (fun s : ℝ => spacetimePoint4 0 (γ_q s)) (Icc 0 1) :=
          (contDiff_spacetimePoint4.continuous.comp
            (continuous_const.prodMk continuous_id)).comp_continuousOn
            (hγq_cd.continuousOn.mono fun _ hs => hIcc_Ioo hs)
        have hVq_cont : ContinuousOn V_q_curve (Icc 0 1) :=
          continuousOn_pi.mpr fun i s hs =>
            (hVq_hd s (hIcc_Ioo hs) i).continuousAt.continuousWithinAt
        have hg_s : ∀ μ ν : Fin 4,
            ContinuousOn (fun s : ℝ => S.g (spacetimePoint4 0 (γ_q s)) μ ν) (Icc 0 1) :=
          fun μ ν => (S.vacuum.smooth μ ν).continuousOn.comp hpt_s fun _ hs =>
            (mem_stationaryCylinder4_spacetimePoint4 S.Ω₃ 0 _).mpr
              (S.Q_sub_Ω₃ (hγq_erg _ (hIcc_Ioo hs)).1)
        have hhor_pi : ContinuousOn (fun s : ℝ => horLift4 S (γ_q s) (V_q_curve s)) (Icc 0 1) := by
          refine continuousOn_pi.mpr fun μ => Fin.cases ?_ (fun i => ?_) μ
          · have hnum : ContinuousOn
                (fun s : ℝ => -(∑ j : Fin 3,
                  S.g (spacetimePoint4 0 (γ_q s)) 0 j.succ * V_q_curve s j)) (Icc 0 1) :=
              (continuousOn_finsetSum univ fun j _ =>
                (hg_s 0 j.succ).mul ((continuous_apply j).comp_continuousOn hVq_cont)).neg
            exact (hnum.div (hg_s 0 0) fun _ hs => by
              have hpos := (hγq_erg _ (hIcc_Ioo hs)).2
              rw [S.killingNorm_stationary_eq_g00] at hpos
              exact ne_of_gt hpos).congr fun _ _ => rfl
          · exact ((continuous_apply i).comp_continuousOn hVq_cont).congr fun _ _ => rfl
        have hsq4_c : Continuous euclidSq4 := by
          simpa [sub_zero] using (contDiff_euclidSqFin_sub 4 0).continuous
        exact Real.continuous_sqrt.comp_continuousOn (hsq4_c.comp_continuousOn hhor_pi)
      have hint_le : S_len ≤
          ∫ s in (0 : ℝ)..1, (C_lift * Real.sqrt (euclidSqFin 3 (V_x s))) := by
        refine intervalIntegral.integral_mono_on zero_le_one
          (hhor_cont.intervalIntegrable_of_Icc zero_le_one)
          ((continuousOn_const.mul hVx_cont).intervalIntegrable_of_Icc zero_le_one)
          fun s hs => hhorLift_bd (γ_x s) (hγx_in_K9r s (hIcc_Ioo hs)) (V_x s)
      rw [intervalIntegral.integral_const_mul] at hint_le
      have h1 : C_lift * (∫ s in (0 : ℝ)..1, Real.sqrt (euclidSqFin 3 (V_x s))) ≤
          C_lift * (C_bvp * (K_Δ * (2 * R))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith only [hC_lift_ge])
        refine hγx_len.trans (mul_le_mul_of_nonneg_left ?_ (by linarith only [hC_bvp_ge]))
        exact ((hchord_and_vel t_star ht_star_Icc).2.1).trans
          (mul_le_mul_of_nonneg_left hd_le_2R (by linarith only [hK_Δ_ge]))
      exact lt_of_le_of_lt (hint_le.trans h1) hR_len_lt
    -- Short `T`-null geodesic convexity of `H` forces `γ_q (1 / 2) ∈ H` (`γ_x (1 / 2) ∈ H_L`)
    have hgeo_euc : IsEuclidUnitTOrthNullGeodOn4 S 0 S_len γ_euc v_euc :=
      { le_endpoints := hS_nn
        in_exterior := fun s hs => by
          obtain ⟨t, ht, hproj⟩ := heuc_sub s hs
          show spatialProj4 (γ_euc s) ∈ S.Q
          rw [hproj]
          exact (hγq_erg t (hIcc_Ioo ht)).1
        deriv_pos := heuc_pos_hd
        deriv_vel := heuc_vel_hd
        unit_speed := fun s hs => (heuc_props s hs).1
        null_vel := fun s hs => (heuc_props s hs).2.1
        orth_T := fun s hs => (heuc_props s hs).2.2 }
    have ha_H : spatialProj4 (γ_euc 0) ∈ H := by
      rw [heuc0]; dsimp [γ_q, γ_x]; rw [hγx0]; exact hp_s_HL
    have hb_H : spatialProj4 (γ_euc S_len) ∈ H := by
      rw [heuc1]; dsimp [γ_q, γ_x]; rw [hγx1]; exact hq_s_HL
    obtain ⟨s_mid, hs_mid_Icc, hproj_mid⟩ :=
      heuc_surj (1 / 2) (by constructor <;> norm_num)
    have hmid_in_H : γ_q (1 / 2) ∈ H := by
      rw [← hproj_mid]
      exact hfam.H_short_null_convex hgeo_euc (by simpa only [sub_zero] using hS_len_lt)
        ha_H hb_H s_mid hs_mid_Icc
    have hz_in_HL : γ_x (1 / 2) ∈ H_L := hmid_in_H
    -- Midpoint calculation `(4.25)`: `z = γ_x (1 / 2) ∈ euclidBall3 c R \ H_L`, contradiction!
    let z : Vec3 := γ_x (1 / 2)
    let m : Vec3 := (1 / 2 : ℝ) • (p + q)
    have hm_c_sq : euclidSqFin 3 (m - c) = R ^ 2 - d ^ 2 / 4 := by
      have hpc_sq : euclidSqFin 3 (p - c) = R ^ 2 := by rw [← sq_euclidNorm3', hpc_R]
      have hqc_sq : euclidSqFin 3 (q - c) = R ^ 2 := by rw [← sq_euclidNorm3', hqc_R]
      have hqp_sq : euclidSqFin 3 (q - p) = d ^ 2 := by rw [← sq_euclidNorm3']
      have hpara : 4 * euclidSqFin 3 (m - c) + euclidSqFin 3 (q - p) =
          2 * euclidSqFin 3 (p - c) + 2 * euclidSqFin 3 (q - c) := by
        dsimp [m]; unfold euclidSqFin
        simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Fin.sum_univ_three]
        ring
      rw [hpc_sq, hqc_sq, hqp_sq] at hpara
      linarith only [hpara]
    have hmc_norm_le : euclidNorm3 (m - c) ≤ R := by
      rw [euclidNorm3_eq_sqrt, hm_c_sq]
      have hd2_nn := sq_nonneg d
      exact (Real.sqrt_le_sqrt (by linarith only [hd2_nn])).trans_eq (Real.sqrt_sq hR_pos.le)
    have hzm_le : euclidNorm3 (z - m) ≤ K_mid * d ^ 2 := by
      obtain ⟨ht_abs, hnt_abs⟩ := ht_small_all t_star ht_star_Icc
      have hC_pos : 0 < C₁ := by linarith only [hC₁_ge]
      have ht_half : |t_star| ≤ r₀ / (2 * C₁) :=
        ht_abs.trans (div_le_div_of_nonneg_left hr₀_pos.le (by positivity) (by linarith only [hC_pos]))
      have hnt_half : |-t_star| ≤ r₀ / (2 * C₁) := by rwa [abs_neg]
      have hp_tay := (hp_flow_est (-t_star) hnt_half).2
      have hq_tay := (hq_flow_est t_star ht_half).2
      rw [neg_sq] at hp_tay
      let rp : Vec3 := p_flow (-t_star) - (p + (-t_star) • V_p)
      let rq : Vec3 := q_flow t_star - (q + t_star • V_q)
      have havg_rew :
          (1 / 2 : ℝ) • (p_flow (-t_star) + q_flow t_star) - m =
            (1 / 2 : ℝ) • ((t_star • (V_q - V_p) + rp) + rq) := by
        dsimp [m, rp, rq]; ext i; simp; ring
      have ht2_le : t_star ^ 2 ≤ M ^ 2 * d ^ 2 := by
        have hms := mul_self_le_mul_self ht_star_Icc.1 ht_star_Icc.2
        nlinarith only [hms]
      have havg_le :
          euclidNorm3 ((1 / 2 : ℝ) • (p_flow (-t_star) + q_flow t_star) - m) ≤
            (3 * C₁ * M + 6 * C₁ ^ 2 * M ^ 2) * d ^ 2 := by
        rw [havg_rew, euclidNorm3_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have h1 := euclidNorm3_add_le (t_star • (V_q - V_p) + rp) rq
        have h2 := euclidNorm3_add_le (t_star • (V_q - V_p)) rp
        have ha : euclidNorm3 (t_star • (V_q - V_p)) ≤ 6 * C₁ * M * d ^ 2 := by
          rw [euclidNorm3_smul, abs_of_nonneg ht_star_Icc.1]
          calc t_star * euclidNorm3 (V_q - V_p)
              ≤ (M * d) * (6 * C₁ * d) :=
                mul_le_mul ht_star_Icc.2 hVq_Vp_le (euclidNorm3_nonneg _) (by positivity)
            _ = 6 * C₁ * M * d ^ 2 := by ring
        have hb : euclidNorm3 rp ≤ 6 * C₁ ^ 2 * M ^ 2 * d ^ 2 :=
          hp_tay.trans (by
            have hm := mul_le_mul_of_nonneg_left ht2_le (by positivity : 0 ≤ 6 * C₁ ^ 2)
            linarith only [hm])
        have hc_rq : euclidNorm3 rq ≤ 6 * C₁ ^ 2 * M ^ 2 * d ^ 2 :=
          hq_tay.trans (by
            have hm := mul_le_mul_of_nonneg_left ht2_le (by positivity : 0 ≤ 6 * C₁ ^ 2)
            linarith only [hm])
        linarith only [h1, h2, ha, hb, hc_rq]
      have hΔ_sq_le : euclidSqFin 3 (q_flow t_star - p_flow (-t_star)) ≤ K_Δ ^ 2 * d ^ 2 := by
        rw [← sq_euclidNorm3']
        have hms := mul_self_le_mul_self (euclidNorm3_nonneg _)
          (hchord_and_vel t_star ht_star_Icc).2.1
        nlinarith only [hms]
      have hmid_bvp :
          euclidNorm3 (z - (1 / 2 : ℝ) • (p_flow (-t_star) + q_flow t_star)) ≤
            C_bvp * K_Δ ^ 2 * d ^ 2 :=
        hγx_mid.trans (by
          have hm := mul_le_mul_of_nonneg_left hΔ_sq_le (by linarith only [hC_bvp_ge])
          linarith only [hm])
      have htri := euclidNorm3_triangle z ((1 / 2 : ℝ) • (p_flow (-t_star) + q_flow t_star)) m
      rw [hK_mid_eq]
      linarith only [htri, hmid_bvp, havg_le]
    have hz_in_ball : z ∈ euclidBall3 c R := by
      refine ⟨hR_pos, ?_⟩
      have hrew : z - c = (m - c) + (z - m) := by abel
      rw [hrew, euclidSq3_add, hm_c_sq]
      have hdot : 2 * euclidDot3 (m - c) (z - m) ≤ (2 * K_mid * R) * d ^ 2 := by
        have hcs := le_trans (le_abs_self _) (abs_euclidDot3_le (m - c) (z - m))
        rw [← euclidNorm3_eq_sqrt, ← euclidNorm3_eq_sqrt] at hcs
        have hm := mul_le_mul hmc_norm_le hzm_le (euclidNorm3_nonneg _) hR_pos.le
        linarith only [hcs, hm]
      have hzm_sq : euclidSqFin 3 (z - m) ≤ (4 * K_mid ^ 2 * R ^ 2) * d ^ 2 := by
        rw [← sq_euclidNorm3']
        have h1 := mul_self_le_mul_self (euclidNorm3_nonneg _) hzm_le
        have hd2_4R2 : d ^ 2 ≤ 4 * R ^ 2 := by
          have hms := mul_self_le_mul_self hd_pos.le hd_le_2R
          nlinarith only [hms]
        have h2 := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hd2_4R2 (sq_nonneg d))
          (by positivity : 0 ≤ K_mid ^ 2)
        have halg1 : K_mid * d ^ 2 * (K_mid * d ^ 2) = K_mid ^ 2 * (d ^ 2 * d ^ 2) := by ring
        have halg2 : K_mid ^ 2 * (4 * R ^ 2 * d ^ 2) = (4 * K_mid ^ 2 * R ^ 2) * d ^ 2 := by ring
        linarith only [h1, h2, halg1, halg2]
      have hmul_strict := mul_lt_mul_of_pos_right hR_mid (sq_pos_of_pos hd_pos)
      linarith only [hdot, hzm_sq, hmul_strict]
    exact (hball_sub hz_in_ball).2 hz_in_HL
  -- Apply Federer's positive-reach theorem `positive_reach_normal_cone_props3` to `H_L`
  obtain ⟨hfed1, hfed2, hfed3⟩ :=
    positive_reach_normal_cone_props3 hHL_closed h0_HL hr₀_pos hR₀_pos h4R₀_lt h_unique_proj
  refine ⟨L, U_amb, r₀, R₀, C₁, hL, hLhL, hU_amb_open, hq₀_Uamb, hU_amb_erg, hU_amb_sdiff,
    hr₀_pos, hR₀_pos, h4R₀_lt, hC₁_ge, h0_HL, h0_frHL, hfr_iff, hK_4r_sub_UL,
    hVL_amb_est, fun hR hsub => (hball_lim_all hr₀_pos hr₀_le_amb hR hsub).2,
    hfed1, hfed2, hfed3⟩

end TruthMines.DegenerateErgoregionKillingExtension
