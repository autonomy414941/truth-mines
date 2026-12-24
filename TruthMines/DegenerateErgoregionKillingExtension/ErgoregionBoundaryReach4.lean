
module

public import TruthMines.DegenerateErgoregionKillingExtension.ErgoregionMaximalReach4

/-!
# Positive Local Euclidean Reach, Boundary Killing Jets, and Semiconvex Boundary Graphs

Formalizes Lemmas 4.3, 4.4, and 4.5 of Radu (`arXiv:2609.23872v3`, pages 33–39) for any
rotational extension triple `(H, Z, Φ) ∈ ℱ` (`IsMaximalFamilyExt4 S P ε₀ H Z Φ`, `0 < ε₀`):

1. **Positive Local Euclidean Reach** (Lemma 4.3, `maximal_ext_positive_local_reach`):
   Combining uniform `C¹` complete-orbit bounds on the unit `h`-timelike vector field `Z₃ / ρ`
   with short `T`-orthogonal null geodesic convexity of `H` rules out two-point boundary contact
   for small open Euclidean balls in `h(q₀)`-orthonormal coordinates around any
   `q₀ ∈ ∂H ∩ S.openErgoregion3`, yielding Federer's positive-reach exterior normal-cone
   estimates `(4.14)` and `(4.26)–(4.27)`.
2. **Uniform `C¹` Bounds on `Z` and on its Covariant Killing `1`-Jet, Spacelike Exterior Normals,
   and Unique Boundary Limits** (Lemma 4.4, `maximal_ext_boundary_jet_limit`):
   Integrating the 20-component Kostant Killing transport system `∂_i U = M_i U` along exterior
   normal rays yields uniform `C¹` bounds on `Z` and on `killingJetSlice3 S Z = (Z♭, D Z♭)` (so
   `(Z, ∂Z)` is uniformly bounded in `C⁰`) together with `c ≤ ρ ≤ c⁻¹` near compact subsets
   `K ⊆ ∂H ∩ S.openErgoregion3`, strict `h⁻¹`-spacelikeness `h⁻¹(α, α) ≥ c |α|²` for all
   `α ∈ N_H(p)`, and unique boundary jet limits `(Z♭, D Z♭)(p)` whenever `N_H(p)` is not a line.
3. **Local Lipschitz Semiconvex Boundary Graph Representations** (Lemma 4.5,
   `maximal_ext_local_semiconvex_graph_pointed` & `maximal_ext_local_semiconvex_graph_line`):
   Represents `H` near `q₀ ∈ ∂H ∩ S.openErgoregion3` in rotated `h(q₀)`-orthonormal coordinates
   `(x, s) ∈ ℝ² × ℝ` as `{s ≥ v(x)}` (when `N_H(q₀)` admits a separating unit vector, in
   particular when `N_H(q₀)` is a single ray) or `{a(x) ≤ s ≤ b(x)}` with `a(0) = b(0) = 0`
   and `|a(x)| + |b(x)| ≤ C' |x|²` (when `N_H(q₀)` is a line), with Lipschitz semiconvex graphs.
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

set_option maxHeartbeats 1600000 in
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
  have hK_4r_cpt : IsCompact K_4r := isCompact_euclidClosedBall3 0 (4 * r₀)
  have h0_K4r : (0 : Vec3) ∈ K_4r :=
    (mem_euclidClosedBall3_iff_norm (by positivity)).mpr
      (by rw [sub_zero, (euclidNorm3_eq_zero_iff 0).mpr rfl]; positivity)
  have hK_4r_sub_UL : K_4r ⊆ U_L := fun x hx =>
    h4r_amb_sub ((mem_euclidClosedBall3_iff_norm (by positivity)).mpr
      (((mem_euclidClosedBall3_iff_norm (by positivity)).mp hx).trans
        (by linarith [hr₀_le_amb])))
  have hK_4r_sub_δη : K_4r ⊆ euclidBall3 0 δ_η := fun x hx =>
    (mem_euclidBall3_iff_norm hδ_η_pos).mpr
      (lt_of_le_of_lt ((mem_euclidClosedBall3_iff_norm (by positivity)).mp hx) h4r₀_lt_δη)
  -- Uniform `C¹` / Lipschitz constant `L_h ≥ 1` for `h_L` on `K_4r`
  obtain ⟨L_h, hL_h_ge, hhL_bilin_bd, hhL_quad_lip, hhL_quad_pert⟩ :
      ∃ L_h : ℝ, 1 ≤ L_h ∧
        (∀ x ∈ K_4r, ∀ u v : Vec3,
          |bilinForm3 (h_L x) u v| ≤ L_h * euclidNorm3 u * euclidNorm3 v) ∧
        (∀ x ∈ K_4r, ∀ y ∈ K_4r, ∀ u : Vec3,
          |quadForm3 (h_L y) u - quadForm3 (h_L x) u| ≤
            L_h * euclidNorm3 (y - x) * euclidSqFin 3 u) ∧
        (∀ x ∈ K_4r, ∀ u e : Vec3,
          |quadForm3 (h_L x) (u + e) - quadForm3 (h_L x) u| ≤
            L_h * (2 * euclidNorm3 u + euclidNorm3 e) * euclidNorm3 e) := by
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
  -- Horizontal-lift 4D length factor `C_lift ≥ 1` on `K_bvp = euclidClosedBall3 0 (9 * r_bvp) ⊆ U_L`
  obtain ⟨C_lift, hC_lift_ge, hhorLift_bd⟩ :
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
                (S.Q_sub_Ω₃ (hU_amb_erg (h9r_bvp_sub hx)).1))
      have hden : ContinuousOn
          (fun x : Vec3 => S.g (spacetimePoint4 0 (φ_L x)) 0 0) K_bvp :=
        (S.vacuum.smooth 0 0).continuousOn.comp hpt_cd.continuous.continuousOn
          fun x hx => (mem_stationaryCylinder4_spacetimePoint4 S.Ω₃ 0 _).mpr
            (S.Q_sub_Ω₃ (hU_amb_erg (h9r_bvp_sub hx)).1)
      exact hnum.div hden fun x hx => by
        have hpos := (hU_amb_erg (h9r_bvp_sub hx)).2
        rw [S.killingNorm_stationary_eq_g00] at hpos
        exact ne_of_gt hpos
    obtain ⟨x_rg, hxrg_K, hxrg_max⟩ := hK_bvp_cpt.exists_isMaxOn ⟨0, h0_Kbvp⟩ hratio_cont
    let M_g0 : ℝ := ratio_g x_rg + 1
    have hratio_nn : 0 ≤ ratio_g x_rg := by
      dsimp [ratio_g]
      have hpos := (hU_amb_erg (h9r_bvp_sub hxrg_K)).2
      rw [S.killingNorm_stationary_eq_g00] at hpos
      exact div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hpos.le
    have hM_g0_ge : 1 ≤ M_g0 := by dsimp [M_g0]; linarith
    let M_L_sum : ℝ := (∑ i : Fin 3, ∑ j : Fin 3, |L i j|) + 1
    have hML_ge : 1 ≤ M_L_sum := by
      dsimp [M_L_sum]
      have : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, |L i j| :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    let C_lift : ℝ := 3 * M_L_sum * (M_g0 + 1)
    have hC_lift_ge : 1 ≤ C_lift := by dsimp [C_lift]; nlinarith [hML_ge, hM_g0_ge]
    refine ⟨C_lift, hC_lift_ge, fun x hx v => ?_⟩
    let w : Vec3 := L.mulVec v
    have hw_le : euclidNorm3 w ≤ 3 * M_L_sum * euclidNorm3 v := by
      have hi : ∀ i : Fin 3, |w i| ≤ (∑ j : Fin 3, |L i j|) * euclidNorm3 v := fun i => by
        dsimp [w, Matrix.mulVec, dotProduct]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        have hvj : |v j| ≤ euclidNorm3 v := by
          simpa [Real.norm_eq_abs] using (norm_le_pi_norm v j).trans (norm_pi_le_euclidNorm3 v)
        exact mul_le_mul_of_nonneg_left hvj (abs_nonneg _)
      have hpi : ‖w‖ ≤ M_L_sum * euclidNorm3 v :=
        (pi_norm_le_iff_of_nonneg (mul_nonneg (by linarith [hML_ge]) (euclidNorm3_nonneg v))).mpr
          fun i => by
            rw [Real.norm_eq_abs]
            refine (hi i).trans (mul_le_mul_of_nonneg_right ?_ (euclidNorm3_nonneg v))
            have h1 : (∑ j : Fin 3, |L i j|) ≤ ∑ a : Fin 3, ∑ j : Fin 3, |L a j| :=
              Finset.single_le_sum (f := fun a : Fin 3 => ∑ j : Fin 3, |L a j|)
                (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i)
            dsimp [M_L_sum]; linarith
      have h2 := euclidNorm3_le_two_mul_norm_pi w
      nlinarith [euclidNorm3_nonneg v, hML_ge]
    have hg00_pos : 0 < S.g (spacetimePoint4 0 (φ_L x)) 0 0 := by
      have hpos := (hU_amb_erg (h9r_bvp_sub hx)).2
      rwa [S.killingNorm_stationary_eq_g00] at hpos
    have hhor0_le : |(horLift4 S (φ_L x) w) 0| ≤ M_g0 * euclidNorm3 w := by
      unfold horLift4
      simp only [spacetimePoint4, Fin.cases_zero, abs_div, abs_neg, abs_of_pos hg00_pos]
      have hnum_le : |∑ i : Fin 3, S.g (spacetimePoint4 0 (φ_L x)) 0 i.succ * w i| ≤
          (∑ i : Fin 3, |S.g (spacetimePoint4 0 (φ_L x)) 0 i.succ|) * euclidNorm3 w := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        have hwi : |w i| ≤ euclidNorm3 w := by
          simpa [Real.norm_eq_abs] using (norm_le_pi_norm w i).trans (norm_pi_le_euclidNorm3 w)
        exact mul_le_mul_of_nonneg_left hwi (abs_nonneg _)
      calc |∑ i : Fin 3, S.g (spacetimePoint4 0 (φ_L x)) 0 i.succ * w i| /
              S.g (spacetimePoint4 0 (φ_L x)) 0 0
          ≤ ((∑ i : Fin 3, |S.g (spacetimePoint4 0 (φ_L x)) 0 i.succ|) * euclidNorm3 w) /
              S.g (spacetimePoint4 0 (φ_L x)) 0 0 :=
            div_le_div_of_nonneg_right hnum_le hg00_pos.le
        _ = ratio_g x * euclidNorm3 w := by dsimp [ratio_g]; ring
        _ ≤ M_g0 * euclidNorm3 w := by
            have hr_le : ratio_g x ≤ M_g0 := by
              have hmax_le : ratio_g x ≤ ratio_g x_rg := hxrg_max hx
              dsimp [M_g0]; linarith
            exact mul_le_mul_of_nonneg_right hr_le (euclidNorm3_nonneg w)
    have hsq4 : euclidSq4 (horLift4 S (φ_L x) w) ≤
        ((M_g0 + 1) * euclidNorm3 w) ^ 2 := by
      have hexp : euclidSq4 (horLift4 S (φ_L x) w) =
          ((horLift4 S (φ_L x) w) 0) ^ 2 + euclidSqFin 3 w := by
        unfold euclidSq4 euclidSqFin
        rw [Fin.sum_univ_succ]
        refine congrArg (((horLift4 S (φ_L x) w) 0) ^ 2 + ·) (Finset.sum_congr rfl fun i _ => ?_)
        rfl
      rw [hexp, ← sq_euclidNorm3']
      have h0_sq : ((horLift4 S (φ_L x) w) 0) ^ 2 ≤ (M_g0 * euclidNorm3 w) ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_of_nonneg (mul_nonneg (by linarith [hM_g0_ge]) (euclidNorm3_nonneg w))]
          exact hhor0_le)
      nlinarith [sq_nonneg (euclidNorm3 w), hM_g0_ge]
    have hsqrt4 := Real.sqrt_le_sqrt hsq4
    rw [Real.sqrt_sq (mul_nonneg (by linarith [hM_g0_ge]) (euclidNorm3_nonneg w))] at hsqrt4
    rw [← euclidNorm3_eq_sqrt]
    calc Real.sqrt (euclidSq4 (horLift4 S (φ_L x) w))
        ≤ (M_g0 + 1) * euclidNorm3 w := hsqrt4
      _ ≤ (M_g0 + 1) * (3 * M_L_sum * euclidNorm3 v) :=
          mul_le_mul_of_nonneg_left hw_le (by linarith [hM_g0_ge])
      _ = C_lift * euclidNorm3 v := by dsimp [C_lift]; ring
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

/-! ### 2. Kostant Killing jet transport and Radu Lemma 4.4 (boundary Killing jet limits) -/

/-- `20`-component `1`-jet `(X♭, D X♭)` of a spacetime vector field `X` at a point `x ∈ ℝ⁴`. -/
abbrev KillJet4 : Type := Vec4 × (Fin 4 → Fin 4 → ℝ)

/-- Metric-lowered Killing `1`-jet `(covectorLower4 g X x, covDerivCovec4 g X x)` at `x ∈ ℝ⁴`. -/
def killingJet4 (g : Sym2Field4) (X : VecField4) (x : Vec4) : KillJet4 :=
  (covectorLower4 g X x, covDerivCovec4 g X x)

/-- Killing `1`-jet of `X` restricted to the `{t = 0}` spatial slice `q ↦ (0, q)`. -/
def killingJetSlice3 (S : RotatingDegenerateVacuumExterior4) (X : VecField4) (q : Vec3) :
    KillJet4 :=
  killingJet4 S.g X (spacetimePoint4 0 q)

/-- Reconstruct a contravariant `4`-vector `X^μ = ∑_ν (g x)⁻¹_{μ ν} ξ_ν` from the `0`-jet `J.1`. -/
def vecFromKillJet4 (g : Sym2Field4) (x : Vec4) (J : KillJet4) : Vec4 :=
  fun μ => ∑ ν : Fin 4, (g x)⁻¹ μ ν * J.1 ν

/-- Euclidean squared norm `∑_b (J.1 b)^2 + ∑_{a, b} (J.2 a b)^2` of a `20`-component Killing jet. -/
def killJetSq4 (J : KillJet4) : ℝ :=
  (∑ b : Fin 4, (J.1 b) ^ 2) + (∑ a : Fin 4, ∑ b : Fin 4, (J.2 a b) ^ 2)

lemma killJetSq4_nonneg (J : KillJet4) : 0 ≤ killJetSq4 J :=
  add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma killJetSq4_eq_zero_iff (J : KillJet4) : killJetSq4 J = 0 ↔ J = 0 := by
  constructor
  · intro h0
    have h1_nn : 0 ≤ ∑ b : Fin 4, (J.1 b) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2_nn : 0 ≤ ∑ a : Fin 4, ∑ b : Fin 4, (J.2 a b) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1_0 : (∑ b : Fin 4, (J.1 b) ^ 2) = 0 := by unfold killJetSq4 at h0; linarith only [h0, h1_nn, h2_nn]
    have h2_0 : (∑ a : Fin 4, ∑ b : Fin 4, (J.2 a b) ^ 2) = 0 := by
      unfold killJetSq4 at h0; linarith only [h0, h1_nn, h2_nn]
    refine Prod.ext (funext fun b => ?_) (funext fun a => funext fun b => ?_)
    · have hb : (J.1 b) ^ 2 ≤ 0 :=
        (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ b)).trans_eq h1_0
      exact sq_eq_zero_iff.mp (le_antisymm hb (sq_nonneg _))
    · have hab : (J.2 a b) ^ 2 ≤ 0 := by
        have h1 : (J.2 a b) ^ 2 ≤ ∑ b' : Fin 4, (J.2 a b') ^ 2 :=
          Finset.single_le_sum (f := fun b' : Fin 4 => (J.2 a b') ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
        have h2 : (∑ b' : Fin 4, (J.2 a b') ^ 2) ≤
            ∑ a' : Fin 4, ∑ b' : Fin 4, (J.2 a' b') ^ 2 :=
          Finset.single_le_sum (f := fun a' : Fin 4 => ∑ b' : Fin 4, (J.2 a' b') ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)
        linarith only [h1, h2, h2_0]
      exact sq_eq_zero_iff.mp (le_antisymm hab (sq_nonneg _))
  · rintro rfl
    unfold killJetSq4
    simp

/-- Directional Kostant linear transport operator `v^u M_u(x) J` for the `20`-component Killing
`1`-jet ODE `(2.53)` / `(4.31)`. -/
def kostantTransportOp4 (g : Sym2Field4) (x : Vec4) (v : Vec4) (J : KillJet4) : KillJet4 :=
  (fun b =>
    ∑ u : Fin 4, v u * (J.2 u b + ∑ τ : Fin 4, christoffel4 g x τ u b * J.1 τ),
   fun a b =>
    ∑ u : Fin 4, v u *
      ((∑ τ : Fin 4, (christoffel4 g x τ u a * J.2 τ b + christoffel4 g x τ u b * J.2 a τ)) +
       (∑ p : Fin 4, (∑ s : Fin 4, riemannLow4 g x b a u s * (g x)⁻¹ s p) * J.1 p)))

/-- Pointwise coefficient envelope `1 + ∑ |Γ| + ∑ |R · g⁻¹| ≥ 1` for `kostantTransportOp4`. -/
def kostantCoeffBound4 (g : Sym2Field4) (x : Vec4) : ℝ :=
  1 + (∑ τ : Fin 4, ∑ u : Fin 4, ∑ a : Fin 4, |christoffel4 g x τ u a|) +
    (∑ b : Fin 4, ∑ a : Fin 4, ∑ u : Fin 4, ∑ p : Fin 4,
      |∑ s : Fin 4, riemannLow4 g x b a u s * (g x)⁻¹ s p|)

lemma one_le_kostantCoeffBound4 (g : Sym2Field4) (x : Vec4) :
    1 ≤ kostantCoeffBound4 g x := by
  unfold kostantCoeffBound4
  have h1 : 0 ≤ ∑ τ : Fin 4, ∑ u : Fin 4, ∑ a : Fin 4, |christoffel4 g x τ u a| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h2 : 0 ≤ ∑ b : Fin 4, ∑ a : Fin 4, ∑ u : Fin 4, ∑ p : Fin 4,
      |∑ s : Fin 4, riemannLow4 g x b a u s * (g x)⁻¹ s p| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  linarith only [h1, h2]

lemma continuousOn_kostantCoeffBound4 {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) :
    ContinuousOn (kostantCoeffBound4 g) U := by
  have hdet_ne : ∀ y ∈ U, (g y).det ≠ 0 :=
    fun y hy => ne_of_lt (hg.lorentzian y hy).det_neg
  have hc1 : ContinuousOn
      (fun y => ∑ τ : Fin 4, ∑ u : Fin 4, ∑ a : Fin 4, |christoffel4 g y τ u a|) U :=
    continuousOn_finsetSum _ fun τ _ => continuousOn_finsetSum _ fun u _ =>
      continuousOn_finsetSum _ fun a _ =>
        ((contDiffOn_christoffel4 hg.open_domain hg.smooth hdet_ne τ u a).continuousOn).abs
  have hc2 : ContinuousOn
      (fun y => ∑ b : Fin 4, ∑ a : Fin 4, ∑ u : Fin 4, ∑ p : Fin 4,
        |∑ s : Fin 4, riemannLow4 g y b a u s * (g y)⁻¹ s p|) U := by
    refine continuousOn_finsetSum _ fun b _ => continuousOn_finsetSum _ fun a _ =>
      continuousOn_finsetSum _ fun u _ => continuousOn_finsetSum _ fun p _ => ?_
    refine (continuousOn_finsetSum _ fun s _ => ?_).abs
    have hriem_c : ContinuousOn (fun y => riemannLow4 g y b a u s) U :=
      continuousOn_finsetSum _ fun k _ =>
        ((hg.smooth b k).continuousOn).mul
          ((contDiffOn_riemann4 hg.open_domain hg.smooth hdet_ne k a u s).continuousOn)
    have hinv_c : ContinuousOn (fun y => (g y)⁻¹ s p) U := fun y hy =>
      ((contDiffAt_matrix_inv_entry4
        (fun i j => (hg.smooth i j).contDiffAt (hg.open_domain.mem_nhds hy))
        (hdet_ne y hy) s p).continuousAt).continuousWithinAt
    exact hriem_c.mul hinv_c
  exact (continuousOn_const.add hc1).add hc2

lemma vecFromKillJet4_killingJet4 (g : Sym2Field4) (X : VecField4) {x : Vec4}
    (hdet : IsUnit (g x).det) :
    vecFromKillJet4 g x (killingJet4 g X x) = X x := by
  ext s
  have hinv_m : (g x)⁻¹ * g x = 1 := Matrix.nonsing_inv_mul (g x) hdet
  calc
    vecFromKillJet4 g x (killingJet4 g X x) s
        = ∑ p : Fin 4, (g x)⁻¹ s p * covectorLower4 g X x p := rfl
    _ = ∑ q : Fin 4, ((g x)⁻¹ * g x) s q * X x q := by
          unfold covectorLower4
          simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
    _ = X x s := by
          rw [hinv_m]; simp [Matrix.one_apply]

lemma contDiffOn_killingJet4 {g : Sym2Field4} {X : VecField4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) (hX : IsKillingField4 X g U) :
    (∀ b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (killingJet4 g X y).1 b) U) ∧
    (∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (killingJet4 g X y).2 a b) U) := by
  have hdet_ne : ∀ y ∈ U, (g y).det ≠ 0 :=
    fun y hy => ne_of_lt (hg.lorentzian y hy).det_neg
  have hξ : ∀ b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => covectorLower4 g X y b) U := fun b =>
    ContDiffOn.sum fun μ _ => (hg.smooth b μ).mul (hX.smooth μ)
  refine ⟨hξ, fun a b => ?_⟩
  exact (contDiffOn_pderiv4_top a hg.open_domain (hξ b)).sub
    (ContDiffOn.sum fun σ _ =>
      (contDiffOn_christoffel4 hg.open_domain hg.smooth hdet_ne σ a b).mul (hξ σ))

lemma killingJet4_pderiv4_eq {g : Sym2Field4} {X : VecField4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) (hX : IsKillingField4 X g U)
    {x : Vec4} (hx : x ∈ U) (u : Fin 4) :
    (∀ b : Fin 4,
      pderiv4 u (fun y => (killingJet4 g X y).1 b) x =
        (kostantTransportOp4 g x (basisVec4 u) (killingJet4 g X x)).1 b) ∧
    (∀ a b : Fin 4,
      pderiv4 u (fun y => (killingJet4 g X y).2 a b) x =
        (kostantTransportOp4 g x (basisVec4 u) (killingJet4 g X x)).2 a b) := by
  have hdet : IsUnit (g x).det :=
    isUnit_iff_ne_zero.mpr (ne_of_lt (hg.lorentzian x hx).det_neg)
  have hX_rec := vecFromKillJet4_killingJet4 g X hdet
  refine ⟨fun b => ?_, fun a b => ?_⟩
  · unfold kostantTransportOp4 killingJet4 covDerivCovec4 basisVec4
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  · have hk := kostant_killing_second_covDeriv4 hg hX hx u a b
    have hX_fn : ∀ s : Fin 4, X x s = ∑ p : Fin 4, (g x)⁻¹ s p * covectorLower4 g X x p :=
      fun s => (congr_fun hX_rec s).symm
    simp_rw [hX_fn] at hk
    have hswap :
        (∑ s : Fin 4, riemannLow4 g x b a u s * ∑ p : Fin 4, (g x)⁻¹ s p * covectorLower4 g X x p) =
        ∑ p : Fin 4, (∑ s : Fin 4, riemannLow4 g x b a u s * (g x)⁻¹ s p) *
          covectorLower4 g X x p := by
      simp only [Fin.sum_univ_four]; ring
    rw [hswap] at hk
    unfold kostantTransportOp4 killingJet4 basisVec4
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    change pderiv4 u (fun y => covDerivCovec4 g X y a b) x -
      ∑ τ : Fin 4, (christoffel4 g x τ u a * covDerivCovec4 g X x τ b +
                    christoffel4 g x τ u b * covDerivCovec4 g X x a τ) =
      ∑ p : Fin 4, (∑ s : Fin 4, riemannLow4 g x b a u s * (g x)⁻¹ s p) *
        covectorLower4 g X x p at hk
    linarith only [hk]

lemma killingJet4_hasDerivAt_curve {g : Sym2Field4} {X : VecField4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) (hX : IsKillingField4 X g U)
    {γ : ℝ → Vec4} {v : Vec4} {t : ℝ}
    (hγU : γ t ∈ U)
    (hγ' : ∀ μ : Fin 4, HasDerivAt (fun s => γ s μ) (v μ) t) :
    (∀ b : Fin 4,
      HasDerivAt (fun s => (killingJet4 g X (γ s)).1 b)
        ((kostantTransportOp4 g (γ t) v (killingJet4 g X (γ t))).1 b) t) ∧
    (∀ a b : Fin 4,
      HasDerivAt (fun s => (killingJet4 g X (γ s)).2 a b)
        ((kostantTransportOp4 g (γ t) v (killingJet4 g X (γ t))).2 a b) t) := by
  obtain ⟨hξ_cd, hF_cd⟩ := contDiffOn_killingJet4 hg hX
  have hp : ∀ u : Fin 4,
      (∀ b : Fin 4, pderiv4 u (fun y => (killingJet4 g X y).1 b) (γ t) =
        (kostantTransportOp4 g (γ t) (basisVec4 u) (killingJet4 g X (γ t))).1 b) ∧
      (∀ a b : Fin 4, pderiv4 u (fun y => (killingJet4 g X y).2 a b) (γ t) =
        (kostantTransportOp4 g (γ t) (basisVec4 u) (killingJet4 g X (γ t))).2 a b) :=
    fun u => killingJet4_pderiv4_eq hg hX hγU u
  refine ⟨fun b => ?_, fun a b => ?_⟩
  · have hd := hasDerivAt_comp_vec4_curve
      ((((hξ_cd b).contDiffAt (hg.open_domain.mem_nhds hγU)).of_le (by simp)).differentiableAt
        one_ne_zero) hγ'
    refine hd.congr_deriv ?_
    simp_rw [fun u => (hp u).1 b]
    unfold kostantTransportOp4 basisVec4
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · have hd := hasDerivAt_comp_vec4_curve
      ((((hF_cd a b).contDiffAt (hg.open_domain.mem_nhds hγU)).of_le (by simp)).differentiableAt
        one_ne_zero) hγ'
    refine hd.congr_deriv ?_
    simp_rw [fun u => (hp u).2 a b]
    unfold kostantTransportOp4 basisVec4
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma kostantTransportOp4_sub (g : Sym2Field4) (x v : Vec4) (J₁ J₂ : KillJet4) :
    kostantTransportOp4 g x v (J₁ - J₂) =
      kostantTransportOp4 g x v J₁ - kostantTransportOp4 g x v J₂ := by
  refine Prod.ext (funext fun b => ?_) (funext fun a => funext fun b => ?_) <;>
  · unfold kostantTransportOp4
    simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Fin.sum_univ_four]
    ring

lemma kostantTransportOp4_bounds {g : Sym2Field4} {x v : Vec4} {M_c V_max : ℝ}
    (hMc : kostantCoeffBound4 g x ≤ M_c) (hV_nn : 0 ≤ V_max)
    (hv : ∀ u : Fin 4, |v u| ≤ V_max) (J : KillJet4) :
    (∀ b : Fin 4,
      |(kostantTransportOp4 g x v J).1 b| ≤
        20 * V_max * M_c * Real.sqrt (killJetSq4 J)) ∧
    (∀ a b : Fin 4,
      |(kostantTransportOp4 g x v J).2 a b| ≤
        48 * V_max * M_c * Real.sqrt (killJetSq4 J)) ∧
    |(∑ b : Fin 4, 2 * (J.1 b * (kostantTransportOp4 g x v J).1 b)) +
      (∑ a : Fin 4, ∑ b : Fin 4, 2 * (J.2 a b * (kostantTransportOp4 g x v J).2 a b))| ≤
        (2000 * V_max * M_c) * killJetSq4 J := by
  have hMc_ge1 : 1 ≤ M_c := (one_le_kostantCoeffBound4 g x).trans hMc
  have hMc_nn : 0 ≤ M_c := by linarith only [hMc_ge1]
  let S_J : ℝ := Real.sqrt (killJetSq4 J)
  have hSJ_nn : 0 ≤ S_J := Real.sqrt_nonneg _
  have hSJ_sq : S_J ^ 2 = killJetSq4 J := Real.sq_sqrt (killJetSq4_nonneg J)
  have hξ_le : ∀ b : Fin 4, |J.1 b| ≤ S_J := fun b => by
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    have h1 : (J.1 b) ^ 2 ≤ ∑ b' : Fin 4, (J.1 b') ^ 2 :=
      Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
    have h2 : 0 ≤ ∑ a' : Fin 4, ∑ b' : Fin 4, (J.2 a' b') ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    unfold killJetSq4; linarith only [h1, h2]
  have hF_le : ∀ a b : Fin 4, |J.2 a b| ≤ S_J := fun a b => by
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    have h1 : (J.2 a b) ^ 2 ≤ ∑ a' : Fin 4, ∑ b' : Fin 4, (J.2 a' b') ^ 2 :=
      (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ b)).trans
        (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (Finset.mem_univ a))
    have h2 : 0 ≤ ∑ b' : Fin 4, (J.1 b') ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    unfold killJetSq4; linarith only [h1, h2]
  have hΓ_le : ∀ τ u a : Fin 4, |christoffel4 g x τ u a| ≤ M_c := fun τ u a => by
    have h1 : |christoffel4 g x τ u a| ≤
        ∑ τ' : Fin 4, ∑ u' : Fin 4, ∑ a' : Fin 4, |christoffel4 g x τ' u' a'| :=
      (Finset.single_le_sum (f := fun a' : Fin 4 => |christoffel4 g x τ u a'|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ a)).trans
        ((Finset.single_le_sum (f := fun u' : Fin 4 => ∑ a' : Fin 4, |christoffel4 g x τ u' a'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ u)).trans
          (Finset.single_le_sum
            (f := fun τ' : Fin 4 => ∑ u' : Fin 4, ∑ a' : Fin 4, |christoffel4 g x τ' u' a'|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
            (Finset.mem_univ τ)))
    have h2 : 0 ≤ ∑ b' : Fin 4, ∑ a' : Fin 4, ∑ u' : Fin 4, ∑ p' : Fin 4,
        |∑ s : Fin 4, riemannLow4 g x b' a' u' s * (g x)⁻¹ s p'| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    unfold kostantCoeffBound4 at hMc
    linarith only [h1, h2, hMc]
  have hR_le : ∀ b a u p : Fin 4,
      |∑ s : Fin 4, riemannLow4 g x b a u s * (g x)⁻¹ s p| ≤ M_c := fun b a u p => by
    have h1 : |∑ s : Fin 4, riemannLow4 g x b a u s * (g x)⁻¹ s p| ≤
        ∑ b' : Fin 4, ∑ a' : Fin 4, ∑ u' : Fin 4, ∑ p' : Fin 4,
          |∑ s : Fin 4, riemannLow4 g x b' a' u' s * (g x)⁻¹ s p'| :=
      (Finset.single_le_sum
        (f := fun p' : Fin 4 => |∑ s : Fin 4, riemannLow4 g x b a u s * (g x)⁻¹ s p'|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ p)).trans
        ((Finset.single_le_sum
          (f := fun u' : Fin 4 => ∑ p' : Fin 4,
            |∑ s : Fin 4, riemannLow4 g x b a u' s * (g x)⁻¹ s p'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ u)).trans
          ((Finset.single_le_sum
            (f := fun a' : Fin 4 => ∑ u' : Fin 4, ∑ p' : Fin 4,
              |∑ s : Fin 4, riemannLow4 g x b a' u' s * (g x)⁻¹ s p'|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
            (Finset.mem_univ a)).trans
            (Finset.single_le_sum
              (f := fun b' : Fin 4 => ∑ a' : Fin 4, ∑ u' : Fin 4, ∑ p' : Fin 4,
                |∑ s : Fin 4, riemannLow4 g x b' a' u' s * (g x)⁻¹ s p'|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ b))))
    have h2 : 0 ≤ ∑ τ' : Fin 4, ∑ u' : Fin 4, ∑ a' : Fin 4, |christoffel4 g x τ' u' a'| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => abs_nonneg _
    unfold kostantCoeffBound4 at hMc
    linarith only [h1, h2, hMc]
  have hb1 : ∀ b : Fin 4,
      |(kostantTransportOp4 g x v J).1 b| ≤ 20 * V_max * M_c * S_J := by
    intro b
    dsimp only [kostantTransportOp4]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hu_bd : ∀ u : Fin 4,
        |v u * (J.2 u b + ∑ τ : Fin 4, christoffel4 g x τ u b * J.1 τ)| ≤
          5 * V_max * M_c * S_J := by
      intro u
      rw [abs_mul]
      have h_in : |J.2 u b + ∑ τ : Fin 4, christoffel4 g x τ u b * J.1 τ| ≤ 5 * M_c * S_J := by
        refine (abs_add_le _ _).trans ?_
        have hF1 : |J.2 u b| ≤ M_c * S_J :=
          (hF_le u b).trans (by nlinarith only [hMc_ge1, hSJ_nn])
        have hsum_τ : |∑ τ : Fin 4, christoffel4 g x τ u b * J.1 τ| ≤ 4 * M_c * S_J := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hτ : ∀ τ : Fin 4, |christoffel4 g x τ u b * J.1 τ| ≤ M_c * S_J := fun τ => by
            rw [abs_mul]
            exact mul_le_mul (hΓ_le τ u b) (hξ_le τ) (abs_nonneg _) hMc_nn
          have hs := Finset.sum_le_sum (s := univ) fun τ _ => hτ τ
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_ofNat] at hs
          linarith only [hs]
        linarith only [hF1, hsum_τ]
      calc |v u| * |J.2 u b + ∑ τ : Fin 4, christoffel4 g x τ u b * J.1 τ|
          ≤ V_max * (5 * M_c * S_J) :=
            mul_le_mul (hv u) h_in (abs_nonneg _) hV_nn
        _ = 5 * V_max * M_c * S_J := by ring
    have hs := Finset.sum_le_sum (s := univ) fun u _ => hu_bd u
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at hs
    linarith only [hs]
  have hb2 : ∀ a b : Fin 4,
      |(kostantTransportOp4 g x v J).2 a b| ≤ 48 * V_max * M_c * S_J := by
    intro a b
    dsimp only [kostantTransportOp4]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hu_bd : ∀ u : Fin 4,
        |v u * ((∑ τ : Fin 4, (christoffel4 g x τ u a * J.2 τ b +
                               christoffel4 g x τ u b * J.2 a τ)) +
                (∑ p : Fin 4, (∑ s : Fin 4, riemannLow4 g x b a u s * (g x)⁻¹ s p) * J.1 p))| ≤
          12 * V_max * M_c * S_J := by
      intro u
      rw [abs_mul]
      have h_in :
          |(∑ τ : Fin 4, (christoffel4 g x τ u a * J.2 τ b +
                          christoffel4 g x τ u b * J.2 a τ)) +
           (∑ p : Fin 4, (∑ s : Fin 4, riemannLow4 g x b a u s * (g x)⁻¹ s p) * J.1 p)| ≤
            12 * M_c * S_J := by
        refine (abs_add_le _ _).trans ?_
        have hs1 : |∑ τ : Fin 4, (christoffel4 g x τ u a * J.2 τ b +
                                  christoffel4 g x τ u b * J.2 a τ)| ≤ 8 * M_c * S_J := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hτ : ∀ τ : Fin 4,
              |christoffel4 g x τ u a * J.2 τ b + christoffel4 g x τ u b * J.2 a τ| ≤
                2 * M_c * S_J := fun τ => by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul]
            have h_1 := mul_le_mul (hΓ_le τ u a) (hF_le τ b) (abs_nonneg _) hMc_nn
            have h_2 := mul_le_mul (hΓ_le τ u b) (hF_le a τ) (abs_nonneg _) hMc_nn
            linarith only [h_1, h_2]
          have hs := Finset.sum_le_sum (s := univ) fun τ _ => hτ τ
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_ofNat] at hs
          linarith only [hs]
        have hs2 : |∑ p : Fin 4,
            (∑ s : Fin 4, riemannLow4 g x b a u s * (g x)⁻¹ s p) * J.1 p| ≤ 4 * M_c * S_J := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hp : ∀ p : Fin 4,
              |(∑ s : Fin 4, riemannLow4 g x b a u s * (g x)⁻¹ s p) * J.1 p| ≤ M_c * S_J :=
            fun p => by
              rw [abs_mul]
              exact mul_le_mul (hR_le b a u p) (hξ_le p) (abs_nonneg _) hMc_nn
          have hs := Finset.sum_le_sum (s := univ) fun p _ => hp p
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_ofNat] at hs
          linarith only [hs]
        linarith only [hs1, hs2]
      exact (mul_le_mul (hv u) h_in (abs_nonneg _) hV_nn).trans_eq (by ring)
    have hs := Finset.sum_le_sum (s := univ) fun u _ => hu_bd u
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at hs
    linarith only [hs]
  refine ⟨hb1, hb2, ?_⟩
  refine (abs_add_le _ _).trans ?_
  have hsum1 : |∑ b : Fin 4, 2 * (J.1 b * (kostantTransportOp4 g x v J).1 b)| ≤
      160 * V_max * M_c * killJetSq4 J := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hb : ∀ b : Fin 4,
        |2 * (J.1 b * (kostantTransportOp4 g x v J).1 b)| ≤
          40 * V_max * M_c * killJetSq4 J := fun b => by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hm := mul_le_mul (hξ_le b) (hb1 b) (abs_nonneg _) hSJ_nn
      calc 2 * (|J.1 b| * |(kostantTransportOp4 g x v J).1 b|)
          ≤ 2 * (S_J * (20 * V_max * M_c * S_J)) := by linarith only [hm]
        _ = 40 * V_max * M_c * S_J ^ 2 := by ring
        _ = 40 * V_max * M_c * killJetSq4 J := by rw [hSJ_sq]
    have hs := Finset.sum_le_sum (s := univ) fun b _ => hb b
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at hs
    linarith only [hs]
  have hsum2 : |∑ a : Fin 4, ∑ b : Fin 4, 2 * (J.2 a b * (kostantTransportOp4 g x v J).2 a b)| ≤
      1536 * V_max * M_c * killJetSq4 J := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have ha : ∀ a : Fin 4,
        |∑ b : Fin 4, 2 * (J.2 a b * (kostantTransportOp4 g x v J).2 a b)| ≤
          384 * V_max * M_c * killJetSq4 J := fun a => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hb : ∀ b : Fin 4,
          |2 * (J.2 a b * (kostantTransportOp4 g x v J).2 a b)| ≤
            96 * V_max * M_c * killJetSq4 J := fun b => by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hm := mul_le_mul (hF_le a b) (hb2 a b) (abs_nonneg _) hSJ_nn
        calc 2 * (|J.2 a b| * |(kostantTransportOp4 g x v J).2 a b|)
            ≤ 2 * (S_J * (48 * V_max * M_c * S_J)) := by linarith only [hm]
          _ = 96 * V_max * M_c * S_J ^ 2 := by ring
          _ = 96 * V_max * M_c * killJetSq4 J := by rw [hSJ_sq]
      have hs := Finset.sum_le_sum (s := univ) fun b _ => hb b
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat] at hs
      linarith only [hs]
    have hs := Finset.sum_le_sum (s := univ) fun a _ => ha a
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at hs
    linarith only [hs]
  have hVMJ_nn : 0 ≤ V_max * M_c * killJetSq4 J :=
    mul_nonneg (mul_nonneg hV_nn hMc_nn) (killJetSq4_nonneg J)
  linarith only [hsum1, hsum2, hVMJ_nn]

/-- **1D Kostant Transport Gronwall Estimate on `uIcc t₀ t₁`** (handling both `t₀ ≤ t₁` and
`t₁ ≤ t₀`): for any curve `γ` and `20`-component jet curve `J` solving
`J'(t) = kostantTransportOp4 g (γ t) (γ' t) (J t)` on `uIcc t₀ t₁` with coefficient bound `M_c`
and velocity bound `V_max`, `killJetSq4 (J t₁) ≤ exp(2000 * V_max * M_c * |t₁ - t₀|) *
killJetSq4 (J t₀)`. -/
lemma kostant_ode_gronwall_uIcc {g : Sym2Field4} {γ γ' : ℝ → Vec4} {J : ℝ → KillJet4}
    {t₀ t₁ M_c V_max : ℝ}
    (hMc : ∀ t ∈ uIcc t₀ t₁, kostantCoeffBound4 g (γ t) ≤ M_c)
    (hV_nn : 0 ≤ V_max)
    (hV : ∀ t ∈ uIcc t₀ t₁, ∀ u : Fin 4, |γ' t u| ≤ V_max)
    (hJ1 : ∀ t ∈ uIcc t₀ t₁, ∀ b : Fin 4,
      HasDerivAt (fun s => (J s).1 b)
        ((kostantTransportOp4 g (γ t) (γ' t) (J t)).1 b) t)
    (hJ2 : ∀ t ∈ uIcc t₀ t₁, ∀ a b : Fin 4,
      HasDerivAt (fun s => (J s).2 a b)
        ((kostantTransportOp4 g (γ t) (γ' t) (J t)).2 a b) t) :
    killJetSq4 (J t₁) ≤ Real.exp ((2000 * V_max * M_c) * |t₁ - t₀|) * killJetSq4 (J t₀) := by
  let e : ℝ → ℝ := fun t => killJetSq4 (J t)
  let de : ℝ → ℝ := fun t =>
    (∑ b : Fin 4, 2 * ((J t).1 b * (kostantTransportOp4 g (γ t) (γ' t) (J t)).1 b)) +
    (∑ a : Fin 4, ∑ b : Fin 4,
      2 * ((J t).2 a b * (kostantTransportOp4 g (γ t) (γ' t) (J t)).2 a b))
  have he_hd : ∀ t ∈ uIcc t₀ t₁, HasDerivAt e (de t) t := by
    intro t ht
    dsimp only [e, killJetSq4, de]
    refine (HasDerivAt.fun_sum fun b _ => ?_).add
      (HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => ?_)
    · have hm : HasDerivAt (fun s => (J s).1 b * (J s).1 b)
          (2 * ((J t).1 b * (kostantTransportOp4 g (γ t) (γ' t) (J t)).1 b)) t :=
        ((hJ1 t ht b).fun_mul (hJ1 t ht b)).congr_deriv (by ring)
      simpa only [← sq] using hm
    · have hm : HasDerivAt (fun s => (J s).2 a b * (J s).2 a b)
          (2 * ((J t).2 a b * (kostantTransportOp4 g (γ t) (γ' t) (J t)).2 a b)) t :=
        ((hJ2 t ht a b).fun_mul (hJ2 t ht a b)).congr_deriv (by ring)
      simpa only [← sq] using hm
  refine gronwall_le_exp_of_hasDerivAt_uIcc (fun t _ => killJetSq4_nonneg (J t)) he_hd ?_
  intro t ht
  exact (kostantTransportOp4_bounds (hMc t ht) hV_nn (hV t ht) (J t)).2.2
/-- Predicate that a subset `C ⊆ ℝ³` is a `1`-dimensional line `ℝ · e` (`e ≠ 0`). -/
def IsLineCone3 (C : Set Vec3) : Prop :=
  ∃ e : Vec3, e ≠ 0 ∧ C = {w : Vec3 | ∃ t : ℝ, w = t • e}

lemma isLineCone3_linearChart_iff
    {H : Set Vec3} {q₀ : Vec3} {L : Matrix (Fin 3) (Fin 3) ℝ} (hL : IsUnit L.det)
    (x_p : Vec3) :
    IsLineCone3 (extNormalCone3 H (q₀ + L.mulVec x_p)) ↔
      IsLineCone3 (extNormalCone3 {x : Vec3 | q₀ + L.mulVec x ∈ H} x_p) := by
  have hmul_inv : L⁻¹ * L = 1 := Matrix.nonsing_inv_mul L hL
  have hinv_mul : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L hL
  have hLt_inv : L.transpose * (L⁻¹).transpose = 1 := by
    rw [← Matrix.transpose_mul, hmul_inv, Matrix.transpose_one]
  have hLinvt_L : (L⁻¹).transpose * L.transpose = 1 := by
    rw [← Matrix.transpose_mul, hinv_mul, Matrix.transpose_one]
  constructor
  · rintro ⟨e, he_ne, hC⟩
    refine ⟨L.transpose.mulVec e, ?_, ?_⟩
    · intro h0
      apply he_ne
      have := congr_arg (L⁻¹).transpose.mulVec h0
      rwa [Matrix.mulVec_mulVec, hLinvt_L, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    · ext β
      constructor
      · intro hβ
        have hα : (L⁻¹).transpose.mulVec β ∈ extNormalCone3 H (q₀ + L.mulVec x_p) := by
          rw [mem_extNormalCone3_linearChart_iff hL, Matrix.mulVec_mulVec, hLt_inv,
            Matrix.one_mulVec]
          exact hβ
        rw [hC] at hα
        rcases hα with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        have := congr_arg L.transpose.mulVec ht
        rwa [Matrix.mulVec_mulVec, hLt_inv, Matrix.one_mulVec, Matrix.mulVec_smul] at this
      · rintro ⟨t, rfl⟩
        have heC : e ∈ extNormalCone3 H (q₀ + L.mulVec x_p) := by
          rw [hC]; exact ⟨1, (one_smul ℝ e).symm⟩
        have hLe : L.transpose.mulVec e ∈
            extNormalCone3 {x : Vec3 | q₀ + L.mulVec x ∈ H} x_p :=
          (mem_extNormalCone3_linearChart_iff hL).mp heC
        have hneC : -e ∈ extNormalCone3 H (q₀ + L.mulVec x_p) := by
          rw [hC]; exact ⟨-1, by simp⟩
        have hLne : L.transpose.mulVec (-e) ∈
            extNormalCone3 {x : Vec3 | q₀ + L.mulVec x ∈ H} x_p :=
          (mem_extNormalCone3_linearChart_iff hL).mp hneC
        rcases le_total 0 t with ht | ht
        · exact extNormalCone3_smul hLe ht
        · have h1 := extNormalCone3_smul hLne (neg_nonneg.mpr ht)
          rwa [Matrix.mulVec_neg, smul_neg, neg_smul, neg_neg] at h1
  · rintro ⟨e', he'_ne, hC'⟩
    refine ⟨(L⁻¹).transpose.mulVec e', ?_, ?_⟩
    · intro h0
      apply he'_ne
      have := congr_arg L.transpose.mulVec h0
      rwa [Matrix.mulVec_mulVec, hLt_inv, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    · ext α
      constructor
      · intro hα
        have hβ := (mem_extNormalCone3_linearChart_iff hL).mp hα
        rw [hC'] at hβ
        rcases hβ with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        have := congr_arg (L⁻¹).transpose.mulVec ht
        rwa [Matrix.mulVec_mulVec, hLinvt_L, Matrix.one_mulVec, Matrix.mulVec_smul] at this
      · rintro ⟨t, rfl⟩
        rw [mem_extNormalCone3_linearChart_iff hL, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
          hLt_inv, Matrix.one_mulVec, hC']
        exact ⟨t, rfl⟩

lemma non_antipodal_unit_segment_pos_norm3
    {ν₁ ν₂ : Vec3} (h₁ : euclidSqFin 3 ν₁ = 1) (h₂ : euclidSqFin 3 ν₂ = 1)
    (hne : ν₁ + ν₂ ≠ 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < euclidNorm3 ((1 - t) • ν₁ + t • ν₂) ∧
      euclidNorm3 ((1 - t) • ν₁ + t • ν₂) ≤ 1 := by
  let w : Vec3 := (1 - t) • ν₁ + t • ν₂
  have hn₁ : euclidNorm3 ν₁ = 1 := by rw [euclidNorm3_eq_sqrt, h₁, Real.sqrt_one]
  have hn₂ : euclidNorm3 ν₂ = 1 := by rw [euclidNorm3_eq_sqrt, h₂, Real.sqrt_one]
  have hle : euclidNorm3 w ≤ 1 := by
    calc euclidNorm3 ((1 - t) • ν₁ + t • ν₂)
        ≤ euclidNorm3 ((1 - t) • ν₁) + euclidNorm3 (t • ν₂) := euclidNorm3_add_le _ _
      _ = (1 - t) * 1 + t * 1 := by
          rw [euclidNorm3_smul, euclidNorm3_smul, abs_of_nonneg (sub_nonneg.mpr ht.2),
            abs_of_nonneg ht.1, hn₁, hn₂]
      _ = 1 := by ring
  refine ⟨lt_of_le_of_ne (euclidNorm3_nonneg w) fun h0 => ?_, hle⟩
  have hw0 : w = 0 := (euclidNorm3_eq_zero_iff w).mp h0.symm
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp [w] at hw0; rw [hw0, (euclidNorm3_eq_zero_iff 0).mpr rfl] at hn₁; norm_num at hn₁
  · rcases eq_or_lt_of_le ht.2 with rfl | ht_lt1
    · simp [w] at hw0; rw [hw0, (euclidNorm3_eq_zero_iff 0).mpr rfl] at hn₂; norm_num at hn₂
    · have hrel : t • ν₂ = -((1 - t) • ν₁) := eq_neg_of_add_eq_zero_right hw0
      have hnorm_eq := congr_arg euclidNorm3 hrel
      rw [euclidNorm3_smul, euclidNorm3_neg, euclidNorm3_smul,
        abs_of_pos ht_pos, abs_of_pos (sub_pos.mpr ht_lt1), hn₁, hn₂, mul_one, mul_one] at hnorm_eq
      have ht_half : t = 1 / 2 := by linarith only [hnorm_eq]
      rw [ht_half] at hrel
      have hsum0 : ν₁ + ν₂ = 0 := by
        ext i
        have hi := congr_fun hrel i
        simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at hi
        simp only [Pi.add_apply, Pi.zero_apply]
        linarith only [hi]
      exact hne hsum0

lemma exists_third_unit_normal_of_not_isLineCone3
    {C : Set Vec3}
    (hsmul : ∀ {α : Vec3}, α ∈ C → ∀ {t : ℝ}, 0 ≤ t → t • α ∈ C)
    {ν₁ : Vec3} (hν₁_C : ν₁ ∈ C) (hnν₁_C : -ν₁ ∈ C) (hν₁_sq : euclidSqFin 3 ν₁ = 1)
    (hnot_line : ¬ IsLineCone3 C) :
    ∃ ν₃ ∈ C, euclidSqFin 3 ν₃ = 1 ∧ ν₁ + ν₃ ≠ 0 ∧ (-ν₁) + ν₃ ≠ 0 := by
  have hν₁_ne : ν₁ ≠ 0 := by
    intro h0; rw [h0] at hν₁_sq; unfold euclidSqFin at hν₁_sq; simp at hν₁_sq
  have hline_sub : {w : Vec3 | ∃ t : ℝ, w = t • ν₁} ⊆ C := by
    rintro _ ⟨t, rfl⟩
    rcases le_total 0 t with ht | ht
    · exact hsmul hν₁_C ht
    · have := hsmul hnν₁_C (neg_nonneg.mpr ht)
      rwa [smul_neg, neg_smul, neg_neg] at this
  have hnot_sub : ¬ C ⊆ {w : Vec3 | ∃ t : ℝ, w = t • ν₁} := fun hsub =>
    hnot_line ⟨ν₁, hν₁_ne, Subset.antisymm hsub hline_sub⟩
  obtain ⟨w₀, hw₀_C, hw₀_not⟩ := Set.not_subset.mp hnot_sub
  have hw₀_ne : w₀ ≠ 0 := fun h0 => hw₀_not ⟨0, by simp [h0]⟩
  have hnorm_pos : 0 < euclidNorm3 w₀ :=
    lt_of_le_of_ne (euclidNorm3_nonneg w₀) fun h0 =>
      hw₀_ne ((euclidNorm3_eq_zero_iff w₀).mp h0.symm)
  let ν₃ : Vec3 := (euclidNorm3 w₀)⁻¹ • w₀
  have hν₃_C : ν₃ ∈ C := hsmul hw₀_C (inv_nonneg.mpr hnorm_pos.le)
  have hν₃_sq : euclidSqFin 3 ν₃ = 1 := by
    dsimp [ν₃]; rw [euclidSq3_smul, ← sq_euclidNorm3']; field_simp [ne_of_gt hnorm_pos]
  refine ⟨ν₃, hν₃_C, hν₃_sq, ?_, ?_⟩
  · intro hsum0
    have heq : ν₃ = -ν₁ := eq_neg_of_add_eq_zero_right hsum0
    apply hw₀_not
    refine ⟨-euclidNorm3 w₀, ?_⟩
    have := congr_arg ((euclidNorm3 w₀) • ·) heq
    dsimp [ν₃] at this
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hnorm_pos), one_smul, smul_neg, ← neg_smul] at this
    exact this
  · intro hsum0
    have heq : ν₃ = ν₁ := by
      ext i; have hi := congr_fun hsum0 i; simp at hi; linarith only [hi]
    apply hw₀_not
    refine ⟨euclidNorm3 w₀, ?_⟩
    have := congr_arg ((euclidNorm3 w₀) • ·) heq
    dsimp [ν₃] at this
    rwa [smul_smul, mul_inv_cancel₀ (ne_of_gt hnorm_pos), one_smul] at this

/-- Nearest-point projection onto a nonempty closed set `A ⊆ ℝ³` from `x ∉ A` yields a frontier
point `p ∈ frontier A`, a positive distance `d = |x - p| > 0`, and a unit exterior normal
`ν = d⁻¹ • (x - p) ∈ extNormalCone3 A p` with `x = p + d • ν`. -/
lemma frontier_and_unit_normal_of_nearest_proj3
    {A : Set Vec3} (hA_closed : IsClosed A) {a₀ : Vec3} (ha₀ : a₀ ∈ A)
    {x : Vec3} (hx : x ∉ A) :
    ∃ (p ν : Vec3) (d : ℝ),
      p ∈ A ∧ p ∈ frontier A ∧
      0 < d ∧ d ≤ euclidNorm3 (x - a₀) ∧
      (∀ y ∈ A, d ≤ euclidNorm3 (y - x)) ∧
      euclidSqFin 3 ν = 1 ∧
      ν ∈ extNormalCone3 A p ∧
      x = p + d • ν := by
  obtain ⟨⟨p, hpA, hp_dist⟩, hle_all, _⟩ := exists_euclid_nearest_of_isClosed hA_closed ha₀ x
  let d : ℝ := euclidNorm3 (x - p)
  have hd_eq : d = euclidDistSet3 A x := by
    dsimp [d]; rw [euclidNorm3_sub_comm x p, hp_dist]
  have hd_pos : 0 < d := by
    refine lt_of_le_of_ne (euclidNorm3_nonneg (x - p)) fun h0 => hx ?_
    have hxp0 : x - p = 0 := (euclidNorm3_eq_zero_iff _).mp h0.symm
    rwa [sub_eq_zero.mp hxp0]
  have hd_le_a₀ : d ≤ euclidNorm3 (x - a₀) := by
    rw [hd_eq, euclidNorm3_sub_comm x a₀]; exact hle_all a₀ ha₀
  have hd_le_all : ∀ y ∈ A, d ≤ euclidNorm3 (y - x) := by
    intro y hy; rw [hd_eq]; exact hle_all y hy
  let ν : Vec3 := d⁻¹ • (x - p)
  have hν_sq : euclidSqFin 3 ν = 1 := by
    dsimp [ν]; rw [euclidSq3_smul, ← sq_euclidNorm3']
    have hd_def : euclidNorm3 (x - p) = d := rfl
    rw [hd_def]; field_simp [ne_of_gt hd_pos]
  have hx_eq : x = p + d • ν := by
    dsimp [ν]; rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hd_pos), one_smul]; abel
  have hν_cone : ν ∈ extNormalCone3 A p := by
    refine ⟨1, 1 / (2 * d), zero_lt_one, by positivity, fun y ⟨hyA, _⟩ => ?_⟩
    have hsq_le : d ^ 2 ≤ euclidSqFin 3 (y - x) := by
      rw [← sq_euclidNorm3']
      exact sq_le_sq' (by linarith only [hd_pos, euclidNorm3_nonneg (y - x)]) (hd_le_all y hyA)
    have hexp : euclidSqFin 3 (y - x) =
        euclidSqFin 3 (y - p) - 2 * d * euclidDot3 ν (y - p) + d ^ 2 := by
      have hrew : y - x = (y - p) - d • ν := by rw [hx_eq]; abel
      rw [hrew]
      unfold euclidSqFin euclidDot3
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
      have h1 := hν_sq
      unfold euclidSqFin at h1
      simp only [Fin.sum_univ_three] at h1
      nlinarith only [h1]
    rw [hexp] at hsq_le
    have h1 : 2 * d * euclidDot3 ν (y - p) ≤ euclidSqFin 3 (y - p) := by linarith only [hsq_le]
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity : 0 < 2 * d)]
    linarith only [h1]
  have hp_fr : p ∈ frontier A := by
    rw [frontier_eq_closure_inter_closure, hA_closed.closure_eq]
    refine ⟨hpA, _root_.mem_closure_iff.mpr fun U hU hpU => ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU p hpU
    let t : ℝ := min (d / 2) (ε / 4)
    have ht_pos : 0 < t := lt_min (half_pos hd_pos) (by positivity)
    have ht_lt_d : t < d := (min_le_left _ _).trans_lt (half_lt_self hd_pos)
    let z : Vec3 := p + t • ν
    have hz_U : z ∈ U := by
      apply hball
      rw [mem_ball, dist_eq_norm]
      have hdiff : z - p = t • ν := by dsimp [z]; abel
      have hnorm_le := norm_pi_le_euclidNorm3 (z - p)
      have hnorm_rhs : euclidNorm3 (z - p) = t := by
        rw [hdiff, euclidNorm3_smul, abs_of_pos ht_pos, euclidNorm3_eq_sqrt, hν_sq,
          Real.sqrt_one, mul_one]
      rw [hnorm_rhs] at hnorm_le
      have ht_le : t ≤ ε / 4 := min_le_right _ _
      linarith only [hnorm_le, ht_le, hε]
    have hz_notA : z ∉ A := by
      intro hzA
      have hd_le_z := hd_le_all z hzA
      have hzx : z - x = (t - d) • ν := by rw [hx_eq]; dsimp [z]; ext i; simp; ring
      rw [hzx, euclidNorm3_smul, euclidNorm3_eq_sqrt, hν_sq, Real.sqrt_one, mul_one,
        abs_of_neg (sub_neg.mpr ht_lt_d)] at hd_le_z
      linarith only [hd_le_z, ht_pos]
    exact ⟨z, hz_U, hz_notA⟩
  exact ⟨p, ν, d, hpA, hp_fr, hd_pos, hd_le_a₀, hd_le_all, hν_sq, hν_cone, hx_eq⟩

/-- Sequential compactness of the unit sphere `{ν : Vec3 | euclidSqFin 3 ν = 1}`. -/
lemma exists_subseq_unit_vec3 {ν_seq : ℕ → Vec3}
    (hunit : ∀ k : ℕ, euclidSqFin 3 (ν_seq k) = 1) :
    ∃ (ν : Vec3) (φ : ℕ → ℕ),
      StrictMono φ ∧ euclidSqFin 3 ν = 1 ∧ Tendsto (ν_seq ∘ φ) atTop (𝓝 ν) := by
  let S_sph : Set Vec3 := {w : Vec3 | euclidSqFin 3 (w - 0) = 1}
  have hS_closed : IsClosed S_sph :=
    isClosed_eq (contDiff_euclidSqFin_sub 3 0).continuous continuous_const
  have hS_sub : S_sph ⊆ euclidClosedBall3 0 1 := fun w hw => by
    refine ⟨zero_le_one, ?_⟩
    have hw1 : euclidSqFin 3 (w - 0) = 1 := hw
    linarith only [hw1]
  have hS_cpt : IsCompact S_sph := (isCompact_euclidClosedBall3 0 1).of_isClosed_subset hS_closed hS_sub
  obtain ⟨ν, hν_S, φ, hφ_mono, hφ_lim⟩ := hS_cpt.tendsto_subseq fun k => by
    show euclidSqFin 3 (ν_seq k - 0) = 1
    simpa only [sub_zero] using hunit k
  have hν1 : euclidSqFin 3 ν = 1 := by
    have : euclidSqFin 3 (ν - 0) = 1 := hν_S
    simpa only [sub_zero] using this
  exact ⟨ν, φ, hφ_mono, hν1, hφ_lim⟩

/-- Any open Euclidean ball `euclidBall3 (p + R₁ • ν) R₁` (`0 < R₁ ≤ R₀`, `euclidSqFin 3 ν = 1`)
inside a radius-`R₀` exterior tangent ball `euclidBall3 (p + R₀ • ν) R₀` is disjoint from `A`,
and in particular `p + s • ν ∉ A` for all `s ∈ Ioc 0 R₀`. -/
lemma not_mem_of_unit_extNormal_ball_and_ray3
    {A : Set Vec3} {p ν : Vec3} {R₀ : ℝ}
    (hR₀_pos : 0 < R₀) (hν_sq : euclidSqFin 3 ν = 1)
    (htang : ∀ y ∈ A, R₀ ^ 2 ≤ euclidSqFin 3 (y - (p + R₀ • ν))) :
    (∀ {R₁ : ℝ}, 0 < R₁ → R₁ ≤ R₀ → ∀ z ∈ euclidBall3 (p + R₁ • ν) R₁, z ∉ A) ∧
    (∀ s ∈ Ioc (0 : ℝ) R₀, p + s • ν ∉ A) := by
  have hν_norm : euclidNorm3 ν = 1 := by rw [euclidNorm3_eq_sqrt, hν_sq, Real.sqrt_one]
  refine ⟨fun {R₁} hR₁_pos hR₁_le z hz hzA => ?_, fun s hs hsA => ?_⟩
  · have hz_norm : euclidNorm3 (z - (p + R₁ • ν)) < R₁ :=
      (mem_euclidBall3_iff_norm hR₁_pos).mp hz
    have hrew : z - (p + R₀ • ν) = (z - (p + R₁ • ν)) + (R₁ - R₀) • ν := by
      ext i; simp; ring
    have htri : euclidNorm3 (z - (p + R₀ • ν)) < R₀ := by
      rw [hrew]
      have h1 := euclidNorm3_add_le (z - (p + R₁ • ν)) ((R₁ - R₀) • ν)
      have h2 : euclidNorm3 ((R₁ - R₀) • ν) = R₀ - R₁ := by
        rw [euclidNorm3_smul, hν_norm, mul_one, abs_of_nonpos (sub_nonpos.mpr hR₁_le)]
        ring
      linarith only [h1, h2, hz_norm]
    have hsq_lt : euclidSqFin 3 (z - (p + R₀ • ν)) < R₀ ^ 2 := by
      rw [← sq_euclidNorm3']
      exact sq_lt_sq' (by linarith only [euclidNorm3_nonneg (z - (p + R₀ • ν)), hR₀_pos]) htri
    exact not_le_of_gt hsq_lt (htang z hzA)
  · have hge := htang (p + s • ν) hsA
    have hrew : (p + s • ν) - (p + R₀ • ν) = (s - R₀) • ν := by ext i; simp; ring
    rw [hrew, euclidSq3_smul, hν_sq, mul_one] at hge
    have hlt : (s - R₀) ^ 2 < R₀ ^ 2 :=
      sq_lt_sq' (by linarith only [hs.1, hs.2, hR₀_pos]) (by linarith only [hs.1, hs.2])
    exact not_le_of_gt hlt hge

/-- A `K`-Lipschitz real function on `Ioc 0 R` (`0 < R`, `0 ≤ K`) has a right-hand limit `L` at `0`
satisfying `|f s - L| ≤ K * s` for all `s ∈ Ioc 0 R`. -/
lemma cauchy_limit_of_lipschitz_ray
    {f : ℝ → ℝ} {R K : ℝ} (hR : 0 < R) (hK : 0 ≤ K)
    (hlip : ∀ s₁ ∈ Ioc (0 : ℝ) R, ∀ s₂ ∈ Ioc (0 : ℝ) R, |f s₂ - f s₁| ≤ K * |s₂ - s₁|) :
    ∃ L : ℝ, Tendsto f (𝓝[>] 0) (𝓝 L) ∧ ∀ s ∈ Ioc (0 : ℝ) R, |f s - L| ≤ K * s := by
  let seq_s : ℕ → ℝ := fun n => R / ((n : ℝ) + 2)
  have hseq_mem : ∀ n : ℕ, seq_s n ∈ Ioc (0 : ℝ) R := fun n => by
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hden : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith only [hn_nn]
    exact ⟨by dsimp [seq_s]; positivity, div_le_self hR.le hden⟩
  have hseq_lim0 : Tendsto seq_s atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 2)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [seq_s, div_eq_mul_inv] using tendsto_const_nhds.mul h1.inv_tendsto_atTop
  have hcauchy : CauchySeq (fun n : ℕ => f (seq_s n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hseq_lim0 (ε / (2 * (K + 1))) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    have hm0 := hN m hm
    have hn0 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (hseq_mem m).1] at hm0
    rw [Real.dist_eq, sub_zero, abs_of_pos (hseq_mem n).1] at hn0
    have hdiff_s : |seq_s m - seq_s n| < ε / (K + 1) := by
      have h1 := abs_sub (seq_s m) (seq_s n)
      rw [abs_of_pos (hseq_mem m).1, abs_of_pos (hseq_mem n).1] at h1
      have halg : ε / (2 * (K + 1)) + ε / (2 * (K + 1)) = ε / (K + 1) := by
        have hK1 : (K + 1 : ℝ) ≠ 0 := by linarith only [hK]
        field_simp [hK1]; ring
      linarith only [h1, hm0, hn0, halg]
    calc |f (seq_s m) - f (seq_s n)|
        ≤ K * |seq_s m - seq_s n| := hlip _ (hseq_mem n) _ (hseq_mem m)
      _ ≤ K * (ε / (K + 1)) := mul_le_mul_of_nonneg_left hdiff_s.le hK
      _ < (K + 1) * (ε / (K + 1)) :=
          mul_lt_mul_of_pos_right (by linarith only) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  obtain ⟨L, hL_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hbd : ∀ s ∈ Ioc (0 : ℝ) R, |f s - L| ≤ K * s := by
    intro s hs
    have hfn_lim : Tendsto (fun n : ℕ => |f s - f (seq_s n)|) atTop (𝓝 |f s - L|) :=
      (tendsto_const_nhds.sub hL_lim).abs
    have hrhs_lim : Tendsto (fun n : ℕ => K * |s - seq_s n|) atTop (𝓝 (K * |s - 0|)) :=
      tendsto_const_nhds.mul ((tendsto_const_nhds.sub hseq_lim0).abs)
    rw [sub_zero, abs_of_pos hs.1] at hrhs_lim
    exact le_of_tendsto_of_tendsto hfn_lim hrhs_lim
      (Eventually.of_forall fun n => hlip (seq_s n) (hseq_mem n) s hs)
  refine ⟨L, Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε => ?_, hbd⟩
  refine ⟨min R (ε / (K + 1)), lt_min hR (by positivity), fun s hs_pos hs_dist => ?_⟩
  have hs_pos' : 0 < s := hs_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos'] at hs_dist
  have hs_mem : s ∈ Ioc (0 : ℝ) R := ⟨hs_pos', (hs_dist.trans_le (min_le_left _ _)).le⟩
  rw [Real.dist_eq]
  calc |f s - L|
      ≤ K * s := hbd s hs_mem
    _ ≤ K * (ε / (K + 1)) :=
        mul_le_mul_of_nonneg_left (hs_dist.trans_le (min_le_right _ _)).le hK
    _ < (K + 1) * (ε / (K + 1)) :=
        mul_lt_mul_of_pos_right (by linarith only) (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Componentwise Lipschitz bound for `killingJet4` along a spatial straight segment `[q₁, q₂]`
on the `{t = 0}` slice. -/
lemma abs_sub_le_of_segment_killingJet4
    {g : Sym2Field4} {X : VecField4} {W : Set Vec3}
    (hg : IsSmoothLorentzianMetric4 g (stationaryCylinder4 W))
    (hX : IsKillingField4 X g (stationaryCylinder4 W))
    {q₁ q₂ : Vec3} {M_c B_J : ℝ} (hBJ_nn : 0 ≤ B_J)
    (hseg_W : ∀ t ∈ Icc (0 : ℝ) 1, q₁ + t • (q₂ - q₁) ∈ W)
    (hseg_Mc : ∀ t ∈ Icc (0 : ℝ) 1,
      kostantCoeffBound4 g (spacetimePoint4 0 (q₁ + t • (q₂ - q₁))) ≤ M_c)
    (hseg_BJ : ∀ t ∈ Icc (0 : ℝ) 1,
      killJetSq4 (killingJet4 g X (spacetimePoint4 0 (q₁ + t • (q₂ - q₁)))) ≤ B_J ^ 2) :
    (∀ b : Fin 4,
      |(killingJet4 g X (spacetimePoint4 0 q₂)).1 b -
        (killingJet4 g X (spacetimePoint4 0 q₁)).1 b| ≤
        (48 * M_c * B_J) * euclidNorm3 (q₂ - q₁)) ∧
    (∀ a b : Fin 4,
      |(killingJet4 g X (spacetimePoint4 0 q₂)).2 a b -
        (killingJet4 g X (spacetimePoint4 0 q₁)).2 a b| ≤
        (48 * M_c * B_J) * euclidNorm3 (q₂ - q₁)) := by
  let γ : ℝ → Vec4 := fun t => spacetimePoint4 0 (q₁ + t • (q₂ - q₁))
  let v : Vec4 := Fin.cases 0 (fun i => (q₂ - q₁) i)
  have hγ0 : γ 0 = spacetimePoint4 0 q₁ := by dsimp [γ]; simp
  have hγ1 : γ 1 = spacetimePoint4 0 q₂ := by
    dsimp [γ]; congr 1; ext i; simp
  have hγ_hd : ∀ t : ℝ, ∀ μ : Fin 4, HasDerivAt (fun s => γ s μ) (v μ) t := by
    intro t μ
    refine Fin.cases ?_ ?_ μ
    · simpa [γ, v, spacetimePoint4] using hasDerivAt_const t (0 : ℝ)
    · intro i
      simpa [γ, v, spacetimePoint4, Pi.add_apply, Pi.smul_apply] using
        ((hasDerivAt_id' t).mul_const ((q₂ - q₁) i)).const_add (q₁ i)
  have hv_le : ∀ u : Fin 4, |v u| ≤ euclidNorm3 (q₂ - q₁) := by
    intro u
    refine Fin.cases ?_ ?_ u
    · simpa [v] using euclidNorm3_nonneg (q₂ - q₁)
    · intro i
      have h1 : |(q₂ - q₁) i| ≤ ‖q₂ - q₁‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (q₂ - q₁) i
      exact h1.trans (norm_pi_le_euclidNorm3 (q₂ - q₁))
  have hMc_ge1 : 1 ≤ M_c :=
    (one_le_kostantCoeffBound4 g (γ 0)).trans (hseg_Mc 0 ⟨le_rfl, zero_le_one⟩)
  have hu01 : uIcc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 := uIcc_of_le zero_le_one
  have hsqrt_le : ∀ t ∈ Icc (0 : ℝ) 1,
      Real.sqrt (killJetSq4 (killingJet4 g X (γ t))) ≤ B_J := fun t ht =>
    (Real.sqrt_le_sqrt (hseg_BJ t ht)).trans_eq (Real.sqrt_sq hBJ_nn)
  refine ⟨fun b => ?_, fun a b => ?_⟩
  · have hhd : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s => (killingJet4 g X (γ s)).1 b)
          ((kostantTransportOp4 g (γ t) v (killingJet4 g X (γ t))).1 b) t := by
      intro t ht; rw [hu01] at ht
      exact (killingJet4_hasDerivAt_curve hg hX
        ((mem_stationaryCylinder4_spacetimePoint4 W 0 _).mpr (hseg_W t ht)) (hγ_hd t)).1 b
    have hbd : ∀ t ∈ uIcc (0 : ℝ) 1,
        |(kostantTransportOp4 g (γ t) v (killingJet4 g X (γ t))).1 b| ≤
          48 * M_c * B_J * euclidNorm3 (q₂ - q₁) := by
      intro t ht; rw [hu01] at ht
      have h1 : |(kostantTransportOp4 g (γ t) v (killingJet4 g X (γ t))).1 b| ≤
          20 * euclidNorm3 (q₂ - q₁) * M_c * Real.sqrt (killJetSq4 (killingJet4 g X (γ t))) :=
        (kostantTransportOp4_bounds (hseg_Mc t ht) (euclidNorm3_nonneg _) hv_le
          (killingJet4 g X (γ t))).1 b
      have h2 : 20 * euclidNorm3 (q₂ - q₁) * M_c * Real.sqrt (killJetSq4 (killingJet4 g X (γ t))) ≤
          20 * euclidNorm3 (q₂ - q₁) * M_c * B_J :=
        mul_le_mul_of_nonneg_left (hsqrt_le t ht)
          (mul_nonneg (mul_nonneg (by norm_num) (euclidNorm3_nonneg _)) (by linarith only [hMc_ge1]))
      have hprod_nn : 0 ≤ M_c * B_J * euclidNorm3 (q₂ - q₁) :=
        mul_nonneg (mul_nonneg (by linarith only [hMc_ge1]) hBJ_nn) (euclidNorm3_nonneg _)
      have h3 : 20 * euclidNorm3 (q₂ - q₁) * M_c * B_J = 20 * (M_c * B_J * euclidNorm3 (q₂ - q₁)) := by ring
      have h4 : 48 * M_c * B_J * euclidNorm3 (q₂ - q₁) = 48 * (M_c * B_J * euclidNorm3 (q₂ - q₁)) := by ring
      linarith only [h1, h2, hprod_nn, h3, h4]
    have hmvt := abs_sub_le_of_hasDerivAt_uIcc hhd hbd
    rw [hγ1, hγ0, show |(1 : ℝ) - 0| = 1 by norm_num, mul_one] at hmvt
    exact hmvt
  · have hhd : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s => (killingJet4 g X (γ s)).2 a b)
          ((kostantTransportOp4 g (γ t) v (killingJet4 g X (γ t))).2 a b) t := by
      intro t ht; rw [hu01] at ht
      exact (killingJet4_hasDerivAt_curve hg hX
        ((mem_stationaryCylinder4_spacetimePoint4 W 0 _).mpr (hseg_W t ht)) (hγ_hd t)).2 a b
    have hbd : ∀ t ∈ uIcc (0 : ℝ) 1,
        |(kostantTransportOp4 g (γ t) v (killingJet4 g X (γ t))).2 a b| ≤
          48 * M_c * B_J * euclidNorm3 (q₂ - q₁) := by
      intro t ht; rw [hu01] at ht
      have h1 : |(kostantTransportOp4 g (γ t) v (killingJet4 g X (γ t))).2 a b| ≤
          48 * euclidNorm3 (q₂ - q₁) * M_c * Real.sqrt (killJetSq4 (killingJet4 g X (γ t))) :=
        (kostantTransportOp4_bounds (hseg_Mc t ht) (euclidNorm3_nonneg _) hv_le
          (killingJet4 g X (γ t))).2.1 a b
      have h2 : 48 * euclidNorm3 (q₂ - q₁) * M_c * Real.sqrt (killJetSq4 (killingJet4 g X (γ t))) ≤
          48 * euclidNorm3 (q₂ - q₁) * M_c * B_J :=
        mul_le_mul_of_nonneg_left (hsqrt_le t ht)
          (mul_nonneg (mul_nonneg (by norm_num) (euclidNorm3_nonneg _)) (by linarith only [hMc_ge1]))
      have h3 : 48 * euclidNorm3 (q₂ - q₁) * M_c * B_J = 48 * M_c * B_J * euclidNorm3 (q₂ - q₁) := by ring
      linarith only [h1, h2, h3]
    have hmvt := abs_sub_le_of_hasDerivAt_uIcc hhd hbd
    rw [hγ1, hγ0, show |(1 : ℝ) - 0| = 1 by norm_num, mul_one] at hmvt
    exact hmvt

lemma isPreconnected_stationaryCylinder4_image_ball3
    (q₀ : Vec3) (L : Matrix (Fin 3) (Fin 3) ℝ) (c : Vec3) (R₁ : ℝ) :
    IsPreconnected (stationaryCylinder4 ((fun x : Vec3 => q₀ + L.mulVec x) '' euclidBall3 c R₁)) := by
  have hconv : Convex ℝ (euclidBall3 c R₁) := by
    intro x hx y hy a b ha hb hab
    have hR : 0 < R₁ := hx.1
    rw [mem_euclidBall3_iff_norm hR] at hx hy ⊢
    have hrew : (a • x + b • y) - c = a • (x - c) + b • (y - c) := by
      ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc a * x i + b * y i - c i = a * x i + b * y i - (a + b) * c i := by rw [hab, one_mul]
        _ = a * (x i - c i) + b * (y i - c i) := by ring
    rw [hrew]
    have htri := euclidNorm3_add_le (a • (x - c)) (b • (y - c))
    rw [euclidNorm3_smul, euclidNorm3_smul, abs_of_nonneg ha, abs_of_nonneg hb] at htri
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith only [hab]
      subst hb1; linarith only [htri, hy]
    · have hax : a * euclidNorm3 (x - c) < a * R₁ := mul_lt_mul_of_pos_left hx ha_pos
      have hby : b * euclidNorm3 (y - c) ≤ b * R₁ := mul_le_mul_of_nonneg_left hy.le hb
      have hsumR : a * R₁ + b * R₁ = R₁ := by rw [← add_mul, hab, one_mul]
      linarith only [htri, hax, hby, hsumR]
  let φ_L : Vec3 → Vec3 := fun x => q₀ + L.mulVec x
  have hφ_cont : Continuous φ_L :=
    continuous_const.add (continuous_pi fun i => by
      have hfn : (fun x : Vec3 => (L.mulVec x) i) =
          fun x : Vec3 => ∑ j : Fin 3, L i j * x j := by
        ext x; simp [Matrix.mulVec, dotProduct]
      rw [hfn]
      exact continuous_finsetSum univ fun j _ => continuous_const.mul (continuous_apply j))
  let B : Set Vec3 := φ_L '' euclidBall3 c R₁
  have hB_pre : IsPreconnected B := hconv.isPreconnected.image φ_L hφ_cont.continuousOn
  have heq : stationaryCylinder4 B =
      (fun p : ℝ × Vec3 => spacetimePoint4 p.1 p.2) '' ((Set.univ : Set ℝ) ×ˢ B) := by
    ext x
    constructor
    · intro hx
      exact ⟨(x 0, spatialProj4 x), ⟨trivial, hx⟩, spacetimePoint4_eta x⟩
    · rintro ⟨⟨t, q⟩, ⟨_, hq⟩, rfl⟩
      exact (mem_stationaryCylinder4_spacetimePoint4 B t q).mpr hq
  rw [heq]
  exact (isPreconnected_univ.prod hB_pre).image _ contDiff_spacetimePoint4.continuous.continuousOn
lemma nhdsWithin_sdiff_neBot_of_mem_frontier
    {H V : Set Vec3} (hV : IsOpen V) {p : Vec3} (hp : p ∈ frontier H ∩ V) :
    (𝓝[V \ H] p).NeBot := by
  rw [nhdsWithin_neBot]
  intro U hU
  obtain ⟨W, hW_sub, hW_open, hpW⟩ := _root_.mem_nhds_iff.mp (Filter.inter_mem hU (hV.mem_nhds hp.2))
  have hnot_sub : ¬ W ⊆ H := fun hsub =>
    hp.1.2 (mem_interior.mpr ⟨W, hsub, hW_open, hpW⟩)
  obtain ⟨q, hqW, hqnotH⟩ := Set.not_subset.mp hnot_sub
  exact ⟨q, (hW_sub hqW).1, (hW_sub hqW).2, hqnotH⟩

lemma quadForm3_inv_conj_transpose3
    {L A : Matrix (Fin 3) (Fin 3) ℝ} (hL : IsUnit L.det) (hA : IsUnit A.det) :
    (L.transpose * A * L)⁻¹ = L⁻¹ * A⁻¹ * (L⁻¹).transpose ∧
    ∀ α : Vec3,
      quadForm3 (L.transpose * A * L)⁻¹ (L.transpose.mulVec α) = quadForm3 A⁻¹ α := by
  have hmul_L : L⁻¹ * L = 1 := Matrix.nonsing_inv_mul L hL
  have hinv_L : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L hL
  have hmul_A : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA
  have hLinvt_Lt : (L⁻¹).transpose * L.transpose = 1 := by
    rw [← Matrix.transpose_mul, hinv_L, Matrix.transpose_one]
  have hleft : (L⁻¹ * A⁻¹ * (L⁻¹).transpose) * (L.transpose * A * L) = 1 := by
    calc (L⁻¹ * A⁻¹ * (L⁻¹).transpose) * (L.transpose * A * L)
        = L⁻¹ * A⁻¹ * ((L⁻¹).transpose * L.transpose) * A * L := by
            simp only [Matrix.mul_assoc]
      _ = L⁻¹ * (A⁻¹ * A) * L := by
            rw [hLinvt_Lt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hmul_A, Matrix.mul_one, hmul_L]
  have hinv_eq : (L.transpose * A * L)⁻¹ = L⁻¹ * A⁻¹ * (L⁻¹).transpose :=
    Matrix.inv_eq_left_inv hleft
  refine ⟨hinv_eq, fun α => ?_⟩
  rw [hinv_eq]
  have hrec : (L⁻¹).transpose.mulVec (L.transpose.mulVec α) = α := by
    rw [Matrix.mulVec_mulVec, hLinvt_Lt, Matrix.one_mulVec]
  have hexp :
      quadForm3 (L⁻¹ * A⁻¹ * (L⁻¹).transpose) (L.transpose.mulVec α) =
        quadForm3 A⁻¹ ((L⁻¹).transpose.mulVec (L.transpose.mulVec α)) := by
    unfold quadForm3 bilinForm3
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Fin.sum_univ_three]
    ring
  rw [hexp, hrec]

lemma diagonal_minkowski3_inv :
    (Matrix.diagonal ![-1, 1, (1 : ℝ)])⁻¹ = Matrix.diagonal ![-1, 1, 1] := by
  refine Matrix.inv_eq_left_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.diagonal]
lemma continuousAt_matrix3_det
    {M : Vec3 → Matrix (Fin 3) (Fin 3) ℝ} {x₀ : Vec3}
    (hM : ∀ a b : Fin 3, ContinuousAt (fun z => M z a b) x₀) :
    ContinuousAt (fun z => (M z).det) x₀ := by
  have hfn : (fun z => (M z).det) = fun z =>
      M z 0 0 * M z 1 1 * M z 2 2 + M z 0 1 * M z 1 2 * M z 2 0 + M z 0 2 * M z 1 0 * M z 2 1 -
      (M z 0 2 * M z 1 1 * M z 2 0 + M z 0 0 * M z 1 2 * M z 2 1 + M z 0 1 * M z 1 0 * M z 2 2) := by
    ext z; rw [Matrix.det_fin_three]; ring
  rw [hfn]
  exact (((((hM 0 0).mul (hM 1 1)).mul (hM 2 2)).add
    (((hM 0 1).mul (hM 1 2)).mul (hM 2 0))).add
    (((hM 0 2).mul (hM 1 0)).mul (hM 2 1))).sub
    (((((hM 0 2).mul (hM 1 1)).mul (hM 2 0)).add
      (((hM 0 0).mul (hM 1 2)).mul (hM 2 1))).add
      (((hM 0 1).mul (hM 1 0)).mul (hM 2 2)))

lemma continuousAt_matrix3_inv_entry
    {M : Vec3 → Matrix (Fin 3) (Fin 3) ℝ} {x₀ : Vec3}
    (hM : ∀ a b : Fin 3, ContinuousAt (fun z => M z a b) x₀)
    (hdet : (M x₀).det ≠ 0) (i j : Fin 3) :
    ContinuousAt (fun z => (M z)⁻¹ i j) x₀ := by
  have heq : (fun z => (M z)⁻¹ i j) =
      fun z => ((M z).det)⁻¹ * ((M z).updateRow j (Pi.single i 1)).det := by
    ext z; simp [Matrix.inv_def, Matrix.adjugate_apply]
  rw [heq]
  refine ((continuousAt_matrix3_det hM).inv₀ hdet).mul (continuousAt_matrix3_det fun a b => ?_)
  by_cases ha : a = j
  · subst ha; simp only [Matrix.updateRow_self]; exact continuousAt_const
  · simp only [Matrix.updateRow_ne ha]; exact hM a b

lemma maximal_ext_stationary_Z
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ} {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ) :
    (∀ q ∈ extDomain3 S P H, ∀ t : ℝ, Z (spacetimePoint4 t q) = Z (spacetimePoint4 0 q)) ∧
    (∀ q ∈ extDomain3 S P H, ∀ ν : Fin 4, pderiv4 0 (fun x => Z x ν) (spacetimePoint4 0 q) = 0) ∧
    (∀ q ∈ extDomain3 S P H, ∀ i : Fin 3, ∀ ν : Fin 4,
      pderiv3 i (fun y => Z (spacetimePoint4 0 y) ν) q =
        pderiv4 i.succ (fun x => Z x ν) (spacetimePoint4 0 q)) := by
  have hadm := hfam.toAdmissible
  have hpflow := hfam.periodic_flow.toIsPeriodicKillingFlow4
  have hUW_open : IsOpen (stationaryCylinder4 (extDomain3 S P H)) :=
    isOpen_stationaryCylinder4 hadm.W_open
  have hstat : ∀ q ∈ extDomain3 S P H, ∀ s : ℝ,
      Z (spacetimePoint4 s q) = Z (spacetimePoint4 0 q) := by
    intro q hqW s
    have hx0 : spacetimePoint4 0 q ∈ stationaryCylinder4 (extDomain3 S P H) :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hqW
    have hxs : spacetimePoint4 s q ∈ stationaryCylinder4 (extDomain3 S P H) :=
      (mem_stationaryCylinder4_spacetimePoint4 _ s q).mpr hqW
    have hsf : stationaryFlow4 s (spacetimePoint4 0 q) = spacetimePoint4 s q := by
      ext μ; fin_cases μ
      · simp [stationaryFlow4, spacetimePoint4]
      · rfl
      · rfl
      · rfl
    ext μ
    rw [← hpflow.flow_generator _ hxs μ, ← hpflow.flow_generator _ hx0 μ, ← hsf]
    have hfn : (fun θ => Φ θ (stationaryFlow4 s (spacetimePoint4 0 q)) μ) =
        fun θ => stationaryFlow4 s (Φ θ (spacetimePoint4 0 q)) μ := by
      ext θ; rw [hpflow.flow_stationary θ s _ hx0]
    rw [hfn]
    fin_cases μ
    · change deriv (fun θ => Φ θ (spacetimePoint4 0 q) 0 + s) 0 = _
      exact deriv_add_const s
    · rfl
    · rfl
    · rfl
  refine ⟨hstat, fun q hqW ν => ?_, fun q hqW i ν => ?_⟩
  · have hx0 : spacetimePoint4 0 q ∈ stationaryCylinder4 (extDomain3 S P H) :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hqW
    have hdZ : DifferentiableAt ℝ (fun x => Z x ν) (spacetimePoint4 0 q) :=
      (((hpflow.killing.smooth ν).contDiffAt (hUW_open.mem_nhds hx0)).of_le
        (by simp)).differentiableAt one_ne_zero
    let γ : ℝ → Vec4 := fun t => spacetimePoint4 t q
    have hγ_hd : ∀ μ : Fin 4, HasDerivAt (fun t => γ t μ) (basisVec4 0 μ) 0 := by
      intro μ
      refine Fin.cases ?_ ?_ μ
      · simpa [γ, spacetimePoint4, basisVec4] using hasDerivAt_id' (0 : ℝ)
      · intro i
        simpa [γ, spacetimePoint4, basisVec4, (Fin.succ_ne_zero i).symm] using
          hasDerivAt_const (0 : ℝ) (q i)
    have hcomp := hasDerivAt_comp_vec4_curve hdZ hγ_hd
    have hconst : (fun t => Z (γ t) ν) = fun _ => Z (spacetimePoint4 0 q) ν := by
      ext t; exact congr_fun (hstat q hqW t) ν
    rw [hconst] at hcomp
    have hsum : (∑ μ : Fin 4, basisVec4 0 μ * pderiv4 μ (fun x => Z x ν) (spacetimePoint4 0 q)) =
        pderiv4 0 (fun x => Z x ν) (spacetimePoint4 0 q) := by
      unfold basisVec4
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum] at hcomp
    exact hcomp.unique (hasDerivAt_const (0 : ℝ) _)
  · have hx0 : spacetimePoint4 0 q ∈ stationaryCylinder4 (extDomain3 S P H) :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hqW
    have hdZ : DifferentiableAt ℝ (fun x => Z x ν) (spacetimePoint4 0 q) :=
      (((hpflow.killing.smooth ν).contDiffAt (hUW_open.mem_nhds hx0)).of_le
        (by simp)).differentiableAt one_ne_zero
    exact pderiv3_slice0_eq_pderiv4_succ hUW_open hx0 hdZ i
set_option maxHeartbeats 1200000 in
/-- Local `h(q₀)`-orthonormal chart uniform `C¹` bounds on `Z` and on `killingJetSlice3 S Z`,
`c ≤ ρ ≤ c⁻¹` bounds, and exterior-normal `h⁻¹`-spacelikeness `(4.28)–(4.29)` around
`q₀ ∈ frontier H ∩ S.openErgoregion3`. -/
lemma maximal_ext_chart_c1_and_spacelike_normals
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ)
    {q₀ : Vec3} (hq₀ : q₀ ∈ frontier H ∩ S.openErgoregion3) :
    ∃ (L : Matrix (Fin 3) (Fin 3) ℝ) (U_amb : Set Vec3) (r₀ R₀ δ_loc C_loc c_loc M_c B_J : ℝ),
      IsUnit L.det ∧
      L.transpose * quotientMetric3 S q₀ * L = Matrix.diagonal ![-1, 1, 1] ∧
      IsOpen U_amb ∧ q₀ ∈ U_amb ∧ U_amb ⊆ S.openErgoregion3 ∧
      U_amb \ H = U_amb ∩ extDomain3 S P H ∧
      0 < r₀ ∧ 0 < R₀ ∧ 4 * R₀ < r₀ ∧
      0 < δ_loc ∧ 4 * δ_loc ≤ R₀ ∧
      1 ≤ C_loc ∧ 0 < c_loc ∧ c_loc ≤ 1 ∧ 1 ≤ M_c ∧ 1 ≤ B_J ∧
      let φ_L : Vec3 → Vec3 := fun x => q₀ + L.mulVec x
      let H_L : Set Vec3 := {x : Vec3 | φ_L x ∈ H}
      let ρ : Vec3 → ℝ := fun q =>
        Real.sqrt (orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q))
      (0 : Vec3) ∈ H_L ∧
      (0 : Vec3) ∈ frontier H_L ∧
      (∀ x : Vec3, x ∈ frontier H_L ↔ φ_L x ∈ frontier H) ∧
      euclidClosedBall3 0 (3 * R₀) ⊆ {x : Vec3 | φ_L x ∈ U_amb} ∧
      (∀ x ∈ euclidClosedBall3 0 (3 * R₀),
        kostantCoeffBound4 S.g (spacetimePoint4 0 (φ_L x)) ≤ M_c) ∧
      (∀ x ∈ euclidBall3 0 R₀ \ H_L,
        killJetSq4 (killingJetSlice3 S Z (φ_L x)) ≤ B_J ^ 2 ∧
        killJetSq4 (killingJetSlice3 S Z (φ_L x)) ≤ C_loc ^ 2 ∧
        (∀ μ : Fin 4, |Z (spacetimePoint4 0 (φ_L x)) μ| ≤ C_loc) ∧
        (∀ i : Fin 3, ∀ μ : Fin 4,
          |pderiv3 i (fun y => Z (spacetimePoint4 0 y) μ) (φ_L x)| ≤ C_loc) ∧
        (∀ μ ν : Fin 4, |pderiv4 μ (fun z => Z z ν) (spacetimePoint4 0 (φ_L x))| ≤ C_loc) ∧
        (∀ i : Fin 3, ∀ b : Fin 4,
          |pderiv3 i (fun y => (killingJetSlice3 S Z y).1 b) (φ_L x)| ≤ C_loc) ∧
        (∀ i : Fin 3, ∀ a b : Fin 4,
          |pderiv3 i (fun y => (killingJetSlice3 S Z y).2 a b) (φ_L x)| ≤ C_loc) ∧
        c_loc ≤ ρ (φ_L x) ∧ ρ (φ_L x) ≤ c_loc⁻¹) ∧
      (∀ x_p ∈ frontier H_L ∩ euclidBall3 0 (2 * δ_loc),
        ∀ α ∈ extNormalCone3 H (φ_L x_p),
          c_loc * euclidSqFin 3 α ≤ quadForm3 ((quotientMetric3 S (φ_L x_p))⁻¹) α) ∧
      (∀ x_p ∈ frontier H_L ∩ euclidBall3 0 (2 * δ_loc),
        ∀ ν ∈ extNormalCone3 H_L x_p, euclidSqFin 3 ν = 1 →
          ∃ V_xp : Vec3,
            euclidDot3 ν V_xp = 0 ∧
            (∀ z_seq : ℕ → Vec3,
              (∀ k : ℕ, z_seq k ∈ euclidBall3 (x_p + R₀ • ν) R₀) →
              Tendsto z_seq atTop (𝓝 x_p) →
              Tendsto (fun k => (ρ (φ_L (z_seq k)))⁻¹ •
                spatialProj4 (Z (spacetimePoint4 0 (φ_L (z_seq k))))) atTop
                (𝓝 (L.mulVec V_xp)))) ∧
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
  obtain ⟨L, U_amb, r₀, R₀, C₁, hL, hLhL, hU_amb_open, hq₀_Uamb, hU_amb_erg, hU_amb_sdiff,
    hr₀_pos, hR₀_pos, h4R₀_lt, hC₁_ge, h0_HL, h0_frHL, hfr_iff, hK_4r_sub_UL,
    hVL_amb_est, hball_lim, hfed1, hfed2, hfed3⟩ :=
    maximal_ext_positive_local_reach hε₀ hfam hq₀
  have hadm := hfam.toAdmissible
  have hpflow := hfam.periodic_flow.toIsPeriodicKillingFlow4
  obtain ⟨_, hpZ0_stat, hpZ3_eq⟩ := maximal_ext_stationary_Z hfam
  obtain ⟨hρ_cd, hρ_props, _, _⟩ := admissible_ext_quotient_covDeriv3 S P hadm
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
  have hHL_closed : IsClosed H_L := hfam.H_compact.isClosed.preimage hφ_cd.continuous
  let U_L : Set Vec3 := {x : Vec3 | φ_L x ∈ U_amb}
  have hU_L_open : IsOpen U_L := hU_amb_open.preimage hφ_cd.continuous
  have h0_UL : (0 : Vec3) ∈ U_L := by show φ_L 0 ∈ U_amb; rw [hφ0]; exact hq₀_Uamb
  have hK_3R_sub_UL : euclidClosedBall3 0 (3 * R₀) ⊆ U_L := by
    intro x hx
    apply hK_4r_sub_UL
    rw [mem_euclidClosedBall3_iff_norm (by positivity)] at hx ⊢
    linarith only [hx, h4R₀_lt, hR₀_pos]
  -- Continuity of `h_L` and `(h_L)⁻¹` at `0` (`h_L 0 = η`, `(h_L 0)⁻¹ = η`)
  have hhL0 : h_L 0 = η := by dsimp [h_L]; rw [hφ0]; exact hLhL
  have hhL0_inv : (h_L 0)⁻¹ = η := by rw [hhL0]; exact diagonal_minkowski3_inv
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
  have hhL0_det_ne : (h_L 0).det ≠ 0 := by
    rw [hhL0]
    simp [η, Matrix.det_diagonal, Fin.prod_univ_three]
  let err_both : Vec3 → ℝ := fun x =>
    (∑ i : Fin 3, ∑ j : Fin 3, |h_L x i j - η i j|) +
    (∑ i : Fin 3, ∑ j : Fin 3, |(h_L x)⁻¹ i j - η i j|)
  have herr0 : err_both 0 = 0 := by
    dsimp [err_both]; rw [hhL0_inv, hhL0]; simp
  have herr_ca : ContinuousAt err_both 0 := by
    have h1 : ∀ i j : Fin 3, ContinuousAt (fun x => h_L x i j) 0 :=
      fun i j => (hhL_cd i j).continuousOn.continuousAt (hU_L_open.mem_nhds h0_UL)
    have h2 : ∀ i j : Fin 3, ContinuousAt (fun x => (h_L x)⁻¹ i j) 0 :=
      fun i j => continuousAt_matrix3_inv_entry h1 hhL0_det_ne i j
    dsimp [err_both]
    exact (tendsto_finsetSum univ fun i _ => tendsto_finsetSum univ fun j _ =>
      continuous_abs.continuousAt.tendsto.comp ((h1 i j).sub continuousAt_const).tendsto).add
      (tendsto_finsetSum univ fun i _ => tendsto_finsetSum univ fun j _ =>
        continuous_abs.continuousAt.tendsto.comp ((h2 i j).sub continuousAt_const).tendsto)
  have h8C_pos : 0 < 1 / (8 * C₁ ^ 2) := by
    have : 0 < C₁ := by linarith only [hC₁_ge]
    positivity
  obtain ⟨δ_η, hδ_η_pos, hδ_η_lt⟩ :=
    Metric.continuousAt_iff.mp herr_ca (1 / (8 * C₁ ^ 2)) h8C_pos
  let δ_loc : ℝ := min (R₀ / 4) (δ_η / 3)
  have hδ_loc_pos : 0 < δ_loc := lt_min (by positivity) (by positivity)
  have h4δ_le_R₀ : 4 * δ_loc ≤ R₀ := by
    have h1 : δ_loc ≤ R₀ / 4 := min_le_left _ _
    linarith only [h1]
  have hquad_entry_err : ∀ (A B : Matrix (Fin 3) (Fin 3) ℝ) (u : Vec3),
      |quadForm3 A u - quadForm3 B u| ≤
        (∑ i : Fin 3, ∑ j : Fin 3, |A i j - B i j|) * euclidSqFin 3 u := by
    intro A B u
    have hrew : quadForm3 A u - quadForm3 B u =
        ∑ i : Fin 3, ∑ j : Fin 3, (A i j - B i j) * (u i * u j) := by
      unfold quadForm3 bilinForm3; simp only [Fin.sum_univ_three]; ring
    rw [hrew, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_mul]
    have hui : |u i| ≤ euclidNorm3 u := by
      simpa [Real.norm_eq_abs] using (norm_le_pi_norm u i).trans (norm_pi_le_euclidNorm3 u)
    have huj : |u j| ≤ euclidNorm3 u := by
      simpa [Real.norm_eq_abs] using (norm_le_pi_norm u j).trans (norm_pi_le_euclidNorm3 u)
    have hprod : |u i| * |u j| ≤ euclidSqFin 3 u := by
      rw [← sq_euclidNorm3', sq]
      exact mul_le_mul hui huj (abs_nonneg _) (euclidNorm3_nonneg _)
    exact mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
  have heta_both_2δ : ∀ x ∈ euclidBall3 0 (2 * δ_loc), ∀ u : Vec3,
      |quadForm3 (h_L x) u - quadForm3 η u| ≤ (1 / (8 * C₁ ^ 2)) * euclidSqFin 3 u ∧
      |quadForm3 ((h_L x)⁻¹) u - quadForm3 η u| ≤ (1 / (8 * C₁ ^ 2)) * euclidSqFin 3 u := by
    intro x hx u
    have hx_norm := (mem_euclidBall3_iff_norm (by positivity)).mp hx
    simp only [sub_zero] at hx_norm
    have hx_le_δη : 2 * δ_loc < δ_η := by
      have h1 : δ_loc ≤ δ_η / 3 := min_le_right _ _
      linarith only [h1, hδ_η_pos]
    have hdist : dist x 0 < δ_η := by
      rw [dist_zero_right]
      exact (norm_pi_le_euclidNorm3 x).trans_lt (hx_norm.trans hx_le_δη)
    have herr_lt := hδ_η_lt hdist
    rw [Real.dist_eq, herr0, sub_zero,
      abs_of_nonneg (add_nonneg
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _))] at herr_lt
    have hs1_nn : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, |h_L x i j - η i j| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hs2_nn : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, |(h_L x)⁻¹ i j - η i j| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h1_le : (∑ i : Fin 3, ∑ j : Fin 3, |h_L x i j - η i j|) ≤ 1 / (8 * C₁ ^ 2) := by
      dsimp [err_both] at herr_lt; linarith only [herr_lt, hs2_nn]
    have h2_le : (∑ i : Fin 3, ∑ j : Fin 3, |(h_L x)⁻¹ i j - η i j|) ≤ 1 / (8 * C₁ ^ 2) := by
      dsimp [err_both] at herr_lt; linarith only [herr_lt, hs1_nn]
    exact ⟨(hquad_entry_err _ _ u).trans (mul_le_mul_of_nonneg_right h1_le (euclidSqFin_nonneg 3 u)),
      (hquad_entry_err _ _ u).trans (mul_le_mul_of_nonneg_right h2_le (euclidSqFin_nonneg 3 u))⟩
  -- Spacelike exterior normal coercion `(4.29)` and `V_{x_p}` tangency on `euclidBall3 0 (2 * δ_loc)`
  let M_LinvT : ℝ := 1 + ∑ i : Fin 3, ∑ j : Fin 3, |((L⁻¹).transpose) i j| ^ 2
  have hMLinvT_def : M_LinvT = 1 + ∑ i : Fin 3, ∑ j : Fin 3, |((L⁻¹).transpose) i j| ^ 2 := rfl
  have hMLinvT_ge1 : 1 ≤ M_LinvT := by
    rw [hMLinvT_def]
    have : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, |((L⁻¹).transpose) i j| ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith only [this]
  have hα_le_β : ∀ α : Vec3,
      euclidSqFin 3 α ≤ M_LinvT * euclidSqFin 3 (L.transpose.mulVec α) := by
    intro α
    have hrec : (L⁻¹).transpose.mulVec (L.transpose.mulVec α) = α := by
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv L hL,
        Matrix.transpose_one, Matrix.one_mulVec]
    conv_lhs => rw [← hrec]
    let β := L.transpose.mulVec α
    have hi : ∀ i : Fin 3, (((L⁻¹).transpose.mulVec β) i) ^ 2 ≤
        (∑ j : Fin 3, |((L⁻¹).transpose) i j| ^ 2) * euclidSqFin 3 β := by
      intro i
      have hcs := euclidDot3_cauchy_schwarz_sq (fun j => ((L⁻¹).transpose) i j) β
      simpa [Matrix.mulVec, dotProduct, euclidDot3, euclidSqFin, sq_abs] using hcs
    have hsum := Finset.sum_le_sum (s := univ) fun i _ => hi i
    rw [← Finset.sum_mul] at hsum
    have hnn := euclidSqFin_nonneg 3 β
    unfold euclidSqFin at hsum hnn ⊢
    rw [hMLinvT_def]
    nlinarith only [hsum, hnn]
  have htang_and_spacelike :
      (∀ x_p ∈ frontier H_L ∩ euclidBall3 0 (2 * δ_loc),
        ∀ ν ∈ extNormalCone3 H_L x_p, euclidSqFin 3 ν = 1 →
          ∃ V_xp : Vec3,
            euclidSqFin 3 V_xp ≤ C₁ ^ 2 ∧
            quadForm3 (h_L x_p) V_xp = -1 ∧
            euclidDot3 ν V_xp = 0 ∧
            (∀ z_seq : ℕ → Vec3,
              (∀ k : ℕ, z_seq k ∈ euclidBall3 (x_p + R₀ • ν) R₀) →
              Tendsto z_seq atTop (𝓝 x_p) →
              Tendsto (fun k => V_unit (φ_L (z_seq k))) atTop (𝓝 (L.mulVec V_xp)))) ∧
      (∀ x_p ∈ frontier H_L ∩ euclidBall3 0 (2 * δ_loc),
        ∀ α ∈ extNormalCone3 H (φ_L x_p),
          (1 / (8 * C₁ ^ 2 * M_LinvT)) * euclidSqFin 3 α ≤
            quadForm3 ((h (φ_L x_p))⁻¹) α) := by
    have hpart1 :
        ∀ x_p ∈ frontier H_L ∩ euclidBall3 0 (2 * δ_loc),
          ∀ ν ∈ extNormalCone3 H_L x_p, euclidSqFin 3 ν = 1 →
            ∃ V_xp : Vec3,
              euclidSqFin 3 V_xp ≤ C₁ ^ 2 ∧
              quadForm3 (h_L x_p) V_xp = -1 ∧
              euclidDot3 ν V_xp = 0 ∧
              (∀ z_seq : ℕ → Vec3,
                (∀ k : ℕ, z_seq k ∈ euclidBall3 (x_p + R₀ • ν) R₀) →
                Tendsto z_seq atTop (𝓝 x_p) →
                Tendsto (fun k => V_unit (φ_L (z_seq k))) atTop (𝓝 (L.mulVec V_xp))) := by
      intro x_p ⟨hxp_fr, hxp_2δ⟩ ν hν_cone hν_sq
      have hxp_HL : x_p ∈ H_L := by rw [← hHL_closed.closure_eq]; exact hxp_fr.1
      have hxp_norm := (mem_euclidBall3_iff_norm (by positivity)).mp hxp_2δ
      simp only [sub_zero] at hxp_norm
      have hxp_r2 : x_p ∈ frontier H_L ∩ euclidBall3 0 (r₀ / 2) := by
        refine ⟨hxp_fr, (mem_euclidBall3_iff_norm (by positivity)).mpr ?_⟩
        simp only [sub_zero]
        linarith only [hxp_norm, h4δ_le_R₀, h4R₀_lt, hR₀_pos]
      have htang := ((hfed1 x_p hxp_r2 ν hν_sq).1).mp hν_cone
      have hdisj := (not_mem_of_unit_extNormal_ball_and_ray3 hR₀_pos hν_sq htang).1 hR₀_pos le_rfl
      have hν_norm : euclidNorm3 ν = 1 := by rw [euclidNorm3_eq_sqrt, hν_sq, Real.sqrt_one]
      have hball_sub : euclidBall3 (x_p + R₀ • ν) R₀ ⊆ euclidBall3 0 (2 * r₀) \ H_L := by
        intro z hz
        refine ⟨(mem_euclidBall3_iff_norm (by positivity)).mpr ?_, hdisj z hz⟩
        simp only [sub_zero]
        have hz_c := (mem_euclidBall3_iff_norm hR₀_pos).mp hz
        have h1 := euclidNorm3_triangle z (x_p + R₀ • ν) 0
        have h2 := euclidNorm3_add_le x_p (R₀ • ν)
        rw [euclidNorm3_smul, abs_of_pos hR₀_pos, hν_norm, mul_one] at h2
        simp only [sub_zero] at h1
        linarith only [hz_c, h1, h2, hxp_norm, h4δ_le_R₀, h4R₀_lt, hR₀_pos]
      have hdist_R₀ : euclidNorm3 (x_p - (x_p + R₀ • ν)) = R₀ := by
        have : x_p - (x_p + R₀ • ν) = (-R₀) • ν := by ext i; simp
        rw [this, euclidNorm3_smul, abs_neg, abs_of_pos hR₀_pos, hν_norm, mul_one]
      obtain ⟨V_xp, _, hlim_VL, hV_sq, hV_hL, _, _, _, hdot0⟩ :=
        hball_lim hR₀_pos hball_sub x_p hxp_HL hdist_R₀
      have hdot_ν : euclidDot3 ν V_xp = 0 := by
        have hrew : (x_p + R₀ • ν) - x_p = R₀ • ν := by abel
        rw [hrew] at hdot0
        have hlin : euclidDot3 (R₀ • ν) V_xp = R₀ * euclidDot3 ν V_xp := by
          unfold euclidDot3; simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
        rw [hlin] at hdot0
        exact (mul_eq_zero.mp hdot0).resolve_left (ne_of_gt hR₀_pos)
      have hL_cont : Continuous L.mulVec :=
        continuous_pi fun i => by
          have hfn : (fun v : Vec3 => (L.mulVec v) i) =
              fun v : Vec3 => ∑ j : Fin 3, L i j * v j := by
            ext v; simp [Matrix.mulVec, dotProduct]
          rw [hfn]
          exact continuous_finsetSum univ fun j _ => continuous_const.mul (continuous_apply j)
      refine ⟨V_xp, hV_sq, hV_hL, hdot_ν, fun z_seq hz_in hz_lim => ?_⟩
      have hcomp := (hL_cont.tendsto V_xp).comp (hlim_VL z_seq hz_in hz_lim)
      have hfn_eq : ((L.mulVec) ∘ fun k => V_L (z_seq k)) =
          fun k => V_unit (φ_L (z_seq k)) := by
        ext k i
        dsimp [V_L]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv L hL, Matrix.one_mulVec]
      rwa [hfn_eq] at hcomp
    refine ⟨hpart1, fun x_p hxp α hα => ?_⟩
    by_cases hα0 : α = 0
    · subst hα0; unfold euclidSqFin quadForm3 bilinForm3; simp
    · let β : Vec3 := L.transpose.mulVec α
      have hβ_cone : β ∈ extNormalCone3 H_L x_p :=
        (mem_extNormalCone3_linearChart_iff hL).mp hα
      have hβ_ne : β ≠ 0 := by
        intro h0; apply hα0
        have := congr_arg (L⁻¹).transpose.mulVec h0
        rwa [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv L hL,
          Matrix.transpose_one, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      have hβ_norm_pos : 0 < euclidNorm3 β :=
        lt_of_le_of_ne (euclidNorm3_nonneg β) fun h0 =>
          hβ_ne ((euclidNorm3_eq_zero_iff β).mp h0.symm)
      let ν : Vec3 := (euclidNorm3 β)⁻¹ • β
      have hν_cone : ν ∈ extNormalCone3 H_L x_p :=
        extNormalCone3_smul hβ_cone (inv_nonneg.mpr hβ_norm_pos.le)
      have hν_sq : euclidSqFin 3 ν = 1 := by
        dsimp [ν]; rw [euclidSq3_smul, ← sq_euclidNorm3']; field_simp [ne_of_gt hβ_norm_pos]
      obtain ⟨V_xp, hV_sq, hV_hL, hdot_ν, _⟩ := hpart1 x_p hxp ν hν_cone hν_sq
      have hV_eta : quadForm3 η V_xp ≤ -7 / 8 := by
        have herr := (heta_both_2δ x_p hxp.2 V_xp).1
        rw [hV_hL] at herr
        have h1 := (abs_le.mp herr).1
        have hC_pos : 0 < C₁ ^ 2 := by
          have : 0 < C₁ := by linarith only [hC₁_ge]
          positivity
        have h2 : (1 / (8 * C₁ ^ 2)) * euclidSqFin 3 V_xp ≤ 1 / 8 := by
          calc (1 / (8 * C₁ ^ 2)) * euclidSqFin 3 V_xp
              ≤ (1 / (8 * C₁ ^ 2)) * C₁ ^ 2 :=
                mul_le_mul_of_nonneg_left hV_sq (by positivity)
            _ = 1 / 8 := by field_simp [ne_of_gt hC_pos]
        linarith only [h1, h2]
      have hν_eta :=
        (minkowski3_spacelike_of_euclid_orth_timelike hC₁_ge hV_eta hV_sq).2 ν hdot_ν
      rw [hν_sq, mul_one] at hν_eta
      have herr_inv := (heta_both_2δ x_p hxp.2 ν).2
      rw [hν_sq, mul_one] at herr_inv
      have hν_hLinv : 1 / (8 * C₁ ^ 2) ≤ quadForm3 ((h_L x_p)⁻¹) ν := by
        have h1 := (abs_le.mp herr_inv).1
        have hsub : (1 / (4 * C₁ ^ 2) : ℝ) - 1 / (8 * C₁ ^ 2) = 1 / (8 * C₁ ^ 2) := by ring
        linarith only [hν_eta, h1, hsub]
      have hβ_eq : β = (euclidNorm3 β) • ν := by
        dsimp [ν]; rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hβ_norm_pos), one_smul]
      have hquad_scale :
          quadForm3 ((h_L x_p)⁻¹) β = euclidSqFin 3 β * quadForm3 ((h_L x_p)⁻¹) ν := by
        conv_lhs => rw [hβ_eq]
        rw [← sq_euclidNorm3']
        unfold quadForm3 bilinForm3
        simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      have hxp_UL : x_p ∈ U_L := by
        apply hK_3R_sub_UL
        rw [mem_euclidClosedBall3_iff_norm (by positivity)]
        have hn := (mem_euclidBall3_iff_norm (by positivity)).mp hxp.2
        linarith only [hn, h4δ_le_R₀, hR₀_pos]
      have hdet_hxp : IsUnit (h (φ_L x_p)).det :=
        isUnit_iff_ne_zero.mpr
          (ne_of_lt (isLorentzianMatrix3_quotientMetric3 S (hU_amb_erg hxp_UL)).det_neg)
      have hconj := (quadForm3_inv_conj_transpose3 hL hdet_hxp).2 α
      change quadForm3 ((h_L x_p)⁻¹) β = quadForm3 ((h (φ_L x_p))⁻¹) α at hconj
      rw [← hconj, hquad_scale]
      have hβ_ge : (1 / (8 * C₁ ^ 2)) * euclidSqFin 3 β ≤
          euclidSqFin 3 β * quadForm3 ((h_L x_p)⁻¹) ν := by
        have := mul_le_mul_of_nonneg_left hν_hLinv (euclidSqFin_nonneg 3 β)
        linarith only [this]
      have hα_bd := hα_le_β α
      have hC_pos : 0 < C₁ := by linarith only [hC₁_ge]
      have hM_pos : 0 < M_LinvT := by linarith only [hMLinvT_ge1]
      have hscale_α :
          (1 / (8 * C₁ ^ 2 * M_LinvT)) * euclidSqFin 3 α ≤
            (1 / (8 * C₁ ^ 2)) * euclidSqFin 3 β := by
        have hm := mul_le_mul_of_nonneg_left hα_bd
          (by positivity : 0 ≤ 1 / (8 * C₁ ^ 2 * M_LinvT))
        have halg : (1 / (8 * C₁ ^ 2 * M_LinvT)) * (M_LinvT * euclidSqFin 3 β) =
            (1 / (8 * C₁ ^ 2)) * euclidSqFin 3 β := by
          field_simp [ne_of_gt hC_pos, ne_of_gt hM_pos]
        rwa [halg] at hm
      exact hscale_α.trans hβ_ge
  -- Compact reference set `K_ref = {z ∈ euclidClosedBall3 0 (3 * R₀) | euclidDistSet3 H_L z = R₀}`
  let K_3R : Set Vec3 := euclidClosedBall3 0 (3 * R₀)
  have hK_3R_cpt : IsCompact K_3R := isCompact_euclidClosedBall3 0 (3 * R₀)
  have h0_K3R : (0 : Vec3) ∈ K_3R :=
    (mem_euclidClosedBall3_iff_norm (by positivity)).mpr
      (by simp [(euclidNorm3_eq_zero_iff 0).mpr rfl]; positivity)
  have hgΩ : IsSmoothLorentzianMetric4 S.g (stationaryCylinder4 S.Ω₃) :=
    S.vacuum.toIsSmoothLorentzianMetric4
  have hUΩ_open : IsOpen (stationaryCylinder4 S.Ω₃) := isOpen_stationaryCylinder4 S.isOpen_Ω₃
  have hUW_open : IsOpen (stationaryCylinder4 (extDomain3 S P H)) :=
    isOpen_stationaryCylinder4 hadm.W_open
  have hpt_cont : Continuous (fun x : Vec3 => spacetimePoint4 0 (φ_L x)) :=
    (contDiff_spacetimePoint4.comp (contDiff_const.prodMk hφ_cd)).continuous
  have hK3R_maps_Ω : MapsTo (fun x : Vec3 => spacetimePoint4 0 (φ_L x)) K_3R
      (stationaryCylinder4 S.Ω₃) := fun x hx =>
    (mem_stationaryCylinder4_spacetimePoint4 S.Ω₃ 0 (φ_L x)).mpr
      (S.Q_sub_Ω₃ (hU_amb_erg (hK_3R_sub_UL hx)).1)
  -- Maximum `M_c ≥ 1` of `kostantCoeffBound4` and `M_ginv ≥ 1` of `(g⁻¹)` and `∂(g⁻¹)` on `K_3R`
  have hMc_cont : ContinuousOn
      (fun x : Vec3 => kostantCoeffBound4 S.g (spacetimePoint4 0 (φ_L x))) K_3R :=
    (continuousOn_kostantCoeffBound4 hgΩ).comp hpt_cont.continuousOn hK3R_maps_Ω
  obtain ⟨x_mc, hx_mc_K, hmc_max⟩ := hK_3R_cpt.exists_isMaxOn ⟨0, h0_K3R⟩ hMc_cont
  let M_c : ℝ := kostantCoeffBound4 S.g (spacetimePoint4 0 (φ_L x_mc))
  have hMc_ge1 : 1 ≤ M_c := one_le_kostantCoeffBound4 _ _
  have hdet_ne_Ω : ∀ y ∈ stationaryCylinder4 S.Ω₃, (S.g y).det ≠ 0 :=
    fun y hy => ne_of_lt (S.vacuum.lorentzian y hy).det_neg
  have hginv_cd : ∀ μ ν : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (S.g y)⁻¹ μ ν) (stationaryCylinder4 S.Ω₃) :=
    fun μ ν y hy => (contDiffAt_matrix_inv_entry4
      (fun a b => (S.vacuum.smooth a b).contDiffAt (hUΩ_open.mem_nhds hy))
      (hdet_ne_Ω y hy) μ ν).contDiffWithinAt
  let ginv_env : Vec3 → ℝ := fun x =>
    1 + ∑ μ : Fin 4, ∑ ν : Fin 4,
      (|(S.g (spacetimePoint4 0 (φ_L x)))⁻¹ μ ν| +
       ∑ u : Fin 4, |pderiv4 u (fun y => (S.g y)⁻¹ μ ν) (spacetimePoint4 0 (φ_L x))|)
  have hginv_cont : ContinuousOn ginv_env K_3R := by
    refine continuousOn_const.add (continuousOn_finsetSum univ fun μ _ =>
      continuousOn_finsetSum univ fun ν _ => ?_)
    have hc0 : ContinuousOn (fun x => |(S.g (spacetimePoint4 0 (φ_L x)))⁻¹ μ ν|) K_3R :=
      ((hginv_cd μ ν).continuousOn.comp hpt_cont.continuousOn hK3R_maps_Ω).abs
    have hc1 : ContinuousOn
        (fun x => ∑ u : Fin 4,
          |pderiv4 u (fun y => (S.g y)⁻¹ μ ν) (spacetimePoint4 0 (φ_L x))|) K_3R :=
      continuousOn_finsetSum univ fun u _ =>
        (((contDiffOn_pderiv4_top u hUΩ_open (hginv_cd μ ν)).continuousOn).comp
          hpt_cont.continuousOn hK3R_maps_Ω).abs
    exact hc0.add hc1
  obtain ⟨x_gi, _, hgi_max⟩ := hK_3R_cpt.exists_isMaxOn ⟨0, h0_K3R⟩ hginv_cont
  let M_ginv : ℝ := ginv_env x_gi
  have hMginv_ge1 : 1 ≤ M_ginv := by
    dsimp [M_ginv, ginv_env]
    have : 0 ≤ ∑ μ : Fin 4, ∑ ν : Fin 4,
        (|(S.g (spacetimePoint4 0 (φ_L x_gi)))⁻¹ μ ν| +
         ∑ u : Fin 4, |pderiv4 u (fun y => (S.g y)⁻¹ μ ν) (spacetimePoint4 0 (φ_L x_gi))|) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    linarith only [this]
  have hginv_entry_le : ∀ x ∈ K_3R, ∀ μ ν : Fin 4,
      |(S.g (spacetimePoint4 0 (φ_L x)))⁻¹ μ ν| ≤ M_ginv ∧
      ∀ u : Fin 4,
        |pderiv4 u (fun y => (S.g y)⁻¹ μ ν) (spacetimePoint4 0 (φ_L x))| ≤ M_ginv := by
    intro x hx μ ν
    have hle := hgi_max hx
    have hpair :
        |(S.g (spacetimePoint4 0 (φ_L x)))⁻¹ μ ν| +
          (∑ u : Fin 4, |pderiv4 u (fun y => (S.g y)⁻¹ μ ν) (spacetimePoint4 0 (φ_L x))|) ≤
        M_ginv := by
      have h1 := Finset.single_le_sum
        (f := fun ν' : Fin 4 =>
          |(S.g (spacetimePoint4 0 (φ_L x)))⁻¹ μ ν'| +
          ∑ u : Fin 4, |pderiv4 u (fun y => (S.g y)⁻¹ μ ν') (spacetimePoint4 0 (φ_L x))|)
        (fun _ _ => add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
        (Finset.mem_univ ν)
      have h2 := Finset.single_le_sum
        (f := fun μ' : Fin 4 => ∑ ν' : Fin 4,
          (|(S.g (spacetimePoint4 0 (φ_L x)))⁻¹ μ' ν'| +
           ∑ u : Fin 4, |pderiv4 u (fun y => (S.g y)⁻¹ μ' ν') (spacetimePoint4 0 (φ_L x))|))
        (fun _ _ => Finset.sum_nonneg fun _ _ =>
          add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
        (Finset.mem_univ μ)
      dsimp [M_ginv, ginv_env] at hle ⊢
      linarith only [h1, h2, hle]
    have hs_nn : 0 ≤ ∑ u : Fin 4,
        |pderiv4 u (fun y => (S.g y)⁻¹ μ ν) (spacetimePoint4 0 (φ_L x))| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine ⟨by linarith only [hpair, hs_nn], fun u => ?_⟩
    have hu1 := Finset.single_le_sum
      (f := fun u' : Fin 4 => |pderiv4 u' (fun y => (S.g y)⁻¹ μ ν) (spacetimePoint4 0 (φ_L x))|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ u)
    have ha_nn := abs_nonneg ((S.g (spacetimePoint4 0 (φ_L x)))⁻¹ μ ν)
    linarith only [hpair, hu1, ha_nn]
  -- Nonempty compact reference shell `K_ref = {z ∈ K_3R | euclidDistSet3 H_L z = R₀} ⊆ U_L \ H_L`
  let K_ref : Set Vec3 := {z ∈ K_3R | euclidDistSet3 H_L z = R₀}
  have hd_HL_cont : Continuous (euclidDistSet3 H_L) := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / 3, by positivity, fun y hy => ?_⟩
    rw [Real.dist_eq]
    have hlip := euclidDistSet3_lipschitz hHL_closed h0_HL y x
    have hnorm := euclidNorm3_le_two_mul_norm_pi (y - x)
    rw [dist_eq_norm] at hy
    linarith only [hlip, hnorm, hy, hε]
  have hK_ref_cpt : IsCompact K_ref :=
    hK_3R_cpt.inter_right (isClosed_eq hd_HL_cont continuous_const)
  obtain ⟨ν₀_0, hν₀_cone, hν₀_sq⟩ :=
    hfed2 0 ⟨h0_frHL, (mem_euclidBall3_iff_norm (by positivity)).mpr
      (by simp [(euclidNorm3_eq_zero_iff 0).mpr rfl]; positivity)⟩
  have hν₀_norm : euclidNorm3 ν₀_0 = 1 := by rw [euclidNorm3_eq_sqrt, hν₀_sq, Real.sqrt_one]
  let z_ref0 : Vec3 := R₀ • ν₀_0
  have hz_ref0_mem : z_ref0 ∈ K_ref := by
    refine ⟨(mem_euclidClosedBall3_iff_norm (by positivity)).mpr ?_, ?_⟩
    · simp only [sub_zero, z_ref0, euclidNorm3_smul, abs_of_pos hR₀_pos, hν₀_norm, mul_one]
      linarith only [hR₀_pos]
    · obtain ⟨⟨p_n, hp_nH, hp_nd⟩, hle_n, _⟩ :=
        exists_euclid_nearest_of_isClosed hHL_closed h0_HL z_ref0
      refine le_antisymm ?_ ?_
      · have h0_le := hle_n 0 h0_HL
        simpa only [zero_sub, euclidNorm3_neg, z_ref0, euclidNorm3_smul, abs_of_pos hR₀_pos,
          hν₀_norm, mul_one] using h0_le
      · rw [← hp_nd]
        have htang0 := ((hfed1 0 ⟨h0_frHL, (mem_euclidBall3_iff_norm (by positivity)).mpr
          (by simp [(euclidNorm3_eq_zero_iff 0).mpr rfl]; positivity)⟩ ν₀_0 hν₀_sq).1).mp hν₀_cone
        have hsq := htang0 p_n hp_nH
        rw [zero_add, ← sq_euclidNorm3'] at hsq
        exact nonneg_le_nonneg_of_sq_le_sq (euclidNorm3_nonneg _) (by linarith only [hsq])
  have hK_ref_notH : ∀ z ∈ K_ref, z ∉ H_L := by
    intro z ⟨_, hdz⟩ hzH
    have hle := (exists_euclid_nearest_of_isClosed hHL_closed h0_HL z).2.1 z hzH
    rw [hdz, sub_self, (euclidNorm3_eq_zero_iff 0).mpr rfl] at hle
    linarith only [hle, hR₀_pos]
  have hUL_sdiff_Wplus : ∀ z ∈ U_L \ H_L, φ_L z ∈ extDomain3 S P H ∩ S.openErgoregion3 := by
    intro z ⟨hzU, hznotH⟩
    have hqs : φ_L z ∈ U_amb \ H := ⟨hzU, hznotH⟩
    have hqW : φ_L z ∈ extDomain3 S P H := (by rwa [hU_amb_sdiff] at hqs : _ ∈ U_amb ∩ _).2
    exact ⟨hqW, hU_amb_erg hzU⟩
  have hgW : IsSmoothLorentzianMetric4 S.g (stationaryCylinder4 (extDomain3 S P H)) :=
    ⟨hUW_open,
     fun a b => (S.vacuum.smooth a b).mono fun _ hx => S.Q_sub_Ω₃ (hadm.W_sub_Q hx),
     fun y hy => S.vacuum.lorentzian y (S.Q_sub_Ω₃ (hadm.W_sub_Q hy))⟩
  obtain ⟨hξW_cd, hFW_cd⟩ := contDiffOn_killingJet4 hgW hpflow.killing
  have hKref_maps_UW : MapsTo (fun z : Vec3 => spacetimePoint4 0 (φ_L z)) K_ref
      (stationaryCylinder4 (extDomain3 S P H)) := fun z hz =>
    (mem_stationaryCylinder4_spacetimePoint4 _ 0 (φ_L z)).mpr
      (hUL_sdiff_Wplus z ⟨hK_3R_sub_UL hz.1, hK_ref_notH z hz⟩).1
  have hKref_maps_Wplus : MapsTo φ_L K_ref (extDomain3 S P H ∩ S.openErgoregion3) :=
    fun z hz => hUL_sdiff_Wplus z ⟨hK_3R_sub_UL hz.1, hK_ref_notH z hz⟩
  have hjetSq_cont_Kref :
      ContinuousOn (fun z : Vec3 => killJetSq4 (killingJetSlice3 S Z (φ_L z))) K_ref := by
    unfold killJetSq4 killingJetSlice3
    exact (continuousOn_finsetSum univ fun b _ =>
      (((hξW_cd b).continuousOn.comp hpt_cont.continuousOn hKref_maps_UW).pow 2)).add
      (continuousOn_finsetSum univ fun a _ =>
        continuousOn_finsetSum univ fun b _ =>
          (((hFW_cd a b).continuousOn.comp hpt_cont.continuousOn hKref_maps_UW).pow 2))
  have hρ_cont_Kref : ContinuousOn (fun z : Vec3 => ρ (φ_L z)) K_ref :=
    hρ_cd.continuousOn.comp hφ_cd.continuous.continuousOn hKref_maps_Wplus
  obtain ⟨z_jmax, _, hj_max⟩ := hK_ref_cpt.exists_isMaxOn ⟨z_ref0, hz_ref0_mem⟩ hjetSq_cont_Kref
  obtain ⟨z_ρmin, hz_ρmin_K, hρ_min⟩ :=
    hK_ref_cpt.exists_isMinOn ⟨z_ref0, hz_ref0_mem⟩ hρ_cont_Kref
  obtain ⟨z_ρmax, _, hρ_max⟩ :=
    hK_ref_cpt.exists_isMaxOn ⟨z_ref0, hz_ref0_mem⟩ hρ_cont_Kref
  let B_ref : ℝ := 1 + killJetSq4 (killingJetSlice3 S Z (φ_L z_jmax))
  have hBref_ge1 : 1 ≤ B_ref := by
    dsimp [B_ref]; linarith only [killJetSq4_nonneg (killingJetSlice3 S Z (φ_L z_jmax))]
  let ρ_min : ℝ := ρ (φ_L z_ρmin)
  let ρ_max : ℝ := ρ (φ_L z_ρmax)
  have hρmin_pos : 0 < ρ_min := (hρ_props (φ_L z_ρmin) (hKref_maps_Wplus hz_ρmin_K)).1
  have hρmax_pos : 0 < ρ_max := lt_of_lt_of_le hρmin_pos (hρ_min hz_ref0_mem |>.trans (hρ_max hz_ref0_mem))
  -- Matrix norm `M_L ≥ 1` of `L` and uniform envelope constants `B_J, C_loc, c_loc`
  let M_L : ℝ := 1 + ∑ i : Fin 3, ∑ j : Fin 3, |L i j|
  have hML_ge1 : 1 ≤ M_L := by
    dsimp [M_L]
    have : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, |L i j| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith only [this]
  let B_J : ℝ := Real.sqrt (Real.exp (2000 * M_L * M_c * R₀) * B_ref) + 1
  have hBJ_ge1 : 1 ≤ B_J := by dsimp [B_J]; linarith only [Real.sqrt_nonneg (Real.exp (2000 * M_L * M_c * R₀) * B_ref)]
  let C_loc : ℝ := 100 * M_ginv * M_c * B_J
  have hCloc_def : C_loc = 100 * M_ginv * M_c * B_J := rfl
  have hMgm_ge1 : 1 ≤ M_ginv * M_c := one_le_mul_of_one_le_of_one_le hMginv_ge1 hMc_ge1
  have hMgb_ge1 : 1 ≤ M_ginv * B_J := one_le_mul_of_one_le_of_one_le hMginv_ge1 hBJ_ge1
  have hMmb_ge1 : 1 ≤ M_c * B_J := one_le_mul_of_one_le_of_one_le hMc_ge1 hBJ_ge1
  have hMgmb_ge1 : 1 ≤ M_ginv * M_c * B_J := one_le_mul_of_one_le_of_one_le hMgm_ge1 hBJ_ge1
  have hgb_le_gmb : M_ginv * B_J ≤ M_ginv * M_c * B_J := by
    have h1 := mul_le_mul_of_nonneg_left hMc_ge1 (by linarith only [hMgb_ge1] : 0 ≤ M_ginv * B_J)
    linarith only [h1, (by ring : (M_ginv * B_J) * 1 = M_ginv * B_J),
      (by ring : (M_ginv * B_J) * M_c = M_ginv * M_c * B_J)]
  have hmb_le_gmb : M_c * B_J ≤ M_ginv * M_c * B_J := by
    have h1 := mul_le_mul_of_nonneg_right hMginv_ge1 (by linarith only [hMmb_ge1] : 0 ≤ M_c * B_J)
    linarith only [h1, (by ring : 1 * (M_c * B_J) = M_c * B_J),
      (by ring : M_ginv * (M_c * B_J) = M_ginv * M_c * B_J)]
  have hCloc_ge1 : 1 ≤ C_loc := by
    rw [hCloc_def]; linarith only [hMgmb_ge1]
  let c_ρ1 : ℝ := Real.exp (-3 * M_L * C₁ * R₀) * ρ_min
  let c_ρ2 : ℝ := (Real.exp (3 * M_L * C₁ * R₀) * ρ_max)⁻¹
  let c_sp : ℝ := 1 / (8 * C₁ ^ 2 * M_LinvT)
  let c_loc : ℝ := min (min 1 c_sp) (min c_ρ1 c_ρ2)
  have hc_loc_pos : 0 < c_loc := by
    have hc_sp_pos : 0 < c_sp := by
      dsimp [c_sp]
      have : 0 < C₁ := by linarith only [hC₁_ge]
      have : 0 < M_LinvT := by linarith only [hMLinvT_ge1]
      positivity
    have hc_ρ1_pos : 0 < c_ρ1 := mul_pos (Real.exp_pos _) hρmin_pos
    have hc_ρ2_pos : 0 < c_ρ2 := inv_pos.mpr (mul_pos (Real.exp_pos _) hρmax_pos)
    exact lt_min (lt_min zero_lt_one hc_sp_pos) (lt_min hc_ρ1_pos hc_ρ2_pos)
  have hc_loc_le1 : c_loc ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  -- Verify `C¹` and `ρ` bounds on `euclidBall3 0 R₀ \ H_L` via 1D Gronwall along normal rays
  have hbounds_R₀ : ∀ x ∈ euclidBall3 0 R₀ \ H_L,
      killJetSq4 (killingJetSlice3 S Z (φ_L x)) ≤ B_J ^ 2 ∧
      killJetSq4 (killingJetSlice3 S Z (φ_L x)) ≤ C_loc ^ 2 ∧
      (∀ μ : Fin 4, |Z (spacetimePoint4 0 (φ_L x)) μ| ≤ C_loc) ∧
      (∀ i : Fin 3, ∀ μ : Fin 4,
        |pderiv3 i (fun y => Z (spacetimePoint4 0 y) μ) (φ_L x)| ≤ C_loc) ∧
      (∀ μ ν : Fin 4, |pderiv4 μ (fun z => Z z ν) (spacetimePoint4 0 (φ_L x))| ≤ C_loc) ∧
      (∀ i : Fin 3, ∀ b : Fin 4,
        |pderiv3 i (fun y => (killingJetSlice3 S Z y).1 b) (φ_L x)| ≤ C_loc) ∧
      (∀ i : Fin 3, ∀ a b : Fin 4,
        |pderiv3 i (fun y => (killingJetSlice3 S Z y).2 a b) (φ_L x)| ≤ C_loc) ∧
      c_loc ≤ ρ (φ_L x) ∧ ρ (φ_L x) ≤ c_loc⁻¹ := by
    intro x ⟨hxB, hxnotH⟩
    have hx_norm := (mem_euclidBall3_iff_norm hR₀_pos).mp hxB
    simp only [sub_zero] at hx_norm
    obtain ⟨p, ν, d, hp_HL, hp_fr, hd_pos, hd_le_x, _, hν_sq, hν_cone, hx_eq⟩ :=
      frontier_and_unit_normal_of_nearest_proj3 hHL_closed h0_HL hxnotH
    simp only [sub_zero] at hd_le_x
    have hd_lt_R₀ : d < R₀ := hd_le_x.trans_lt hx_norm
    have hν_norm : euclidNorm3 ν = 1 := by rw [euclidNorm3_eq_sqrt, hν_sq, Real.sqrt_one]
    have hp_norm_lt : euclidNorm3 p < 2 * R₀ := by
      have hp_eq : p = x - d • ν := by rw [hx_eq]; abel
      rw [hp_eq]
      have h1 := euclidNorm3_add_le x (-(d • ν))
      rw [euclidNorm3_neg, euclidNorm3_smul, abs_of_pos hd_pos, hν_norm, mul_one] at h1
      have hsub : x - d • ν = x + -(d • ν) := sub_eq_add_neg x (d • ν)
      rw [hsub]
      linarith only [h1, hx_norm, hd_lt_R₀]
    have hp_r2 : p ∈ frontier H_L ∩ euclidBall3 0 (r₀ / 2) := by
      refine ⟨hp_fr, (mem_euclidBall3_iff_norm (by positivity)).mpr ?_⟩
      simp only [sub_zero]; linarith only [hp_norm_lt, h4R₀_lt]
    have htang_p := ((hfed1 p hp_r2 ν hν_sq).1).mp hν_cone
    have hray_notH := (not_mem_of_unit_extNormal_ball_and_ray3 hR₀_pos hν_sq htang_p).2
    let z_end : Vec3 := p + R₀ • ν
    have hzend_Kref : z_end ∈ K_ref := by
      refine ⟨(mem_euclidClosedBall3_iff_norm (by positivity)).mpr ?_, ?_⟩
      · simp only [sub_zero]
        have h1 := euclidNorm3_add_le p (R₀ • ν)
        rw [euclidNorm3_smul, abs_of_pos hR₀_pos, hν_norm, mul_one] at h1
        linarith only [h1, hp_norm_lt]
      · obtain ⟨⟨p_n, hp_nH, hp_nd⟩, hle_n, _⟩ :=
          exists_euclid_nearest_of_isClosed hHL_closed h0_HL z_end
        refine le_antisymm ?_ ?_
        · have hp_le := hle_n p hp_HL
          have : p - z_end = (-R₀) • ν := by dsimp [z_end]; ext i; simp
          rw [this, euclidNorm3_smul, abs_neg, abs_of_pos hR₀_pos, hν_norm, mul_one] at hp_le
          exact hp_le
        · rw [← hp_nd]
          have hsq := htang_p p_n hp_nH
          rw [← sq_euclidNorm3'] at hsq
          exact nonneg_le_nonneg_of_sq_le_sq (euclidNorm3_nonneg _) (by linarith only [hsq])
    have hray_K3R_sdiff : ∀ t ∈ uIcc R₀ d,
        p + t • ν ∈ K_3R ∧ p + t • ν ∉ H_L := by
      intro t ht
      rw [uIcc_of_ge hd_lt_R₀.le] at ht
      refine ⟨(mem_euclidClosedBall3_iff_norm (by positivity)).mpr ?_,
        hray_notH t ⟨lt_of_lt_of_le hd_pos ht.1, ht.2⟩⟩
      simp only [sub_zero]
      have h1 := euclidNorm3_add_le p (t • ν)
      rw [euclidNorm3_smul, abs_of_pos (lt_of_lt_of_le hd_pos ht.1), hν_norm, mul_one] at h1
      linarith only [h1, hp_norm_lt, ht.2]
    -- 1D Kostant Gronwall along `γ(t) = spacetimePoint4 0 (φ_L (p + t • ν))` from `R₀` to `d`
    let γ : ℝ → Vec4 := fun t => spacetimePoint4 0 (φ_L (p + t • ν))
    let v_L : Vec4 := Fin.cases 0 (fun i => (L.mulVec ν) i)
    have hγ_hd : ∀ t : ℝ, ∀ μ : Fin 4, HasDerivAt (fun s => γ s μ) (v_L μ) t := by
      intro t μ
      refine Fin.cases ?_ ?_ μ
      · simpa [γ, v_L, spacetimePoint4] using hasDerivAt_const t (0 : ℝ)
      · intro i
        have hlin : (fun s : ℝ => (φ_L (p + s • ν)) i) =
            fun s : ℝ => (q₀ i + (L.mulVec p) i) + s * (L.mulVec ν) i := by
          ext s; dsimp [φ_L]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
        change HasDerivAt (fun s : ℝ => (φ_L (p + s • ν)) i) ((L.mulVec ν) i) t
        rw [hlin]
        simpa using ((hasDerivAt_id' t).mul_const ((L.mulVec ν) i)).const_add (q₀ i + (L.mulVec p) i)
    have hvL_le : ∀ u : Fin 4, |v_L u| ≤ M_L := by
      intro u
      refine Fin.cases ?_ ?_ u
      · dsimp [v_L]; rw [abs_zero]; linarith only [hML_ge1]
      · intro i
        dsimp [v_L]
        have hexp : |(L.mulVec ν) i| ≤ ∑ j : Fin 3, |L i j| := by
          change |∑ j : Fin 3, L i j * ν j| ≤ _
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul]
          have hνj : |ν j| ≤ 1 := by
            have h1 : |ν j| ≤ euclidNorm3 ν := by
              simpa [Real.norm_eq_abs] using (norm_le_pi_norm ν j).trans (norm_pi_le_euclidNorm3 ν)
            rwa [hν_norm] at h1
          nlinarith only [hνj, abs_nonneg (L i j)]
        have hi_le := Finset.single_le_sum (f := fun i' : Fin 3 => ∑ j : Fin 3, |L i' j|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
        dsimp [M_L]
        linarith only [hexp, hi_le]
    have hgron := kostant_ode_gronwall_uIcc
      (g := S.g) (γ := γ) (γ' := fun _ => v_L)
      (J := fun t => killingJet4 S.g Z (γ t))
      (t₀ := R₀) (t₁ := d) (M_c := M_c) (V_max := M_L)
      (fun t ht => hmc_max (hray_K3R_sdiff t ht).1)
      (by linarith only [hML_ge1])
      (fun _ _ => hvL_le)
      (fun t ht b => (killingJet4_hasDerivAt_curve hgW hpflow.killing
        ((mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr
          (hUL_sdiff_Wplus _ ⟨hK_3R_sub_UL (hray_K3R_sdiff t ht).1,
            (hray_K3R_sdiff t ht).2⟩).1) (hγ_hd t)).1 b)
      (fun t ht a b => (killingJet4_hasDerivAt_curve hgW hpflow.killing
        ((mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr
          (hUL_sdiff_Wplus _ ⟨hK_3R_sub_UL (hray_K3R_sdiff t ht).1,
            (hray_K3R_sdiff t ht).2⟩).1) (hγ_hd t)).2 a b)
    have hγd : γ d = spacetimePoint4 0 (φ_L x) := by dsimp [γ]; rw [← hx_eq]
    have hγR₀ : γ R₀ = spacetimePoint4 0 (φ_L z_end) := rfl
    rw [hγd, hγR₀] at hgron
    have hd_sub_le : |d - R₀| ≤ R₀ := by
      rw [abs_of_neg (sub_neg.mpr hd_lt_R₀)]; linarith only [hd_pos]
    have hexp_mono : Real.exp ((2000 * M_L * M_c) * |d - R₀|) ≤
        Real.exp (2000 * M_L * M_c * R₀) :=
      Real.exp_le_exp.mpr (by
        have hpos : 0 ≤ 2000 * M_L * M_c := by
          have : 0 ≤ M_L := by linarith only [hML_ge1]
          have : 0 ≤ M_c := by linarith only [hMc_ge1]
          positivity
        nlinarith only [hd_sub_le, hpos])
    have hj_end_le : killJetSq4 (killingJetSlice3 S Z (φ_L z_end)) ≤ B_ref := by
      have h1 : killJetSq4 (killingJetSlice3 S Z (φ_L z_end)) ≤
          killJetSq4 (killingJetSlice3 S Z (φ_L z_jmax)) := hj_max hzend_Kref
      have hBref_def : B_ref = 1 + killJetSq4 (killingJetSlice3 S Z (φ_L z_jmax)) := rfl
      rw [hBref_def]; linarith only [h1]
    have hjet_le_BJ2 : killJetSq4 (killingJetSlice3 S Z (φ_L x)) ≤ B_J ^ 2 := by
      have h1 : killJetSq4 (killingJetSlice3 S Z (φ_L x)) ≤
          Real.exp (2000 * M_L * M_c * R₀) * B_ref :=
        hgron.trans (mul_le_mul hexp_mono hj_end_le (killJetSq4_nonneg _) (Real.exp_pos _).le)
      have h2 : Real.exp (2000 * M_L * M_c * R₀) * B_ref ≤ B_J ^ 2 := by
        have hnn : 0 ≤ Real.exp (2000 * M_L * M_c * R₀) * B_ref :=
          mul_nonneg (Real.exp_pos _).le (by linarith only [hBref_ge1])
        have hsq := Real.sq_sqrt hnn
        have hBJ_def : B_J = Real.sqrt (Real.exp (2000 * M_L * M_c * R₀) * B_ref) + 1 := rfl
        rw [hBJ_def]
        have hs_nn := Real.sqrt_nonneg (Real.exp (2000 * M_L * M_c * R₀) * B_ref)
        nlinarith only [hsq, hs_nn]
      exact h1.trans h2
    have hBJ_le_Cloc : B_J ≤ C_loc := by
      have h1 : B_J ≤ (M_ginv * M_c) * B_J :=
        le_mul_of_one_le_left (by linarith only [hBJ_ge1]) hMgm_ge1
      rw [hCloc_def]; linarith only [h1, hMgmb_ge1]
    have hjet_le_Cloc2 : killJetSq4 (killingJetSlice3 S Z (φ_L x)) ≤ C_loc ^ 2 :=
      hjet_le_BJ2.trans (sq_le_sq' (by linarith only [hBJ_ge1, hBJ_le_Cloc]) hBJ_le_Cloc)
    -- `C⁰` and `C¹` bounds on `Z` and `killingJetSlice3 S Z` at `q = φ_L x`
    let q : Vec3 := φ_L x
    let x₄ : Vec4 := spacetimePoint4 0 q
    have hx_K3R : x ∈ K_3R :=
      (mem_euclidClosedBall3_iff_norm (by positivity)).mpr
        (by simp only [sub_zero]; linarith only [hx_norm, hR₀_pos])
    have hq_Wplus := hUL_sdiff_Wplus x ⟨hK_3R_sub_UL hx_K3R, hxnotH⟩
    have hx₄_UW : x₄ ∈ stationaryCylinder4 (extDomain3 S P H) :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hq_Wplus.1
    have hx₄_UΩ : x₄ ∈ stationaryCylinder4 S.Ω₃ :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr (S.Q_sub_Ω₃ hq_Wplus.2.1)
    have hdet_x₄ : IsUnit (S.g x₄).det := isUnit_iff_ne_zero.mpr (hdet_ne_Ω x₄ hx₄_UΩ)
    have hsqrt_BJ : Real.sqrt (killJetSq4 (killingJet4 S.g Z x₄)) ≤ B_J :=
      (Real.sqrt_le_sqrt hjet_le_BJ2).trans_eq (Real.sqrt_sq (by linarith only [hBJ_ge1]))
    have hξ_le_BJ : ∀ p_idx : Fin 4, |(killingJet4 S.g Z x₄).1 p_idx| ≤ B_J := fun p_idx => by
      have h1 : ((killingJet4 S.g Z x₄).1 p_idx) ^ 2 ≤ killJetSq4 (killingJet4 S.g Z x₄) := by
        unfold killJetSq4
        have ha := Finset.single_le_sum
          (f := fun p' : Fin 4 => ((killingJet4 S.g Z x₄).1 p') ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ p_idx)
        have hb : 0 ≤ ∑ a' : Fin 4, ∑ b' : Fin 4, ((killingJet4 S.g Z x₄).2 a' b') ^ 2 :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith only [ha, hb]
      rw [← Real.sqrt_sq_eq_abs]
      exact (Real.sqrt_le_sqrt h1).trans hsqrt_BJ
    have hZ0_bd : ∀ μ : Fin 4, |Z x₄ μ| ≤ C_loc := fun μ => by
      rw [← vecFromKillJet4_killingJet4 S.g Z hdet_x₄]
      unfold vecFromKillJet4
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hp_bd : ∀ ν : Fin 4,
          |(S.g x₄)⁻¹ μ ν * (killingJet4 S.g Z x₄).1 ν| ≤ M_ginv * B_J := fun ν => by
        rw [abs_mul]
        exact mul_le_mul (hginv_entry_le x hx_K3R μ ν).1 (hξ_le_BJ ν)
          (abs_nonneg _) (by linarith only [hMginv_ge1])
      have hs := Finset.sum_le_sum (s := univ) fun ν _ => hp_bd ν
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat] at hs
      rw [hCloc_def]
      linarith only [hs, hgb_le_gmb, hMgmb_ge1]
    have hbas_le1 : ∀ u v : Fin 4, |basisVec4 u v| ≤ 1 := fun u v => by
      unfold basisVec4; split_ifs <;> norm_num
    have hmc_x₄ : kostantCoeffBound4 S.g x₄ ≤ M_c := hmc_max hx_K3R
    have hpJ_bd :
        (∀ i : Fin 3, ∀ b : Fin 4,
          |pderiv3 i (fun y => (killingJetSlice3 S Z y).1 b) q| ≤ C_loc) ∧
        (∀ i : Fin 3, ∀ a b : Fin 4,
          |pderiv3 i (fun y => (killingJetSlice3 S Z y).2 a b) q| ≤ C_loc) := by
      refine ⟨fun i b => ?_, fun i a b => ?_⟩
      · have hd1 : DifferentiableAt ℝ (fun y => (killingJet4 S.g Z y).1 b) x₄ :=
          (((hξW_cd b).contDiffAt (hUW_open.mem_nhds hx₄_UW)).of_le
            (by simp)).differentiableAt one_ne_zero
        rw [show (fun y => (killingJetSlice3 S Z y).1 b) =
            fun y => (killingJet4 S.g Z (spacetimePoint4 0 y)).1 b from rfl,
          pderiv3_slice0_eq_pderiv4_succ hUW_open hx₄_UW hd1 i,
          (killingJet4_pderiv4_eq hgW hpflow.killing hx₄_UW i.succ).1 b]
        have h1 := (kostantTransportOp4_bounds hmc_x₄ zero_le_one (hbas_le1 i.succ)
          (killingJet4 S.g Z x₄)).1 b
        have h2 : 20 * 1 * M_c * Real.sqrt (killJetSq4 (killingJet4 S.g Z x₄)) ≤ 20 * (M_c * B_J) := by
          have hm := mul_le_mul_of_nonneg_left hsqrt_BJ (by linarith only [hMc_ge1] : 0 ≤ 20 * M_c)
          linarith only [hm, (by ring : 20 * 1 * M_c * Real.sqrt (killJetSq4 (killingJet4 S.g Z x₄)) =
            (20 * M_c) * Real.sqrt (killJetSq4 (killingJet4 S.g Z x₄))),
            (by ring : (20 * M_c) * B_J = 20 * (M_c * B_J))]
        rw [hCloc_def]
        linarith only [h1, h2, hmb_le_gmb, hMgmb_ge1]
      · have hd2 : DifferentiableAt ℝ (fun y => (killingJet4 S.g Z y).2 a b) x₄ :=
          (((hFW_cd a b).contDiffAt (hUW_open.mem_nhds hx₄_UW)).of_le
            (by simp)).differentiableAt one_ne_zero
        rw [show (fun y => (killingJetSlice3 S Z y).2 a b) =
            fun y => (killingJet4 S.g Z (spacetimePoint4 0 y)).2 a b from rfl,
          pderiv3_slice0_eq_pderiv4_succ hUW_open hx₄_UW hd2 i,
          (killingJet4_pderiv4_eq hgW hpflow.killing hx₄_UW i.succ).2 a b]
        have h1 := (kostantTransportOp4_bounds hmc_x₄ zero_le_one (hbas_le1 i.succ)
          (killingJet4 S.g Z x₄)).2.1 a b
        have h2 : 48 * 1 * M_c * Real.sqrt (killJetSq4 (killingJet4 S.g Z x₄)) ≤ 48 * (M_c * B_J) := by
          have hm := mul_le_mul_of_nonneg_left hsqrt_BJ (by linarith only [hMc_ge1] : 0 ≤ 48 * M_c)
          linarith only [hm, (by ring : 48 * 1 * M_c * Real.sqrt (killJetSq4 (killingJet4 S.g Z x₄)) =
            (48 * M_c) * Real.sqrt (killJetSq4 (killingJet4 S.g Z x₄))),
            (by ring : (48 * M_c) * B_J = 48 * (M_c * B_J))]
        rw [hCloc_def]
        linarith only [h1, h2, hmb_le_gmb, hMgmb_ge1]
    have hpZ4_bd : ∀ u ν : Fin 4, |pderiv4 u (fun z => Z z ν) x₄| ≤ C_loc := by
      intro u ν
      refine Fin.cases ?_ ?_ u
      · rw [hpZ0_stat q hq_Wplus.1 ν, abs_zero]; linarith only [hCloc_ge1]
      · intro i
        have hev : (fun z => Z z ν) =ᶠ[𝓝 x₄]
            fun z => ∑ p_idx : Fin 4, (S.g z)⁻¹ ν p_idx * (killingJet4 S.g Z z).1 p_idx := by
          filter_upwards [hUW_open.mem_nhds hx₄_UW] with z hz
          have hz_det : IsUnit (S.g z).det :=
            isUnit_iff_ne_zero.mpr (ne_of_lt (hgW.lorentzian z hz).det_neg)
          exact (congr_fun (vecFromKillJet4_killingJet4 S.g Z hz_det) ν).symm
        rw [pderiv4_eq_of_eventuallyEq hev i.succ]
        have hgi_d : ∀ p_idx : Fin 4, DifferentiableAt ℝ (fun z => (S.g z)⁻¹ ν p_idx) x₄ :=
          fun p_idx => (((hginv_cd ν p_idx).contDiffAt (hUΩ_open.mem_nhds hx₄_UΩ)).of_le
            (by simp)).differentiableAt one_ne_zero
        have hξ_d : ∀ p_idx : Fin 4, DifferentiableAt ℝ (fun z => (killingJet4 S.g Z z).1 p_idx) x₄ :=
          fun p_idx => (((hξW_cd p_idx).contDiffAt (hUW_open.mem_nhds hx₄_UW)).of_le
            (by simp)).differentiableAt one_ne_zero
        rw [pderiv4_sum univ (fun p_idx _ => (hgi_d p_idx).fun_mul (hξ_d p_idx)) i.succ]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hterm : ∀ p_idx : Fin 4,
            |pderiv4 i.succ (fun z => (S.g z)⁻¹ ν p_idx * (killingJet4 S.g Z z).1 p_idx) x₄| ≤
              21 * M_ginv * M_c * B_J := fun p_idx => by
          rw [pderiv4_mul (hgi_d p_idx) (hξ_d p_idx) i.succ,
            (killingJet4_pderiv4_eq hgW hpflow.killing hx₄_UW i.succ).1 p_idx]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
          have h1 : |pderiv4 i.succ (fun z => (S.g z)⁻¹ ν p_idx) x₄| *
              |(killingJet4 S.g Z x₄).1 p_idx| ≤ M_ginv * B_J :=
            mul_le_mul ((hginv_entry_le x hx_K3R ν p_idx).2 i.succ) (hξ_le_BJ p_idx)
              (abs_nonneg _) (by linarith only [hMginv_ge1])
          have h2_raw := (kostantTransportOp4_bounds hmc_x₄ zero_le_one (hbas_le1 i.succ)
            (killingJet4 S.g Z x₄)).1 p_idx
          have h2_step : |(kostantTransportOp4 S.g x₄ (basisVec4 i.succ) (killingJet4 S.g Z x₄)).1 p_idx| ≤
              20 * M_c * B_J := by
            have hm := mul_le_mul_of_nonneg_left hsqrt_BJ (by linarith only [hMc_ge1] : 0 ≤ 20 * M_c)
            linarith only [h2_raw, hm,
              (by ring : 20 * 1 * M_c * Real.sqrt (killJetSq4 (killingJet4 S.g Z x₄)) =
                (20 * M_c) * Real.sqrt (killJetSq4 (killingJet4 S.g Z x₄))),
              (by ring : (20 * M_c) * B_J = 20 * M_c * B_J)]
          have h2 : |(S.g x₄)⁻¹ ν p_idx| *
              |(kostantTransportOp4 S.g x₄ (basisVec4 i.succ) (killingJet4 S.g Z x₄)).1 p_idx| ≤
              20 * (M_ginv * M_c * B_J) := by
            have hm := mul_le_mul (hginv_entry_le x hx_K3R ν p_idx).1 h2_step
              (abs_nonneg _) (by linarith only [hMginv_ge1])
            linarith only [hm, (by ring : M_ginv * (20 * M_c * B_J) = 20 * (M_ginv * M_c * B_J))]
          linarith only [h1, h2, hgb_le_gmb]
        have hs := Finset.sum_le_sum (s := univ) fun p_idx _ => hterm p_idx
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat] at hs
        rw [hCloc_def]
        linarith only [hs, hMgmb_ge1]
    have hpZ3_bd : ∀ i : Fin 3, ∀ μ : Fin 4,
        |pderiv3 i (fun y => Z (spacetimePoint4 0 y) μ) q| ≤ C_loc := fun i μ => by
      rw [hpZ3_eq q hq_Wplus.1 i μ]
      exact hpZ4_bd i.succ μ
    -- `c_loc ≤ ρ(φ_L x) ≤ c_loc⁻¹` along `t ↦ Real.log (ρ (φ_L (p + t • ν)))` on `uIcc R₀ d`
    let f_log : ℝ → ℝ := fun t => Real.log (ρ (φ_L (p + t • ν)))
    let df_log : ℝ → ℝ := fun t =>
      ∑ j : Fin 3, (L.mulVec ν) j * (pderiv3 j ρ (φ_L (p + t • ν)) / ρ (φ_L (p + t • ν)))
    have hflog_hd : ∀ t ∈ uIcc R₀ d, HasDerivAt f_log (df_log t) t := by
      intro t ht
      have hzt := hray_K3R_sdiff t ht
      have hqt_Wp := hUL_sdiff_Wplus _ ⟨hK_3R_sub_UL hzt.1, hzt.2⟩
      have hρ_pos_t : 0 < ρ (φ_L (p + t • ν)) := (hρ_props _ hqt_Wp).1
      have hρ_diff_t : DifferentiableAt ℝ ρ (φ_L (p + t • ν)) :=
        ((hρ_cd.contDiffAt ((hadm.W_open.inter S.isOpen_openErgoregion3).mem_nhds hqt_Wp)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hcurve_j : ∀ j : Fin 3,
          HasDerivAt (fun s => (φ_L (p + s • ν)) j) ((L.mulVec ν) j) t :=
        fun j => hγ_hd t j.succ
      have hρ_curve : HasDerivAt (fun s => ρ (φ_L (p + s • ν)))
          (∑ j : Fin 3, (L.mulVec ν) j * pderiv3 j ρ (φ_L (p + t • ν))) t :=
        hasDerivAt_comp_vec3 hρ_diff_t hcurve_j
      refine (hρ_curve.log (ne_of_gt hρ_pos_t)).congr_deriv ?_
      dsimp [df_log]
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => mul_div_assoc _ _ _
    have hdflog_bd : ∀ t ∈ uIcc R₀ d, |df_log t| ≤ 3 * M_L * C₁ := by
      intro t ht
      have hzt := hray_K3R_sdiff t ht
      have hdlog := (hVL_amb_est _ ⟨hK_3R_sub_UL hzt.1, hzt.2⟩).2.2.1
      dsimp [df_log]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hj_bd : ∀ j : Fin 3,
          |(L.mulVec ν) j * (pderiv3 j ρ (φ_L (p + t • ν)) / ρ (φ_L (p + t • ν)))| ≤
            M_L * C₁ := fun j => by
        rw [abs_mul]
        exact mul_le_mul (hvL_le j.succ) (hdlog j) (abs_nonneg _) (by linarith only [hML_ge1])
      have hs := Finset.sum_le_sum (s := univ) fun j _ => hj_bd j
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat] at hs
      linarith only [hs]
    have hlog_mvt := abs_sub_le_of_hasDerivAt_uIcc hflog_hd hdflog_bd
    have hlog_le : |f_log d - f_log R₀| ≤ 3 * M_L * C₁ * R₀ := by
      refine hlog_mvt.trans ?_
      have : 0 ≤ 3 * M_L * C₁ := by
        have : 0 ≤ M_L := by linarith only [hML_ge1]
        have : 0 ≤ C₁ := by linarith only [hC₁_ge]
        positivity
      have hm := mul_le_mul_of_nonneg_left hd_sub_le this
      linarith only [hm]
    have hfd_eq : f_log d = Real.log (ρ (φ_L x)) := by dsimp [f_log]; rw [← hx_eq]
    have hfR_eq : f_log R₀ = Real.log (ρ (φ_L z_end)) := rfl
    rw [hfd_eq, hfR_eq] at hlog_le
    have hρ_x_pos : 0 < ρ (φ_L x) := (hρ_props _ hq_Wplus).1
    have hρ_end_pos : 0 < ρ (φ_L z_end) := (hρ_props _ (hKref_maps_Wplus hzend_Kref)).1
    have hρ_lo : c_loc ≤ ρ (φ_L x) := by
      have h1 : c_loc ≤ c_ρ1 := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : Real.log (ρ (φ_L z_end)) - 3 * M_L * C₁ * R₀ ≤ Real.log (ρ (φ_L x)) := by
        have := (abs_le.mp hlog_le).1
        linarith only [this]
      have h3 := Real.exp_le_exp.mpr h2
      rw [Real.exp_log hρ_x_pos, sub_eq_add_neg, Real.exp_add, Real.exp_log hρ_end_pos,
        mul_comm (ρ (φ_L z_end))] at h3
      have h4 : c_ρ1 ≤ Real.exp (-(3 * M_L * C₁ * R₀)) * ρ (φ_L z_end) := by
        dsimp [c_ρ1]
        rw [show -3 * M_L * C₁ * R₀ = -(3 * M_L * C₁ * R₀) by ring]
        exact mul_le_mul_of_nonneg_left (hρ_min hzend_Kref) (Real.exp_pos _).le
      exact h1.trans (h4.trans h3)
    have hρ_hi : ρ (φ_L x) ≤ c_loc⁻¹ := by
      have h1 : c_loc ≤ c_ρ2 := (min_le_right _ _).trans (min_le_right _ _)
      have hinv1 : c_ρ2⁻¹ ≤ c_loc⁻¹ := inv_anti₀ hc_loc_pos h1
      have hcρ2_inv : c_ρ2⁻¹ = Real.exp (3 * M_L * C₁ * R₀) * ρ_max := inv_inv _
      have h2 : Real.log (ρ (φ_L x)) ≤ Real.log (ρ (φ_L z_end)) + 3 * M_L * C₁ * R₀ := by
        have := (abs_le.mp hlog_le).2
        linarith only [this]
      have h3 := Real.exp_le_exp.mpr h2
      rw [Real.exp_log hρ_x_pos, Real.exp_add, Real.exp_log hρ_end_pos,
        mul_comm (ρ (φ_L z_end))] at h3
      have h4 : Real.exp (3 * M_L * C₁ * R₀) * ρ (φ_L z_end) ≤
          Real.exp (3 * M_L * C₁ * R₀) * ρ_max :=
        mul_le_mul_of_nonneg_left (hρ_max hzend_Kref) (Real.exp_pos _).le
      rw [← hcρ2_inv] at h4
      exact (h3.trans h4).trans hinv1
    exact ⟨hjet_le_BJ2, hjet_le_Cloc2, hZ0_bd, hpZ3_bd, hpZ4_bd, hpJ_bd.1, hpJ_bd.2,
      hρ_lo, hρ_hi⟩
  refine ⟨L, U_amb, r₀, R₀, δ_loc, C_loc, c_loc, M_c, B_J,
    hL, hLhL, hU_amb_open, hq₀_Uamb, hU_amb_erg, hU_amb_sdiff,
    hr₀_pos, hR₀_pos, h4R₀_lt, hδ_loc_pos, h4δ_le_R₀,
    hCloc_ge1, hc_loc_pos, hc_loc_le1, hMc_ge1, hBJ_ge1,
    h0_HL, h0_frHL, hfr_iff, hK_3R_sub_UL,
    fun x hx => hmc_max hx, hbounds_R₀,
    fun x_p hxp α hα => ?_,
    fun x_p hxp ν hν hν_sq => ?_,
    hfed1, hfed2, hfed3⟩
  · have hc_le_sp : c_loc ≤ c_sp := (min_le_left _ _).trans (min_le_right _ _)
    exact (mul_le_mul_of_nonneg_right hc_le_sp (euclidSqFin_nonneg 3 α)).trans
      (htang_and_spacelike.2 x_p hxp α hα)
  · obtain ⟨V_xp, _, _, hdot, hlim⟩ := htang_and_spacelike.1 x_p hxp ν hν hν_sq
    exact ⟨V_xp, hdot, hlim⟩
/-- `ℓ¹` distance between two `20`-component Killing jets, metrizing product convergence on
`KillJet4`. -/
def killJetL1Dist4 (J₁ J₂ : KillJet4) : ℝ :=
  (∑ b : Fin 4, |J₁.1 b - J₂.1 b|) + (∑ a : Fin 4, ∑ b : Fin 4, |J₁.2 a b - J₂.2 a b|)

lemma killJetL1Dist4_nonneg (J₁ J₂ : KillJet4) : 0 ≤ killJetL1Dist4 J₁ J₂ :=
  add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)

lemma killJetL1Dist4_self (J : KillJet4) : killJetL1Dist4 J J = 0 := by
  unfold killJetL1Dist4; simp

lemma killJetL1Dist4_comm (J₁ J₂ : KillJet4) :
    killJetL1Dist4 J₁ J₂ = killJetL1Dist4 J₂ J₁ := by
  unfold killJetL1Dist4
  simp_rw [abs_sub_comm]

lemma killJetL1Dist4_triangle (J₁ J₂ J₃ : KillJet4) :
    killJetL1Dist4 J₁ J₃ ≤ killJetL1Dist4 J₁ J₂ + killJetL1Dist4 J₂ J₃ := by
  unfold killJetL1Dist4
  have h1 : (∑ b : Fin 4, |J₁.1 b - J₃.1 b|) ≤
      (∑ b : Fin 4, |J₁.1 b - J₂.1 b|) + (∑ b : Fin 4, |J₂.1 b - J₃.1 b|) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun b _ => abs_sub_le (J₁.1 b) (J₂.1 b) (J₃.1 b)
  have h2 : (∑ a : Fin 4, ∑ b : Fin 4, |J₁.2 a b - J₃.2 a b|) ≤
      (∑ a : Fin 4, ∑ b : Fin 4, |J₁.2 a b - J₂.2 a b|) +
      (∑ a : Fin 4, ∑ b : Fin 4, |J₂.2 a b - J₃.2 a b|) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun b _ => abs_sub_le (J₁.2 a b) (J₂.2 a b) (J₃.2 a b)
  linarith only [h1, h2]

lemma killJetL1Dist4_eq_zero_iff (J₁ J₂ : KillJet4) :
    killJetL1Dist4 J₁ J₂ = 0 ↔ J₁ = J₂ := by
  constructor
  · intro h0
    have hs1_nn : 0 ≤ ∑ b : Fin 4, |J₁.1 b - J₂.1 b| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hs2_nn : 0 ≤ ∑ a : Fin 4, ∑ b : Fin 4, |J₁.2 a b - J₂.2 a b| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine Prod.ext (funext fun b => ?_) (funext fun a => funext fun b => ?_)
    · have hb := Finset.single_le_sum (f := fun b' : Fin 4 => |J₁.1 b' - J₂.1 b'|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ b)
      have habs0 : |J₁.1 b - J₂.1 b| = 0 := by
        unfold killJetL1Dist4 at h0
        linarith only [h0, hs1_nn, hs2_nn, hb, abs_nonneg (J₁.1 b - J₂.1 b)]
      exact sub_eq_zero.mp (abs_eq_zero.mp habs0)
    · have h_b := Finset.single_le_sum (f := fun b' : Fin 4 => |J₁.2 a b' - J₂.2 a b'|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ b)
      have h_a := Finset.single_le_sum
        (f := fun a' : Fin 4 => ∑ b' : Fin 4, |J₁.2 a' b' - J₂.2 a' b'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a)
      have habs0 : |J₁.2 a b - J₂.2 a b| = 0 := by
        unfold killJetL1Dist4 at h0
        linarith only [h0, hs1_nn, hs2_nn, h_b, h_a, abs_nonneg (J₁.2 a b - J₂.2 a b)]
      exact sub_eq_zero.mp (abs_eq_zero.mp habs0)
  · rintro rfl; exact killJetL1Dist4_self J₁

lemma tendsto_killJet4_iff_l1Dist {α : Type*} {l : Filter α} {F : α → KillJet4} {J₀ : KillJet4} :
    Tendsto F l (𝓝 J₀) ↔ Tendsto (fun z => killJetL1Dist4 (F z) J₀) l (𝓝 0) := by
  rw [Prod.tendsto_iff, tendsto_pi_nhds, tendsto_pi_nhds]
  simp only [tendsto_pi_nhds]
  constructor
  · rintro ⟨h1, h2⟩
    have hs1 : Tendsto (fun z => ∑ b : Fin 4, |(F z).1 b - J₀.1 b|) l (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ _b : Fin 4, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_finsetSum Finset.univ fun b _ => ?_
      simpa using ((h1 b).sub (tendsto_const_nhds (x := J₀.1 b))).abs
    have hs2 : Tendsto (fun z => ∑ a : Fin 4, ∑ b : Fin 4, |(F z).2 a b - J₀.2 a b|) l (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ _a : Fin 4, ∑ _b : Fin 4, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_finsetSum Finset.univ fun a _ =>
        tendsto_finsetSum Finset.univ fun b _ => ?_
      simpa using ((h2 a b).sub (tendsto_const_nhds (x := J₀.2 a b))).abs
    simpa [killJetL1Dist4] using hs1.add hs2
  · intro hdist
    have hcomp_le : ∀ z : α,
        (∀ b : Fin 4, |(F z).1 b - J₀.1 b| ≤ killJetL1Dist4 (F z) J₀) ∧
        (∀ a b : Fin 4, |(F z).2 a b - J₀.2 a b| ≤ killJetL1Dist4 (F z) J₀) := by
      intro z
      have hs1_nn : 0 ≤ ∑ b : Fin 4, |(F z).1 b - J₀.1 b| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hs2_nn : 0 ≤ ∑ a : Fin 4, ∑ b : Fin 4, |(F z).2 a b - J₀.2 a b| :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      refine ⟨fun b => ?_, fun a b => ?_⟩
      · have hb := Finset.single_le_sum (f := fun b' : Fin 4 => |(F z).1 b' - J₀.1 b'|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ b)
        unfold killJetL1Dist4; linarith only [hb, hs2_nn]
      · have h_b := Finset.single_le_sum (f := fun b' : Fin 4 => |(F z).2 a b' - J₀.2 a b'|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ b)
        have h_a := Finset.single_le_sum
          (f := fun a' : Fin 4 => ∑ b' : Fin 4, |(F z).2 a' b' - J₀.2 a' b'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a)
        unfold killJetL1Dist4; linarith only [h_b, h_a, hs1_nn]
    refine ⟨fun b => ?_, fun a b => ?_⟩
    · rw [Metric.tendsto_nhds] at hdist ⊢
      intro ε hε
      filter_upwards [hdist ε hε] with z hz
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (killJetL1Dist4_nonneg _ _)] at hz
      rw [Real.dist_eq]
      exact lt_of_le_of_lt ((hcomp_le z).1 b) hz
    · rw [Metric.tendsto_nhds] at hdist ⊢
      intro ε hε
      filter_upwards [hdist ε hε] with z hz
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (killJetL1Dist4_nonneg _ _)] at hz
      rw [Real.dist_eq]
      exact lt_of_le_of_lt ((hcomp_le z).2 a b) hz

set_option maxHeartbeats 1400000 in
/-- Pointwise-neighborhood version of Radu Lemma 4.4 (`(4.28)–(4.36)`) around a single boundary
point `q₀ ∈ frontier H ∩ S.openErgoregion3`. -/
lemma maximal_ext_local_jet_bounds_and_limit
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ)
    {q₀ : Vec3} (hq₀ : q₀ ∈ frontier H ∩ S.openErgoregion3) :
    ∃ (V_loc : Set Vec3) (C_loc c_loc : ℝ) (J_loc : Vec3 → KillJet4),
      IsOpen V_loc ∧ q₀ ∈ V_loc ∧ V_loc ⊆ S.openErgoregion3 ∧
      V_loc \ H = V_loc ∩ extDomain3 S P H ∧
      1 ≤ C_loc ∧ 0 < c_loc ∧ c_loc ≤ 1 ∧
      (∀ q ∈ V_loc \ H,
        killJetSq4 (killingJetSlice3 S Z q) ≤ C_loc ^ 2 ∧
        (∀ μ : Fin 4, |Z (spacetimePoint4 0 q) μ| ≤ C_loc) ∧
        (∀ i : Fin 3, ∀ μ : Fin 4, |pderiv3 i (fun y => Z (spacetimePoint4 0 y) μ) q| ≤ C_loc) ∧
        (∀ μ ν : Fin 4, |pderiv4 μ (fun z => Z z ν) (spacetimePoint4 0 q)| ≤ C_loc) ∧
        (∀ i : Fin 3, ∀ b : Fin 4,
          |pderiv3 i (fun y => (killingJetSlice3 S Z y).1 b) q| ≤ C_loc) ∧
        (∀ i : Fin 3, ∀ a b : Fin 4,
          |pderiv3 i (fun y => (killingJetSlice3 S Z y).2 a b) q| ≤ C_loc) ∧
        c_loc ≤ Real.sqrt (orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q)) ∧
        Real.sqrt (orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q)) ≤ c_loc⁻¹) ∧
      (∀ p ∈ frontier H ∩ V_loc, ∀ α ∈ extNormalCone3 H p,
        c_loc * euclidSqFin 3 α ≤ quadForm3 ((quotientMetric3 S p)⁻¹) α) ∧
      ContinuousOn J_loc {p ∈ frontier H ∩ V_loc | ¬ IsLineCone3 (extNormalCone3 H p)} ∧
      (∀ p ∈ frontier H ∩ V_loc, ¬ IsLineCone3 (extNormalCone3 H p) →
        Tendsto (killingJetSlice3 S Z) (𝓝[V_loc \ H] p) (𝓝 (J_loc p)) ∧
        Tendsto (fun q => Z (spacetimePoint4 0 q)) (𝓝[V_loc \ H] p)
          (𝓝 (vecFromKillJet4 S.g (spacetimePoint4 0 p) (J_loc p))) ∧
        quadForm3 (quotientMetric3 S p)
          (spatialProj4 (vecFromKillJet4 S.g (spacetimePoint4 0 p) (J_loc p))) ≤ -(c_loc ^ 2) ∧
        (∀ α ∈ extNormalCone3 H p,
          euclidDot3 α (spatialProj4 (vecFromKillJet4 S.g (spacetimePoint4 0 p) (J_loc p))) = 0) ∧
        (∀ (W_ext : Set Vec3) (Z_ext : VecField4),
          IsOpen W_ext → p ∈ W_ext → W_ext ⊆ S.Ω₃ →
          IsKillingField4 Z_ext S.g (stationaryCylinder4 W_ext) →
          (∀ q ∈ W_ext, ∀ t : ℝ, Z_ext (spacetimePoint4 t q) = Z_ext (spacetimePoint4 0 q)) →
          killingJetSlice3 S Z_ext p = J_loc p →
          ∃ r_eq > 0, euclidBall3 p r_eq ⊆ W_ext ∧
            ∀ x ∈ stationaryCylinder4 (euclidBall3 p r_eq ∩ extDomain3 S P H), Z_ext x = Z x)) := by
  obtain ⟨L, U_amb, r₀, R₀, δ_loc, C_loc, c_loc, M_c, B_J,
    hL, _, hU_amb_open, _, hU_amb_erg, hU_amb_sdiff,
    hr₀_pos, hR₀_pos, h4R₀_lt, hδ_loc_pos, h4δ_le_R₀,
    hCloc_ge1, hc_loc_pos, hc_loc_le1, hMc_ge1, hBJ_ge1,
    h0_HL, _, hfr_iff, hK_3R_sub_UL, hMc_K3R, hbounds_R₀,
    hspacelike_2δ, htang_V_2δ, hfed1, hfed2, hfed3⟩ :=
    maximal_ext_chart_c1_and_spacelike_normals hε₀ hfam hq₀
  have hadm := hfam.toAdmissible
  have hpflow := hfam.periodic_flow.toIsPeriodicKillingFlow4
  obtain ⟨hZ_stat, _, _⟩ := maximal_ext_stationary_Z hfam
  obtain ⟨_, hρ_props, _, _⟩ := admissible_ext_quotient_covDeriv3 S P hadm
  let e_chart := linearChartHomeomorph3 q₀ L hL
  let φ_L : Vec3 → Vec3 := fun x => q₀ + L.mulVec x
  have he_toFun : ∀ x : Vec3, e_chart x = φ_L x := fun _ => rfl
  let H_L : Set Vec3 := {x : Vec3 | φ_L x ∈ H}
  let ρ : Vec3 → ℝ := fun q =>
    Real.sqrt (orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q))
  let J_L : Vec3 → KillJet4 := fun x => killingJetSlice3 S Z (φ_L x)
  have hHL_closed : IsClosed H_L := hfam.H_compact.isClosed.preimage e_chart.continuous
  let V_loc : Set Vec3 := e_chart '' euclidBall3 0 δ_loc
  have hV_loc_eq_pre : V_loc = e_chart.symm ⁻¹' euclidBall3 0 δ_loc :=
    e_chart.image_eq_preimage_symm _
  have hV_loc_open : IsOpen V_loc := by
    rw [hV_loc_eq_pre]; exact (isOpen_euclidBall3 0 δ_loc).preimage e_chart.symm.continuous
  have h0_Bδ : (0 : Vec3) ∈ euclidBall3 0 δ_loc :=
    (mem_euclidBall3_iff_norm hδ_loc_pos).mpr
      (by simp [(euclidNorm3_eq_zero_iff 0).mpr rfl]; exact hδ_loc_pos)
  have hq₀_Vloc : q₀ ∈ V_loc := ⟨0, h0_Bδ, by dsimp [e_chart, linearChartHomeomorph3]; simp⟩
  have hV_loc_sub_Uamb : V_loc ⊆ U_amb := by
    rintro _ ⟨x, hx, rfl⟩
    apply hK_3R_sub_UL
    rw [mem_euclidClosedBall3_iff_norm (by positivity)]
    have hn := (mem_euclidBall3_iff_norm hδ_loc_pos).mp hx
    linarith only [hn, h4δ_le_R₀, hR₀_pos]
  have hV_loc_erg : V_loc ⊆ S.openErgoregion3 := hV_loc_sub_Uamb.trans hU_amb_erg
  have hV_loc_sdiff : V_loc \ H = V_loc ∩ extDomain3 S P H := by
    ext q
    constructor
    · rintro ⟨hqV, hqnotH⟩
      have hqs : q ∈ U_amb \ H := ⟨hV_loc_sub_Uamb hqV, hqnotH⟩
      rw [hU_amb_sdiff] at hqs
      exact ⟨hqV, hqs.2⟩
    · rintro ⟨hqV, hqW⟩
      refine ⟨hqV, fun hqH => disjoint_extDomain3_of_subset_collarH0 hfam.H_sub_H0 q hqH hqW⟩
  -- Straight-segment `L¹` Lipschitz estimate on `J_L` in `euclidBall3 0 R₀ \ H_L`
  let M_Lop : ℝ := 3 * (1 + ∑ i : Fin 3, ∑ j : Fin 3, |L i j|)
  have hMLop_ge1 : 1 ≤ M_Lop := by
    dsimp [M_Lop]
    have : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, |L i j| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith only [this]
  have hL_norm_le : ∀ v : Vec3, euclidNorm3 (L.mulVec v) ≤ M_Lop * euclidNorm3 v := by
    intro v
    have hi : ∀ i : Fin 3, |(L.mulVec v) i| ≤ (∑ j : Fin 3, |L i j|) * euclidNorm3 v := by
      intro i
      change |∑ j : Fin 3, L i j * v j| ≤ _
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      have hvj : |v j| ≤ euclidNorm3 v := by
        simpa [Real.norm_eq_abs] using (norm_le_pi_norm v j).trans (norm_pi_le_euclidNorm3 v)
      exact mul_le_mul_of_nonneg_left hvj (abs_nonneg _)
    have hsq_le : euclidSqFin 3 (L.mulVec v) ≤ (M_Lop * euclidNorm3 v) ^ 2 := by
      unfold euclidSqFin
      simp only [Fin.sum_univ_three]
      have h0 := sq_le_sq' (by
        have := (abs_le.mp (le_rfl : |(L.mulVec v) 0| ≤ _)).1
        have h_1 := hi 0
        have h_nn : 0 ≤ (∑ j : Fin 3, |L 0 j|) * euclidNorm3 v :=
          mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (euclidNorm3_nonneg v)
        linarith only [this, h_1, h_nn]) ((le_abs_self _).trans (hi 0))
      have h1 := sq_le_sq' (by
        have := (abs_le.mp (le_rfl : |(L.mulVec v) 1| ≤ _)).1
        have h_1 := hi 1
        have h_nn : 0 ≤ (∑ j : Fin 3, |L 1 j|) * euclidNorm3 v :=
          mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (euclidNorm3_nonneg v)
        linarith only [this, h_1, h_nn]) ((le_abs_self _).trans (hi 1))
      have h2 := sq_le_sq' (by
        have := (abs_le.mp (le_rfl : |(L.mulVec v) 2| ≤ _)).1
        have h_1 := hi 2
        have h_nn : 0 ≤ (∑ j : Fin 3, |L 2 j|) * euclidNorm3 v :=
          mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (euclidNorm3_nonneg v)
        linarith only [this, h_1, h_nn]) ((le_abs_self _).trans (hi 2))
      have hs0 : ∑ j : Fin 3, |L 0 j| ≤ ∑ a : Fin 3, ∑ j : Fin 3, |L a j| :=
        Finset.single_le_sum (f := fun a : Fin 3 => ∑ j : Fin 3, |L a j|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ 0)
      have hs1 : ∑ j : Fin 3, |L 1 j| ≤ ∑ a : Fin 3, ∑ j : Fin 3, |L a j| :=
        Finset.single_le_sum (f := fun a : Fin 3 => ∑ j : Fin 3, |L a j|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ 1)
      have hs2 : ∑ j : Fin 3, |L 2 j| ≤ ∑ a : Fin 3, ∑ j : Fin 3, |L a j| :=
        Finset.single_le_sum (f := fun a : Fin 3 => ∑ j : Fin 3, |L a j|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ 2)
      let S_L := ∑ a : Fin 3, ∑ j : Fin 3, |L a j|
      have hSL_nn : 0 ≤ S_L := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hv_nn := euclidNorm3_nonneg v
      have hm0 : ((∑ j : Fin 3, |L 0 j|) * euclidNorm3 v) ^ 2 ≤ (S_L * euclidNorm3 v) ^ 2 :=
        sq_le_sq' (by nlinarith only [hSL_nn, hv_nn, hs0,
          (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => abs_nonneg (L 0 j))])
          (mul_le_mul_of_nonneg_right hs0 hv_nn)
      have hm1 : ((∑ j : Fin 3, |L 1 j|) * euclidNorm3 v) ^ 2 ≤ (S_L * euclidNorm3 v) ^ 2 :=
        sq_le_sq' (by nlinarith only [hSL_nn, hv_nn, hs1,
          (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => abs_nonneg (L 1 j))])
          (mul_le_mul_of_nonneg_right hs1 hv_nn)
      have hm2 : ((∑ j : Fin 3, |L 2 j|) * euclidNorm3 v) ^ 2 ≤ (S_L * euclidNorm3 v) ^ 2 :=
        sq_le_sq' (by nlinarith only [hSL_nn, hv_nn, hs2,
          (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => abs_nonneg (L 2 j))])
          (mul_le_mul_of_nonneg_right hs2 hv_nn)
      have hMLop_eq : M_Lop = 3 * (1 + S_L) := rfl
      rw [hMLop_eq]
      have h3S : 3 * (S_L * euclidNorm3 v) ^ 2 ≤ (3 * (1 + S_L) * euclidNorm3 v) ^ 2 := by
        have hle : 2 * (S_L * euclidNorm3 v) ≤ 3 * (1 + S_L) * euclidNorm3 v := by
          nlinarith only [hSL_nn, hv_nn]
        have hsq := mul_self_le_mul_self
          (mul_nonneg (by norm_num) (mul_nonneg hSL_nn hv_nn)) hle
        have h4 : 4 * (S_L * euclidNorm3 v) ^ 2 ≤ (3 * (1 + S_L) * euclidNorm3 v) ^ 2 := by
          linarith only [hsq,
            (by ring : 2 * (S_L * euclidNorm3 v) * (2 * (S_L * euclidNorm3 v)) =
              4 * (S_L * euclidNorm3 v) ^ 2),
            (by ring : 3 * (1 + S_L) * euclidNorm3 v * (3 * (1 + S_L) * euclidNorm3 v) =
              (3 * (1 + S_L) * euclidNorm3 v) ^ 2)]
        have hsq_nn := sq_nonneg (S_L * euclidNorm3 v)
        linarith only [h4, hsq_nn]
      linarith only [h0, h1, h2, hm0, hm1, hm2, h3S]
    rw [euclidNorm3_eq_sqrt]
    exact (Real.sqrt_le_sqrt hsq_le).trans_eq
      (Real.sqrt_sq (mul_nonneg (by linarith only [hMLop_ge1]) (euclidNorm3_nonneg v)))
  have hgW : IsSmoothLorentzianMetric4 S.g (stationaryCylinder4 (extDomain3 S P H)) :=
    ⟨isOpen_stationaryCylinder4 hadm.W_open,
     fun a b => (S.vacuum.smooth a b).mono fun _ hx => S.Q_sub_Ω₃ (hadm.W_sub_Q hx),
     fun y hy => S.vacuum.lorentzian y (S.Q_sub_Ω₃ (hadm.W_sub_Q hy))⟩
  let K_lip : ℝ := 960 * M_c * B_J * M_Lop
  have hKlip_pos : 0 < K_lip := by
    dsimp [K_lip]
    have : 0 < M_c := by linarith only [hMc_ge1]
    have : 0 < B_J := by linarith only [hBJ_ge1]
    have : 0 < M_Lop := by linarith only [hMLop_ge1]
    positivity
  have hJL_seg_lip : ∀ {x₁ x₂ : Vec3},
      (∀ t ∈ Icc (0 : ℝ) 1, x₁ + t • (x₂ - x₁) ∈ euclidBall3 0 R₀ \ H_L) →
      killJetL1Dist4 (J_L x₂) (J_L x₁) ≤ K_lip * euclidNorm3 (x₂ - x₁) := by
    intro x₁ x₂ hseg
    have hφ_seg : ∀ t : ℝ,
        φ_L x₁ + t • (φ_L x₂ - φ_L x₁) = φ_L (x₁ + t • (x₂ - x₁)) := by
      intro t; dsimp [φ_L]; ext i
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    have hseg_W : ∀ t ∈ Icc (0 : ℝ) 1, φ_L x₁ + t • (φ_L x₂ - φ_L x₁) ∈ extDomain3 S P H := by
      intro t ht
      rw [hφ_seg t]
      have hz := hseg t ht
      have hz_K3R : x₁ + t • (x₂ - x₁) ∈ euclidClosedBall3 0 (3 * R₀) := by
        rw [mem_euclidClosedBall3_iff_norm (by positivity)]
        have hn := (mem_euclidBall3_iff_norm hR₀_pos).mp hz.1
        linarith only [hn, hR₀_pos]
      have hqs : φ_L (x₁ + t • (x₂ - x₁)) ∈ U_amb \ H := ⟨hK_3R_sub_UL hz_K3R, hz.2⟩
      rw [hU_amb_sdiff] at hqs
      exact hqs.2
    have hseg_Mc : ∀ t ∈ Icc (0 : ℝ) 1,
        kostantCoeffBound4 S.g (spacetimePoint4 0 (φ_L x₁ + t • (φ_L x₂ - φ_L x₁))) ≤ M_c := by
      intro t ht
      rw [hφ_seg t]
      have hz := hseg t ht
      apply hMc_K3R
      rw [mem_euclidClosedBall3_iff_norm (by positivity)]
      have hn := (mem_euclidBall3_iff_norm hR₀_pos).mp hz.1
      linarith only [hn, hR₀_pos]
    have hseg_BJ : ∀ t ∈ Icc (0 : ℝ) 1,
        killJetSq4 (killingJet4 S.g Z
          (spacetimePoint4 0 (φ_L x₁ + t • (φ_L x₂ - φ_L x₁)))) ≤ B_J ^ 2 := by
      intro t ht; rw [hφ_seg t]; exact (hbounds_R₀ _ (hseg t ht)).1
    obtain ⟨hb1, hb2⟩ := abs_sub_le_of_segment_killingJet4 hgW hpflow.killing
      (by linarith only [hBJ_ge1]) hseg_W hseg_Mc hseg_BJ
    have hφ_diff : euclidNorm3 (φ_L x₂ - φ_L x₁) ≤ M_Lop * euclidNorm3 (x₂ - x₁) := by
      have : φ_L x₂ - φ_L x₁ = L.mulVec (x₂ - x₁) := by
        dsimp [φ_L]; ext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
      rw [this]; exact hL_norm_le (x₂ - x₁)
    unfold killJetL1Dist4
    dsimp [J_L, killingJetSlice3]
    have hs1 : (∑ b : Fin 4, |(killingJet4 S.g Z (spacetimePoint4 0 (φ_L x₂))).1 b -
        (killingJet4 S.g Z (spacetimePoint4 0 (φ_L x₁))).1 b|) ≤
        4 * ((48 * M_c * B_J) * euclidNorm3 (φ_L x₂ - φ_L x₁)) := by
      have hs := Finset.sum_le_sum (s := univ) fun b _ => hb1 b
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat] at hs
      exact hs
    have hs2 : (∑ a : Fin 4, ∑ b : Fin 4,
        |(killingJet4 S.g Z (spacetimePoint4 0 (φ_L x₂))).2 a b -
         (killingJet4 S.g Z (spacetimePoint4 0 (φ_L x₁))).2 a b|) ≤
        16 * ((48 * M_c * B_J) * euclidNorm3 (φ_L x₂ - φ_L x₁)) := by
      have hs := Finset.sum_le_sum (s := univ) fun a _ =>
        Finset.sum_le_sum (s := univ) fun b _ => hb2 a b
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat] at hs
      linarith only [hs]
    have h48_nn : 0 ≤ 48 * M_c * B_J := by
      have : 0 ≤ M_c := by linarith only [hMc_ge1]
      have : 0 ≤ B_J := by linarith only [hBJ_ge1]
      positivity
    have hmul_φ := mul_le_mul_of_nonneg_left hφ_diff (by positivity : 0 ≤ 20 * (48 * M_c * B_J))
    dsimp [K_lip]
    linarith only [hs1, hs2, hmul_φ]
  -- Continuity of `J_L` on the open set `euclidBall3 0 R₀ \ H_L`
  have hJL_contAt : ∀ z ∈ euclidBall3 0 R₀ \ H_L, ContinuousAt J_L z := by
    intro z hz
    obtain ⟨hξW_cd, hFW_cd⟩ := contDiffOn_killingJet4 hgW hpflow.killing
    have hz_K3R : z ∈ euclidClosedBall3 0 (3 * R₀) := by
      rw [mem_euclidClosedBall3_iff_norm (by positivity)]
      have hn := (mem_euclidBall3_iff_norm hR₀_pos).mp hz.1
      linarith only [hn, hR₀_pos]
    have hqs : φ_L z ∈ U_amb \ H := ⟨hK_3R_sub_UL hz_K3R, hz.2⟩
    rw [hU_amb_sdiff] at hqs
    have hz4 : spacetimePoint4 0 (φ_L z) ∈ stationaryCylinder4 (extDomain3 S P H) :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr hqs.2
    have hUW_open := isOpen_stationaryCylinder4 hadm.W_open
    have hpt_ca : ContinuousAt (fun y : Vec3 => spacetimePoint4 0 (φ_L y)) z :=
      (contDiff_spacetimePoint4.continuous.comp
        (continuous_const.prodMk e_chart.continuous)).continuousAt
    rw [ContinuousAt, Prod.tendsto_iff, tendsto_pi_nhds, tendsto_pi_nhds]
    simp only [tendsto_pi_nhds]
    exact ⟨fun b => ((hξW_cd b).continuousOn.continuousAt (hUW_open.mem_nhds hz4)).tendsto.comp hpt_ca.tendsto,
      fun a b => ((hFW_cd a b).continuousOn.continuousAt (hUW_open.mem_nhds hz4)).tendsto.comp hpt_ca.tendsto⟩
  -- Ray limit existence along any exterior unit normal at `x_p ∈ frontier H_L ∩ euclidBall3 0 (2 * δ_loc)`
  have hray_mem : ∀ {x_p ν : Vec3} {s : ℝ},
      x_p ∈ frontier H_L ∩ euclidBall3 0 (2 * δ_loc) →
      ν ∈ extNormalCone3 H_L x_p → euclidSqFin 3 ν = 1 →
      s ∈ Ioc (0 : ℝ) (R₀ / 2) →
      x_p + s • ν ∈ euclidBall3 0 R₀ \ H_L := by
    intro x_p ν s ⟨hxp_fr, hxp_2δ⟩ hν_cone hν_sq hs
    have hxp_norm := (mem_euclidBall3_iff_norm (by positivity)).mp hxp_2δ
    simp only [sub_zero] at hxp_norm
    have hxp_r2 : x_p ∈ frontier H_L ∩ euclidBall3 0 (r₀ / 2) := by
      refine ⟨hxp_fr, (mem_euclidBall3_iff_norm (by positivity)).mpr ?_⟩
      simp only [sub_zero]; linarith only [hxp_norm, h4δ_le_R₀, h4R₀_lt, hR₀_pos]
    have htang := ((hfed1 x_p hxp_r2 ν hν_sq).1).mp hν_cone
    have hnotH := (not_mem_of_unit_extNormal_ball_and_ray3 hR₀_pos hν_sq htang).2 s
      ⟨hs.1, hs.2.trans (half_le_self hR₀_pos.le)⟩
    have hν_norm : euclidNorm3 ν = 1 := by rw [euclidNorm3_eq_sqrt, hν_sq, Real.sqrt_one]
    refine ⟨(mem_euclidBall3_iff_norm hR₀_pos).mpr ?_, hnotH⟩
    simp only [sub_zero]
    have h1 := euclidNorm3_add_le x_p (s • ν)
    rw [euclidNorm3_smul, abs_of_pos hs.1, hν_norm, mul_one] at h1
    linarith only [h1, hxp_norm, h4δ_le_R₀, hs.2]
  have hray_limit_exists :
      ∀ x_p ∈ frontier H_L ∩ euclidBall3 0 (2 * δ_loc),
        ∀ ν ∈ extNormalCone3 H_L x_p, euclidSqFin 3 ν = 1 →
          ∃ J_ray : KillJet4,
            Tendsto (fun s : ℝ => J_L (x_p + s • ν)) (𝓝[>] 0) (𝓝 J_ray) ∧
            ∀ s ∈ Ioc (0 : ℝ) (R₀ / 2),
              killJetL1Dist4 (J_L (x_p + s • ν)) J_ray ≤ (20 * K_lip) * s := by
    intro x_p hxp ν hν_cone hν_sq
    have hν_norm : euclidNorm3 ν = 1 := by rw [euclidNorm3_eq_sqrt, hν_sq, Real.sqrt_one]
    have hray_lip : ∀ s₁ ∈ Ioc (0 : ℝ) (R₀ / 2), ∀ s₂ ∈ Ioc (0 : ℝ) (R₀ / 2),
        killJetL1Dist4 (J_L (x_p + s₂ • ν)) (J_L (x_p + s₁ • ν)) ≤ K_lip * |s₂ - s₁| := by
      intro s₁ hs₁ s₂ hs₂
      have hseg : ∀ t ∈ Icc (0 : ℝ) 1,
          (x_p + s₁ • ν) + t • ((x_p + s₂ • ν) - (x_p + s₁ • ν)) ∈
            euclidBall3 0 R₀ \ H_L := by
        intro t ht
        have hrew : (x_p + s₁ • ν) + t • ((x_p + s₂ • ν) - (x_p + s₁ • ν)) =
            x_p + ((1 - t) * s₁ + t * s₂) • ν := by ext i; simp; ring
        rw [hrew]
        refine hray_mem hxp hν_cone hν_sq ⟨?_, ?_⟩
        · rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
          · simpa using hs₁.1
          · have h1 : 0 ≤ (1 - t) * s₁ := mul_nonneg (sub_nonneg.mpr ht.2) hs₁.1.le
            have h2 : 0 < t * s₂ := mul_pos ht_pos hs₂.1
            linarith only [h1, h2]
        · have h1 : (1 - t) * s₁ ≤ (1 - t) * (R₀ / 2) :=
            mul_le_mul_of_nonneg_left hs₁.2 (sub_nonneg.mpr ht.2)
          have h2 : t * s₂ ≤ t * (R₀ / 2) := mul_le_mul_of_nonneg_left hs₂.2 ht.1
          linarith only [h1, h2]
      have h1 := hJL_seg_lip hseg
      have hdiff : (x_p + s₂ • ν) - (x_p + s₁ • ν) = (s₂ - s₁) • ν := by ext i; simp; ring
      rwa [hdiff, euclidNorm3_smul, hν_norm, mul_one] at h1
    have h1_ex : ∀ b : Fin 4, ∃ L1 : ℝ,
        Tendsto (fun s : ℝ => (J_L (x_p + s • ν)).1 b) (𝓝[>] 0) (𝓝 L1) ∧
        ∀ s ∈ Ioc (0 : ℝ) (R₀ / 2), |(J_L (x_p + s • ν)).1 b - L1| ≤ K_lip * s := by
      intro b
      refine cauchy_limit_of_lipschitz_ray (f := fun s => (J_L (x_p + s • ν)).1 b)
        (half_pos hR₀_pos) hKlip_pos.le fun s₁ hs₁ s₂ hs₂ => ?_
      have hb := Finset.single_le_sum
        (f := fun b' : Fin 4 => |(J_L (x_p + s₂ • ν)).1 b' - (J_L (x_p + s₁ • ν)).1 b'|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ b)
      have hs2_nn : 0 ≤ ∑ a' : Fin 4, ∑ b' : Fin 4,
          |(J_L (x_p + s₂ • ν)).2 a' b' - (J_L (x_p + s₁ • ν)).2 a' b'| :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      have htot := hray_lip s₁ hs₁ s₂ hs₂
      unfold killJetL1Dist4 at htot
      linarith only [hb, hs2_nn, htot]
    have h2_ex : ∀ a b : Fin 4, ∃ L2 : ℝ,
        Tendsto (fun s : ℝ => (J_L (x_p + s • ν)).2 a b) (𝓝[>] 0) (𝓝 L2) ∧
        ∀ s ∈ Ioc (0 : ℝ) (R₀ / 2), |(J_L (x_p + s • ν)).2 a b - L2| ≤ K_lip * s := by
      intro a b
      refine cauchy_limit_of_lipschitz_ray (f := fun s => (J_L (x_p + s • ν)).2 a b)
        (half_pos hR₀_pos) hKlip_pos.le fun s₁ hs₁ s₂ hs₂ => ?_
      have h_b := Finset.single_le_sum
        (f := fun b' : Fin 4 => |(J_L (x_p + s₂ • ν)).2 a b' - (J_L (x_p + s₁ • ν)).2 a b'|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ b)
      have h_a := Finset.single_le_sum
        (f := fun a' : Fin 4 => ∑ b' : Fin 4,
          |(J_L (x_p + s₂ • ν)).2 a' b' - (J_L (x_p + s₁ • ν)).2 a' b'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a)
      have hs1_nn : 0 ≤ ∑ b' : Fin 4,
          |(J_L (x_p + s₂ • ν)).1 b' - (J_L (x_p + s₁ • ν)).1 b'| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      have htot := hray_lip s₁ hs₁ s₂ hs₂
      unfold killJetL1Dist4 at htot
      linarith only [h_b, h_a, hs1_nn, htot]
    choose L1 hL1_lim hL1_bd using h1_ex
    choose L2 hL2_lim hL2_bd using h2_ex
    let J_ray : KillJet4 := (L1, L2)
    have hbd_20 : ∀ s ∈ Ioc (0 : ℝ) (R₀ / 2),
        killJetL1Dist4 (J_L (x_p + s • ν)) J_ray ≤ (20 * K_lip) * s := by
      intro s hs
      unfold killJetL1Dist4
      dsimp [J_ray]
      have hs1 := Finset.sum_le_sum (s := univ) fun b _ => hL1_bd b s hs
      have hs2 := Finset.sum_le_sum (s := univ) fun a _ =>
        Finset.sum_le_sum (s := univ) fun b _ => hL2_bd a b s hs
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat] at hs1 hs2
      linarith only [hs1, hs2]
    refine ⟨J_ray, ?_, hbd_20⟩
    rw [Prod.tendsto_iff, tendsto_pi_nhds, tendsto_pi_nhds]
    simp only [tendsto_pi_nhds]
    exact ⟨hL1_lim, hL2_lim⟩
  -- Independence of `J_ray` from `ν` whenever `¬ IsLineCone3 (extNormalCone3 H_L x_p)`
  have hray_indep :
      ∀ x_p ∈ frontier H_L ∩ euclidBall3 0 (2 * δ_loc),
        ¬ IsLineCone3 (extNormalCone3 H_L x_p) →
        ∀ ν₁ ∈ extNormalCone3 H_L x_p, euclidSqFin 3 ν₁ = 1 →
        ∀ ν₂ ∈ extNormalCone3 H_L x_p, euclidSqFin 3 ν₂ = 1 →
        ∀ J₁ J₂ : KillJet4,
          (∀ s ∈ Ioc (0 : ℝ) (R₀ / 2),
            killJetL1Dist4 (J_L (x_p + s • ν₁)) J₁ ≤ (20 * K_lip) * s) →
          (∀ s ∈ Ioc (0 : ℝ) (R₀ / 2),
            killJetL1Dist4 (J_L (x_p + s • ν₂)) J₂ ≤ (20 * K_lip) * s) →
          J₁ = J₂ := by
    have hnon_antipodal :
        ∀ x_p ∈ frontier H_L ∩ euclidBall3 0 (2 * δ_loc),
          ∀ ν₁ ∈ extNormalCone3 H_L x_p, euclidSqFin 3 ν₁ = 1 →
          ∀ ν₂ ∈ extNormalCone3 H_L x_p, euclidSqFin 3 ν₂ = 1 →
          ν₁ + ν₂ ≠ 0 →
          ∀ J₁ J₂ : KillJet4,
            (∀ s ∈ Ioc (0 : ℝ) (R₀ / 2),
              killJetL1Dist4 (J_L (x_p + s • ν₁)) J₁ ≤ (20 * K_lip) * s) →
            (∀ s ∈ Ioc (0 : ℝ) (R₀ / 2),
              killJetL1Dist4 (J_L (x_p + s • ν₂)) J₂ ≤ (20 * K_lip) * s) →
            J₁ = J₂ := by
      intro x_p hxp ν₁ hν₁ hν₁_sq ν₂ hν₂ hν₂_sq hne J₁ J₂ hbd₁ hbd₂
      have hν₁_norm : euclidNorm3 ν₁ = 1 := by rw [euclidNorm3_eq_sqrt, hν₁_sq, Real.sqrt_one]
      have hν₂_norm : euclidNorm3 ν₂ = 1 := by rw [euclidNorm3_eq_sqrt, hν₂_sq, Real.sqrt_one]
      have hdist_le : ∀ s ∈ Ioc (0 : ℝ) (R₀ / 2),
          killJetL1Dist4 J₁ J₂ ≤ (42 * K_lip) * s := by
        intro s hs
        have hseg_in : ∀ t ∈ Icc (0 : ℝ) 1,
            (x_p + s • ν₁) + t • ((x_p + s • ν₂) - (x_p + s • ν₁)) ∈
              euclidBall3 0 R₀ \ H_L := by
          intro t ht
          let w : Vec3 := (1 - t) • ν₁ + t • ν₂
          obtain ⟨hw_pos, hw_le1⟩ := non_antipodal_unit_segment_pos_norm3 hν₁_sq hν₂_sq hne ht
          let u : Vec3 := (euclidNorm3 w)⁻¹ • w
          have hw_cone : w ∈ extNormalCone3 H_L x_p :=
            extNormalCone3_add (extNormalCone3_smul hν₁ (sub_nonneg.mpr ht.2))
              (extNormalCone3_smul hν₂ ht.1)
          have hu_cone : u ∈ extNormalCone3 H_L x_p :=
            extNormalCone3_smul hw_cone (inv_nonneg.mpr hw_pos.le)
          have hu_sq : euclidSqFin 3 u = 1 := by
            have hw_ne : euclidNorm3 w ≠ 0 := ne_of_gt hw_pos
            change euclidSqFin 3 ((euclidNorm3 w)⁻¹ • w) = 1
            rw [euclidSq3_smul, ← sq_euclidNorm3']
            field_simp [hw_ne]
          have hrew : (x_p + s • ν₁) + t • ((x_p + s • ν₂) - (x_p + s • ν₁)) =
              x_p + (s * euclidNorm3 w) • u := by
            dsimp [u, w]
            rw [smul_smul, mul_assoc, mul_inv_cancel₀ (ne_of_gt hw_pos), mul_one]
            ext i; simp; ring
          rw [hrew]
          exact hray_mem hxp hu_cone hu_sq
            ⟨mul_pos hs.1 hw_pos,
             (mul_le_of_le_one_right hs.1.le hw_le1).trans hs.2⟩
        have hseg_lip := hJL_seg_lip hseg_in
        have hdiff_2s : euclidNorm3 ((x_p + s • ν₂) - (x_p + s • ν₁)) ≤ 2 * s := by
          have : (x_p + s • ν₂) - (x_p + s • ν₁) = s • ν₂ + (-s) • ν₁ := by ext i; simp; ring
          rw [this]
          have h1 := euclidNorm3_add_le (s • ν₂) ((-s) • ν₁)
          rw [euclidNorm3_smul, euclidNorm3_smul, abs_neg, abs_of_pos hs.1,
            hν₁_norm, hν₂_norm] at h1
          linarith only [h1]
        have hmid_le : killJetL1Dist4 (J_L (x_p + s • ν₂)) (J_L (x_p + s • ν₁)) ≤
            2 * K_lip * s :=
          hseg_lip.trans (by
            have hm := mul_le_mul_of_nonneg_left hdiff_2s hKlip_pos.le
            linarith only [hm])
        have ht1 := killJetL1Dist4_triangle J₁ (J_L (x_p + s • ν₁)) J₂
        have ht2 := killJetL1Dist4_triangle (J_L (x_p + s • ν₁)) (J_L (x_p + s • ν₂)) J₂
        have hc1 := killJetL1Dist4_comm J₁ (J_L (x_p + s • ν₁))
        have hc2 := killJetL1Dist4_comm (J_L (x_p + s • ν₁)) (J_L (x_p + s • ν₂))
        have hb1 := hbd₁ s hs
        have hb2 := hbd₂ s hs
        linarith only [ht1, ht2, hc1, hc2, hb1, hb2, hmid_le]
      apply (killJetL1Dist4_eq_zero_iff J₁ J₂).mp
      refine le_antisymm ?_ (killJetL1Dist4_nonneg J₁ J₂)
      by_contra hpos; push Not at hpos
      let s₀ : ℝ := min (R₀ / 2) (killJetL1Dist4 J₁ J₂ / (2 * (42 * K_lip)))
      have hs₀_pos : 0 < s₀ := lt_min (half_pos hR₀_pos) (by positivity)
      have hs₀_mem : s₀ ∈ Ioc (0 : ℝ) (R₀ / 2) := ⟨hs₀_pos, min_le_left _ _⟩
      have h1 := hdist_le s₀ hs₀_mem
      have h2 : s₀ ≤ killJetL1Dist4 J₁ J₂ / (2 * (42 * K_lip)) := min_le_right _ _
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 42 * K_lip)
      have halg : (42 * K_lip) * (killJetL1Dist4 J₁ J₂ / (2 * (42 * K_lip))) =
          killJetL1Dist4 J₁ J₂ / 2 := by
        field_simp [ne_of_gt hKlip_pos]
      rw [halg] at h3
      linarith only [h1, h3, hpos]
    intro x_p hxp hnot_line ν₁ hν₁ hν₁_sq ν₂ hν₂ hν₂_sq J₁ J₂ hbd₁ hbd₂
    by_cases hne : ν₁ + ν₂ ≠ 0
    · exact hnon_antipodal x_p hxp ν₁ hν₁ hν₁_sq ν₂ hν₂ hν₂_sq hne J₁ J₂ hbd₁ hbd₂
    · push Not at hne
      have hν₂_eq : ν₂ = -ν₁ := eq_neg_of_add_eq_zero_right hne
      have hnν₁ : -ν₁ ∈ extNormalCone3 H_L x_p := hν₂_eq ▸ hν₂
      obtain ⟨ν₃, hν₃, hν₃_sq, hne13, hne23⟩ :=
        exists_third_unit_normal_of_not_isLineCone3
          (fun {α} h {t} ht => extNormalCone3_smul h ht) hν₁ hnν₁ hν₁_sq hnot_line
      obtain ⟨J₃, _, hbd₃⟩ := hray_limit_exists x_p hxp ν₃ hν₃ hν₃_sq
      have h13 := hnon_antipodal x_p hxp ν₁ hν₁ hν₁_sq ν₃ hν₃ hν₃_sq hne13 J₁ J₃ hbd₁ hbd₃
      have h23 := hnon_antipodal x_p hxp ν₂ hν₂ hν₂_sq ν₃ hν₃ hν₃_sq
        (by rwa [hν₂_eq]) J₂ J₃ hbd₂ hbd₃
      exact h13.trans h23.symm
  -- Define `J_loc p` for `p ∈ S_nonline_loc` by choosing any unit `ν ∈ extNormalCone3 H_L (e_chart.symm p)`
  let S_nonline_loc : Set Vec3 :=
    {p ∈ frontier H ∩ V_loc | ¬ IsLineCone3 (extNormalCone3 H p)}
  have hex_J_loc : ∀ p : Vec3, ∃ J_p : KillJet4,
      p ∈ frontier H ∩ V_loc →
      ¬ IsLineCone3 (extNormalCone3 H p) →
      ∀ ν ∈ extNormalCone3 H_L (e_chart.symm p), euclidSqFin 3 ν = 1 →
        Tendsto (fun s : ℝ => J_L (e_chart.symm p + s • ν)) (𝓝[>] 0) (𝓝 J_p) ∧
        ∀ s ∈ Ioc (0 : ℝ) (R₀ / 2),
          killJetL1Dist4 (J_L (e_chart.symm p + s • ν)) J_p ≤ (20 * K_lip) * s := by
    intro p
    by_cases hp : p ∈ frontier H ∩ V_loc ∧ ¬ IsLineCone3 (extNormalCone3 H p)
    · let x_p : Vec3 := e_chart.symm p
      have hφ_xp : φ_L x_p = p := e_chart.apply_symm_apply p
      have hxp_Bδ : x_p ∈ euclidBall3 0 δ_loc := by
        have hpV := hp.1.2
        rw [hV_loc_eq_pre] at hpV; exact hpV
      have hxp_norm := (mem_euclidBall3_iff_norm hδ_loc_pos).mp hxp_Bδ
      simp only [sub_zero] at hxp_norm
      have hxp_2δ : x_p ∈ frontier H_L ∩ euclidBall3 0 (2 * δ_loc) :=
        ⟨(hfr_iff x_p).mpr (by change φ_L x_p ∈ frontier H; rw [hφ_xp]; exact hp.1.1),
         (mem_euclidBall3_iff_norm (by positivity)).mpr
           (by simp only [sub_zero]; linarith only [hxp_norm, hδ_loc_pos])⟩
      have hxp_r2 : x_p ∈ frontier H_L ∩ euclidBall3 0 (r₀ / 2) :=
        ⟨hxp_2δ.1, (mem_euclidBall3_iff_norm (by positivity)).mpr
          (by simp only [sub_zero]; linarith only [hxp_norm, h4δ_le_R₀, h4R₀_lt, hR₀_pos])⟩
      have hnot_line_L : ¬ IsLineCone3 (extNormalCone3 H_L x_p) := by
        intro hline
        apply hp.2
        rw [← hφ_xp]
        exact (isLineCone3_linearChart_iff hL x_p).mpr hline
      obtain ⟨ν₀, hν₀, hν₀_sq⟩ := hfed2 x_p hxp_r2
      obtain ⟨J₀, hJ₀_lim, hJ₀_bd⟩ := hray_limit_exists x_p hxp_2δ ν₀ hν₀ hν₀_sq
      refine ⟨J₀, fun _ _ ν hν hν_sq => ?_⟩
      obtain ⟨J_ν, hJν_lim, hJν_bd⟩ := hray_limit_exists x_p hxp_2δ ν hν hν_sq
      have heq := hray_indep x_p hxp_2δ hnot_line_L ν hν hν_sq ν₀ hν₀ hν₀_sq J_ν J₀ hJν_bd hJ₀_bd
      rw [← heq]
      exact ⟨hJν_lim, hJν_bd⟩
    · exact ⟨0, fun h1 h2 => False.elim (hp ⟨h1, h2⟩)⟩
  choose J_loc hJ_loc_ray using hex_J_loc
  -- Filter convergence `Tendsto (killingJetSlice3 S Z) (𝓝[V_loc \ H] p) (𝓝 (J_loc p))`
  have hJ_loc_tendsto :
      ∀ p ∈ frontier H ∩ V_loc, ¬ IsLineCone3 (extNormalCone3 H p) →
        Tendsto (killingJetSlice3 S Z) (𝓝[V_loc \ H] p) (𝓝 (J_loc p)) := by
    intro p hp hnot_line
    rw [tendsto_killJet4_iff_l1Dist]
    let x_p : Vec3 := e_chart.symm p
    have hφ_xp : φ_L x_p = p := e_chart.apply_symm_apply p
    have hxp_Bδ : x_p ∈ euclidBall3 0 δ_loc := by
      have hpV := hp.2; rw [hV_loc_eq_pre] at hpV; exact hpV
    have hxp_norm := (mem_euclidBall3_iff_norm hδ_loc_pos).mp hxp_Bδ
    simp only [sub_zero] at hxp_norm
    have hxp_HL : x_p ∈ H_L := by
      rw [← hHL_closed.closure_eq]
      exact ((hfr_iff x_p).mpr (by change φ_L x_p ∈ frontier H; rw [hφ_xp]; exact hp.1)).1
    have hxp_r2 : x_p ∈ frontier H_L ∩ euclidBall3 0 (r₀ / 2) :=
      ⟨(hfr_iff x_p).mpr (by change φ_L x_p ∈ frontier H; rw [hφ_xp]; exact hp.1),
       (mem_euclidBall3_iff_norm (by positivity)).mpr
         (by simp only [sub_zero]; linarith only [hxp_norm, h4δ_le_R₀, h4R₀_lt, hR₀_pos])⟩
    -- Reduce via `e_chart` homeomorphism to `x → x_p` in `euclidBall3 0 δ_loc \ H_L`
    suffices hchart_lim :
        Tendsto (fun x => killJetL1Dist4 (J_L x) (J_loc p))
          (𝓝[euclidBall3 0 δ_loc \ H_L] x_p) (𝓝 0) by
      have hmaps : MapsTo e_chart.symm (V_loc \ H) (euclidBall3 0 δ_loc \ H_L) := by
        intro q ⟨hqV, hqnotH⟩
        rw [hV_loc_eq_pre] at hqV
        refine ⟨hqV, fun hHL => hqnotH ?_⟩
        have : e_chart (e_chart.symm q) ∈ H := hHL
        rwa [e_chart.apply_symm_apply q] at this
      have hnhds : Tendsto e_chart.symm (𝓝[V_loc \ H] p)
          (𝓝[euclidBall3 0 δ_loc \ H_L] x_p) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (e_chart.symm.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun q hq => hmaps hq)
      have hcomp := hchart_lim.comp hnhds
      refine hcomp.congr' (eventually_nhdsWithin_of_forall fun q _ => ?_)
      show killJetL1Dist4 (J_L (e_chart.symm q)) (J_loc p) =
        killJetL1Dist4 (killingJetSlice3 S Z q) (J_loc p)
      dsimp [J_L]
      rw [show φ_L (e_chart.symm q) = q from e_chart.apply_symm_apply q]
    by_contra hnot_t
    rw [Metric.tendsto_nhdsWithin_nhds] at hnot_t
    push Not at hnot_t
    obtain ⟨ε, hε_pos, hbad_all⟩ := hnot_t
    have hex_seq : ∀ k : ℕ, ∃ x_k ∈ euclidBall3 0 δ_loc \ H_L,
        dist x_k x_p < 1 / ((k : ℝ) + 1) ∧
        ε ≤ killJetL1Dist4 (J_L x_k) (J_loc p) := by
      intro k
      obtain ⟨x_k, hxk_mem, hxk_dist, hxk_ge⟩ :=
        hbad_all (1 / ((k : ℝ) + 1)) (by positivity)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (killJetL1Dist4_nonneg _ _)] at hxk_ge
      exact ⟨x_k, hxk_mem, hxk_dist, hxk_ge⟩
    choose x_seq hx_mem hx_dist hx_ge_ε using hex_seq
    have hx_lim : Tendsto x_seq atTop (𝓝 x_p) := by
      rw [Metric.tendsto_atTop]
      intro η_d hη_d
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / η_d)
      refine ⟨N, fun k hk => (hx_dist k).trans ?_⟩
      have hN_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hN_pos]
      have hk_ge : (N : ℝ) ≤ k := Nat.cast_le.mpr hk
      have h1 := (div_lt_iff₀ hη_d).mp hN
      nlinarith only [h1, hk_ge, hη_d]
    have hproj_all : ∀ k : ℕ, ∃ (p_k ν_k : Vec3) (d_k : ℝ),
        p_k ∈ H_L ∧ p_k ∈ frontier H_L ∧
        0 < d_k ∧ d_k ≤ euclidNorm3 (x_seq k - x_p) ∧
        euclidSqFin 3 ν_k = 1 ∧
        ν_k ∈ extNormalCone3 H_L p_k ∧
        x_seq k = p_k + d_k • ν_k := by
      intro k
      obtain ⟨p_k, ν_k, d_k, hpH, hpfr, hd_pos, hd_le, _, hν_sq, hν_c, hxeq⟩ :=
        frontier_and_unit_normal_of_nearest_proj3 hHL_closed hxp_HL (hx_mem k).2
      exact ⟨p_k, ν_k, d_k, hpH, hpfr, hd_pos, hd_le, hν_sq, hν_c, hxeq⟩
    choose p_seq ν_seq d_seq hp_HL hp_fr hd_pos hd_le_xp hν_sq hν_cone hx_decomp using hproj_all
    have hnorm_sub_lim0 : Tendsto (fun k => euclidNorm3 (x_seq k - x_p)) atTop (𝓝 0) := by
      have hc : Continuous (fun z : Vec3 => euclidNorm3 (z - x_p)) :=
        Real.continuous_sqrt.comp (contDiff_euclidSqFin_sub 3 x_p).continuous
      have h0 := (hc.tendsto x_p).comp hx_lim
      change Tendsto (fun k => euclidNorm3 (x_seq k - x_p)) atTop (𝓝 (euclidNorm3 (x_p - x_p))) at h0
      rwa [sub_self, (euclidNorm3_eq_zero_iff 0).mpr rfl] at h0
    have hd_lim0 : Tendsto d_seq atTop (𝓝 0) :=
      squeeze_zero (fun k => (hd_pos k).le) hd_le_xp hnorm_sub_lim0
    have hp_lim : Tendsto p_seq atTop (𝓝 x_p) := by
      rw [Metric.tendsto_atTop]
      intro η_d hη_d
      have h1 : Tendsto (fun k => euclidNorm3 (x_seq k - x_p) + d_seq k) atTop (𝓝 (0 + 0)) :=
        hnorm_sub_lim0.add hd_lim0
      rw [add_zero] at h1
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h1) η_d hη_d
      refine ⟨N, fun k hk => ?_⟩
      rw [dist_eq_norm]
      have hnorm_le := norm_pi_le_euclidNorm3 (p_seq k - x_p)
      have hνk_norm : euclidNorm3 (ν_seq k) = 1 := by
        rw [euclidNorm3_eq_sqrt, hν_sq k, Real.sqrt_one]
      have hpk_rew : p_seq k - x_p = (x_seq k - x_p) + (-d_seq k) • ν_seq k := by
        rw [hx_decomp k]; ext i; simp; ring
      have htri : euclidNorm3 (p_seq k - x_p) ≤ euclidNorm3 (x_seq k - x_p) + d_seq k := by
        rw [hpk_rew]
        have h_add := euclidNorm3_add_le (x_seq k - x_p) ((-d_seq k) • ν_seq k)
        rw [euclidNorm3_smul, abs_neg, abs_of_pos (hd_pos k), hνk_norm, mul_one] at h_add
        exact h_add
      have hNk := hN k hk
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (add_nonneg (euclidNorm3_nonneg _) (hd_pos k).le)] at hNk
      linarith only [hnorm_le, htri, hNk]
    -- Eventually `p_seq k ∈ frontier H_L ∩ euclidBall3 0 (2 * δ_loc)`
    have hp_ev_2δ : ∀ᶠ k in atTop, p_seq k ∈ frontier H_L ∩ euclidBall3 0 (2 * δ_loc) := by
      have hopen : IsOpen (euclidBall3 0 (2 * δ_loc)) := isOpen_euclidBall3 0 (2 * δ_loc)
      have hxp_in : x_p ∈ euclidBall3 0 (2 * δ_loc) :=
        (mem_euclidBall3_iff_norm (by positivity)).mpr
          (by simp only [sub_zero]; linarith only [hxp_norm, hδ_loc_pos])
      filter_upwards [hp_lim.eventually (hopen.mem_nhds hxp_in)] with k hk
      exact ⟨hp_fr k, hk⟩
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hp_ev_2δ
    let p_sh : ℕ → Vec3 := fun k => p_seq (k + N₀)
    let ν_sh : ℕ → Vec3 := fun k => ν_seq (k + N₀)
    let d_sh : ℕ → ℝ := fun k => d_seq (k + N₀)
    obtain ⟨ν_lim, φ_sub, hφ_mono, hν_lim_sq, hν_sub_lim⟩ :=
      exists_subseq_unit_vec3 (fun k => hν_sq (k + N₀))
    have hp_sh_lim : Tendsto p_sh atTop (𝓝 x_p) := hp_lim.comp (tendsto_add_atTop_nat N₀)
    have hp_sub_lim : Tendsto (p_sh ∘ φ_sub) atTop (𝓝 x_p) := hp_sh_lim.comp hφ_mono.tendsto_atTop
    have hd_sub_lim : Tendsto (d_sh ∘ φ_sub) atTop (𝓝 0) :=
      (hd_lim0.comp (tendsto_add_atTop_nat N₀)).comp hφ_mono.tendsto_atTop
    have hν_lim_cone : ν_lim ∈ extNormalCone3 H_L x_p := by
      refine hfed3 hxp_r2 (p_sh ∘ φ_sub) (ν_sh ∘ φ_sub) ν_lim (fun k => ?_) hp_sub_lim hν_sub_lim
      have hk2δ := hN₀ (φ_sub k + N₀) (Nat.le_add_left N₀ _)
      have hkn := (mem_euclidBall3_iff_norm (by positivity)).mp hk2δ.2
      simp only [sub_zero] at hkn
      refine ⟨⟨hk2δ.1, (mem_euclidBall3_iff_norm (by positivity)).mpr ?_⟩,
        hν_cone (φ_sub k + N₀)⟩
      change euclidNorm3 (p_seq (φ_sub k + N₀) - 0) < r₀ / 2
      simp only [sub_zero]
      linarith only [hkn, h4δ_le_R₀, h4R₀_lt, hR₀_pos]
    -- Pick fixed small step `τ > 0`
    let τ : ℝ := min (R₀ / 4) (ε / (4 * (22 * K_lip + 1)))
    have hτ_pos : 0 < τ := lt_min (by positivity) (by positivity)
    have hτ_mem : τ ∈ Ioc (0 : ℝ) (R₀ / 2) :=
      ⟨hτ_pos, (min_le_left _ _).trans (by linarith only [hR₀_pos])⟩
    have hxp_2δ : x_p ∈ frontier H_L ∩ euclidBall3 0 (2 * δ_loc) :=
      ⟨hxp_r2.1, (mem_euclidBall3_iff_norm (by positivity)).mpr
        (by simp only [sub_zero]; linarith only [hxp_norm, hδ_loc_pos])⟩
    have hJ_τ_Jp : killJetL1Dist4 (J_L (x_p + τ • ν_lim)) (J_loc p) ≤ (20 * K_lip) * τ :=
      ((hJ_loc_ray p hp hnot_line ν_lim hν_lim_cone hν_lim_sq).2) τ hτ_mem
    have hz_τ_in : x_p + τ • ν_lim ∈ euclidBall3 0 R₀ \ H_L :=
      hray_mem hxp_2δ hν_lim_cone hν_lim_sq hτ_mem
    have hz_sub_lim :
        Tendsto (fun k => (p_sh (φ_sub k)) + τ • (ν_sh (φ_sub k))) atTop
          (𝓝 (x_p + τ • ν_lim)) :=
      hp_sub_lim.add (hν_sub_lim.const_smul τ)
    have hJL_sub_lim :
        Tendsto (fun k => killJetL1Dist4 (J_L (p_sh (φ_sub k) + τ • ν_sh (φ_sub k)))
          (J_L (x_p + τ • ν_lim))) atTop (𝓝 0) :=
      tendsto_killJet4_iff_l1Dist.mp
        ((hJL_contAt _ hz_τ_in).tendsto.comp hz_sub_lim)
    have h1_ev : ∀ᶠ k in atTop, d_sh (φ_sub k) < τ :=
      hd_sub_lim.eventually (gt_mem_nhds hτ_pos)
    have h2_ev : ∀ᶠ k in atTop,
        killJetL1Dist4 (J_L (p_sh (φ_sub k) + τ • ν_sh (φ_sub k)))
          (J_L (x_p + τ • ν_lim)) < ε / 4 := by
      filter_upwards [(Metric.tendsto_nhds.mp hJL_sub_lim) (ε / 4) (by positivity)] with k hk
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (killJetL1Dist4_nonneg _ _)] at hk
    obtain ⟨k₀, hk₀_d, hk₀_mid⟩ := (h1_ev.and h2_ev).exists
    let idx : ℕ := φ_sub k₀ + N₀
    have hidx_2δ : p_seq idx ∈ frontier H_L ∩ euclidBall3 0 (2 * δ_loc) :=
      hN₀ idx (Nat.le_add_left N₀ _)
    have hd_lt_τ : d_seq idx < τ := hk₀_d
    have hseg_ray : ∀ t ∈ Icc (0 : ℝ) 1,
        (p_seq idx + d_seq idx • ν_seq idx) +
          t • ((p_seq idx + τ • ν_seq idx) - (p_seq idx + d_seq idx • ν_seq idx)) ∈
          euclidBall3 0 R₀ \ H_L := by
      intro t ht
      have hrew :
          (p_seq idx + d_seq idx • ν_seq idx) +
            t • ((p_seq idx + τ • ν_seq idx) - (p_seq idx + d_seq idx • ν_seq idx)) =
          p_seq idx + ((1 - t) * d_seq idx + t * τ) • ν_seq idx := by
        ext i; simp; ring
      rw [hrew]
      refine hray_mem hidx_2δ (hν_cone idx) (hν_sq idx) ⟨?_, ?_⟩
      · have h_1 : 0 ≤ (1 - t) * d_seq idx := mul_nonneg (sub_nonneg.mpr ht.2) (hd_pos idx).le
        have h_2 : 0 ≤ t * τ := mul_nonneg ht.1 hτ_pos.le
        rcases eq_or_lt_of_le ht.1 with rfl | ht_p
        · simpa using hd_pos idx
        · have : 0 < t * τ := mul_pos ht_p hτ_pos
          linarith only [h_1, this]
      · have h_1 : (1 - t) * d_seq idx ≤ (1 - t) * τ :=
          mul_le_mul_of_nonneg_left hd_lt_τ.le (sub_nonneg.mpr ht.2)
        linarith only [h_1, hτ_mem.2]
    have hray_diff := hJL_seg_lip hseg_ray
    rw [← hx_decomp idx] at hray_diff
    have hν_idx_norm : euclidNorm3 (ν_seq idx) = 1 := by
      rw [euclidNorm3_eq_sqrt, hν_sq idx, Real.sqrt_one]
    have hdiff_τ : euclidNorm3 ((p_seq idx + τ • ν_seq idx) - x_seq idx) ≤ τ := by
      rw [hx_decomp idx]
      have : (p_seq idx + τ • ν_seq idx) - (p_seq idx + d_seq idx • ν_seq idx) =
          (τ - d_seq idx) • ν_seq idx := by ext i; simp; ring
      rw [this, euclidNorm3_smul, hν_idx_norm, mul_one, abs_of_pos (sub_pos.mpr hd_lt_τ)]
      linarith only [hd_pos idx]
    have hstep1_raw : killJetL1Dist4 (J_L (p_seq idx + τ • ν_seq idx)) (J_L (x_seq idx)) ≤
        K_lip * τ :=
      hray_diff.trans (mul_le_mul_of_nonneg_left hdiff_τ hKlip_pos.le)
    have hstep1 : killJetL1Dist4 (J_L (x_seq idx)) (J_L (p_seq idx + τ • ν_seq idx)) ≤
        K_lip * τ := by
      rwa [killJetL1Dist4_comm]
    have ht_a := killJetL1Dist4_triangle (J_L (x_seq idx))
      (J_L (p_seq idx + τ • ν_seq idx)) (J_loc p)
    have ht_b := killJetL1Dist4_triangle (J_L (p_seq idx + τ • ν_seq idx))
      (J_L (x_p + τ • ν_lim)) (J_loc p)
    have hτ_le_ε : (21 * K_lip) * τ < ε / 2 := by
      have h1 : τ ≤ ε / (4 * (22 * K_lip + 1)) := min_le_right _ _
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 21 * K_lip)
      have h3 : (21 * K_lip) * (ε / (4 * (22 * K_lip + 1))) <
          (22 * K_lip + 1) * (ε / (4 * (22 * K_lip + 1))) :=
        mul_lt_mul_of_pos_right (by linarith only [hKlip_pos]) (by positivity)
      have halg : (22 * K_lip + 1) * (ε / (4 * (22 * K_lip + 1))) = ε / 4 := by
        field_simp [show (22 * K_lip + 1 : ℝ) ≠ 0 by positivity]
      linarith only [h2, h3, halg, hε_pos]
    have hge := hx_ge_ε idx
    change killJetL1Dist4 (J_L (p_seq idx + τ • ν_seq idx)) (J_L (x_p + τ • ν_lim)) < ε / 4 at hk₀_mid
    change killJetL1Dist4 (J_L (x_p + τ • ν_lim)) (J_loc p) ≤ (20 * K_lip) * τ at hJ_τ_Jp
    linarith only [hge, ht_a, ht_b, hstep1, hk₀_mid, hJ_τ_Jp, hτ_le_ε, hε_pos]
  -- Continuity of `J_loc` on `S_nonline_loc`
  have hJ_loc_cont : ContinuousOn J_loc S_nonline_loc := by
    intro p hp_S
    rw [ContinuousWithinAt, tendsto_killJet4_iff_l1Dist]
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp
        (tendsto_killJet4_iff_l1Dist.mp (hJ_loc_tendsto p hp_S.1 hp_S.2))
        (ε / 2) (half_pos hε)
    refine ⟨δ₁ / 2, half_pos hδ₁_pos, fun q hq_S hqp_dist => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (killJetL1Dist4_nonneg _ _)]
    have hne_bot : (𝓝[V_loc \ H] q).NeBot :=
      nhdsWithin_sdiff_neBot_of_mem_frontier hV_loc_open hq_S.1
    have hq_lim := tendsto_killJet4_iff_l1Dist.mp (hJ_loc_tendsto q hq_S.1 hq_S.2)
    have hev1 : ∀ᶠ z in 𝓝[V_loc \ H] q,
        killJetL1Dist4 (killingJetSlice3 S Z z) (J_loc q) < ε / 2 := by
      filter_upwards [(Metric.tendsto_nhds.mp hq_lim) (ε / 2) (half_pos hε)] with z hz
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (killJetL1Dist4_nonneg _ _)] at hz
    have hev2 : ∀ᶠ z in 𝓝[V_loc \ H] q, dist z q < δ₁ / 2 :=
      eventually_nhds_iff.mpr ⟨Metric.ball q (δ₁ / 2), fun _ hz => hz,
        Metric.isOpen_ball, Metric.mem_ball_self (half_pos hδ₁_pos)⟩ |>.filter_mono
        nhdsWithin_le_nhds
    have hev3 : ∀ᶠ z in 𝓝[V_loc \ H] q, z ∈ V_loc \ H := self_mem_nhdsWithin
    obtain ⟨z, ⟨hz_q, hz_dist⟩, hz_VH⟩ := ((hev1.and hev2).and hev3).exists
    have hzp_dist : dist z p < δ₁ := by
      have htri := dist_triangle z q p
      linarith only [htri, hz_dist, hqp_dist]
    have hz_p := hδ₁_sub hz_VH hzp_dist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (killJetL1Dist4_nonneg _ _)] at hz_p
    have htri_J := killJetL1Dist4_triangle (J_loc q) (killingJetSlice3 S Z z) (J_loc p)
    have hcomm_J := killJetL1Dist4_comm (J_loc q) (killingJetSlice3 S Z z)
    linarith only [htri_J, hcomm_J, hz_q, hz_p]
  -- Assemble all conclusions of `maximal_ext_local_jet_bounds_and_limit`
  refine ⟨V_loc, C_loc, c_loc, J_loc, hV_loc_open, hq₀_Vloc, hV_loc_erg, hV_loc_sdiff,
    hCloc_ge1, hc_loc_pos, hc_loc_le1,
    fun q ⟨hqV, hqnotH⟩ => ?_,
    fun p ⟨hp_fr, hpV⟩ α hα => ?_,
    hJ_loc_cont,
    fun p hp hnot_line => ?_⟩
  · rcases hqV with ⟨x, hxB, rfl⟩
    have hxR₀ : x ∈ euclidBall3 0 R₀ \ H_L := by
      refine ⟨(mem_euclidBall3_iff_norm hR₀_pos).mpr ?_, hqnotH⟩
      have hn := (mem_euclidBall3_iff_norm hδ_loc_pos).mp hxB
      linarith only [hn, h4δ_le_R₀, hδ_loc_pos]
    have hb := hbounds_R₀ x hxR₀
    exact ⟨hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1,
      hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2⟩
  · rcases hpV with ⟨x_p, hxp_Bδ, rfl⟩
    have hxp_2δ : x_p ∈ frontier H_L ∩ euclidBall3 0 (2 * δ_loc) := by
      have hn := (mem_euclidBall3_iff_norm hδ_loc_pos).mp hxp_Bδ
      exact ⟨(hfr_iff x_p).mpr (by change φ_L x_p ∈ frontier H; exact hp_fr),
        (mem_euclidBall3_iff_norm (by positivity)).mpr (by linarith only [hn, hδ_loc_pos])⟩
    exact hspacelike_2δ x_p hxp_2δ α hα
  · have hJ_lim := hJ_loc_tendsto p hp hnot_line
    let Z_p : Vec4 := vecFromKillJet4 S.g (spacetimePoint4 0 p) (J_loc p)
    have hp_Ω : spacetimePoint4 0 p ∈ stationaryCylinder4 S.Ω₃ :=
      (mem_stationaryCylinder4_spacetimePoint4 S.Ω₃ 0 p).mpr (S.Q_sub_Ω₃ (hV_loc_erg hp.2).1)
    have hUΩ_open := isOpen_stationaryCylinder4 S.isOpen_Ω₃
    have hdet_p : (S.g (spacetimePoint4 0 p)).det ≠ 0 :=
      ne_of_lt (S.vacuum.lorentzian _ hp_Ω).det_neg
    -- `Z(0, q) → Z_p` as `q → p` in `V_loc \ H`
    have hZ_lim : Tendsto (fun q => Z (spacetimePoint4 0 q)) (𝓝[V_loc \ H] p) (𝓝 Z_p) := by
      rw [tendsto_pi_nhds]
      intro μ
      have hgi_lim : ∀ ν : Fin 4,
          Tendsto (fun q => (S.g (spacetimePoint4 0 q))⁻¹ μ ν) (𝓝[V_loc \ H] p)
            (𝓝 ((S.g (spacetimePoint4 0 p))⁻¹ μ ν)) := fun ν => by
        have hca : ContinuousAt (fun y => (S.g y)⁻¹ μ ν) (spacetimePoint4 0 p) :=
          (contDiffAt_matrix_inv_entry4
            (fun a b => (S.vacuum.smooth a b).contDiffAt (hUΩ_open.mem_nhds hp_Ω))
            hdet_p μ ν).continuousAt
        have hpt_ca : ContinuousAt (spacetimePoint4 0) p :=
          (contDiff_spacetimePoint4.continuous.comp
            (continuous_const.prodMk continuous_id)).continuousAt
        exact (hca.tendsto.comp hpt_ca.tendsto).mono_left nhdsWithin_le_nhds
      have hJ1_lim : ∀ ν : Fin 4,
          Tendsto (fun q => (killingJetSlice3 S Z q).1 ν) (𝓝[V_loc \ H] p)
            (𝓝 ((J_loc p).1 ν)) := fun ν =>
        ((continuous_apply ν).comp continuous_fst).continuousAt.tendsto.comp hJ_lim
      have hsum_lim :
          Tendsto (fun q => ∑ ν : Fin 4,
            (S.g (spacetimePoint4 0 q))⁻¹ μ ν * (killingJetSlice3 S Z q).1 ν)
            (𝓝[V_loc \ H] p) (𝓝 (Z_p μ)) := by
        dsimp [Z_p, vecFromKillJet4]
        exact tendsto_finsetSum univ fun ν _ => (hgi_lim ν).mul (hJ1_lim ν)
      refine hsum_lim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with q hq
      have hq_W : q ∈ extDomain3 S P H := (by rwa [hV_loc_sdiff] at hq : _ ∈ V_loc ∩ _).2
      have hq_Ω : spacetimePoint4 0 q ∈ stationaryCylinder4 S.Ω₃ :=
        (mem_stationaryCylinder4_spacetimePoint4 S.Ω₃ 0 q).mpr (S.Q_sub_Ω₃ (hadm.W_sub_Q hq_W))
      have hdet_q : IsUnit (S.g (spacetimePoint4 0 q)).det :=
        isUnit_iff_ne_zero.mpr (ne_of_lt (S.vacuum.lorentzian _ hq_Ω).det_neg)
      exact congr_fun (vecFromKillJet4_killingJet4 S.g Z hdet_q) μ
    -- `quadForm3 (quotientMetric3 S p) (spatialProj4 Z_p) ≤ -c_loc ^ 2`
    have hZ3_lim :
        Tendsto (fun q => spatialProj4 (Z (spacetimePoint4 0 q))) (𝓝[V_loc \ H] p)
          (𝓝 (spatialProj4 Z_p)) := by
      rw [tendsto_pi_nhds] at hZ_lim ⊢
      exact fun i => hZ_lim i.succ
    have hquad_lim :
        Tendsto (fun q => quadForm3 (quotientMetric3 S q)
          (spatialProj4 (Z (spacetimePoint4 0 q)))) (𝓝[V_loc \ H] p)
          (𝓝 (quadForm3 (quotientMetric3 S p) (spatialProj4 Z_p))) := by
      unfold quadForm3 bilinForm3
      refine tendsto_finsetSum univ fun i _ => tendsto_finsetSum univ fun j _ => ?_
      have hh_ca : ContinuousAt (fun q => quotientMetric3 S q i j) p :=
        (contDiffOn_quotientMetric3 S i j).continuousOn.continuousAt
          (S.isOpen_Ω₃.mem_nhds (S.Q_sub_Ω₃ (hV_loc_erg hp.2).1))
      rw [tendsto_pi_nhds] at hZ3_lim
      exact ((hZ3_lim i).mul (hh_ca.tendsto.mono_left nhdsWithin_le_nhds)).mul (hZ3_lim j)
    have hne_p : (𝓝[V_loc \ H] p).NeBot :=
      nhdsWithin_sdiff_neBot_of_mem_frontier hV_loc_open hp
    have hquad_le : quadForm3 (quotientMetric3 S p) (spatialProj4 Z_p) ≤ -(c_loc ^ 2) := by
      refine le_of_tendsto hquad_lim ?_
      filter_upwards [self_mem_nhdsWithin] with q hq
      have hq_W : q ∈ extDomain3 S P H := (by rwa [hV_loc_sdiff] at hq : _ ∈ V_loc ∩ _).2
      have hq_Wp : q ∈ extDomain3 S P H ∩ S.openErgoregion3 := ⟨hq_W, hV_loc_erg hq.1⟩
      have hq_quad : quadForm3 (quotientMetric3 S q)
          (spatialProj4 (Z (spacetimePoint4 0 q))) = -(ρ q) ^ 2 :=
        (hρ_props q hq_Wp).2.1
      rw [hq_quad]
      rcases hq.1 with ⟨x, hxB, rfl⟩
      have hxR₀ : x ∈ euclidBall3 0 R₀ \ H_L := by
        refine ⟨(mem_euclidBall3_iff_norm hR₀_pos).mpr ?_, hq.2⟩
        have hn := (mem_euclidBall3_iff_norm hδ_loc_pos).mp hxB
        linarith only [hn, h4δ_le_R₀, hδ_loc_pos]
      have hρ_lo : c_loc ≤ ρ (e_chart x) := (hbounds_R₀ x hxR₀).2.2.2.2.2.2.2.1
      have hsq : c_loc ^ 2 ≤ (ρ (e_chart x)) ^ 2 :=
        sq_le_sq' (by linarith only [hc_loc_pos, hρ_lo]) hρ_lo
      linarith only [hsq]
    -- `euclidDot3 α (spatialProj4 Z_p) = 0` for all `α ∈ extNormalCone3 H p`
    let x_p : Vec3 := e_chart.symm p
    have hφ_xp : φ_L x_p = p := e_chart.apply_symm_apply p
    have hxp_Bδ : x_p ∈ euclidBall3 0 δ_loc := by
      have hpV := hp.2; rw [hV_loc_eq_pre] at hpV; exact hpV
    have hxp_norm := (mem_euclidBall3_iff_norm hδ_loc_pos).mp hxp_Bδ
    simp only [sub_zero] at hxp_norm
    have hxp_2δ : x_p ∈ frontier H_L ∩ euclidBall3 0 (2 * δ_loc) :=
      ⟨(hfr_iff x_p).mpr (by change φ_L x_p ∈ frontier H; rw [hφ_xp]; exact hp.1),
       (mem_euclidBall3_iff_norm (by positivity)).mpr
         (by simp only [sub_zero]; linarith only [hxp_norm, hδ_loc_pos])⟩
    have horth_Zp : ∀ α ∈ extNormalCone3 H p, euclidDot3 α (spatialProj4 Z_p) = 0 := by
      intro α hα
      by_cases hα0 : α = 0
      · subst hα0; unfold euclidDot3; simp
      · let β : Vec3 := L.transpose.mulVec α
        have hβ_cone : β ∈ extNormalCone3 H_L x_p :=
          (mem_extNormalCone3_linearChart_iff hL).mp
            (by change α ∈ extNormalCone3 H (φ_L x_p); rwa [hφ_xp])
        have hβ_ne : β ≠ 0 := by
          intro h0; apply hα0
          have := congr_arg (L⁻¹).transpose.mulVec h0
          rwa [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv L hL,
            Matrix.transpose_one, Matrix.one_mulVec, Matrix.mulVec_zero] at this
        have hβ_pos : 0 < euclidNorm3 β :=
          lt_of_le_of_ne (euclidNorm3_nonneg β) fun h0 =>
            hβ_ne ((euclidNorm3_eq_zero_iff β).mp h0.symm)
        let ν : Vec3 := (euclidNorm3 β)⁻¹ • β
        have hν_cone : ν ∈ extNormalCone3 H_L x_p :=
          extNormalCone3_smul hβ_cone (inv_nonneg.mpr hβ_pos.le)
        have hν_sq : euclidSqFin 3 ν = 1 := by
          dsimp [ν]; rw [euclidSq3_smul, ← sq_euclidNorm3']; field_simp [ne_of_gt hβ_pos]
        obtain ⟨V_xp, hdot_ν, hV_seq_lim⟩ := htang_V_2δ x_p hxp_2δ ν hν_cone hν_sq
        -- Sequence `z_k = x_p + s_k • ν ∈ euclidBall3 (x_p + R₀ • ν) R₀ ∩ (euclidBall3 0 δ_loc \ H_L)`
        let s_step : ℝ := min (R₀ / 2) ((δ_loc - euclidNorm3 x_p) / 2)
        have hs_step_pos : 0 < s_step :=
          lt_min (half_pos hR₀_pos) (half_pos (sub_pos.mpr hxp_norm))
        let z_seq : ℕ → Vec3 := fun k => x_p + (s_step / ((k : ℝ) + 2)) • ν
        have hν_norm : euclidNorm3 ν = 1 := by rw [euclidNorm3_eq_sqrt, hν_sq, Real.sqrt_one]
        have hz_in_ballR : ∀ k : ℕ, z_seq k ∈ euclidBall3 (x_p + R₀ • ν) R₀ := by
          intro k
          rw [mem_euclidBall3_iff_norm hR₀_pos]
          have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have hk2_ge1 : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith only [hk_nn]
          have hsk_pos : 0 < s_step / ((k : ℝ) + 2) := by positivity
          have hsk_lt : s_step / ((k : ℝ) + 2) < R₀ := by
            have h1 : s_step / ((k : ℝ) + 2) ≤ s_step :=
              div_le_self hs_step_pos.le hk2_ge1
            have h2 : s_step ≤ R₀ / 2 := min_le_left _ _
            linarith only [h1, h2, hR₀_pos]
          have hrew : z_seq k - (x_p + R₀ • ν) = (s_step / ((k : ℝ) + 2) - R₀) • ν := by
            dsimp [z_seq]; ext i; simp; ring
          rw [hrew, euclidNorm3_smul, hν_norm, mul_one, abs_of_neg (sub_neg.mpr hsk_lt)]
          linarith only [hsk_pos]
        have hz_in_VH : ∀ k : ℕ, φ_L (z_seq k) ∈ V_loc \ H := by
          intro k
          have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have hk2_ge1 : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith only [hk_nn]
          have hsk_pos : 0 < s_step / ((k : ℝ) + 2) := by positivity
          have hsk_le : s_step / ((k : ℝ) + 2) ≤ s_step :=
            div_le_self hs_step_pos.le hk2_ge1
          have hsk_mem : s_step / ((k : ℝ) + 2) ∈ Ioc (0 : ℝ) (R₀ / 2) :=
            ⟨hsk_pos, hsk_le.trans (min_le_left _ _)⟩
          have hnotH := (hray_mem hxp_2δ hν_cone hν_sq hsk_mem).2
          have hz_Bδ : z_seq k ∈ euclidBall3 0 δ_loc := by
            rw [mem_euclidBall3_iff_norm hδ_loc_pos]; simp only [sub_zero]
            have h1 := euclidNorm3_add_le x_p ((s_step / ((k : ℝ) + 2)) • ν)
            rw [euclidNorm3_smul, abs_of_pos hsk_pos, hν_norm, mul_one] at h1
            have h2 : s_step ≤ (δ_loc - euclidNorm3 x_p) / 2 := min_le_right _ _
            linarith only [h1, hsk_le, h2, hxp_norm]
          exact ⟨⟨z_seq k, hz_Bδ, rfl⟩, hnotH⟩
        have hz_lim : Tendsto z_seq atTop (𝓝 x_p) := by
          have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 2)) atTop atTop :=
            tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
          have h2 : Tendsto (fun k : ℕ => s_step / ((k : ℝ) + 2)) atTop (𝓝 0) := by
            simpa [div_eq_mul_inv] using tendsto_const_nhds.mul h1.inv_tendsto_atTop
          simpa [z_seq] using tendsto_const_nhds.add (h2.smul_const ν)
        have hφz_lim : Tendsto (fun k => φ_L (z_seq k)) atTop (𝓝 p) := by
          have h0 := (e_chart.continuous.tendsto x_p).comp hz_lim
          change Tendsto (fun k => φ_L (z_seq k)) atTop (𝓝 (φ_L x_p)) at h0
          rwa [hφ_xp] at h0
        have hφz_nhdsW : Tendsto (fun k => φ_L (z_seq k)) atTop (𝓝[V_loc \ H] p) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφz_lim
            (Eventually.of_forall hz_in_VH)
        have hV_lim1 := hV_seq_lim z_seq hz_in_ballR hz_lim
        have hρ_lim_p : Tendsto (fun k => ρ (φ_L (z_seq k))) atTop
            (𝓝 (Real.sqrt (-quadForm3 (quotientMetric3 S p) (spatialProj4 Z_p)))) := by
          have h1 := (Real.continuous_sqrt.tendsto _).comp (hquad_lim.neg.comp hφz_nhdsW)
          refine h1.congr fun k => ?_
          have hqk := hz_in_VH k
          have hqW : φ_L (z_seq k) ∈ extDomain3 S P H :=
            (by rwa [hV_loc_sdiff] at hqk : _ ∈ V_loc ∩ _).2
          have hquad_k := (hρ_props _ ⟨hqW, hV_loc_erg hqk.1⟩).2.1
          dsimp only [Function.comp]
          rw [hquad_k, neg_neg, Real.sqrt_sq (hρ_props _ ⟨hqW, hV_loc_erg hqk.1⟩).1.le]
        let ρ_p : ℝ := Real.sqrt (-quadForm3 (quotientMetric3 S p) (spatialProj4 Z_p))
        have hZp_eq : spatialProj4 Z_p = ρ_p • (L.mulVec V_xp) := by
          have hprod_lim :
              Tendsto (fun k => ρ (φ_L (z_seq k)) •
                ((ρ (φ_L (z_seq k)))⁻¹ • spatialProj4 (Z (spacetimePoint4 0 (φ_L (z_seq k))))))
                atTop (𝓝 (ρ_p • (L.mulVec V_xp))) :=
            hρ_lim_p.smul hV_lim1
          have hprod_eq :
              Tendsto (fun k => spatialProj4 (Z (spacetimePoint4 0 (φ_L (z_seq k)))))
                atTop (𝓝 (ρ_p • (L.mulVec V_xp))) := by
            refine hprod_lim.congr fun k => ?_
            have hqk := hz_in_VH k
            have hqW : φ_L (z_seq k) ∈ extDomain3 S P H :=
              (by rwa [hV_loc_sdiff] at hqk : _ ∈ V_loc ∩ _).2
            have hpos := (hρ_props _ ⟨hqW, hV_loc_erg hqk.1⟩).1
            rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hpos), one_smul]
          exact tendsto_nhds_unique (hZ3_lim.comp hφz_nhdsW) hprod_eq
        rw [hZp_eq]
        have hdot_LV : euclidDot3 α (L.mulVec V_xp) = (euclidNorm3 β) * euclidDot3 ν V_xp := by
          have h1 : euclidDot3 α (L.mulVec V_xp) = euclidDot3 β V_xp := by
            dsimp [β]; unfold euclidDot3 Matrix.mulVec dotProduct
            simp only [Matrix.transpose_apply, Fin.sum_univ_three]; ring
          have hβ_eq : β = (euclidNorm3 β) • ν := by
            dsimp [ν]; rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hβ_pos), one_smul]
          rw [h1]
          conv_lhs => rw [hβ_eq]
          unfold euclidDot3; simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
        have hlin : euclidDot3 α (ρ_p • (L.mulVec V_xp)) = ρ_p * euclidDot3 α (L.mulVec V_xp) := by
          unfold euclidDot3; simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
        rw [hlin, hdot_LV, hdot_ν, mul_zero, mul_zero]
    -- Local Killing jet uniqueness `(4.36)`
    refine ⟨hJ_lim, hZ_lim, hquad_le, horth_Zp,
      fun W_ext Z_ext hW_open hp_Wext hW_sub_Ω hZext_kill hZext_stat hZext_jet => ?_⟩
    let W_ext_L : Set Vec3 := {x : Vec3 | φ_L x ∈ W_ext}
    have hWextL_open : IsOpen W_ext_L := hW_open.preimage e_chart.continuous
    have hxp_WextL : x_p ∈ W_ext_L := by show φ_L x_p ∈ W_ext; rwa [hφ_xp]
    obtain ⟨r_w, hr_w_pos, hr_w_sub⟩ := Metric.isOpen_iff.mp hWextL_open x_p hxp_WextL
    let R₁ : ℝ := min (min (R₀ / 4) ((δ_loc - euclidNorm3 x_p) / 4)) (r_w / 4)
    have hR₁_pos : 0 < R₁ :=
      lt_min (lt_min (by positivity) (by linarith only [hxp_norm])) (by positivity)
    have hR₁_le_R₀4 : R₁ ≤ R₀ / 4 := (min_le_left _ _).trans (min_le_left _ _)
    have h3R₁_sub_Wext_Bδ :
        euclidClosedBall3 x_p (3 * R₁) ⊆ W_ext_L ∩ euclidBall3 0 δ_loc := by
      intro z hz
      have hzn := (mem_euclidClosedBall3_iff_norm (by positivity)).mp hz
      refine ⟨hr_w_sub ?_, (mem_euclidBall3_iff_norm hδ_loc_pos).mpr ?_⟩
      · rw [mem_ball, dist_eq_norm]
        have h1 := norm_pi_le_euclidNorm3 (z - x_p)
        have h2 : R₁ ≤ r_w / 4 := min_le_right _ _
        linarith only [h1, hzn, h2, hr_w_pos]
      · simp only [sub_zero]
        have h1 := euclidNorm3_triangle z x_p 0
        simp only [sub_zero] at h1
        have h2 : R₁ ≤ (δ_loc - euclidNorm3 x_p) / 4 :=
          (min_le_left _ _).trans (min_le_right _ _)
        linarith only [h1, hzn, h2, hR₁_pos]
    have hg_Wext : IsSmoothLorentzianMetric4 S.g (stationaryCylinder4 W_ext) :=
      ⟨isOpen_stationaryCylinder4 hW_open,
       fun a b => (S.vacuum.smooth a b).mono fun _ hx => hW_sub_Ω hx,
       fun y hy => S.vacuum.lorentzian y (hW_sub_Ω hy)⟩
    obtain ⟨hξ_ext_cd, hF_ext_cd⟩ := contDiffOn_killingJet4 hg_Wext hZext_kill
    -- Step 1 of `(4.36)`: for every unit `ν ∈ extNormalCone3 H_L x_p`, `Z_ext = Z` on `euclidBall3 (x_p + R₁ • ν) R₁`
    let M_L1 : ℝ := 1 + ∑ i : Fin 3, ∑ j : Fin 3, |L i j|
    have hML1_ge1 : 1 ≤ M_L1 := by
      dsimp [M_L1]
      have : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, |L i j| :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith only [this]
    have hball_eq_of_unit_normal :
        ∀ ν ∈ extNormalCone3 H_L x_p, euclidSqFin 3 ν = 1 →
          ∀ z ∈ euclidBall3 (x_p + R₁ • ν) R₁,
            killingJetSlice3 S Z_ext (φ_L z) = killingJetSlice3 S Z (φ_L z) := by
      intro ν hν_cone hν_sq
      have hν_norm : euclidNorm3 ν = 1 := by rw [euclidNorm3_eq_sqrt, hν_sq, Real.sqrt_one]
      have hxp_r2 : x_p ∈ frontier H_L ∩ euclidBall3 0 (r₀ / 2) :=
        ⟨hxp_2δ.1, (mem_euclidBall3_iff_norm (by positivity)).mpr
          (by simp only [sub_zero]; linarith only [hxp_norm, h4δ_le_R₀, h4R₀_lt, hR₀_pos])⟩
      have htang := ((hfed1 x_p hxp_r2 ν hν_sq).1).mp hν_cone
      have hdisj_R₁ := (not_mem_of_unit_extNormal_ball_and_ray3 hR₀_pos hν_sq htang).1
        hR₁_pos (hR₁_le_R₀4.trans (by linarith only [hR₀_pos]))
      -- Along `t ↦ x_p + t • ν` (`t ∈ Ioc 0 R₁`), Gronwall from `t₀ → 0⁺` to `R₁` proves jet equality at `x_p + R₁ • ν`
      let γ : ℝ → Vec4 := fun t => spacetimePoint4 0 (φ_L (x_p + t • ν))
      let v_L : Vec4 := Fin.cases 0 (fun i => (L.mulVec ν) i)
      have hγ_hd : ∀ t : ℝ, ∀ μ : Fin 4, HasDerivAt (fun s => γ s μ) (v_L μ) t := by
        intro t μ
        refine Fin.cases ?_ ?_ μ
        · simpa [γ, v_L, spacetimePoint4] using hasDerivAt_const t (0 : ℝ)
        · intro i
          have hlin : (fun s : ℝ => (φ_L (x_p + s • ν)) i) =
              fun s : ℝ => (q₀ i + (L.mulVec x_p) i) + s * (L.mulVec ν) i := by
            ext s; dsimp [φ_L]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
          change HasDerivAt (fun s : ℝ => (φ_L (x_p + s • ν)) i) ((L.mulVec ν) i) t
          rw [hlin]
          simpa using ((hasDerivAt_id' t).mul_const ((L.mulVec ν) i)).const_add (q₀ i + (L.mulVec x_p) i)
      have hvL_le : ∀ u : Fin 4, |v_L u| ≤ M_L1 := by
        intro u
        refine Fin.cases ?_ ?_ u
        · dsimp [v_L]; rw [abs_zero]; linarith only [hML1_ge1]
        · intro i
          dsimp [v_L]
          have hexp : |(L.mulVec ν) i| ≤ ∑ j : Fin 3, |L i j| := by
            change |∑ j : Fin 3, L i j * ν j| ≤ _
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            rw [abs_mul]
            have hνj : |ν j| ≤ 1 := by
              have h1 : |ν j| ≤ euclidNorm3 ν := by
                simpa [Real.norm_eq_abs] using (norm_le_pi_norm ν j).trans (norm_pi_le_euclidNorm3 ν)
              rwa [hν_norm] at h1
            nlinarith only [hνj, abs_nonneg (L i j)]
          have hi_le := Finset.single_le_sum (f := fun i' : Fin 3 => ∑ j : Fin 3, |L i' j|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
          dsimp [M_L1]; linarith only [hexp, hi_le]
      let J_diff : ℝ → KillJet4 := fun t => killingJet4 S.g Z_ext (γ t) - killingJet4 S.g Z (γ t)
      have hdiff_R₁_le : ∀ t₀ ∈ Ioc (0 : ℝ) R₁,
          killJetSq4 (J_diff R₁) ≤
            Real.exp ((2000 * M_L1 * M_c) * R₁) * killJetSq4 (J_diff t₀) := by
        intro t₀ ht₀
        have hseg_props : ∀ t ∈ uIcc t₀ R₁,
            φ_L (x_p + t • ν) ∈ W_ext ∧
            φ_L (x_p + t • ν) ∈ extDomain3 S P H ∧
            kostantCoeffBound4 S.g (γ t) ≤ M_c := by
          intro t ht
          rw [uIcc_of_le ht₀.2] at ht
          have ht_pos : 0 < t := lt_of_lt_of_le ht₀.1 ht.1
          have ht_3R₁ : x_p + t • ν ∈ euclidClosedBall3 x_p (3 * R₁) := by
            rw [mem_euclidClosedBall3_iff_norm (by positivity)]
            have : (x_p + t • ν) - x_p = t • ν := by abel
            rw [this, euclidNorm3_smul, abs_of_pos ht_pos, hν_norm, mul_one]
            linarith only [ht.2, hR₁_pos]
          have hWB := h3R₁_sub_Wext_Bδ ht_3R₁
          have hnotH := (hray_mem hxp_2δ hν_cone hν_sq
            ⟨ht_pos, ht.2.trans (hR₁_le_R₀4.trans (by linarith only [hR₀_pos]))⟩).2
          have hVH : φ_L (x_p + t • ν) ∈ V_loc \ H := ⟨⟨_, hWB.2, rfl⟩, hnotH⟩
          rw [hV_loc_sdiff] at hVH
          have hK3R : x_p + t • ν ∈ euclidClosedBall3 0 (3 * R₀) := by
            rw [mem_euclidClosedBall3_iff_norm (by positivity)]
            have hn := (mem_euclidBall3_iff_norm hδ_loc_pos).mp hWB.2
            linarith only [hn, h4δ_le_R₀, hR₀_pos]
          exact ⟨hWB.1, hVH.2, hMc_K3R _ hK3R⟩
        have hgr := kostant_ode_gronwall_uIcc
          (g := S.g) (γ := γ) (γ' := fun _ => v_L) (J := J_diff)
          (t₀ := t₀) (t₁ := R₁) (M_c := M_c) (V_max := M_L1)
          (fun t ht => (hseg_props t ht).2.2)
          (by linarith only [hML1_ge1])
          (fun _ _ => hvL_le)
          (fun t ht b => by
            have hd_ext := (killingJet4_hasDerivAt_curve hg_Wext hZext_kill
              ((mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr (hseg_props t ht).1)
              (hγ_hd t)).1 b
            have hd_Z := (killingJet4_hasDerivAt_curve hgW hpflow.killing
              ((mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr (hseg_props t ht).2.1)
              (hγ_hd t)).1 b
            have hsub := hd_ext.sub hd_Z
            have hlin : (kostantTransportOp4 S.g (γ t) v_L (J_diff t)).1 b =
                (kostantTransportOp4 S.g (γ t) v_L (killingJet4 S.g Z_ext (γ t))).1 b -
                (kostantTransportOp4 S.g (γ t) v_L (killingJet4 S.g Z (γ t))).1 b := by
              rw [kostantTransportOp4_sub]; rfl
            rw [hlin]; exact hsub)
          (fun t ht a b => by
            have hd_ext := (killingJet4_hasDerivAt_curve hg_Wext hZext_kill
              ((mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr (hseg_props t ht).1)
              (hγ_hd t)).2 a b
            have hd_Z := (killingJet4_hasDerivAt_curve hgW hpflow.killing
              ((mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr (hseg_props t ht).2.1)
              (hγ_hd t)).2 a b
            have hsub := hd_ext.sub hd_Z
            have hlin : (kostantTransportOp4 S.g (γ t) v_L (J_diff t)).2 a b =
                (kostantTransportOp4 S.g (γ t) v_L (killingJet4 S.g Z_ext (γ t))).2 a b -
                (kostantTransportOp4 S.g (γ t) v_L (killingJet4 S.g Z (γ t))).2 a b := by
              rw [kostantTransportOp4_sub]; rfl
            rw [hlin]; exact hsub)
        have habs_le : |R₁ - t₀| ≤ R₁ := by
          rw [abs_of_nonneg (sub_nonneg.mpr ht₀.2)]; linarith only [ht₀.1]
        have hexp_le : Real.exp ((2000 * M_L1 * M_c) * |R₁ - t₀|) ≤
            Real.exp ((2000 * M_L1 * M_c) * R₁) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs_le
            (by
              have : 0 ≤ M_L1 := by linarith only [hML1_ge1]
              have : 0 ≤ M_c := by linarith only [hMc_ge1]
              positivity))
        exact hgr.trans (mul_le_mul_of_nonneg_right hexp_le (killJetSq4_nonneg _))
      -- `killJetSq4 (J_diff t₀) → 0` as `t₀ → 0⁺`
      have hJ_Z_ray : Tendsto (fun t : ℝ => killingJet4 S.g Z (γ t)) (𝓝[>] 0) (𝓝 (J_loc p)) :=
        (hJ_loc_ray p hp hnot_line ν hν_cone hν_sq).1.congr fun _ => rfl
      have hJ_ext_ray : Tendsto (fun t => killingJet4 S.g Z_ext (γ t)) (𝓝[>] 0) (𝓝 (J_loc p)) := by
        rw [← hZext_jet]
        have hp_UWext : spacetimePoint4 0 p ∈ stationaryCylinder4 W_ext :=
          (mem_stationaryCylinder4_spacetimePoint4 _ 0 p).mpr hp_Wext
        have hUWext_open := isOpen_stationaryCylinder4 hW_open
        have hγ0 : γ 0 = spacetimePoint4 0 p := by dsimp [γ]; simp [hφ_xp]
        have hγ_cont : Continuous γ :=
          (contDiff_spacetimePoint4.continuous.comp
            (continuous_const.prodMk
              (e_chart.continuous.comp
                (continuous_const.add (continuous_id.smul continuous_const)))))
        have hγ_ca : ContinuousAt γ 0 := hγ_cont.continuousAt
        rw [Prod.tendsto_iff, tendsto_pi_nhds, tendsto_pi_nhds]
        simp only [tendsto_pi_nhds]
        have hmem0 : γ 0 ∈ stationaryCylinder4 W_ext := by rw [hγ0]; exact hp_UWext
        refine ⟨fun b => ?_, fun a b => ?_⟩
        · have hc := (hξ_ext_cd b).continuousOn.continuousAt (hUWext_open.mem_nhds hmem0)
          have hlim : Tendsto (fun t : ℝ => (killingJet4 S.g Z_ext (γ t)).1 b) (𝓝[>] 0)
              (𝓝 ((killingJet4 S.g Z_ext (γ 0)).1 b)) :=
            (hc.tendsto.comp hγ_ca.tendsto).mono_left nhdsWithin_le_nhds
          rwa [hγ0] at hlim
        · have hc := (hF_ext_cd a b).continuousOn.continuousAt (hUWext_open.mem_nhds hmem0)
          have hlim : Tendsto (fun t : ℝ => (killingJet4 S.g Z_ext (γ t)).2 a b) (𝓝[>] 0)
              (𝓝 ((killingJet4 S.g Z_ext (γ 0)).2 a b)) :=
            (hc.tendsto.comp hγ_ca.tendsto).mono_left nhdsWithin_le_nhds
          rwa [hγ0] at hlim
      have hdiff_lim0 : Tendsto (fun t => killJetSq4 (J_diff t)) (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto J_diff (𝓝[>] 0) (𝓝 (J_loc p - J_loc p)) :=
          hJ_ext_ray.sub hJ_Z_ray
        rw [sub_self] at h1
        rw [Prod.tendsto_iff, tendsto_pi_nhds, tendsto_pi_nhds] at h1
        simp only [tendsto_pi_nhds, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply] at h1
        have hs1 : Tendsto (fun t => ∑ b : Fin 4, ((J_diff t).1 b) ^ 2) (𝓝[>] 0) (𝓝 0) := by
          simpa using tendsto_finsetSum univ fun b _ => (h1.1 b).pow 2
        have hs2 : Tendsto (fun t => ∑ a : Fin 4, ∑ b : Fin 4, ((J_diff t).2 a b) ^ 2)
            (𝓝[>] 0) (𝓝 0) := by
          simpa using tendsto_finsetSum univ fun a _ =>
            tendsto_finsetSum univ fun b _ => (h1.2 a b).pow 2
        simpa [killJetSq4] using hs1.add hs2
      have hJR1_eq : killingJet4 S.g Z_ext (γ R₁) = killingJet4 S.g Z (γ R₁) := by
        apply sub_eq_zero.mp
        apply (killJetSq4_eq_zero_iff (J_diff R₁)).mp
        refine le_antisymm ?_ (killJetSq4_nonneg _)
        have hrhs : Tendsto
            (fun t => Real.exp ((2000 * M_L1 * M_c) * R₁) * killJetSq4 (J_diff t))
            (𝓝[>] 0) (𝓝 0) := by
          simpa using tendsto_const_nhds.mul hdiff_lim0
        have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc (0 : ℝ) R₁ := by
          rw [eventually_nhdsWithin_iff]
          filter_upwards [gt_mem_nhds hR₁_pos] with t ht_lt ht_pos
          exact ⟨ht_pos, ht_lt.le⟩
        exact ge_of_tendsto hrhs (hev.mono fun t ht => hdiff_R₁_le t ht)
      -- Connected ball `B_ν = φ_L '' euclidBall3 (x_p + R₁ • ν) R₁ ⊆ W_ext ∩ extDomain3 S P H`
      let B_ν : Set Vec3 := φ_L '' euclidBall3 (x_p + R₁ • ν) R₁
      have hBν_open : IsOpen B_ν := by
        change IsOpen (e_chart '' euclidBall3 (x_p + R₁ • ν) R₁)
        rw [e_chart.image_eq_preimage_symm]
        exact (isOpen_euclidBall3 _ R₁).preimage e_chart.symm.continuous
      have hBν_sub : B_ν ⊆ W_ext ∩ extDomain3 S P H := by
        rintro _ ⟨w, hwB, rfl⟩
        have hw_norm := (mem_euclidBall3_iff_norm hR₁_pos).mp hwB
        have hw_3R₁ : w ∈ euclidClosedBall3 x_p (3 * R₁) := by
          rw [mem_euclidClosedBall3_iff_norm (by positivity)]
          have hrew : w - x_p = (w - (x_p + R₁ • ν)) + R₁ • ν := by abel
          rw [hrew]
          have h1 := euclidNorm3_add_le (w - (x_p + R₁ • ν)) (R₁ • ν)
          rw [euclidNorm3_smul, abs_of_pos hR₁_pos, hν_norm, mul_one] at h1
          linarith only [h1, hw_norm, hR₁_pos]
        have hWB := h3R₁_sub_Wext_Bδ hw_3R₁
        have hVH : φ_L w ∈ V_loc \ H := ⟨⟨w, hWB.2, rfl⟩, hdisj_R₁ w hwB⟩
        rw [hV_loc_sdiff] at hVH
        exact ⟨hWB.1, hVH.2⟩
      let U_Bν : Set Vec4 := stationaryCylinder4 B_ν
      have hUBν_open : IsOpen U_Bν := isOpen_stationaryCylinder4 hBν_open
      have hg_UBν : IsSmoothLorentzianMetric4 S.g U_Bν :=
        ⟨hUBν_open,
         fun a b => (S.vacuum.smooth a b).mono fun _ hx => hW_sub_Ω (hBν_sub hx).1,
         fun y hy => S.vacuum.lorentzian y (hW_sub_Ω (hBν_sub hy).1)⟩
      have hUBν_pre : IsPreconnected U_Bν :=
        isPreconnected_stationaryCylinder4_image_ball3 q₀ L (x_p + R₁ • ν) R₁
      have hZext_UBν : IsKillingField4 Z_ext S.g U_Bν :=
        ⟨fun μ => (hZext_kill.smooth μ).mono fun _ hx => (hBν_sub hx).1,
         fun y hy => hZext_kill.killing y (hBν_sub hy).1⟩
      have hZ_UBν : IsKillingField4 Z S.g U_Bν :=
        ⟨fun μ => (hpflow.killing.smooth μ).mono fun _ hx => (hBν_sub hx).2,
         fun y hy => hpflow.killing.killing y (hBν_sub hy).2⟩
      have hc_in_Bν : x_p + R₁ • ν ∈ euclidBall3 (x_p + R₁ • ν) R₁ :=
        (mem_euclidBall3_iff_norm hR₁_pos).mpr
          (by simp [(euclidNorm3_eq_zero_iff 0).mpr rfl]; exact hR₁_pos)
      have hγR₁_mem : γ R₁ ∈ U_Bν :=
        (mem_stationaryCylinder4_spacetimePoint4 B_ν 0 _).mpr ⟨x_p + R₁ • ν, hc_in_Bν, rfl⟩
      have hdet_γR₁ : IsUnit (S.g (γ R₁)).det :=
        isUnit_iff_ne_zero.mpr (ne_of_lt (hg_UBν.lorentzian _ hγR₁_mem).det_neg)
      have hval_γR₁ : Z_ext (γ R₁) = Z (γ R₁) := by
        rw [← vecFromKillJet4_killingJet4 S.g Z_ext hdet_γR₁,
          ← vecFromKillJet4_killingJet4 S.g Z hdet_γR₁, hJR1_eq]
      have hcov_γR₁ : ∀ a b : Fin 4,
          covDerivCovec4 S.g Z_ext (γ R₁) a b = covDerivCovec4 S.g Z (γ R₁) a b :=
        fun a b => congr_fun (congr_fun (congr_arg Prod.snd hJR1_eq) a) b
      have heq_UBν := killing_eq_on_connected_of_jet_eq hg_UBν hUBν_pre hZext_UBν hZ_UBν
        hγR₁_mem hval_γR₁ hcov_γR₁
      intro z hzB
      have hz4_mem : spacetimePoint4 0 (φ_L z) ∈ U_Bν :=
        (mem_stationaryCylinder4_spacetimePoint4 B_ν 0 _).mpr ⟨z, hzB, rfl⟩
      have hev_eq : Z_ext =ᶠ[𝓝 (spacetimePoint4 0 (φ_L z))] Z := by
        filter_upwards [hUBν_open.mem_nhds hz4_mem] with y hy
        exact heq_UBν y hy
      have hξ_eq : covectorLower4 S.g Z_ext =ᶠ[𝓝 (spacetimePoint4 0 (φ_L z))]
          covectorLower4 S.g Z := by
        filter_upwards [hev_eq] with y hy
        ext b; unfold covectorLower4; rw [hy]
      refine Prod.ext (hξ_eq.eq_of_nhds) (funext fun a => funext fun b => ?_)
      change covDerivCovec4 S.g Z_ext (spacetimePoint4 0 (φ_L z)) a b =
        covDerivCovec4 S.g Z (spacetimePoint4 0 (φ_L z)) a b
      unfold covDerivCovec4
      rw [pderiv4_eq_of_eventuallyEq (hξ_eq.mono fun y hy => congr_fun hy b) a, hξ_eq.eq_of_nhds]
    -- Step 2 of `(4.36)`: sequential compactness gives `δ_chart ∈ (0, R₁)` whose normal rays land in `⋃ B_ν`
    have hex_δ_chart :
        ∃ δ_chart : ℝ, 0 < δ_chart ∧ δ_chart < R₁ ∧
          ∀ x ∈ euclidBall3 x_p δ_chart \ H_L,
            ∃ p_x ν_x : Vec3, ∃ d_x : ℝ,
              p_x ∈ frontier H_L ∩ euclidBall3 0 (2 * δ_loc) ∧
              0 < d_x ∧ d_x < R₁ ∧
              euclidSqFin 3 ν_x = 1 ∧
              ν_x ∈ extNormalCone3 H_L p_x ∧
              x = p_x + d_x • ν_x ∧
              killingJetSlice3 S Z_ext (φ_L (p_x + R₁ • ν_x)) =
                killingJetSlice3 S Z (φ_L (p_x + R₁ • ν_x)) := by
      have hxp_HL : x_p ∈ H_L := by rw [← hHL_closed.closure_eq]; exact hxp_2δ.1.1
      have hxp_r2 : x_p ∈ frontier H_L ∩ euclidBall3 0 (r₀ / 2) :=
        ⟨hxp_2δ.1, (mem_euclidBall3_iff_norm (by positivity)).mpr
          (by simp only [sub_zero]; linarith only [hxp_norm, h4δ_le_R₀, h4R₀_lt, hR₀_pos])⟩
      by_contra hno_δ
      have hbad : ∀ k : ℕ, ∃ x_k ∈ euclidBall3 x_p (min (R₁ / 2) (1 / ((k : ℝ) + 1))) \ H_L,
          ∀ p_x ν_x : Vec3, ∀ d_x : ℝ,
            p_x ∈ frontier H_L ∩ euclidBall3 0 (2 * δ_loc) →
            0 < d_x → d_x < R₁ →
            euclidSqFin 3 ν_x = 1 →
            ν_x ∈ extNormalCone3 H_L p_x →
            x_k = p_x + d_x • ν_x →
            killingJetSlice3 S Z_ext (φ_L (p_x + R₁ • ν_x)) ≠
              killingJetSlice3 S Z (φ_L (p_x + R₁ • ν_x)) := by
        intro k
        let δ_k : ℝ := min (R₁ / 2) (1 / ((k : ℝ) + 1))
        have hδk_pos : 0 < δ_k := lt_min (half_pos hR₁_pos) (by positivity)
        have hδk_lt : δ_k < R₁ := (min_le_left _ _).trans_lt (half_lt_self hR₁_pos)
        by_contra hall
        push Not at hall
        exact hno_δ ⟨δ_k, hδk_pos, hδk_lt, hall⟩
      choose x_seq hx_mem hx_neq using hbad
      have hproj_k : ∀ k : ℕ, ∃ (p_k ν_k : Vec3) (d_k : ℝ),
          p_k ∈ H_L ∧ p_k ∈ frontier H_L ∧
          0 < d_k ∧ d_k ≤ euclidNorm3 (x_seq k - x_p) ∧
          euclidSqFin 3 ν_k = 1 ∧
          ν_k ∈ extNormalCone3 H_L p_k ∧
          x_seq k = p_k + d_k • ν_k := by
        intro k
        obtain ⟨p_k, ν_k, d_k, hpH, hpfr, hdp, hdl, _, hνs, hνc, hxe⟩ :=
          frontier_and_unit_normal_of_nearest_proj3 hHL_closed hxp_HL (hx_mem k).2
        exact ⟨p_k, ν_k, d_k, hpH, hpfr, hdp, hdl, hνs, hνc, hxe⟩
      choose p_seq ν_seq d_seq _ hp_fr hd_pos hd_le hν_sq hν_cone hx_eq using hproj_k
      have hx_norm_k : ∀ k : ℕ,
          euclidNorm3 (x_seq k - x_p) < min (R₁ / 2) (1 / ((k : ℝ) + 1)) := fun k =>
        (mem_euclidBall3_iff_norm (lt_min (half_pos hR₁_pos) (by positivity))).mp (hx_mem k).1
      have hp_lim : Tendsto p_seq atTop (𝓝 x_p) := by
        rw [Metric.tendsto_atTop]
        intro η_d hη_d
        obtain ⟨N, hN⟩ := exists_nat_gt (2 / η_d)
        refine ⟨N, fun k hk => ?_⟩
        rw [dist_eq_norm]
        have h1 := norm_pi_le_euclidNorm3 (p_seq k - x_p)
        have hν_n : euclidNorm3 (ν_seq k) = 1 := by
          rw [euclidNorm3_eq_sqrt, hν_sq k, Real.sqrt_one]
        have hrew : p_seq k - x_p = (x_seq k - x_p) + (-d_seq k) • ν_seq k := by
          rw [hx_eq k]; ext i; simp; ring
        have htri : euclidNorm3 (p_seq k - x_p) ≤ 2 * euclidNorm3 (x_seq k - x_p) := by
          rw [hrew]
          have ha := euclidNorm3_add_le (x_seq k - x_p) ((-d_seq k) • ν_seq k)
          rw [euclidNorm3_smul, abs_neg, abs_of_pos (hd_pos k), hν_n, mul_one] at ha
          have hd_k := hd_le k
          linarith only [ha, hd_k]
        have hlt_inv : euclidNorm3 (x_seq k - x_p) < 1 / ((k : ℝ) + 1) :=
          (hx_norm_k k).trans_le (min_le_right _ _)
        have h2inv : 2 * (1 / ((k : ℝ) + 1)) < η_d := by
          have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          rw [mul_one_div, div_lt_iff₀ hk_pos]
          have hk_ge : (N : ℝ) ≤ k := Nat.cast_le.mpr hk
          have hN' := (div_lt_iff₀ hη_d).mp hN
          nlinarith only [hN', hk_ge, hη_d]
        linarith only [h1, htri, hlt_inv, h2inv]
      have hp_ev_2δ : ∀ᶠ k in atTop, p_seq k ∈ frontier H_L ∩ euclidBall3 0 (2 * δ_loc) := by
        filter_upwards [hp_lim.eventually
          ((isOpen_euclidBall3 0 (2 * δ_loc)).mem_nhds hxp_2δ.2)] with k hk
        exact ⟨hp_fr k, hk⟩
      obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hp_ev_2δ
      obtain ⟨ν_lim, φ_sub, hφ_mono, hν_lim_sq, hν_sub_lim⟩ :=
        exists_subseq_unit_vec3 (fun k => hν_sq (k + N₀))
      have hp_sub_lim : Tendsto (fun k => p_seq (φ_sub k + N₀)) atTop (𝓝 x_p) :=
        (hp_lim.comp (tendsto_add_atTop_nat N₀)).comp hφ_mono.tendsto_atTop
      have hν_lim_cone : ν_lim ∈ extNormalCone3 H_L x_p := by
        refine hfed3 hxp_r2 (fun k => p_seq (φ_sub k + N₀)) (fun k => ν_seq (φ_sub k + N₀)) ν_lim
          (fun k => ?_) hp_sub_lim hν_sub_lim
        have hk2δ := hN₀ (φ_sub k + N₀) (Nat.le_add_left N₀ _)
        have hkn := (mem_euclidBall3_iff_norm (by positivity)).mp hk2δ.2
        simp only [sub_zero] at hkn
        exact ⟨⟨hk2δ.1, (mem_euclidBall3_iff_norm (by positivity)).mpr
          (by simp only [sub_zero]; linarith only [hkn, h4δ_le_R₀, h4R₀_lt, hR₀_pos])⟩,
          hν_cone (φ_sub k + N₀)⟩
      have hend_lim :
          Tendsto (fun k => p_seq (φ_sub k + N₀) + R₁ • ν_seq (φ_sub k + N₀)) atTop
            (𝓝 (x_p + R₁ • ν_lim)) :=
        hp_sub_lim.add (hν_sub_lim.const_smul R₁)
      have hc_mem : x_p + R₁ • ν_lim ∈ euclidBall3 (x_p + R₁ • ν_lim) R₁ :=
        (mem_euclidBall3_iff_norm hR₁_pos).mpr
          (by simp [(euclidNorm3_eq_zero_iff 0).mpr rfl]; exact hR₁_pos)
      obtain ⟨k₀, hk₀_ball⟩ :=
        (hend_lim.eventually ((isOpen_euclidBall3 (x_p + R₁ • ν_lim) R₁).mem_nhds hc_mem)).exists
      let idx := φ_sub k₀ + N₀
      have hd_lt_R₁ : d_seq idx < R₁ := by
        have h1 := hd_le idx
        have h2 := hx_norm_k idx
        have h3 : min (R₁ / 2) (1 / ((idx : ℝ) + 1)) ≤ R₁ / 2 := min_le_left _ _
        linarith only [h1, h2, h3, hR₁_pos]
      exact hx_neq idx (p_seq idx) (ν_seq idx) (d_seq idx)
        (hN₀ idx (Nat.le_add_left N₀ _)) (hd_pos idx) hd_lt_R₁
        (hν_sq idx) (hν_cone idx) (hx_eq idx)
        (hball_eq_of_unit_normal ν_lim hν_lim_cone hν_lim_sq _ hk₀_ball)
    obtain ⟨δ_chart, hδ_chart_pos, hδ_chart_lt_R₁, hδ_chart_prop⟩ := hex_δ_chart
    -- Step 3 of `(4.36)`: 1D Kostant Gronwall from `p_x + R₁ • ν_x` down to `x = p_x + d_x • ν_x`
    have hZext_eq_Z_chart :
        ∀ x ∈ euclidBall3 x_p δ_chart \ H_L,
          Z_ext (spacetimePoint4 0 (φ_L x)) = Z (spacetimePoint4 0 (φ_L x)) := by
      intro x hx
      obtain ⟨p_x, ν_x, d_x, hpx_2δ, hdx_pos, hdx_lt_R₁, hνx_sq, hνx_cone, hx_eq, hjet_R₁⟩ :=
        hδ_chart_prop x hx
      have hνx_norm : euclidNorm3 ν_x = 1 := by rw [euclidNorm3_eq_sqrt, hνx_sq, Real.sqrt_one]
      have hx_norm := (mem_euclidBall3_iff_norm hδ_chart_pos).mp hx.1
      have hpx_xp : euclidNorm3 (p_x - x_p) < 2 * R₁ := by
        have hrew : p_x - x_p = (x - x_p) + (-d_x) • ν_x := by rw [hx_eq]; ext i; simp; ring
        rw [hrew]
        have ha := euclidNorm3_add_le (x - x_p) ((-d_x) • ν_x)
        rw [euclidNorm3_smul, abs_neg, abs_of_pos hdx_pos, hνx_norm, mul_one] at ha
        linarith only [ha, hx_norm, hδ_chart_lt_R₁, hdx_lt_R₁]
      let γ : ℝ → Vec4 := fun t => spacetimePoint4 0 (φ_L (p_x + t • ν_x))
      let v_L : Vec4 := Fin.cases 0 (fun i => (L.mulVec ν_x) i)
      have hγ_hd : ∀ t : ℝ, ∀ μ : Fin 4, HasDerivAt (fun s => γ s μ) (v_L μ) t := by
        intro t μ
        refine Fin.cases ?_ ?_ μ
        · simpa [γ, v_L, spacetimePoint4] using hasDerivAt_const t (0 : ℝ)
        · intro i
          have hlin : (fun s : ℝ => (φ_L (p_x + s • ν_x)) i) =
              fun s : ℝ => (q₀ i + (L.mulVec p_x) i) + s * (L.mulVec ν_x) i := by
            ext s; dsimp [φ_L]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
          change HasDerivAt (fun s : ℝ => (φ_L (p_x + s • ν_x)) i) ((L.mulVec ν_x) i) t
          rw [hlin]
          simpa using ((hasDerivAt_id' t).mul_const ((L.mulVec ν_x) i)).const_add (q₀ i + (L.mulVec p_x) i)
      have hvL_le : ∀ u : Fin 4, |v_L u| ≤ M_L1 := by
        intro u
        refine Fin.cases ?_ ?_ u
        · dsimp [v_L]; rw [abs_zero]; linarith only [hML1_ge1]
        · intro i
          dsimp [v_L]
          have hexp : |(L.mulVec ν_x) i| ≤ ∑ j : Fin 3, |L i j| := by
            change |∑ j : Fin 3, L i j * ν_x j| ≤ _
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            rw [abs_mul]
            have hνj : |ν_x j| ≤ 1 := by
              have h1 : |ν_x j| ≤ euclidNorm3 ν_x := by
                simpa [Real.norm_eq_abs] using
                  (norm_le_pi_norm ν_x j).trans (norm_pi_le_euclidNorm3 ν_x)
              rwa [hνx_norm] at h1
            nlinarith only [hνj, abs_nonneg (L i j)]
          have hi_le := Finset.single_le_sum (f := fun i' : Fin 3 => ∑ j : Fin 3, |L i' j|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
          dsimp [M_L1]; linarith only [hexp, hi_le]
      have hseg_props : ∀ t ∈ uIcc R₁ d_x,
          φ_L (p_x + t • ν_x) ∈ W_ext ∧
          φ_L (p_x + t • ν_x) ∈ extDomain3 S P H ∧
          kostantCoeffBound4 S.g (γ t) ≤ M_c := by
        intro t ht
        rw [uIcc_of_ge hdx_lt_R₁.le] at ht
        have ht_pos : 0 < t := lt_of_lt_of_le hdx_pos ht.1
        have ht_3R₁ : p_x + t • ν_x ∈ euclidClosedBall3 x_p (3 * R₁) := by
          rw [mem_euclidClosedBall3_iff_norm (by positivity)]
          have hrew : (p_x + t • ν_x) - x_p = (p_x - x_p) + t • ν_x := by abel
          rw [hrew]
          have ha := euclidNorm3_add_le (p_x - x_p) (t • ν_x)
          rw [euclidNorm3_smul, abs_of_pos ht_pos, hνx_norm, mul_one] at ha
          linarith only [ha, hpx_xp, ht.2]
        have hWB := h3R₁_sub_Wext_Bδ ht_3R₁
        have hnotH := (hray_mem hpx_2δ hνx_cone hνx_sq
          ⟨ht_pos, ht.2.trans (hR₁_le_R₀4.trans (by linarith only [hR₀_pos]))⟩).2
        have hVH : φ_L (p_x + t • ν_x) ∈ V_loc \ H := ⟨⟨_, hWB.2, rfl⟩, hnotH⟩
        rw [hV_loc_sdiff] at hVH
        have hK3R : p_x + t • ν_x ∈ euclidClosedBall3 0 (3 * R₀) := by
          rw [mem_euclidClosedBall3_iff_norm (by positivity)]
          have hn := (mem_euclidBall3_iff_norm hδ_loc_pos).mp hWB.2
          linarith only [hn, h4δ_le_R₀, hR₀_pos]
        exact ⟨hWB.1, hVH.2, hMc_K3R _ hK3R⟩
      let J_diff : ℝ → KillJet4 := fun t => killingJet4 S.g Z_ext (γ t) - killingJet4 S.g Z (γ t)
      have hgr := kostant_ode_gronwall_uIcc
        (g := S.g) (γ := γ) (γ' := fun _ => v_L) (J := J_diff)
        (t₀ := R₁) (t₁ := d_x) (M_c := M_c) (V_max := M_L1)
        (fun t ht => (hseg_props t ht).2.2)
        (by linarith only [hML1_ge1])
        (fun _ _ => hvL_le)
        (fun t ht b => by
          have hd_ext := (killingJet4_hasDerivAt_curve hg_Wext hZext_kill
            ((mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr (hseg_props t ht).1)
            (hγ_hd t)).1 b
          have hd_Z := (killingJet4_hasDerivAt_curve hgW hpflow.killing
            ((mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr (hseg_props t ht).2.1)
            (hγ_hd t)).1 b
          have hsub := hd_ext.sub hd_Z
          have hlin : (kostantTransportOp4 S.g (γ t) v_L (J_diff t)).1 b =
              (kostantTransportOp4 S.g (γ t) v_L (killingJet4 S.g Z_ext (γ t))).1 b -
              (kostantTransportOp4 S.g (γ t) v_L (killingJet4 S.g Z (γ t))).1 b := by
            rw [kostantTransportOp4_sub]; rfl
          rw [hlin]; exact hsub)
        (fun t ht a b => by
          have hd_ext := (killingJet4_hasDerivAt_curve hg_Wext hZext_kill
            ((mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr (hseg_props t ht).1)
            (hγ_hd t)).2 a b
          have hd_Z := (killingJet4_hasDerivAt_curve hgW hpflow.killing
            ((mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr (hseg_props t ht).2.1)
            (hγ_hd t)).2 a b
          have hsub := hd_ext.sub hd_Z
          have hlin : (kostantTransportOp4 S.g (γ t) v_L (J_diff t)).2 a b =
              (kostantTransportOp4 S.g (γ t) v_L (killingJet4 S.g Z_ext (γ t))).2 a b -
              (kostantTransportOp4 S.g (γ t) v_L (killingJet4 S.g Z (γ t))).2 a b := by
            rw [kostantTransportOp4_sub]; rfl
          rw [hlin]; exact hsub)
      have hJR1_0 : J_diff R₁ = 0 := sub_eq_zero.mpr hjet_R₁
      rw [hJR1_0, (killJetSq4_eq_zero_iff 0).mpr rfl, mul_zero] at hgr
      have hJdx_0 : J_diff d_x = 0 :=
        (killJetSq4_eq_zero_iff _).mp (le_antisymm hgr (killJetSq4_nonneg _))
      have hγdx : γ d_x = spacetimePoint4 0 (φ_L x) := by dsimp [γ]; rw [← hx_eq]
      have hjet_x : killingJet4 S.g Z_ext (spacetimePoint4 0 (φ_L x)) =
          killingJet4 S.g Z (spacetimePoint4 0 (φ_L x)) := by
        rw [← hγdx]; exact sub_eq_zero.mp hJdx_0
      have hx_Wext : φ_L x ∈ W_ext := by
        rw [hx_eq]
        exact (hseg_props d_x (by rw [uIcc_of_ge hdx_lt_R₁.le]; exact ⟨le_rfl, hdx_lt_R₁.le⟩)).1
      have hdet_x : IsUnit (S.g (spacetimePoint4 0 (φ_L x))).det :=
        isUnit_iff_ne_zero.mpr (ne_of_lt (S.vacuum.lorentzian _
          ((mem_stationaryCylinder4_spacetimePoint4 S.Ω₃ 0 _).mpr (hW_sub_Ω hx_Wext))).det_neg)
      rw [← vecFromKillJet4_killingJet4 S.g Z_ext hdet_x,
        ← vecFromKillJet4_killingJet4 S.g Z hdet_x, hjet_x]
    -- Convert chart ball `φ_L '' euclidBall3 x_p δ_chart` to a Euclidean ball `euclidBall3 p r_eq`
    let W_ball_q : Set Vec3 := (e_chart '' euclidBall3 x_p δ_chart) ∩ W_ext ∩ V_loc
    have hWbq_open : IsOpen W_ball_q := by
      have h1 : IsOpen (e_chart '' euclidBall3 x_p δ_chart) := by
        rw [e_chart.image_eq_preimage_symm]
        exact (isOpen_euclidBall3 x_p δ_chart).preimage e_chart.symm.continuous
      exact (h1.inter hW_open).inter hV_loc_open
    have hp_Wbq : p ∈ W_ball_q :=
      ⟨⟨⟨x_p, (mem_euclidBall3_iff_norm hδ_chart_pos).mpr
        (by simp [(euclidNorm3_eq_zero_iff 0).mpr rfl]; exact hδ_chart_pos), hφ_xp⟩, hp_Wext⟩, hp.2⟩
    obtain ⟨r_m, hr_m_pos, hr_m_sub⟩ := Metric.isOpen_iff.mp hWbq_open p hp_Wbq
    refine ⟨r_m / 2, half_pos hr_m_pos, ?_, ?_⟩
    · intro q hq
      have hqn := (mem_euclidBall3_iff_norm (half_pos hr_m_pos)).mp hq
      have hqm : q ∈ Metric.ball p r_m := by
        rw [mem_ball, dist_eq_norm]
        have h1 := norm_pi_le_euclidNorm3 (q - p)
        linarith only [h1, hqn, hr_m_pos]
      exact (hr_m_sub hqm).1.2
    · intro y₄ ⟨hq_req, hq_WH⟩
      let q : Vec3 := spatialProj4 y₄
      change q ∈ euclidBall3 p (r_m / 2) at hq_req
      change q ∈ extDomain3 S P H at hq_WH
      have hqn := (mem_euclidBall3_iff_norm (half_pos hr_m_pos)).mp hq_req
      have hqm : q ∈ Metric.ball p r_m := by
        rw [mem_ball, dist_eq_norm]
        have h1 := norm_pi_le_euclidNorm3 (q - p)
        linarith only [h1, hqn, hr_m_pos]
      have hq_all := hr_m_sub hqm
      rcases hq_all.1.1 with ⟨x, hx_δc, hx_eq_q⟩
      have hq_ex : e_chart x ∈ extDomain3 S P H := by rwa [hx_eq_q]
      have hnotH : x ∉ H_L :=
        fun hxH => disjoint_extDomain3_of_subset_collarH0 hfam.H_sub_H0 (e_chart x) hxH hq_ex
      have h0_eq := hZext_eq_Z_chart x ⟨hx_δc, hnotH⟩
      have hy_eta : y₄ = spacetimePoint4 (y₄ 0) (e_chart x) := by
        rw [hx_eq_q]; exact (spacetimePoint4_eta y₄).symm
      have hqx_Wext : e_chart x ∈ W_ext := by rw [hx_eq_q]; exact hq_all.1.2
      rw [hy_eta, hZext_stat (e_chart x) hqx_Wext (y₄ 0), hZ_stat (e_chart x) hq_ex (y₄ 0)]
      exact h0_eq

set_option maxHeartbeats 1000000 in
/-- **Radu Lemma 4.4** (`arXiv:2609.23872v3`, pages 36–38, `(4.28)–(4.36)`):
for any compact subset `K ⊆ frontier H ∩ S.openErgoregion3` of `(H, Z, Φ) ∈ ℱ` (`0 < ε₀`),
there exist an open neighborhood `O ⊆ S.openErgoregion3` of `K`, constants `C ≥ 1` and
`0 < c ≤ 1`, and a boundary jet map `J_lim : Vec3 → KillJet4` such that:
1. `Z` and the covariant Killing `1`-jet `killingJetSlice3 S Z = (Z♭, D Z♭)` satisfy uniform `C¹`
   bounds `C` (with `killJetSq4 (killingJetSlice3 S Z) ≤ C²`, so `(Z, ∂Z)` is uniformly bounded in
   `C⁰`) and `c ≤ ρ ≤ c⁻¹` on `O \ H = O ∩ extDomain3 S P H`;
2. at every `p ∈ frontier H ∩ O`, every `α ∈ extNormalCone3 H p` is strictly `h⁻¹`-spacelike
   (`c * |α|² ≤ h⁻¹(α, α)`); and
3. `J_lim` is continuous on `{p ∈ frontier H ∩ O | ¬ IsLineCone3 (extNormalCone3 H p)}`, where
   `(Z, DZ)(0, q) → J_lim p` as `q → p` in `O \ H`, the boundary vector `Z_p` is `h`-timelike and
   orthogonal to `extNormalCone3 H p`, and any smooth stationary Killing field `Z_ext` near `p`
   with `1`-jet `J_lim p` at `(0, p)` agrees with `Z` on `U_H` near `π⁻¹(p)`. -/
theorem maximal_ext_boundary_jet_limit
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ)
    {K : Set Vec3} (hK_cpt : IsCompact K) (hK_sub : K ⊆ frontier H ∩ S.openErgoregion3) :
    ∃ (O : Set Vec3) (C c : ℝ) (J_lim : Vec3 → KillJet4),
      IsOpen O ∧ K ⊆ O ∧ O ⊆ S.openErgoregion3 ∧
      O \ H = O ∩ extDomain3 S P H ∧
      1 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧
      (∀ q ∈ O \ H,
        killJetSq4 (killingJetSlice3 S Z q) ≤ C ^ 2 ∧
        (∀ μ : Fin 4, |Z (spacetimePoint4 0 q) μ| ≤ C) ∧
        (∀ i : Fin 3, ∀ μ : Fin 4, |pderiv3 i (fun y => Z (spacetimePoint4 0 y) μ) q| ≤ C) ∧
        (∀ μ ν : Fin 4, |pderiv4 μ (fun z => Z z ν) (spacetimePoint4 0 q)| ≤ C) ∧
        (∀ i : Fin 3, ∀ b : Fin 4,
          |pderiv3 i (fun y => (killingJetSlice3 S Z y).1 b) q| ≤ C) ∧
        (∀ i : Fin 3, ∀ a b : Fin 4,
          |pderiv3 i (fun y => (killingJetSlice3 S Z y).2 a b) q| ≤ C) ∧
        c ≤ Real.sqrt (orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q)) ∧
        Real.sqrt (orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q)) ≤ c⁻¹) ∧
      (∀ p ∈ frontier H ∩ O, ∀ α ∈ extNormalCone3 H p,
        c * euclidSqFin 3 α ≤ quadForm3 ((quotientMetric3 S p)⁻¹) α) ∧
      ContinuousOn J_lim {p ∈ frontier H ∩ O | ¬ IsLineCone3 (extNormalCone3 H p)} ∧
      (∀ p ∈ frontier H ∩ O, ¬ IsLineCone3 (extNormalCone3 H p) →
        Tendsto (killingJetSlice3 S Z) (𝓝[O \ H] p) (𝓝 (J_lim p)) ∧
        Tendsto (fun q => Z (spacetimePoint4 0 q)) (𝓝[O \ H] p)
          (𝓝 (vecFromKillJet4 S.g (spacetimePoint4 0 p) (J_lim p))) ∧
        quadForm3 (quotientMetric3 S p)
          (spatialProj4 (vecFromKillJet4 S.g (spacetimePoint4 0 p) (J_lim p))) ≤ -(c ^ 2) ∧
        (∀ α ∈ extNormalCone3 H p,
          euclidDot3 α (spatialProj4 (vecFromKillJet4 S.g (spacetimePoint4 0 p) (J_lim p))) = 0) ∧
        (∀ (W_ext : Set Vec3) (Z_ext : VecField4),
          IsOpen W_ext → p ∈ W_ext → W_ext ⊆ S.Ω₃ →
          IsKillingField4 Z_ext S.g (stationaryCylinder4 W_ext) →
          (∀ q ∈ W_ext, ∀ t : ℝ, Z_ext (spacetimePoint4 t q) = Z_ext (spacetimePoint4 0 q)) →
          killingJetSlice3 S Z_ext p = J_lim p →
          ∃ r_eq > 0, euclidBall3 p r_eq ⊆ W_ext ∧
            ∀ x ∈ stationaryCylinder4 (euclidBall3 p r_eq ∩ extDomain3 S P H), Z_ext x = Z x)) := by
  by_cases hK_emp : K = ∅
  · subst hK_emp
    refine ⟨∅, 1, 1, fun _ => 0, isOpen_empty, empty_subset _, empty_subset _,
      by simp, le_rfl, zero_lt_one, le_rfl,
      fun _ hq => False.elim hq.1,
      fun _ hp => False.elim hp.2,
      by simp,
      fun _ hp => False.elim hp.2⟩
  · obtain ⟨q_init, hq_init⟩ := Set.nonempty_iff_ne_empty.mpr hK_emp
    have hloc_all : ∀ z : K,
        ∃ (V_loc : Set Vec3) (C_loc c_loc : ℝ) (J_loc : Vec3 → KillJet4),
          IsOpen V_loc ∧ (z : Vec3) ∈ V_loc ∧ V_loc ⊆ S.openErgoregion3 ∧
          V_loc \ H = V_loc ∩ extDomain3 S P H ∧
          1 ≤ C_loc ∧ 0 < c_loc ∧ c_loc ≤ 1 ∧
          (∀ q ∈ V_loc \ H,
            killJetSq4 (killingJetSlice3 S Z q) ≤ C_loc ^ 2 ∧
            (∀ μ : Fin 4, |Z (spacetimePoint4 0 q) μ| ≤ C_loc) ∧
            (∀ i : Fin 3, ∀ μ : Fin 4,
              |pderiv3 i (fun y => Z (spacetimePoint4 0 y) μ) q| ≤ C_loc) ∧
            (∀ μ ν : Fin 4, |pderiv4 μ (fun w => Z w ν) (spacetimePoint4 0 q)| ≤ C_loc) ∧
            (∀ i : Fin 3, ∀ b : Fin 4,
              |pderiv3 i (fun y => (killingJetSlice3 S Z y).1 b) q| ≤ C_loc) ∧
            (∀ i : Fin 3, ∀ a b : Fin 4,
              |pderiv3 i (fun y => (killingJetSlice3 S Z y).2 a b) q| ≤ C_loc) ∧
            c_loc ≤ Real.sqrt (orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q)) ∧
            Real.sqrt (orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q)) ≤
              c_loc⁻¹) ∧
          (∀ p ∈ frontier H ∩ V_loc, ∀ α ∈ extNormalCone3 H p,
            c_loc * euclidSqFin 3 α ≤ quadForm3 ((quotientMetric3 S p)⁻¹) α) ∧
          ContinuousOn J_loc {p ∈ frontier H ∩ V_loc | ¬ IsLineCone3 (extNormalCone3 H p)} ∧
          (∀ p ∈ frontier H ∩ V_loc, ¬ IsLineCone3 (extNormalCone3 H p) →
            Tendsto (killingJetSlice3 S Z) (𝓝[V_loc \ H] p) (𝓝 (J_loc p)) ∧
            Tendsto (fun q => Z (spacetimePoint4 0 q)) (𝓝[V_loc \ H] p)
              (𝓝 (vecFromKillJet4 S.g (spacetimePoint4 0 p) (J_loc p))) ∧
            quadForm3 (quotientMetric3 S p)
              (spatialProj4 (vecFromKillJet4 S.g (spacetimePoint4 0 p) (J_loc p))) ≤
                -(c_loc ^ 2) ∧
            (∀ α ∈ extNormalCone3 H p,
              euclidDot3 α
                (spatialProj4 (vecFromKillJet4 S.g (spacetimePoint4 0 p) (J_loc p))) = 0) ∧
            (∀ (W_ext : Set Vec3) (Z_ext : VecField4),
              IsOpen W_ext → p ∈ W_ext → W_ext ⊆ S.Ω₃ →
              IsKillingField4 Z_ext S.g (stationaryCylinder4 W_ext) →
              (∀ q ∈ W_ext, ∀ t : ℝ,
                Z_ext (spacetimePoint4 t q) = Z_ext (spacetimePoint4 0 q)) →
              killingJetSlice3 S Z_ext p = J_loc p →
              ∃ r_eq > 0, euclidBall3 p r_eq ⊆ W_ext ∧
                ∀ x ∈ stationaryCylinder4 (euclidBall3 p r_eq ∩ extDomain3 S P H),
                  Z_ext x = Z x)) :=
      fun z => maximal_ext_local_jet_bounds_and_limit hε₀ hfam (hK_sub z.2)
    choose V_z C_z c_z J_z hVz_open hz_Vz hVz_erg hVz_sdiff hCz_ge1 hcz_pos hcz_le1
      hVz_bds hVz_sp hJz_cont hJz_lim using hloc_all
    obtain ⟨S_fin_raw, hS_cov_raw⟩ := hK_cpt.elim_finite_subcover
      V_z hVz_open (fun q hq => mem_iUnion.mpr ⟨⟨q, hq⟩, hz_Vz ⟨q, hq⟩⟩)
    classical
    let S_fin : Finset K := insert ⟨q_init, hq_init⟩ S_fin_raw
    let O : Set Vec3 := ⋃ z ∈ S_fin, V_z z
    have hO_open : IsOpen O := isOpen_biUnion fun z _ => hVz_open z
    have hK_sub_O : K ⊆ O := fun q hq => by
      obtain ⟨z, hz_raw, hq_Vz⟩ := mem_iUnion₂.mp (hS_cov_raw hq)
      exact mem_iUnion₂.mpr ⟨z, Finset.mem_insert_of_mem hz_raw, hq_Vz⟩
    have hO_erg : O ⊆ S.openErgoregion3 :=
      iUnion₂_subset fun z _ => hVz_erg z
    have hO_sdiff : O \ H = O ∩ extDomain3 S P H := by
      ext q
      constructor
      · rintro ⟨hqO, hqnotH⟩
        obtain ⟨z, hzS, hqVz⟩ := mem_iUnion₂.mp hqO
        have hqs : q ∈ V_z z \ H := ⟨hqVz, hqnotH⟩
        rw [hVz_sdiff z] at hqs
        exact ⟨hqO, hqs.2⟩
      · rintro ⟨hqO, hqW⟩
        exact ⟨hqO, fun hqH => disjoint_extDomain3_of_subset_collarH0 hfam.H_sub_H0 q hqH hqW⟩
    let C : ℝ := 1 + ∑ z ∈ S_fin, C_z z
    have hC_ge1 : 1 ≤ C := by
      dsimp [C]
      have : 0 ≤ ∑ z ∈ S_fin, C_z z :=
        Finset.sum_nonneg fun z _ => by linarith only [hCz_ge1 z]
      linarith only [this]
    have hCz_le_C : ∀ z ∈ S_fin, C_z z ≤ C := fun z hz => by
      have h1 := Finset.single_le_sum (f := C_z)
        (fun w _ => by linarith only [hCz_ge1 w]) hz
      dsimp [C]; linarith only [h1]
    let c : ℝ := S_fin.fold min 1 c_z
    have hc_pos : 0 < c := by
      dsimp [c]; rw [Finset.lt_fold_min]; exact ⟨zero_lt_one, fun z _ => hcz_pos z⟩
    have hc_le1 : c ≤ 1 := by
      dsimp [c]
      by_contra hgt; push Not at hgt
      rw [Finset.lt_fold_min] at hgt
      exact lt_irrefl 1 hgt.1
    have hc_le_cz : ∀ z ∈ S_fin, c ≤ c_z z := fun z hz => by
      dsimp [c]
      by_contra hgt; push Not at hgt
      rw [Finset.lt_fold_min] at hgt
      exact lt_irrefl _ (hgt.2 z hz)
    -- Filter equivalence `𝓝[O \ H] p ≤ 𝓝[V_z z \ H] p` doesn't hold unless `V_z z ∈ 𝓝 p`:
    -- in fact `𝓝[V_z z \ H] p = 𝓝[O \ H] p` whenever `z ∈ S_fin` and `p ∈ V_z z`!
    have hnhdsW_eq : ∀ z ∈ S_fin, ∀ {p : Vec3}, p ∈ V_z z →
        𝓝[V_z z \ H] p = 𝓝[O \ H] p := by
      intro z hzS p hpVz
      refine le_antisymm
        (nhdsWithin_mono p fun q ⟨hqVz, hqnotH⟩ => ⟨mem_iUnion₂.mpr ⟨z, hzS, hqVz⟩, hqnotH⟩) ?_
      rw [Filter.le_def]
      intro M hM
      rw [mem_nhdsWithin] at hM ⊢
      obtain ⟨U, hU_open, hpU, hU_sub⟩ := hM
      refine ⟨U ∩ V_z z, hU_open.inter (hVz_open z), ⟨hpU, hpVz⟩, fun q ⟨⟨hqU, hqVz⟩, _, hqnotH⟩ => ?_⟩
      exact hU_sub ⟨hqU, hqVz, hqnotH⟩
    let J_lim : Vec3 → KillJet4 := fun p =>
      if h : ∃ z ∈ S_fin, p ∈ V_z z then J_z (Classical.choose h) p else 0
    have hJ_lim_eq :
        ∀ z ∈ S_fin, ∀ p ∈ frontier H ∩ V_z z, ¬ IsLineCone3 (extNormalCone3 H p) →
          J_lim p = J_z z p := by
      intro z hzS p ⟨hp_fr, hpVz⟩ hnot_line
      have hex : ∃ w ∈ S_fin, p ∈ V_z w := ⟨z, hzS, hpVz⟩
      have hdef : J_lim p = J_z (Classical.choose hex) p := by
        dsimp only [J_lim]
        split_ifs
        rfl
      rw [hdef]
      let w := Classical.choose hex
      have hwS : w ∈ S_fin := (Classical.choose_spec hex).1
      have hpVw : p ∈ V_z w := (Classical.choose_spec hex).2
      have hlim_w : Tendsto (killingJetSlice3 S Z) (𝓝[O \ H] p) (𝓝 (J_z w p)) := by
        rw [← hnhdsW_eq w hwS hpVw]
        exact (hJz_lim w p ⟨hp_fr, hpVw⟩ hnot_line).1
      have hlim_z : Tendsto (killingJetSlice3 S Z) (𝓝[O \ H] p) (𝓝 (J_z z p)) := by
        rw [← hnhdsW_eq z hzS hpVz]
        exact (hJz_lim z p ⟨hp_fr, hpVz⟩ hnot_line).1
      have hne : (𝓝[O \ H] p).NeBot :=
        nhdsWithin_sdiff_neBot_of_mem_frontier hO_open ⟨hp_fr, mem_iUnion₂.mpr ⟨z, hzS, hpVz⟩⟩
      exact tendsto_nhds_unique hlim_w hlim_z
    refine ⟨O, C, c, J_lim, hO_open, hK_sub_O, hO_erg, hO_sdiff, hC_ge1, hc_pos, hc_le1,
      fun q ⟨hqO, hqnotH⟩ => ?_,
      fun p ⟨hp_fr, hpO⟩ α hα => ?_,
      ?_,
      fun p ⟨hp_fr, hpO⟩ hnot_line => ?_⟩
    · obtain ⟨z, hzS, hqVz⟩ := mem_iUnion₂.mp hqO
      have hb := hVz_bds z q ⟨hqVz, hqnotH⟩
      have hCle := hCz_le_C z hzS
      have hcle := hc_le_cz z hzS
      have hC2 : (C_z z) ^ 2 ≤ C ^ 2 :=
        sq_le_sq' (by linarith only [hCz_ge1 z, hCle]) hCle
      have hcinv : (c_z z)⁻¹ ≤ c⁻¹ := inv_anti₀ hc_pos hcle
      exact ⟨hb.1.trans hC2,
        fun μ => (hb.2.1 μ).trans hCle,
        fun i μ => (hb.2.2.1 i μ).trans hCle,
        fun μ ν => (hb.2.2.2.1 μ ν).trans hCle,
        fun i b => (hb.2.2.2.2.1 i b).trans hCle,
        fun i a b => (hb.2.2.2.2.2.1 i a b).trans hCle,
        hcle.trans hb.2.2.2.2.2.2.1,
        hb.2.2.2.2.2.2.2.trans hcinv⟩
    · obtain ⟨z, hzS, hpVz⟩ := mem_iUnion₂.mp hpO
      exact (mul_le_mul_of_nonneg_right (hc_le_cz z hzS) (euclidSqFin_nonneg 3 α)).trans
        (hVz_sp z p ⟨hp_fr, hpVz⟩ α hα)
    · -- `ContinuousOn J_lim S_nonline`
      let S_nonline : Set Vec3 := {p ∈ frontier H ∩ O | ¬ IsLineCone3 (extNormalCone3 H p)}
      intro p hpS
      obtain ⟨z, hzS, hpVz⟩ := mem_iUnion₂.mp hpS.1.2
      let S_z : Set Vec3 := {q ∈ frontier H ∩ V_z z | ¬ IsLineCone3 (extNormalCone3 H q)}
      have hpSz : p ∈ S_z := ⟨⟨hpS.1.1, hpVz⟩, hpS.2⟩
      have hcw_z : ContinuousWithinAt (J_z z) S_z p := hJz_cont z p hpSz
      have hnhds_Sz : 𝓝[S_nonline] p = 𝓝[S_z] p := by
        refine le_antisymm ?_
          (nhdsWithin_mono p fun q hq =>
            ⟨⟨hq.1.1, mem_iUnion₂.mpr ⟨z, hzS, hq.1.2⟩⟩, hq.2⟩)
        rw [Filter.le_def]
        intro M hM
        rw [mem_nhdsWithin] at hM ⊢
        obtain ⟨U, hU_open, hpU, hU_sub⟩ := hM
        refine ⟨U ∩ V_z z, hU_open.inter (hVz_open z), ⟨hpU, hpVz⟩,
          fun q ⟨⟨hqU, hqVz⟩, hqS⟩ => hU_sub ⟨hqU, ⟨hqS.1.1, hqVz⟩, hqS.2⟩⟩
      rw [ContinuousWithinAt, hnhds_Sz, hJ_lim_eq z hzS p ⟨hpS.1.1, hpVz⟩ hpS.2]
      refine hcw_z.tendsto.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with q hq
      exact (hJ_lim_eq z hzS q hq.1 hq.2).symm
    · obtain ⟨z, hzS, hpVz⟩ := mem_iUnion₂.mp hpO
      have hJeq := hJ_lim_eq z hzS p ⟨hp_fr, hpVz⟩ hnot_line
      have hprops := hJz_lim z p ⟨hp_fr, hpVz⟩ hnot_line
      rw [hJeq, ← hnhdsW_eq z hzS hpVz]
      have hcle := hc_le_cz z hzS
      have hc2 : c ^ 2 ≤ (c_z z) ^ 2 := sq_le_sq' (by linarith only [hc_pos, hcle]) hcle
      exact ⟨hprops.1, hprops.2.1,
        hprops.2.2.1.trans (by linarith only [hc2]),
        hprops.2.2.2.1, hprops.2.2.2.2⟩

/-- **Uniform `C¹` Killing Bounds and `c ≤ ρ ≤ c⁻¹` on `K₀ ∩ extDomain3 S P H` for Any Compact
`K₀ ⊆ S.openErgoregion3`** (direct corollary of Radu Lemma 4.4 `(4.28)`, used in Proposition 4.9
`(4.65)`): covering `K₀ ∩ frontier H` by `O` from `maximal_ext_boundary_jet_limit` and bounding
the smooth exterior remainder `(K₀ ∩ closure (extDomain3 S P H)) \ O ⊆ extDomain3 S P H` by
compactness yields uniform `C¹` bounds on `Z` and `c ≤ ρ ≤ c⁻¹` throughout `K₀ ∩ extDomain3 S P H`. -/
theorem maximal_ext_compact_ergoregion_c1_bounds
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ)
    {K₀ : Set Vec3} (hK₀_cpt : IsCompact K₀) (hK₀_erg : K₀ ⊆ S.openErgoregion3) :
    ∃ (C c : ℝ),
      1 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧
      ∀ q ∈ K₀ ∩ extDomain3 S P H,
        killJetSq4 (killingJetSlice3 S Z q) ≤ C ^ 2 ∧
        (∀ μ : Fin 4, |Z (spacetimePoint4 0 q) μ| ≤ C) ∧
        (∀ i : Fin 3, ∀ μ : Fin 4, |pderiv3 i (fun y => Z (spacetimePoint4 0 y) μ) q| ≤ C) ∧
        (∀ μ ν : Fin 4, |pderiv4 μ (fun z => Z z ν) (spacetimePoint4 0 q)| ≤ C) ∧
        c ≤ Real.sqrt (orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q)) ∧
        Real.sqrt (orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q)) ≤ c⁻¹ := by
  let K_fr : Set Vec3 := K₀ ∩ frontier H
  have hKfr_cpt : IsCompact K_fr := hK₀_cpt.inter_right isClosed_frontier
  have hKfr_sub : K_fr ⊆ frontier H ∩ S.openErgoregion3 :=
    fun q ⟨hqK, hqfr⟩ => ⟨hqfr, hK₀_erg hqK⟩
  obtain ⟨O, C_O, c_O, _, hO_open, hKfr_sub_O, _, hO_sdiff, hCO_ge1, hcO_pos, hcO_le1,
    hO_bds, _, _, _⟩ :=
    maximal_ext_boundary_jet_limit hε₀ hfam hKfr_cpt hKfr_sub
  let K_rem : Set Vec3 := (K₀ ∩ closure (extDomain3 S P H)) \ O
  have hKrem_cpt : IsCompact K_rem :=
    (hK₀_cpt.inter_right isClosed_closure).inter_right hO_open.isClosed_compl
  have hKrem_sub : K_rem ⊆ extDomain3 S P H ∩ S.openErgoregion3 := by
    intro q ⟨⟨hqK, hq_clW⟩, hq_notO⟩
    have hq_erg : q ∈ S.openErgoregion3 := hK₀_erg hqK
    refine ⟨?_, hq_erg⟩
    by_cases hcl_Cm : q ∈ closure P.C_minus
    · exact Or.inl (P.closure_C_minus_sub ⟨hcl_Cm, hq_erg.1⟩)
    · have hq_notH : q ∉ H := by
        intro hqH
        have hnot_int : q ∉ interior H := by
          intro hq_int
          obtain ⟨w, hw_int, hw_W⟩ :=
            _root_.mem_closure_iff.mp hq_clW (interior H) isOpen_interior hq_int
          exact disjoint_extDomain3_of_subset_collarH0 hfam.H_sub_H0 w (interior_subset hw_int) hw_W
        have hq_fr : q ∈ frontier H := ⟨subset_closure hqH, hnot_int⟩
        exact hq_notO (hKfr_sub_O ⟨hqK, hq_fr⟩)
      exact Or.inr ⟨⟨⟨⟨hq_erg.1, hq_erg.2.le⟩, fun hCm => hcl_Cm (subset_closure hCm)⟩, hq_notH⟩, hq_erg⟩
  by_cases hKrem_emp : K_rem = ∅
  · refine ⟨C_O, c_O, hCO_ge1, hcO_pos, hcO_le1, fun q ⟨hqK, hqW⟩ => ?_⟩
    have hqO : q ∈ O := by
      by_contra hnotO
      have hmem : q ∈ K_rem := ⟨⟨hqK, subset_closure hqW⟩, hnotO⟩
      rw [hKrem_emp] at hmem; exact hmem
    have hqs : q ∈ O \ H := by rw [hO_sdiff]; exact ⟨hqO, hqW⟩
    have hb := hO_bds q hqs
    exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2⟩
  · obtain ⟨q_r0, hq_r0⟩ := Set.nonempty_iff_ne_empty.mpr hKrem_emp
    have hadm := hfam.toAdmissible
    have hpflow := hfam.periodic_flow.toIsPeriodicKillingFlow4
    obtain ⟨_, _, hpZ3_eq⟩ := maximal_ext_stationary_Z hfam
    obtain ⟨hρ_cd, hρ_props, _, _⟩ := admissible_ext_quotient_covDeriv3 S P hadm
    let ρ : Vec3 → ℝ := fun q =>
      Real.sqrt (orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q))
    have hUW_open := isOpen_stationaryCylinder4 hadm.W_open
    have hgW : IsSmoothLorentzianMetric4 S.g (stationaryCylinder4 (extDomain3 S P H)) :=
      ⟨hUW_open,
       fun a b => (S.vacuum.smooth a b).mono fun _ hx => S.Q_sub_Ω₃ (hadm.W_sub_Q hx),
       fun y hy => S.vacuum.lorentzian y (S.Q_sub_Ω₃ (hadm.W_sub_Q hy))⟩
    obtain ⟨hξW_cd, hFW_cd⟩ := contDiffOn_killingJet4 hgW hpflow.killing
    have hpt_cont : Continuous (spacetimePoint4 0) :=
      contDiff_spacetimePoint4.continuous.comp (continuous_const.prodMk continuous_id)
    have hmaps_UW : MapsTo (spacetimePoint4 0) K_rem (stationaryCylinder4 (extDomain3 S P H)) :=
      fun q hq => (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr (hKrem_sub hq).1
    let env_rem : Vec3 → ℝ := fun q =>
      1 + Real.sqrt (killJetSq4 (killingJetSlice3 S Z q)) +
      (∑ μ : Fin 4, |Z (spacetimePoint4 0 q) μ|) +
      (∑ u : Fin 4, ∑ ν : Fin 4, |pderiv4 u (fun z => Z z ν) (spacetimePoint4 0 q)|)
    have henv_cont : ContinuousOn env_rem K_rem := by
      have hc_jet : ContinuousOn (fun q => Real.sqrt (killJetSq4 (killingJetSlice3 S Z q))) K_rem := by
        refine Real.continuous_sqrt.comp_continuousOn ?_
        unfold killJetSq4 killingJetSlice3
        exact (continuousOn_finsetSum univ fun b _ =>
          (((hξW_cd b).continuousOn.comp hpt_cont.continuousOn hmaps_UW).pow 2)).add
          (continuousOn_finsetSum univ fun a _ =>
            continuousOn_finsetSum univ fun b _ =>
              (((hFW_cd a b).continuousOn.comp hpt_cont.continuousOn hmaps_UW).pow 2))
      have hc_Z : ContinuousOn (fun q => ∑ μ : Fin 4, |Z (spacetimePoint4 0 q) μ|) K_rem :=
        continuousOn_finsetSum univ fun μ _ =>
          (((hpflow.killing.smooth μ).continuousOn.comp hpt_cont.continuousOn hmaps_UW).abs)
      have hc_dZ : ContinuousOn
          (fun q => ∑ u : Fin 4, ∑ ν : Fin 4,
            |pderiv4 u (fun z => Z z ν) (spacetimePoint4 0 q)|) K_rem :=
        continuousOn_finsetSum univ fun u _ =>
          continuousOn_finsetSum univ fun ν _ =>
            (((contDiffOn_pderiv4_top u hUW_open (hpflow.killing.smooth ν)).continuousOn.comp
              hpt_cont.continuousOn hmaps_UW).abs)
      exact ((continuousOn_const.add hc_jet).add hc_Z).add hc_dZ
    obtain ⟨q_em, _, hem_max⟩ := hKrem_cpt.exists_isMaxOn ⟨q_r0, hq_r0⟩ henv_cont
    have hρ_cont_rem : ContinuousOn ρ K_rem := hρ_cd.continuousOn.mono hKrem_sub
    obtain ⟨q_ρlo, hq_ρlo_K, hρ_lo_min⟩ := hKrem_cpt.exists_isMinOn ⟨q_r0, hq_r0⟩ hρ_cont_rem
    obtain ⟨q_ρhi, _, hρ_hi_max⟩ := hKrem_cpt.exists_isMaxOn ⟨q_r0, hq_r0⟩ hρ_cont_rem
    let C : ℝ := max C_O (env_rem q_em)
    have hC_ge1 : 1 ≤ C := hCO_ge1.trans (le_max_left _ _)
    have hρlo_pos : 0 < ρ q_ρlo := (hρ_props q_ρlo (hKrem_sub hq_ρlo_K)).1
    have hρhi_pos : 0 < ρ q_ρhi :=
      lt_of_lt_of_le hρlo_pos ((hρ_lo_min hq_r0).trans (hρ_hi_max hq_r0))
    let c : ℝ := min c_O (min (ρ q_ρlo) (ρ q_ρhi)⁻¹)
    have hc_pos : 0 < c := lt_min hcO_pos (lt_min hρlo_pos (inv_pos.mpr hρhi_pos))
    have hc_le1 : c ≤ 1 := (min_le_left _ _).trans hcO_le1
    refine ⟨C, c, hC_ge1, hc_pos, hc_le1, fun q ⟨hqK, hqW⟩ => ?_⟩
    by_cases hqO : q ∈ O
    · have hqs : q ∈ O \ H := by rw [hO_sdiff]; exact ⟨hqO, hqW⟩
      have hb := hO_bds q hqs
      have hCle : C_O ≤ C := le_max_left _ _
      have hC2 : C_O ^ 2 ≤ C ^ 2 := sq_le_sq' (by linarith only [hCO_ge1, hCle]) hCle
      have hcle : c ≤ c_O := min_le_left _ _
      have hcinv : c_O⁻¹ ≤ c⁻¹ := inv_anti₀ hc_pos hcle
      exact ⟨hb.1.trans hC2,
        fun μ => (hb.2.1 μ).trans hCle,
        fun i μ => (hb.2.2.1 i μ).trans hCle,
        fun μ ν => (hb.2.2.2.1 μ ν).trans hCle,
        hcle.trans hb.2.2.2.2.2.2.1,
        hb.2.2.2.2.2.2.2.trans hcinv⟩
    · have hq_rem : q ∈ K_rem := ⟨⟨hqK, subset_closure hqW⟩, hqO⟩
      have hle_env : env_rem q ≤ C := (hem_max hq_rem).trans (le_max_right _ _)
      have hs0_nn : 0 ≤ Real.sqrt (killJetSq4 (killingJetSlice3 S Z q)) := Real.sqrt_nonneg _
      have hs1_nn : 0 ≤ ∑ μ : Fin 4, |Z (spacetimePoint4 0 q) μ| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hs2_nn : 0 ≤ ∑ u : Fin 4, ∑ ν : Fin 4,
          |pderiv4 u (fun z => Z z ν) (spacetimePoint4 0 q)| :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hjet_le : killJetSq4 (killingJetSlice3 S Z q) ≤ C ^ 2 := by
        have h1 : Real.sqrt (killJetSq4 (killingJetSlice3 S Z q)) ≤ C := by
          dsimp [env_rem] at hle_env; linarith only [hle_env, hs1_nn, hs2_nn]
        rw [← Real.sq_sqrt (killJetSq4_nonneg _)]
        exact sq_le_sq' (by linarith only [hs0_nn, hC_ge1]) h1
      have hZ_le : ∀ μ : Fin 4, |Z (spacetimePoint4 0 q) μ| ≤ C := fun μ => by
        have h1 := Finset.single_le_sum (f := fun μ' : Fin 4 => |Z (spacetimePoint4 0 q) μ'|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ μ)
        dsimp [env_rem] at hle_env; linarith only [h1, hle_env, hs0_nn, hs2_nn]
      have hdZ4_le : ∀ u ν : Fin 4, |pderiv4 u (fun z => Z z ν) (spacetimePoint4 0 q)| ≤ C :=
        fun u ν => by
          have h_1 := Finset.single_le_sum
            (f := fun ν' : Fin 4 => |pderiv4 u (fun z => Z z ν') (spacetimePoint4 0 q)|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ ν)
          have h_2 := Finset.single_le_sum
            (f := fun u' : Fin 4 => ∑ ν' : Fin 4,
              |pderiv4 u' (fun z => Z z ν') (spacetimePoint4 0 q)|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ u)
          dsimp [env_rem] at hle_env; linarith only [h_1, h_2, hle_env, hs0_nn, hs1_nn]
      have hdZ3_le : ∀ i : Fin 3, ∀ μ : Fin 4,
          |pderiv3 i (fun y => Z (spacetimePoint4 0 y) μ) q| ≤ C := fun i μ => by
        rw [hpZ3_eq q hqW i μ]; exact hdZ4_le i.succ μ
      have hρ_lo : c ≤ ρ q :=
        ((min_le_right _ _).trans (min_le_left _ _)).trans (hρ_lo_min hq_rem)
      have hρ_hi : ρ q ≤ c⁻¹ := by
        have hc_inv : ((ρ q_ρhi)⁻¹)⁻¹ ≤ c⁻¹ :=
          inv_anti₀ hc_pos ((min_le_right _ _).trans (min_le_right _ _))
        rw [inv_inv] at hc_inv
        exact (hρ_hi_max hq_rem).trans hc_inv
      exact ⟨hjet_le, hZ_le, hdZ3_le, hdZ4_le, hρ_lo, hρ_hi⟩

/-! ### 3. Local Lipschitz semiconvex boundary graph representations (Radu Lemma 4.5) -/

/-- `2D` Euclidean norm `|x| = √(x₀² + x₁²)` on `Vec2 = Fin 2 → ℝ`. -/
def euclidNorm2 (x : Vec2) : ℝ :=
  Real.sqrt (euclidSqFin 2 x)

/-- `2D` Euclidean dot product `x · y = x₀ y₀ + x₁ y₁` on `Vec2`. -/
def euclidDot2 (x y : Vec2) : ℝ :=
  ∑ a : Fin 2, x a * y a

/-- Open `2D` Euclidean ball `{x : Vec2 | 0 < r ∧ |x - c|² < r²}`. -/
def euclidBall2 (c : Vec2) (r : ℝ) : Set Vec2 :=
  {x : Vec2 | 0 < r ∧ euclidSqFin 2 (x - c) < r ^ 2}

/-- Combine `(x, s) ∈ Vec2 × ℝ` into `(x₀, x₁, s) ∈ Vec3`. -/
def splitVec3 (x : Vec2) (s : ℝ) : Vec3 :=
  ![x 0, x 1, s]

/-- Project `z ∈ Vec3` onto its horizontal coordinates `(z₀, z₁) ∈ Vec2`. -/
def projVec2 (z : Vec3) : Vec2 :=
  ![z 0, z 1]

/-- `3D` Euclidean cross product `u × v` on `Vec3`. -/
def crossVec3 (u v : Vec3) : Vec3 :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

lemma projVec2_splitVec3 (x : Vec2) (s : ℝ) : projVec2 (splitVec3 x s) = x := by
  ext a; fin_cases a <;> rfl

lemma splitVec3_coord2 (x : Vec2) (s : ℝ) : splitVec3 x s 2 = s := rfl

lemma splitVec3_projVec2 (z : Vec3) : splitVec3 (projVec2 z) (z 2) = z := by
  ext i; fin_cases i <;> rfl

lemma splitVec3_zero : splitVec3 0 0 = (0 : Vec3) := by
  ext i; fin_cases i <;> rfl

lemma splitVec3_add (x₁ x₂ : Vec2) (s₁ s₂ : ℝ) :
    splitVec3 x₁ s₁ + splitVec3 x₂ s₂ = splitVec3 (x₁ + x₂) (s₁ + s₂) := by
  ext i; fin_cases i <;> rfl

lemma splitVec3_sub (x₁ x₂ : Vec2) (s₁ s₂ : ℝ) :
    splitVec3 x₁ s₁ - splitVec3 x₂ s₂ = splitVec3 (x₁ - x₂) (s₁ - s₂) := by
  ext i; fin_cases i <;> rfl

lemma splitVec3_smul (t : ℝ) (x : Vec2) (s : ℝ) :
    t • splitVec3 x s = splitVec3 (t • x) (t * s) := by
  ext i; fin_cases i <;> rfl

lemma euclidSq3_splitVec3 (x : Vec2) (s : ℝ) :
    euclidSqFin 3 (splitVec3 x s) = euclidSqFin 2 x + s ^ 2 := by
  unfold euclidSqFin splitVec3
  simp [Fin.sum_univ_three, Fin.sum_univ_two]

lemma euclidDot3_splitVec3 (x y : Vec2) (s t : ℝ) :
    euclidDot3 (splitVec3 x s) (splitVec3 y t) = euclidDot2 x y + s * t := by
  unfold euclidDot3 euclidDot2 splitVec3
  simp [Fin.sum_univ_three, Fin.sum_univ_two]

lemma continuous_splitVec3 : Continuous (fun p : Vec2 × ℝ => splitVec3 p.1 p.2) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact (continuous_apply (0 : Fin 2)).comp (continuous_fst (X := Vec2) (Y := ℝ))
  · exact (continuous_apply (1 : Fin 2)).comp (continuous_fst (X := Vec2) (Y := ℝ))
  · exact continuous_snd

lemma continuous_projVec2 : Continuous projVec2 := by
  refine continuous_pi fun a => ?_
  fin_cases a
  · exact continuous_apply 0
  · exact continuous_apply 1

lemma euclidNorm2_nonneg (x : Vec2) : 0 ≤ euclidNorm2 x :=
  Real.sqrt_nonneg _

lemma sq_euclidNorm2 (x : Vec2) : (euclidNorm2 x) ^ 2 = euclidSqFin 2 x :=
  Real.sq_sqrt (euclidSqFin_nonneg 2 x)

lemma euclidSq2_zero : euclidSqFin 2 (0 : Vec2) = 0 := by
  unfold euclidSqFin; simp

lemma euclidNorm2_zero : euclidNorm2 0 = 0 := by
  unfold euclidNorm2; rw [euclidSq2_zero, Real.sqrt_zero]

lemma euclidNorm2_eq_zero_iff (x : Vec2) : euclidNorm2 x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hsq : euclidSqFin 2 x = 0 := by rw [← sq_euclidNorm2 x, h, zero_pow two_ne_zero]
    unfold euclidSqFin at hsq
    simp only [Fin.sum_univ_two] at hsq
    have h0 : x 0 = 0 := by nlinarith only [hsq, sq_nonneg (x 0), sq_nonneg (x 1)]
    have h1 : x 1 = 0 := by nlinarith only [hsq, sq_nonneg (x 0), sq_nonneg (x 1)]
    ext a; fin_cases a
    · exact h0
    · exact h1
  · rintro rfl; exact euclidNorm2_zero

lemma euclidNorm2_neg (x : Vec2) : euclidNorm2 (-x) = euclidNorm2 x := by
  unfold euclidNorm2 euclidSqFin; simp

lemma euclidNorm2_smul (t : ℝ) (x : Vec2) : euclidNorm2 (t • x) = |t| * euclidNorm2 x := by
  have hsq : euclidSqFin 2 (t • x) = t ^ 2 * euclidSqFin 2 x := by
    unfold euclidSqFin; simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]; ring
  unfold euclidNorm2
  rw [hsq, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]

lemma euclidDot2_cauchy_schwarz_sq (x y : Vec2) :
    (euclidDot2 x y) ^ 2 ≤ euclidSqFin 2 x * euclidSqFin 2 y := by
  unfold euclidDot2 euclidSqFin
  simp only [Fin.sum_univ_two]
  have hlag : (x 0 * y 1 - x 1 * y 0) ^ 2 ≥ 0 := sq_nonneg _
  nlinarith only [hlag]

lemma abs_euclidDot2_le (x y : Vec2) :
    |euclidDot2 x y| ≤ euclidNorm2 x * euclidNorm2 y := by
  rw [← Real.sqrt_sq_eq_abs]
  have h1 := Real.sqrt_le_sqrt (euclidDot2_cauchy_schwarz_sq x y)
  rwa [Real.sqrt_mul (euclidSqFin_nonneg 2 x)] at h1

lemma euclidNorm2_add_le (x y : Vec2) :
    euclidNorm2 (x + y) ≤ euclidNorm2 x + euclidNorm2 y := by
  have hexp : euclidSqFin 2 (x + y) =
      euclidSqFin 2 x + 2 * euclidDot2 x y + euclidSqFin 2 y := by
    unfold euclidSqFin euclidDot2; simp only [Pi.add_apply, Fin.sum_univ_two]; ring
  have hdot := (le_abs_self _).trans (abs_euclidDot2_le x y)
  have hsq : euclidSqFin 2 (x + y) ≤ (euclidNorm2 x + euclidNorm2 y) ^ 2 := by
    rw [hexp, ← sq_euclidNorm2 x, ← sq_euclidNorm2 y]
    nlinarith only [hdot]
  unfold euclidNorm2
  exact (Real.sqrt_le_sqrt hsq).trans_eq
    (Real.sqrt_sq (add_nonneg (euclidNorm2_nonneg x) (euclidNorm2_nonneg y)))

lemma euclidSq2_le_two_mul_norm_sq (x : Vec2) :
    euclidSqFin 2 x ≤ 2 * ‖x‖ ^ 2 := by
  unfold euclidSqFin
  simp only [Fin.sum_univ_two]
  have h0 : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 0
  have h1 : |x 1| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 1
  have hs0 : (x 0) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← sq_abs (x 0)]; exact sq_le_sq' (by linarith only [abs_nonneg (x 0), h0]) h0
  have hs1 : (x 1) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← sq_abs (x 1)]; exact sq_le_sq' (by linarith only [abs_nonneg (x 1), h1]) h1
  linarith only [hs0, hs1]

lemma norm_pi_le_euclidNorm2 (x : Vec2) : ‖x‖ ≤ euclidNorm2 x := by
  refine (pi_norm_le_iff_of_nonneg (euclidNorm2_nonneg x)).mpr fun a => ?_
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  unfold euclidSqFin
  simp only [Fin.sum_univ_two]
  fin_cases a <;> dsimp
  · linarith only [sq_nonneg (x 1)]
  · linarith only [sq_nonneg (x 0)]

lemma mem_euclidBall2_iff_norm {c x : Vec2} {r : ℝ} (hr : 0 < r) :
    x ∈ euclidBall2 c r ↔ euclidNorm2 (x - c) < r := by
  change (0 < r ∧ euclidSqFin 2 (x - c) < r ^ 2) ↔ euclidNorm2 (x - c) < r
  simp only [hr, true_and]
  constructor
  · intro h
    rw [← Real.sqrt_sq hr.le]
    exact Real.sqrt_lt_sqrt (euclidSqFin_nonneg 2 _) h
  · intro h
    rw [← sq_euclidNorm2]
    exact sq_lt_sq' (by linarith only [euclidNorm2_nonneg (x - c), hr]) h

lemma isOpen_euclidBall2 (c : Vec2) (r : ℝ) : IsOpen (euclidBall2 c r) := by
  by_cases hr : 0 < r
  · have heq : euclidBall2 c r = {x : Vec2 | euclidSqFin 2 (x - c) < r ^ 2} := by
      ext x; simp [euclidBall2, hr]
    rw [heq]
    exact isOpen_lt (contDiff_euclidSqFin_sub 2 c).continuous continuous_const
  · have heq : euclidBall2 c r = ∅ := by
      ext x; simp [euclidBall2, hr]
    rw [heq]; exact isOpen_empty

lemma convex_euclidBall2 (c : Vec2) (r : ℝ) : Convex ℝ (euclidBall2 c r) := by
  intro x hx y hy a b ha hb hab
  have hr : 0 < r := hx.1
  rw [mem_euclidBall2_iff_norm hr] at hx hy ⊢
  have hrew : (a • x + b • y) - c = a • (x - c) + b • (y - c) := by
    ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a * x i + b * y i - c i = a * x i + b * y i - (a + b) * c i := by rw [hab, one_mul]
      _ = a * (x i - c i) + b * (y i - c i) := by ring
  rw [hrew]
  have htri := euclidNorm2_add_le (a • (x - c)) (b • (y - c))
  rw [euclidNorm2_smul, euclidNorm2_smul, abs_of_nonneg ha, abs_of_nonneg hb] at htri
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith only [hab]
    subst hb1; simpa using hy
  · have hax : a * euclidNorm2 (x - c) < a * r := mul_lt_mul_of_pos_left hx ha_pos
    have hby : b * euclidNorm2 (y - c) ≤ b * r := mul_le_mul_of_nonneg_left hy.le hb
    have hsum : a * r + b * r = r := by rw [← add_mul, hab, one_mul]
    linarith only [htri, hax, hby, hsum]

/-- A real function `f : Vec2 → ℝ` with `f 0 = 0` and `|f x| ≤ K * |x|²` near `0` has
Fréchet derivative `0` at `0` (`Df(0) = 0`). -/
lemma hasFDerivAt_zero_of_abs_le_euclidSq2
    {f : Vec2 → ℝ} {ρ K : ℝ} (hρ : 0 < ρ) (hK : 0 ≤ K) (hf0 : f 0 = 0)
    (hbd : ∀ x ∈ euclidBall2 0 ρ, |f x| ≤ K * euclidSqFin 2 x) :
    HasFDerivAt f (0 : Vec2 →L[ℝ] ℝ) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  let δ : ℝ := min (ρ / 2) (ε / (2 * K + 1))
  have hδ_pos : 0 < δ := lt_min (half_pos hρ) (by positivity)
  filter_upwards [Metric.ball_mem_nhds (0 : Vec2) hδ_pos] with x hx
  rw [mem_ball, dist_zero_right] at hx
  have hx_B : x ∈ euclidBall2 0 ρ := by
    refine ⟨hρ, ?_⟩
    simp only [sub_zero]
    have h1 := euclidSq2_le_two_mul_norm_sq x
    have h2 : ‖x‖ < ρ / 2 := hx.trans_le (min_le_left _ _)
    have h3 : ‖x‖ ^ 2 < (ρ / 2) ^ 2 :=
      sq_lt_sq' (by linarith only [norm_nonneg x, hρ]) h2
    nlinarith only [h1, h3]
  simp only [zero_add, hf0, sub_zero, _root_.zero_apply, Real.norm_eq_abs]
  have h1 := (hbd x hx_B).trans (mul_le_mul_of_nonneg_left (euclidSq2_le_two_mul_norm_sq x) hK)
  have h2 : ‖x‖ ≤ ε / (2 * K + 1) := hx.le.trans (min_le_right _ _)
  have h3 : (2 * K) * ‖x‖ ≤ ε := by
    have hm := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * K)
    have hlt : (2 * K) * (ε / (2 * K + 1)) ≤ (2 * K + 1) * (ε / (2 * K + 1)) :=
      mul_le_mul_of_nonneg_right (by linarith only) (by positivity)
    have halg : (2 * K + 1) * (ε / (2 * K + 1)) = ε :=
      mul_div_cancel₀ ε (by positivity)
    linarith only [hm, hlt, halg]
  have h4 := mul_le_mul_of_nonneg_right h3 (norm_nonneg x)
  have halg2 : K * (2 * ‖x‖ ^ 2) = ((2 * K) * ‖x‖) * ‖x‖ := by ring
  linarith only [h1, h4, halg2]

lemma euclidDot3_smul_left (t : ℝ) (u v : Vec3) :
    euclidDot3 (t • u) v = t * euclidDot3 u v := by
  unfold euclidDot3; simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring

lemma euclidDot3_smul_right (u : Vec3) (t : ℝ) (v : Vec3) :
    euclidDot3 u (t • v) = t * euclidDot3 u v := by
  unfold euclidDot3; simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring

lemma euclidDot3_neg_right (u v : Vec3) :
    euclidDot3 u (-v) = -euclidDot3 u v := by
  unfold euclidDot3; simp only [Pi.neg_apply, Fin.sum_univ_three]; ring

lemma euclidSq3_crossVec3 (u v : Vec3) :
    euclidSqFin 3 (crossVec3 u v) =
      euclidSqFin 3 u * euclidSqFin 3 v - (euclidDot3 u v) ^ 2 := by
  unfold euclidSqFin euclidDot3 crossVec3
  simp [Fin.sum_univ_three]; ring

lemma euclidDot3_crossVec3_left (u v : Vec3) : euclidDot3 (crossVec3 u v) u = 0 := by
  unfold euclidDot3 crossVec3
  simp [Fin.sum_univ_three]; ring

lemma euclidDot3_crossVec3_right (u v : Vec3) : euclidDot3 (crossVec3 u v) v = 0 := by
  unfold euclidDot3 crossVec3
  simp [Fin.sum_univ_three]; ring

/-- Any `3 × 3` matrix `Q` whose columns `(c₀, c₁, c₂)` form an orthonormal triple satisfies
`Qᵀ * Q = 1`, `Q * Qᵀ = 1`, and `IsUnit Q.det`. -/
lemma orthMatrix3_of_orthonormal_cols
    {c₀ c₁ c₂ : Vec3}
    (h0 : euclidSqFin 3 c₀ = 1) (h1 : euclidSqFin 3 c₁ = 1) (h2 : euclidSqFin 3 c₂ = 1)
    (h01 : euclidDot3 c₀ c₁ = 0) (h02 : euclidDot3 c₀ c₂ = 0) (h12 : euclidDot3 c₁ c₂ = 0) :
    let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => (![c₀, c₁, c₂] j) i
    Q.transpose * Q = 1 ∧ Q * Q.transpose = 1 ∧ IsUnit Q.det := by
  intro Q
  have h00 : euclidDot3 c₀ c₀ = 1 := by rwa [euclidDot3_self]
  have h11 : euclidDot3 c₁ c₁ = 1 := by rwa [euclidDot3_self]
  have h22 : euclidDot3 c₂ c₂ = 1 := by rwa [euclidDot3_self]
  have h10 : euclidDot3 c₁ c₀ = 0 := by rw [euclidDot3_comm, h01]
  have h20 : euclidDot3 c₂ c₀ = 0 := by rw [euclidDot3_comm, h02]
  have h21 : euclidDot3 c₂ c₁ = 0 := by rw [euclidDot3_comm, h12]
  have hQtQ : Q.transpose * Q = 1 := by
    ext a b
    have hentry : (Q.transpose * Q) a b = euclidDot3 (![c₀, c₁, c₂] a) (![c₀, c₁, c₂] b) := by
      simp [Q, Matrix.mul_apply, Matrix.transpose_apply, euclidDot3]
    rw [hentry]
    fin_cases a <;> fin_cases b <;> simp [h00, h11, h22, h01, h02, h12, h10, h20, h21]
  have hdet_sq : Q.det * Q.det = 1 := by
    have hd := congr_arg Matrix.det hQtQ
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hd
  have hQdet : IsUnit Q.det :=
    isUnit_iff_ne_zero.mpr fun h0 => by rw [h0, zero_mul] at hdet_sq; norm_num at hdet_sq
  have hQinv : Q⁻¹ = Q.transpose := Matrix.inv_eq_left_inv hQtQ
  have hQQt : Q * Q.transpose = 1 := by rw [← hQinv]; exact Matrix.mul_nonsing_inv Q hQdet
  exact ⟨hQtQ, hQQt, hQdet⟩

/-- Construct an orthogonal `3 × 3` matrix `Q` whose `2`-nd column (`Q · ![0, 0, 1]`) equals a
prescribed unit vector `e : Vec3` (`euclidSqFin 3 e = 1`). -/
lemma exists_orthMatrix3_col2 {e : Vec3} (he : euclidSqFin 3 e = 1) :
    ∃ Q : Matrix (Fin 3) (Fin 3) ℝ,
      Q.transpose * Q = 1 ∧ Q * Q.transpose = 1 ∧ IsUnit Q.det ∧
      (∀ i : Fin 3, Q i 2 = e i) ∧ Q.mulVec (splitVec3 0 1) = e := by
  let a_seed : Vec3 :=
    if (1 / 2 : ℝ) ≤ (e 0) ^ 2 + (e 1) ^ 2 then ![0, 0, 1] else ![1, 0, 0]
  let w : Vec3 := crossVec3 a_seed e
  have hw_sq_ge : (1 / 2 : ℝ) ≤ euclidSqFin 3 w := by
    have he_exp : (e 0) ^ 2 + (e 1) ^ 2 + (e 2) ^ 2 = 1 := by
      simpa [euclidSqFin, Fin.sum_univ_three] using he
    dsimp [w, a_seed]
    split_ifs with hcond
    · unfold crossVec3 euclidSqFin
      simp [Fin.sum_univ_three]
      linarith only [hcond]
    · unfold crossVec3 euclidSqFin
      simp [Fin.sum_univ_three]
      nlinarith only [hcond, he_exp, sq_nonneg (e 1)]
  have hw_norm_pos : 0 < euclidNorm3 w := by
    rw [euclidNorm3_eq_sqrt]
    exact Real.sqrt_pos.mpr (by linarith only [hw_sq_ge])
  let c₀ : Vec3 := (euclidNorm3 w)⁻¹ • w
  have hc₀_sq : euclidSqFin 3 c₀ = 1 := by
    dsimp [c₀]; rw [euclidSq3_smul, ← sq_euclidNorm3']
    have hne : euclidNorm3 w ≠ 0 := ne_of_gt hw_norm_pos
    field_simp [hne]
  have hc₀_e : euclidDot3 c₀ e = 0 := by
    dsimp [c₀]
    rw [euclidDot3_smul_left, euclidDot3_crossVec3_right, mul_zero]
  let c₁ : Vec3 := crossVec3 e c₀
  have hc₁_sq : euclidSqFin 3 c₁ = 1 := by
    dsimp [c₁]
    rw [euclidSq3_crossVec3, he, hc₀_sq, euclidDot3_comm e c₀, hc₀_e]
    norm_num
  have hc₀_c₁ : euclidDot3 c₀ c₁ = 0 := by
    rw [euclidDot3_comm]; exact euclidDot3_crossVec3_right e c₀
  have hc₁_e : euclidDot3 c₁ e = 0 := euclidDot3_crossVec3_left e c₀
  let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => (![c₀, c₁, e] j) i
  obtain ⟨hQtQ, hQQt, hQdet⟩ :=
    orthMatrix3_of_orthonormal_cols hc₀_sq hc₁_sq he hc₀_c₁ hc₀_e hc₁_e
  refine ⟨Q, hQtQ, hQQt, hQdet, fun i => rfl, ?_⟩
  ext i
  simp [Q, splitVec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Orthogonal invariance of `euclidDot3`, `euclidSqFin 3`, `euclidNorm3`, `euclidBall3`,
`frontier`, and `extNormalCone3` under `z ↦ Q *ᵥ z` (`Qᵀ * Q = 1`, `Q * Qᵀ = 1`, `IsUnit Q.det`). -/
lemma orthMatrix3_euclid_and_cone_invariance
    {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQtQ : Q.transpose * Q = 1) (_hQQt : Q * Q.transpose = 1) (hQdet : IsUnit Q.det) :
    (∀ u v : Vec3, euclidDot3 (Q.mulVec u) (Q.mulVec v) = euclidDot3 u v) ∧
    (∀ u : Vec3, euclidSqFin 3 (Q.mulVec u) = euclidSqFin 3 u) ∧
    (∀ u : Vec3, euclidNorm3 (Q.mulVec u) = euclidNorm3 u) ∧
    (∀ c z : Vec3, ∀ r : ℝ, Q.mulVec z ∈ euclidBall3 (Q.mulVec c) r ↔ z ∈ euclidBall3 c r) ∧
    (∀ (H₀ : Set Vec3) (z : Vec3),
      z ∈ frontier {w : Vec3 | Q.mulVec w ∈ H₀} ↔ Q.mulVec z ∈ frontier H₀) ∧
    (∀ (H₀ : Set Vec3) (z ν : Vec3),
      ν ∈ extNormalCone3 {w : Vec3 | Q.mulVec w ∈ H₀} z ↔
        Q.mulVec ν ∈ extNormalCone3 H₀ (Q.mulVec z)) := by
  have hdot : ∀ u v : Vec3, euclidDot3 (Q.mulVec u) (Q.mulVec v) = euclidDot3 u v := by
    intro u v
    have h1 : euclidDot3 (Q.mulVec u) (Q.mulVec v) =
        euclidDot3 u ((Q.transpose * Q).mulVec v) := by
      unfold euclidDot3
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_three]
      ring
    rw [h1, hQtQ, Matrix.one_mulVec]
  have hsq : ∀ u : Vec3, euclidSqFin 3 (Q.mulVec u) = euclidSqFin 3 u := by
    intro u; rw [← euclidDot3_self, ← euclidDot3_self]; exact hdot u u
  have hnorm : ∀ u : Vec3, euclidNorm3 (Q.mulVec u) = euclidNorm3 u := by
    intro u; rw [euclidNorm3_eq_sqrt, euclidNorm3_eq_sqrt, hsq u]
  have hball : ∀ c z : Vec3, ∀ r : ℝ,
      Q.mulVec z ∈ euclidBall3 (Q.mulVec c) r ↔ z ∈ euclidBall3 c r := by
    intro c z r
    change (0 < r ∧ euclidSqFin 3 (Q.mulVec z - Q.mulVec c) < r ^ 2) ↔
      (0 < r ∧ euclidSqFin 3 (z - c) < r ^ 2)
    rw [← Matrix.mulVec_sub, hsq (z - c)]
  have hfr : ∀ (H₀ : Set Vec3) (z : Vec3),
      z ∈ frontier {w : Vec3 | Q.mulVec w ∈ H₀} ↔ Q.mulVec z ∈ frontier H₀ := by
    intro H₀ z
    let e := linearChartHomeomorph3 0 Q hQdet
    have he : ∀ w : Vec3, e w = Q.mulVec w := fun w => zero_add (Q.mulVec w)
    have hset : {w : Vec3 | Q.mulVec w ∈ H₀} = e ⁻¹' H₀ := by ext w; simp [he]
    rw [hset, ← e.preimage_frontier H₀]
    simp [he]
  have hcone : ∀ (H₀ : Set Vec3) (z ν : Vec3),
      ν ∈ extNormalCone3 {w : Vec3 | Q.mulVec w ∈ H₀} z ↔
        Q.mulVec ν ∈ extNormalCone3 H₀ (Q.mulVec z) := by
    intro H₀ z ν
    have hlin := @mem_extNormalCone3_linearChart_iff H₀ 0 Q hQdet z (Q.mulVec ν)
    simp only [zero_add, Matrix.mulVec_mulVec, hQtQ, Matrix.one_mulVec] at hlin
    exact hlin.symm
  exact ⟨hdot, hsq, hnorm, hball, hfr, hcone⟩

/-- **Elementary separation of a pointed cone in `V₀^⊥ ⊂ ℝ³`**: if `C ⊆ ℝ³` is closed under
addition and nonnegative scaling, pointed (`α ∈ C → -α ∈ C → α = 0`), orthogonal to a nonzero
vector `V₀ ∈ ℝ³`, and its unit cross-section `S_C = {ν ∈ C | |ν|² = 1}` is closed and nonempty,
then there exist a unit vector `E ∈ ℝ³` (`euclidSqFin 3 E = 1`) and `c ∈ (0, 1 / 2]` such that
`2 * c < euclidDot3 ν E` for every `ν ∈ S_C`. -/
lemma exists_separating_unit_of_pointed_orth_cone3
    {C : Set Vec3}
    (hadd : ∀ {α β : Vec3}, α ∈ C → β ∈ C → α + β ∈ C)
    (hsmul : ∀ {α : Vec3}, α ∈ C → ∀ {t : ℝ}, 0 ≤ t → t • α ∈ C)
    (hpointed : ∀ α ∈ C, -α ∈ C → α = 0)
    {V₀ : Vec3} (hV₀_ne : V₀ ≠ 0) (horth : ∀ α ∈ C, euclidDot3 α V₀ = 0)
    (hSC_closed : IsClosed {ν ∈ C | euclidSqFin 3 ν = 1})
    {ν₀ : Vec3} (hν₀_C : ν₀ ∈ C) (hν₀_sq : euclidSqFin 3 ν₀ = 1) :
    ∃ (E : Vec3) (c : ℝ),
      euclidSqFin 3 E = 1 ∧ 0 < c ∧ c ≤ 1 / 2 ∧
      ∀ ν ∈ C, euclidSqFin 3 ν = 1 → 2 * c < euclidDot3 ν E := by
  let S_C : Set Vec3 := {ν ∈ C | euclidSqFin 3 ν = 1}
  have hSC_cpt : IsCompact S_C := by
    refine (isCompact_euclidClosedBall3 0 1).of_isClosed_subset hSC_closed fun ν hν => ?_
    refine ⟨zero_le_one, ?_⟩
    simp only [sub_zero, hν.2, one_pow, le_rfl]
  have hν₀_SC : ν₀ ∈ S_C := ⟨hν₀_C, hν₀_sq⟩
  have hν₀_ne : ν₀ ≠ 0 := by
    intro h0; rw [h0] at hν₀_sq; unfold euclidSqFin at hν₀_sq; simp at hν₀_sq
  have hV₀_pos : 0 < euclidNorm3 V₀ :=
    lt_of_le_of_ne (euclidNorm3_nonneg V₀) fun h0 =>
      hV₀_ne ((euclidNorm3_eq_zero_iff V₀).mp h0.symm)
  let u₀ : Vec3 := (euclidNorm3 V₀)⁻¹ • V₀
  have hu₀_sq : euclidSqFin 3 u₀ = 1 := by
    dsimp [u₀]; rw [euclidSq3_smul, ← sq_euclidNorm3']
    have hne : euclidNorm3 V₀ ≠ 0 := ne_of_gt hV₀_pos
    field_simp [hne]
  have hu₀_orth : ∀ α ∈ C, euclidDot3 α u₀ = 0 := by
    intro α hα
    dsimp [u₀]; rw [euclidDot3_smul_right, horth α hα, mul_zero]
  let w₀ : Vec3 := crossVec3 u₀ ν₀
  have hw₀_sq : euclidSqFin 3 w₀ = 1 := by
    dsimp [w₀]
    rw [euclidSq3_crossVec3, hu₀_sq, hν₀_sq, euclidDot3_comm u₀ ν₀, hu₀_orth ν₀ hν₀_C]
    norm_num
  have hu₀_ν₀ : euclidDot3 u₀ ν₀ = 0 := by rw [euclidDot3_comm]; exact hu₀_orth ν₀ hν₀_C
  have hu₀_w₀ : euclidDot3 u₀ w₀ = 0 := by
    rw [euclidDot3_comm]; exact euclidDot3_crossVec3_left u₀ ν₀
  have hν₀_w₀ : euclidDot3 ν₀ w₀ = 0 := by
    rw [euclidDot3_comm]; exact euclidDot3_crossVec3_right u₀ ν₀
  -- Orthonormal frame expansion in `(u₀, ν₀, w₀)` on `C`
  have hdecomp_w₀ : ∀ α ∈ C,
      α = (euclidDot3 α ν₀) • ν₀ + (euclidDot3 α w₀) • w₀ ∧
      euclidSqFin 3 α = (euclidDot3 α ν₀) ^ 2 + (euclidDot3 α w₀) ^ 2 := by
    obtain ⟨_, hMMt, _⟩ :=
      orthMatrix3_of_orthonormal_cols hu₀_sq hν₀_sq hw₀_sq hu₀_ν₀ hu₀_w₀ hν₀_w₀
    let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => (![u₀, ν₀, w₀] j) i
    change M * M.transpose = 1 at hMMt
    intro α hα
    have hαu : euclidDot3 α u₀ = 0 := hu₀_orth α hα
    have hexp : α = (M * M.transpose).mulVec α := by rw [hMMt, Matrix.one_mulVec]
    have h1 : α = (euclidDot3 α ν₀) • ν₀ + (euclidDot3 α w₀) • w₀ := by
      ext i
      have hi := congr_fun hexp i
      rw [← Matrix.mulVec_mulVec] at hi
      have hMtv : M.transpose.mulVec α = ![euclidDot3 α u₀, euclidDot3 α ν₀, euclidDot3 α w₀] := by
        ext j; fin_cases j <;>
          simp [M, Matrix.mulVec, dotProduct, euclidDot3, Fin.sum_univ_three, mul_comm]
      rw [hMtv, hαu] at hi
      simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hi ⊢
      linarith only [hi]
    refine ⟨h1, ?_⟩
    conv_lhs => rw [h1]
    rw [← euclidDot3_self]
    have hd : euclidDot3 ((euclidDot3 α ν₀) • ν₀ + (euclidDot3 α w₀) • w₀)
        ((euclidDot3 α ν₀) • ν₀ + (euclidDot3 α w₀) • w₀) =
        (euclidDot3 α ν₀) ^ 2 * euclidDot3 ν₀ ν₀ +
        2 * (euclidDot3 α ν₀) * (euclidDot3 α w₀) * euclidDot3 ν₀ w₀ +
        (euclidDot3 α w₀) ^ 2 * euclidDot3 w₀ w₀ := by
      unfold euclidDot3; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    rw [hd, euclidDot3_self ν₀, hν₀_sq, hν₀_w₀, euclidDot3_self w₀, hw₀_sq]
    ring
  -- Helper ruling out nonpositive combinations along `ν₀`
  have hno_nonpos_comb :
      ∀ {ν₁ ν₂ : Vec3} {a₁ a₂ : ℝ},
        ν₁ ∈ S_C → ν₂ ∈ S_C → 0 < a₁ → 0 < a₂ →
        a₁ * euclidDot3 ν₁ w₀ + a₂ * euclidDot3 ν₂ w₀ = 0 →
        0 < a₁ * euclidDot3 ν₁ ν₀ + a₂ * euclidDot3 ν₂ ν₀ := by
    intro ν₁ ν₂ a₁ a₂ hν₁ hν₂ ha₁ ha₂ hw_zero
    let γ : Vec3 := a₁ • ν₁ + a₂ • ν₂
    have hγ_C : γ ∈ C := hadd (hsmul hν₁.1 ha₁.le) (hsmul hν₂.1 ha₂.le)
    have hγ_w : euclidDot3 γ w₀ = 0 := by
      have : euclidDot3 γ w₀ = a₁ * euclidDot3 ν₁ w₀ + a₂ * euclidDot3 ν₂ w₀ := by
        dsimp [γ]; unfold euclidDot3
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      rw [this, hw_zero]
    have hγ_ν : euclidDot3 γ ν₀ = a₁ * euclidDot3 ν₁ ν₀ + a₂ * euclidDot3 ν₂ ν₀ := by
      dsimp [γ]; unfold euclidDot3
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    have hγ_eq : γ = (euclidDot3 γ ν₀) • ν₀ := by
      have hd := (hdecomp_w₀ γ hγ_C).1
      rw [hγ_w, zero_smul, add_zero] at hd; exact hd
    by_contra hle; push Not at hle
    rw [← hγ_ν] at hle
    rcases eq_or_lt_of_le hle with h0 | hneg
    · rw [h0, zero_smul] at hγ_eq
      have hnν₁ : -ν₁ = (a₁⁻¹ * a₂) • ν₂ := by
        ext i
        have hi := congr_fun hγ_eq i
        dsimp [γ] at hi
        simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at hi ⊢
        have ha₁_ne : a₁ ≠ 0 := ne_of_gt ha₁
        field_simp [ha₁_ne]
        linarith only [hi]
      have hnν₁_C : -ν₁ ∈ C := by
        rw [hnν₁]; exact hsmul hν₂.1 (mul_nonneg (inv_nonneg.mpr ha₁.le) ha₂.le)
      have hν₁_0 := hpointed ν₁ hν₁.1 hnν₁_C
      have hsq1 := hν₁.2
      rw [hν₁_0] at hsq1; unfold euclidSqFin at hsq1; simp at hsq1
    · let s_γ : ℝ := euclidDot3 γ ν₀
      have hs_neg : s_γ < 0 := hneg
      have hs_eq : γ = s_γ • ν₀ := hγ_eq
      have hnν₀ : -ν₀ = (-s_γ)⁻¹ • γ := by
        rw [hs_eq, smul_smul]
        have hne : s_γ ≠ 0 := ne_of_lt hs_neg
        have hmul : (-s_γ)⁻¹ * s_γ = -1 := by field_simp [hne]
        rw [hmul, neg_one_smul]
      have hnν₀_C : -ν₀ ∈ C := by
        rw [hnν₀]; exact hsmul hγ_C (inv_nonneg.mpr (neg_nonneg.mpr hneg.le))
      exact hν₀_ne (hpointed ν₀ hν₀_C hnν₀_C)
  let S_neg : Set Vec3 := {ν ∈ S_C | euclidDot3 ν ν₀ ≤ 0}
  have hSneg_w_ne0 : ∀ ν ∈ S_neg, euclidDot3 ν w₀ ≠ 0 := by
    intro ν ⟨hν_SC, hν_le⟩ hw0
    obtain ⟨hdec, hsq⟩ := hdecomp_w₀ ν hν_SC.1
    rw [hν_SC.2, hw0, zero_pow two_ne_zero, add_zero] at hsq
    have h_m1 : euclidDot3 ν ν₀ = -1 := by nlinarith only [hsq, hν_le]
    rw [h_m1, hw0, neg_one_smul, zero_smul, add_zero] at hdec
    have hnν₀_C : -ν₀ ∈ C := hdec ▸ hν_SC.1
    exact hν₀_ne (hpointed ν₀ hν₀_C hnν₀_C)
  -- Orient `w₁ ∈ {w₀, -w₀}` so `euclidDot3 ν w₁ > 0` on `S_neg`
  classical
  let w₁ : Vec3 := if ∃ ν ∈ S_neg, euclidDot3 ν w₀ < 0 then -w₀ else w₀
  have hw₁_sq : euclidSqFin 3 w₁ = 1 := by
    dsimp [w₁]; split_ifs
    · unfold euclidSqFin at hw₀_sq ⊢; simpa [neg_sq] using hw₀_sq
    · exact hw₀_sq
  have hν₀_w₁ : euclidDot3 ν₀ w₁ = 0 := by
    dsimp [w₁]; split_ifs
    · rw [euclidDot3_neg_right, hν₀_w₀, neg_zero]
    · exact hν₀_w₀
  have hSneg_w₁_pos : ∀ ν ∈ S_neg, 0 < euclidDot3 ν w₁ := by
    intro ν hν
    dsimp [w₁]; split_ifs with hex
    · rcases hex with ⟨ν_m, hν_m, hlt_m⟩
      have hne := hSneg_w_ne0 ν hν
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [euclidDot3_neg_right]; linarith only [hlt]
      · exfalso
        have hpos := hno_nonpos_comb hν.1 hν_m.1 (neg_pos.mpr hlt_m) hgt (by ring)
        have h1 : (-euclidDot3 ν_m w₀) * euclidDot3 ν ν₀ ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr hlt_m.le) hν.2
        have h2 : (euclidDot3 ν w₀) * euclidDot3 ν_m ν₀ ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hgt.le hν_m.2
        linarith only [hpos, h1, h2]
    · push Not at hex
      exact lt_of_le_of_ne (hex ν hν) (hSneg_w_ne0 ν hν).symm
  -- Helper extracting `(E, c)` from any nonzero vector `W` with `euclidDot3 ν W > 0` on `S_C`
  have hfinish_of_pos_on_SC :
      ∀ (W : Vec3), euclidSqFin 3 W > 0 → (∀ ν ∈ S_C, 0 < euclidDot3 ν W) →
        ∃ (E : Vec3) (c : ℝ),
          euclidSqFin 3 E = 1 ∧ 0 < c ∧ c ≤ 1 / 2 ∧
          ∀ ν ∈ C, euclidSqFin 3 ν = 1 → 2 * c < euclidDot3 ν E := by
    intro W hW_sq hW_pos
    have hWn_pos : 0 < euclidNorm3 W := by rw [euclidNorm3_eq_sqrt]; exact Real.sqrt_pos.mpr hW_sq
    let E : Vec3 := (euclidNorm3 W)⁻¹ • W
    have hE_sq : euclidSqFin 3 E = 1 := by
      dsimp [E]; rw [euclidSq3_smul, ← sq_euclidNorm3']
      have hne : euclidNorm3 W ≠ 0 := ne_of_gt hWn_pos
      field_simp [hne]
    have hdotE_cont : Continuous (fun ν : Vec3 => euclidDot3 ν E) := by
      unfold euclidDot3
      exact continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).mul continuous_const
    obtain ⟨ν_min, hν_min_SC, hmin_E⟩ :=
      hSC_cpt.exists_isMinOn ⟨ν₀, hν₀_SC⟩ hdotE_cont.continuousOn
    have hm_pos : 0 < euclidDot3 ν_min E := by
      have hlin : euclidDot3 ν_min E = (euclidNorm3 W)⁻¹ * euclidDot3 ν_min W := by
        dsimp [E]; unfold euclidDot3
        simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      rw [hlin]
      exact mul_pos (inv_pos.mpr hWn_pos) (hW_pos ν_min hν_min_SC)
    let c : ℝ := min (1 / 2) (euclidDot3 ν_min E / 3)
    have hc_pos : 0 < c := lt_min (by norm_num) (by positivity)
    refine ⟨E, c, hE_sq, hc_pos, min_le_left _ _, fun ν hνC hν1 => ?_⟩
    have hle : euclidDot3 ν_min E ≤ euclidDot3 ν E := hmin_E ⟨hνC, hν1⟩
    have hc_le : c ≤ euclidDot3 ν_min E / 3 := min_le_right _ _
    linarith only [hle, hc_le, hm_pos]
  -- Case split on `S_neg = ∅` vs `S_neg.Nonempty`
  by_cases hSneg_emp : S_neg = ∅
  · apply hfinish_of_pos_on_SC ν₀ (by linarith only [hν₀_sq])
    intro ν hν
    by_contra hle; push Not at hle
    have hmem : ν ∈ S_neg := ⟨hν, hle⟩
    rw [hSneg_emp] at hmem; exact hmem
  · obtain ⟨ν_n0, hν_n0⟩ := Set.nonempty_iff_ne_empty.mpr hSneg_emp
    have hdot_ν₀_cont : Continuous (fun ν : Vec3 => euclidDot3 ν ν₀) := by
      unfold euclidDot3
      exact continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).mul continuous_const
    have hdot_w₁_cont : Continuous (fun ν : Vec3 => euclidDot3 ν w₁) := by
      unfold euclidDot3
      exact continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).mul continuous_const
    have hSneg_cpt : IsCompact S_neg :=
      hSC_cpt.inter_right (isClosed_le hdot_ν₀_cont continuous_const)
    -- Ratio `(-euclidDot3 ν ν₀) / euclidDot3 ν w₁` attains its maximum `M₁ ≥ 0` on compact `S_neg`
    have hratio_cont : ContinuousOn (fun ν : Vec3 => (-euclidDot3 ν ν₀) / euclidDot3 ν w₁) S_neg :=
      hdot_ν₀_cont.neg.continuousOn.div hdot_w₁_cont.continuousOn
        fun ν hν => ne_of_gt (hSneg_w₁_pos ν hν)
    obtain ⟨ν_star, hν_star, hM₁_max⟩ :=
      hSneg_cpt.exists_isMaxOn ⟨ν_n0, hν_n0⟩ hratio_cont
    let M₁ : ℝ := (-euclidDot3 ν_star ν₀) / euclidDot3 ν_star w₁
    have hy_star_pos : 0 < euclidDot3 ν_star w₁ := hSneg_w₁_pos ν_star hν_star
    have hM₁_nn : 0 ≤ M₁ :=
      div_nonneg (neg_nonneg.mpr hν_star.2) hy_star_pos.le
    have hM₁_rel : -euclidDot3 ν_star ν₀ = M₁ * euclidDot3 ν_star w₁ :=
      (div_mul_cancel₀ _ (ne_of_gt hy_star_pos)).symm
    -- Every `ν ∈ S_C` with `euclidDot3 ν w₁ ≤ 0` satisfies `0 < euclidDot3 ν ν₀ + M₁ * euclidDot3 ν w₁`
    let S_y_neg : Set Vec3 := {ν ∈ S_C | euclidDot3 ν w₁ ≤ 0}
    have hpos_on_Sy_neg : ∀ ν ∈ S_y_neg, 0 < euclidDot3 ν ν₀ + M₁ * euclidDot3 ν w₁ := by
      intro ν ⟨hν_SC, hy_le⟩
      rcases eq_or_lt_of_le hy_le with hy0 | hy_lt
      · rw [hy0, mul_zero, add_zero]
        by_contra hx_le; push Not at hx_le
        have := hSneg_w₁_pos ν ⟨hν_SC, hx_le⟩
        linarith only [this, hy0]
      · -- Combine `ν_star ∈ S_neg` and `ν` (`euclidDot3 ν w₁ < 0`) with positive weights!
        have hw_comb : (-euclidDot3 ν w₁) * euclidDot3 ν_star w₀ +
            (euclidDot3 ν_star w₁) * euclidDot3 ν w₀ = 0 := by
          dsimp [w₁]
          split_ifs
          · rw [euclidDot3_neg_right, euclidDot3_neg_right]; ring
          · ring
        have hx_comb := hno_nonpos_comb hν_star.1 hν_SC (neg_pos.mpr hy_lt) hy_star_pos hw_comb
        have hfactor : (-euclidDot3 ν w₁) * euclidDot3 ν_star ν₀ +
            (euclidDot3 ν_star w₁) * euclidDot3 ν ν₀ =
            (euclidDot3 ν_star w₁) * (euclidDot3 ν ν₀ + M₁ * euclidDot3 ν w₁) := by
          have hx_star : euclidDot3 ν_star ν₀ = -(M₁ * euclidDot3 ν_star w₁) := by
            linarith only [hM₁_rel]
          rw [hx_star]; ring
        rw [hfactor] at hx_comb
        exact (mul_pos_iff_of_pos_left hy_star_pos).mp hx_comb
    by_cases hSy_emp : S_y_neg = ∅
    · apply hfinish_of_pos_on_SC w₁ (by linarith only [hw₁_sq])
      intro ν hν
      by_contra hle; push Not at hle
      have hmem : ν ∈ S_y_neg := ⟨hν, hle⟩
      rw [hSy_emp] at hmem; exact hmem
    · obtain ⟨ν_y0, hν_y0⟩ := Set.nonempty_iff_ne_empty.mpr hSy_emp
      have hSy_cpt : IsCompact S_y_neg :=
        hSC_cpt.inter_right (isClosed_le hdot_w₁_cont continuous_const)
      have hcomb_cont : Continuous (fun ν : Vec3 => euclidDot3 ν ν₀ + M₁ * euclidDot3 ν w₁) :=
        hdot_ν₀_cont.add (continuous_const.mul hdot_w₁_cont)
      obtain ⟨ν_ymin, hν_ymin, hδ₂_min⟩ :=
        hSy_cpt.exists_isMinOn ⟨ν_y0, hν_y0⟩ hcomb_cont.continuousOn
      let δ₂ : ℝ := euclidDot3 ν_ymin ν₀ + M₁ * euclidDot3 ν_ymin w₁
      have hδ₂_pos : 0 < δ₂ := hpos_on_Sy_neg ν_ymin hν_ymin
      let k : ℝ := M₁ + δ₂ / 2
      have hk_pos : 0 < k := by change 0 < M₁ + δ₂ / 2; linarith only [hM₁_nn, hδ₂_pos]
      let W : Vec3 := ν₀ + k • w₁
      have hW_sq : euclidSqFin 3 W = 1 + k ^ 2 := by
        rw [← euclidDot3_self]
        have hd : euclidDot3 W W =
            euclidDot3 ν₀ ν₀ + 2 * k * euclidDot3 ν₀ w₁ + k ^ 2 * euclidDot3 w₁ w₁ := by
          dsimp [W]; unfold euclidDot3
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
        rw [hd, euclidDot3_self ν₀, hν₀_sq, hν₀_w₁, euclidDot3_self w₁, hw₁_sq]; ring
      apply hfinish_of_pos_on_SC W (by rw [hW_sq]; positivity)
      intro ν hν_SC
      have hdotW : euclidDot3 ν W = euclidDot3 ν ν₀ + k * euclidDot3 ν w₁ := by
        dsimp [W]; unfold euclidDot3
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      rw [hdotW]
      by_cases hy_le : euclidDot3 ν w₁ ≤ 0
      · have hge_δ₂ : δ₂ ≤ euclidDot3 ν ν₀ + M₁ * euclidDot3 ν w₁ := hδ₂_min ⟨hν_SC, hy_le⟩
        have hy_ge_m1 : -1 ≤ euclidDot3 ν w₁ := by
          have hcs := abs_euclidDot3_le ν w₁
          rw [hν_SC.2, hw₁_sq] at hcs
          norm_num at hcs
          exact (abs_le.mp hcs).1
        have hhalf : -(δ₂ / 2) ≤ (δ₂ / 2) * euclidDot3 ν w₁ := by
          have hm := mul_le_mul_of_nonneg_left hy_ge_m1 (by positivity : 0 ≤ δ₂ / 2)
          linarith only [hm]
        have hexp_k : euclidDot3 ν ν₀ + k * euclidDot3 ν w₁ =
            (euclidDot3 ν ν₀ + M₁ * euclidDot3 ν w₁) + (δ₂ / 2) * euclidDot3 ν w₁ := by
          dsimp [k]; ring
        linarith only [hexp_k, hge_δ₂, hhalf, hδ₂_pos]
      · push Not at hy_le
        by_cases hx_le : euclidDot3 ν ν₀ ≤ 0
        · have hrat_le : (-euclidDot3 ν ν₀) / euclidDot3 ν w₁ ≤ M₁ := hM₁_max ⟨hν_SC, hx_le⟩
          have hxM_nn : 0 ≤ euclidDot3 ν ν₀ + M₁ * euclidDot3 ν w₁ := by
            have hm := (div_le_iff₀ hy_le).mp hrat_le
            linarith only [hm]
          have hhalf_pos : 0 < (δ₂ / 2) * euclidDot3 ν w₁ := mul_pos (half_pos hδ₂_pos) hy_le
          have hexp_k : euclidDot3 ν ν₀ + k * euclidDot3 ν w₁ =
              (euclidDot3 ν ν₀ + M₁ * euclidDot3 ν w₁) + (δ₂ / 2) * euclidDot3 ν w₁ := by
            dsimp [k]; ring
          linarith only [hexp_k, hxM_nn, hhalf_pos]
        · push Not at hx_le
          have hky_pos : 0 < k * euclidDot3 ν w₁ := mul_pos hk_pos hy_le
          linarith only [hx_le, hky_pos]

/-- **Shared Lipschitz and Semiconvexity Helper `(4.38)` / `(4.41)`**:
if `v : Vec2 → ℝ` on `B_x = euclidBall2 0 ρ_x` (`2 * ρ_x ≤ c * R₀ / 4`, `|v x| ≤ δ_s ≤ c * R₀ / 4`,
`0 < R₀`, `0 < c ≤ 1`) admits at each `x ∈ B_x` a unit vector `ν_x ∈ ℝ³` (`euclidSqFin 3 ν_x = 1`)
with `ν_x 2 ≤ -c` and
`euclidDot3 ν_x ((y, v y) - (x, v x)) ≤ (2 * R₀)⁻¹ * |(y, v y) - (x, v x)|²` for all `y ∈ B_x`,
then `v` is `(2 / c)`-Lipschitz on `B_x` and `x ↦ v x + C' * euclidSqFin 2 x` is convex on `B_x`
with `C' = (1 + (2 / c) ^ 2) / (2 * c * R₀)`. -/
lemma lipschitz_and_semiconvex_of_lower_normal_bound
    {R₀ c ρ_x δ_s : ℝ} (hR₀ : 0 < R₀) (hc_pos : 0 < c) (hc_le1 : c ≤ 1)
    (hρ_pos : 0 < ρ_x) (h2ρ_le : 2 * ρ_x ≤ c * R₀ / 4) (hδ_le : δ_s ≤ c * R₀ / 4)
    {v : Vec2 → ℝ} (hv_bd : ∀ x ∈ euclidBall2 0 ρ_x, |v x| ≤ δ_s)
    (hnorm_bd : ∀ x ∈ euclidBall2 0 ρ_x, ∃ ν : Vec3,
      euclidSqFin 3 ν = 1 ∧ ν 2 ≤ -c ∧
      ∀ y ∈ euclidBall2 0 ρ_x,
        euclidDot3 ν (splitVec3 y (v y) - splitVec3 x (v x)) ≤
          (1 / (2 * R₀)) * euclidSqFin 3 (splitVec3 y (v y) - splitVec3 x (v x))) :
    let C' : ℝ := (1 + (2 / c) ^ 2) / (2 * c * R₀)
    0 ≤ C' ∧
    (∀ x ∈ euclidBall2 0 ρ_x, ∀ y ∈ euclidBall2 0 ρ_x,
      |v y - v x| ≤ (2 / c) * euclidNorm2 (y - x)) ∧
    ConvexOn ℝ (euclidBall2 0 ρ_x) (fun x => v x + C' * euclidSqFin 2 x) := by
  intro C'
  have hC'_nn : 0 ≤ C' := by dsimp [C']; positivity
  have hone_side : ∀ x ∈ euclidBall2 0 ρ_x, ∀ y ∈ euclidBall2 0 ρ_x,
      v y ≤ v x → v x - v y ≤ (2 / c) * euclidNorm2 (y - x) := by
    intro x hx y hy hvy_le
    obtain ⟨ν, hν_sq, hν2_le, hineq⟩ := hnorm_bd x hx
    have hxy := hineq y hy
    conv at hxy => lhs; rw [← splitVec3_projVec2 ν]
    rw [splitVec3_sub, euclidDot3_splitVec3, euclidSq3_splitVec3] at hxy
    have hproj_le1 : euclidNorm2 (projVec2 ν) ≤ 1 := by
      have h1 : euclidSqFin 2 (projVec2 ν) ≤ 1 := by
        have h3 := hν_sq
        unfold euclidSqFin at h3
        unfold euclidSqFin projVec2
        simp only [Fin.sum_univ_three, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one] at h3 ⊢
        linarith only [h3, sq_nonneg (ν 2)]
      unfold euclidNorm2
      exact (Real.sqrt_le_sqrt h1).trans_eq Real.sqrt_one
    have hdot_lo : -euclidNorm2 (y - x) ≤ euclidDot2 (projVec2 ν) (y - x) := by
      have h1 := (neg_le_abs _).trans (abs_euclidDot2_le (projVec2 ν) (y - x))
      have h2 := mul_le_mul_of_nonneg_right hproj_le1 (euclidNorm2_nonneg (y - x))
      linarith only [h1, h2]
    let Δs : ℝ := v x - v y
    have hΔs_nn : 0 ≤ Δs := sub_nonneg.mpr hvy_le
    have hΔs_le : Δs ≤ c * R₀ / 2 := by
      have h1 := (abs_le.mp (hv_bd x hx)).2
      have h2 := (abs_le.mp (hv_bd y hy)).1
      dsimp [Δs]; linarith only [h1, h2, hδ_le]
    have hνs_lo : c * Δs ≤ ν 2 * (v y - v x) := by
      have heq : ν 2 * (v y - v x) = (-ν 2) * Δs := by dsimp [Δs]; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right (by linarith only [hν2_le]) hΔs_nn
    have hdx_lt_R₀ : euclidNorm2 (y - x) ≤ R₀ := by
      have hx_n := (mem_euclidBall2_iff_norm hρ_pos).mp hx
      have hy_n := (mem_euclidBall2_iff_norm hρ_pos).mp hy
      simp only [sub_zero] at hx_n hy_n
      have hrew : y - x = y + (-x) := sub_eq_add_neg y x
      have htri := euclidNorm2_add_le y (-x)
      rw [← hrew, euclidNorm2_neg] at htri
      have hcR : c * R₀ ≤ 1 * R₀ := mul_le_mul_of_nonneg_right hc_le1 hR₀.le
      linarith only [htri, hx_n, hy_n, h2ρ_le, hcR, hR₀]
    have hrhs1 : (1 / (2 * R₀)) * euclidSqFin 2 (y - x) ≤ (1 / 2) * euclidNorm2 (y - x) := by
      rw [← sq_euclidNorm2 (y - x), sq]
      have hm := mul_le_mul_of_nonneg_right hdx_lt_R₀ (euclidNorm2_nonneg (y - x))
      have hm2 := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 1 / (2 * R₀))
      have halg : (1 / (2 * R₀)) * (R₀ * euclidNorm2 (y - x)) = (1 / 2) * euclidNorm2 (y - x) := by
        field_simp [ne_of_gt hR₀]
      linarith only [hm2, halg]
    have hrhs2 : (1 / (2 * R₀)) * (v y - v x) ^ 2 ≤ (c / 4) * Δs := by
      have hsq_eq : (v y - v x) ^ 2 = Δs * Δs := by dsimp [Δs]; ring
      rw [hsq_eq]
      have hm := mul_le_mul_of_nonneg_right hΔs_le hΔs_nn
      have hm2 := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 1 / (2 * R₀))
      have halg : (1 / (2 * R₀)) * ((c * R₀ / 2) * Δs) = (c / 4) * Δs := by
        field_simp [ne_of_gt hR₀]; ring
      linarith only [hm2, halg]
    have hcomb : (3 * c / 4) * Δs ≤ (3 / 2) * euclidNorm2 (y - x) := by
      have hadd_r : (1 / (2 * R₀)) * (euclidSqFin 2 (y - x) + (v y - v x) ^ 2) =
          (1 / (2 * R₀)) * euclidSqFin 2 (y - x) + (1 / (2 * R₀)) * (v y - v x) ^ 2 := by ring
      linarith only [hxy, hdot_lo, hνs_lo, hrhs1, hrhs2, hadd_r]
    have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 4 / (3 * c))
    have halg_l : (4 / (3 * c)) * ((3 * c / 4) * Δs) = Δs := by
      field_simp [ne_of_gt hc_pos]
    have halg_r : (4 / (3 * c)) * ((3 / 2) * euclidNorm2 (y - x)) =
        (2 / c) * euclidNorm2 (y - x) := by
      field_simp [ne_of_gt hc_pos]; ring
    linarith only [hmul, halg_l, halg_r]
  have hlip : ∀ x ∈ euclidBall2 0 ρ_x, ∀ y ∈ euclidBall2 0 ρ_x,
      |v y - v x| ≤ (2 / c) * euclidNorm2 (y - x) := by
    intro x hx y hy
    rcases le_total (v y) (v x) with hle | hge
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hone_side x hx y hy hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hge)]
      have h1 := hone_side y hy x hx hge
      have hsym : euclidNorm2 (x - y) = euclidNorm2 (y - x) := by
        rw [← euclidNorm2_neg (x - y), neg_sub]
      rwa [hsym] at h1
  -- Subgradient support inequality for `F(x) = v x + C' * euclidSqFin 2 x` at every `x ∈ B_x`
  let F : Vec2 → ℝ := fun x => v x + C' * euclidSqFin 2 x
  have hsubgrad : ∀ x ∈ euclidBall2 0 ρ_x, ∃ g_x : Vec2,
      ∀ y ∈ euclidBall2 0 ρ_x, F x + euclidDot2 g_x (y - x) ≤ F y := by
    intro x hx
    obtain ⟨ν, _, hν2_le, hineq⟩ := hnorm_bd x hx
    have hmν2_ge : c ≤ -ν 2 := by linarith only [hν2_le]
    have hmν2_pos : 0 < -ν 2 := lt_of_lt_of_le hc_pos hmν2_ge
    let g_x : Vec2 := (-ν 2)⁻¹ • projVec2 ν + (2 * C') • x
    refine ⟨g_x, fun y hy => ?_⟩
    have hxy := hineq y hy
    conv at hxy => lhs; rw [← splitVec3_projVec2 ν]
    rw [splitVec3_sub, euclidDot3_splitVec3, euclidSq3_splitVec3] at hxy
    have hlip_sq : (v y - v x) ^ 2 ≤ (2 / c) ^ 2 * euclidSqFin 2 (y - x) := by
      rw [← sq_abs (v y - v x), ← sq_euclidNorm2 (y - x)]
      have hl := hlip x hx y hy
      have hm := mul_self_le_mul_self (abs_nonneg _) hl
      linarith only [hm, (by ring : |v y - v x| * |v y - v x| = |v y - v x| ^ 2),
        (by ring : (2 / c) * euclidNorm2 (y - x) * ((2 / c) * euclidNorm2 (y - x)) =
          (2 / c) ^ 2 * (euclidNorm2 (y - x)) ^ 2)]
    have hrhs_le :
        (1 / (2 * R₀)) * (euclidSqFin 2 (y - x) + (v y - v x) ^ 2) ≤
          ((-ν 2) * C') * euclidSqFin 2 (y - x) := by
      have h1 : (1 / (2 * R₀)) * (euclidSqFin 2 (y - x) + (v y - v x) ^ 2) ≤
          ((1 + (2 / c) ^ 2) / (2 * R₀)) * euclidSqFin 2 (y - x) := by
        have hm := mul_le_mul_of_nonneg_left
          (add_le_add_left hlip_sq (euclidSqFin 2 (y - x)))
          (by positivity : 0 ≤ 1 / (2 * R₀))
        have halg : (1 / (2 * R₀)) * (euclidSqFin 2 (y - x) + (2 / c) ^ 2 * euclidSqFin 2 (y - x)) =
            ((1 + (2 / c) ^ 2) / (2 * R₀)) * euclidSqFin 2 (y - x) := by ring
        linarith only [hm, halg]
      have h2 : (1 + (2 / c) ^ 2) / (2 * R₀) ≤ (-ν 2) * C' := by
        have hm := mul_le_mul_of_nonneg_right hmν2_ge hC'_nn
        have halg : c * C' = (1 + (2 / c) ^ 2) / (2 * R₀) := by
          dsimp [C']; field_simp [ne_of_gt hc_pos, ne_of_gt hR₀]
        linarith only [hm, halg]
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (euclidSqFin_nonneg 2 _))
    have hcomb := hxy.trans hrhs_le
    have hmul_inv := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hmν2_pos.le)
    have hdiv : euclidDot2 ((-ν 2)⁻¹ • projVec2 ν) (y - x) - (v y - v x) ≤
        C' * euclidSqFin 2 (y - x) := by
      have hl : (-ν 2)⁻¹ * (euclidDot2 (projVec2 ν) (y - x) + ν 2 * (v y - v x)) =
          euclidDot2 ((-ν 2)⁻¹ • projVec2 ν) (y - x) - (v y - v x) := by
        unfold euclidDot2
        simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]
        have hne : -ν 2 ≠ 0 := ne_of_gt hmν2_pos
        have hne' : ν 2 ≠ 0 := fun h0 => hne (by simp [h0])
        field_simp [hne, hne']; ring
      have hr : (-ν 2)⁻¹ * (((-ν 2) * C') * euclidSqFin 2 (y - x)) =
          C' * euclidSqFin 2 (y - x) := by
        have hne : -ν 2 ≠ 0 := ne_of_gt hmν2_pos
        have hne' : ν 2 ≠ 0 := fun h0 => hne (by simp [h0])
        field_simp [hne, hne']
      linarith only [hmul_inv, hl, hr]
    have hsq_id : euclidSqFin 2 y - euclidSqFin 2 x - euclidSqFin 2 (y - x) =
        2 * euclidDot2 x (y - x) := by
      unfold euclidSqFin euclidDot2
      simp only [Pi.sub_apply, Fin.sum_univ_two]; ring
    have hgx_dot : euclidDot2 g_x (y - x) =
        euclidDot2 ((-ν 2)⁻¹ • projVec2 ν) (y - x) + C' * (2 * euclidDot2 x (y - x)) := by
      dsimp [g_x]; unfold euclidDot2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]; ring
    dsimp [F]
    have hC_id : C' * (2 * euclidDot2 x (y - x)) =
        C' * euclidSqFin 2 y - C' * euclidSqFin 2 x - C' * euclidSqFin 2 (y - x) := by
      rw [← hsq_id]; ring
    linarith only [hdiv, hgx_dot, hC_id]
  -- Deduce `ConvexOn ℝ (euclidBall2 0 ρ_x) F` from midpoint subgradient support
  refine ⟨hC'_nn, hlip, convex_euclidBall2 0 ρ_x, fun y₁ hy₁ y₂ hy₂ a b ha hb hab => ?_⟩
  let x : Vec2 := a • y₁ + b • y₂
  have hx : x ∈ euclidBall2 0 ρ_x := convex_euclidBall2 0 ρ_x hy₁ hy₂ ha hb hab
  obtain ⟨g_x, hgx⟩ := hsubgrad x hx
  have h1 := mul_le_mul_of_nonneg_left (hgx y₁ hy₁) ha
  have h2 := mul_le_mul_of_nonneg_left (hgx y₂ hy₂) hb
  have hzero_comb : a * euclidDot2 g_x (y₁ - x) + b * euclidDot2 g_x (y₂ - x) = 0 := by
    have hvec : a • (y₁ - x) + b • (y₂ - x) = 0 := by
      dsimp [x]; ext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      calc a * (y₁ i - (a * y₁ i + b * y₂ i)) + b * (y₂ i - (a * y₁ i + b * y₂ i))
          = (1 - (a + b)) * (a * y₁ i + b * y₂ i) := by ring
        _ = 0 := by rw [hab, sub_self, zero_mul]
    have hlin : a * euclidDot2 g_x (y₁ - x) + b * euclidDot2 g_x (y₂ - x) =
        euclidDot2 g_x (a • (y₁ - x) + b • (y₂ - x)) := by
      unfold euclidDot2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]; ring
    rw [hlin, hvec]; unfold euclidDot2; simp
  have hab_F : a * F x + b * F x = F x := by rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul]
  change F x ≤ a * F y₁ + b * F y₂
  linarith only [h1, h2, hzero_comb, hab_F]

/-- Adding a nonnegative multiple `K * euclidSqFin 2 x` (`0 ≤ K`) preserves `ConvexOn`. -/
lemma convexOn_add_nonneg_euclidSq2
    {s : Set Vec2} {f : Vec2 → ℝ} (hf : ConvexOn ℝ s f) {K : ℝ} (hK : 0 ≤ K) :
    ConvexOn ℝ s (fun x => f x + K * euclidSqFin 2 x) := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab => ?_⟩
  have h1 := hf.2 hx hy ha hb hab
  simp only [smul_eq_mul] at h1 ⊢
  have hsq_conv : euclidSqFin 2 (a • x + b • y) ≤ a * euclidSqFin 2 x + b * euclidSqFin 2 y := by
    have hdiff : (a * euclidSqFin 2 x + b * euclidSqFin 2 y) - euclidSqFin 2 (a • x + b • y) =
        a * b * euclidSqFin 2 (x - y) := by
      unfold euclidSqFin
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]
      calc (a * (x 0 ^ 2 + x 1 ^ 2) + b * (y 0 ^ 2 + y 1 ^ 2)) -
            ((a * x 0 + b * y 0) ^ 2 + (a * x 1 + b * y 1) ^ 2)
          = (a + b) * (a * (x 0 ^ 2 + x 1 ^ 2) + b * (y 0 ^ 2 + y 1 ^ 2)) -
            ((a * x 0 + b * y 0) ^ 2 + (a * x 1 + b * y 1) ^ 2) := by rw [hab, one_mul]
        _ = a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by ring
    have hnn : 0 ≤ a * b * euclidSqFin 2 (x - y) :=
      mul_nonneg (mul_nonneg ha hb) (euclidSqFin_nonneg 2 _)
    linarith only [hdiff, hnn]
  have h2 := mul_le_mul_of_nonneg_left hsq_conv hK
  linarith only [h1, h2, (by ring : K * (a * euclidSqFin 2 x + b * euclidSqFin 2 y) =
    a * (K * euclidSqFin 2 x) + b * (K * euclidSqFin 2 y))]



/-- Frontier criterion for a vertical boundary point `(x, s₀) ∈ A`: if `(x, s₀) ∈ A` and there is
`δ > 0` such that `(x, s₀ + σ * t) ∉ A` for all `t ∈ (0, δ]` (`σ ∈ {-1, 1}`), then
`splitVec3 x s₀ ∈ frontier A`. -/
lemma mem_frontier_of_vertical_exterior_ray3
    {A : Set Vec3} (hA_closed : IsClosed A) {x : Vec2} {s₀ σ δ : ℝ}
    (hmem : splitVec3 x s₀ ∈ A) (hδ : 0 < δ) (hσ : |σ| = 1)
    (hext : ∀ t ∈ Set.Ioc (0 : ℝ) δ, splitVec3 x (s₀ + σ * t) ∉ A) :
    splitVec3 x s₀ ∈ frontier A := by
  rw [frontier_eq_closure_inter_closure, hA_closed.closure_eq]
  refine ⟨hmem, _root_.mem_closure_iff.mpr fun U hU hpU => ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU (splitVec3 x s₀) hpU
  let t : ℝ := min δ (ε / 2)
  have ht_pos : 0 < t := lt_min hδ (half_pos hε)
  have ht_mem : t ∈ Set.Ioc (0 : ℝ) δ := ⟨ht_pos, min_le_left _ _⟩
  refine ⟨splitVec3 x (s₀ + σ * t), hball ?_, hext t ht_mem⟩
  rw [mem_ball, dist_eq_norm]
  have hdiff : splitVec3 x (s₀ + σ * t) - splitVec3 x s₀ = splitVec3 0 (σ * t) := by
    rw [splitVec3_sub]; simp
  rw [hdiff]
  have hnorm_le := norm_pi_le_euclidNorm3 (splitVec3 0 (σ * t))
  have hn : euclidNorm3 (splitVec3 0 (σ * t)) = t := by
    rw [euclidNorm3_eq_sqrt, euclidSq3_splitVec3, euclidSq2_zero, zero_add,
      Real.sqrt_sq_eq_abs, abs_mul, hσ, one_mul, abs_of_pos ht_pos]
  rw [hn] at hnorm_le
  have ht_le : t ≤ ε / 2 := min_le_right _ _
  linarith only [hnorm_le, ht_le, hε]

/-- **Positive-Reach Single-Graph Theorem `(4.37)–(4.38)`** (geometric core of Radu Lemma 4.5(i)):
if `H₁ ⊆ ℝ³` is closed with `0 ∈ frontier H₁`, has positive local reach `R₀` on
`euclidBall3 0 (r₀ / 2)` (`4 * R₀ < r₀`), and every unit `ν ∈ extNormalCone3 H₁ 0` satisfies
`ν 2 < -2 * c` (`0 < c ≤ 1 / 2`), then near `0` the set `H₁` is the epigraph `{s ≥ v(x)}` of a
`(2 / c)`-Lipschitz function `v` (`v 0 = 0`, `|v x| ≤ δ_s / 2`) such that
`x ↦ v x + C' * euclidSqFin 2 x` is convex. -/
lemma positive_reach_semiconvex_graph_of_lower_normals3
    {H₁ : Set Vec3} (hH₁_closed : IsClosed H₁) (h0_fr : (0 : Vec3) ∈ frontier H₁)
    {r₀ R₀ c r_amb : ℝ} (hr₀_pos : 0 < r₀) (hR₀_pos : 0 < R₀) (_h4R₀_lt : 4 * R₀ < r₀)
    (hc_pos : 0 < c) (hc_le : c ≤ 1 / 2) (hr_amb_pos : 0 < r_amb)
    (hfed1 : ∀ p ∈ frontier H₁ ∩ euclidBall3 0 (r₀ / 2), ∀ ν : Vec3, euclidSqFin 3 ν = 1 →
      (ν ∈ extNormalCone3 H₁ p ↔ ∀ y ∈ H₁, R₀ ^ 2 ≤ euclidSqFin 3 (y - (p + R₀ • ν))) ∧
      (ν ∈ extNormalCone3 H₁ p →
        ∀ y ∈ H₁, euclidDot3 ν (y - p) ≤ (1 / (2 * R₀)) * euclidSqFin 3 (y - p)))
    (hfed2 : ∀ p ∈ frontier H₁ ∩ euclidBall3 0 (r₀ / 2),
      ∃ ν ∈ extNormalCone3 H₁ p, euclidSqFin 3 ν = 1)
    (hfed3 : ∀ {p : Vec3}, p ∈ frontier H₁ ∩ euclidBall3 0 (r₀ / 2) →
      ∀ (p_seq α_seq : ℕ → Vec3) (α : Vec3),
        (∀ k : ℕ, p_seq k ∈ frontier H₁ ∩ euclidBall3 0 (r₀ / 2) ∧
          α_seq k ∈ extNormalCone3 H₁ (p_seq k)) →
        Tendsto p_seq atTop (𝓝 p) → Tendsto α_seq atTop (𝓝 α) →
        α ∈ extNormalCone3 H₁ p)
    (h0_lower : ∀ ν ∈ extNormalCone3 H₁ 0, euclidSqFin 3 ν = 1 → ν 2 < -2 * c) :
    ∃ (ρ_x δ_s C' K_lip : ℝ) (v : Vec2 → ℝ),
      0 < ρ_x ∧ 0 < δ_s ∧ 0 ≤ C' ∧ 0 < K_lip ∧
      (∀ x ∈ euclidBall2 0 ρ_x, ∀ s ∈ Set.Ioo (-δ_s) δ_s,
        splitVec3 x s ∈ euclidBall3 0 r_amb) ∧
      v 0 = 0 ∧
      (∀ x ∈ euclidBall2 0 ρ_x, |v x| ≤ δ_s / 2) ∧
      (∀ x ∈ euclidBall2 0 ρ_x, ∀ y ∈ euclidBall2 0 ρ_x,
        |v y - v x| ≤ K_lip * euclidNorm2 (y - x)) ∧
      ConvexOn ℝ (euclidBall2 0 ρ_x) (fun x => v x + C' * euclidSqFin 2 x) ∧
      (∀ x ∈ euclidBall2 0 ρ_x, ∀ s ∈ Set.Ioo (-δ_s) δ_s,
        (splitVec3 x s ∈ H₁ ↔ v x ≤ s)) ∧
      (∀ x ∈ euclidBall2 0 ρ_x, ∀ s ∈ Set.Ioo (-δ_s) δ_s,
        (splitVec3 x s ∈ frontier H₁ ↔ s = v x)) := by
  have h0_H₁ : (0 : Vec3) ∈ H₁ := by rw [← hH₁_closed.closure_eq]; exact h0_fr.1
  have hc_le1 : c ≤ 1 := by linarith only [hc_le]
  have h0_r2 : (0 : Vec3) ∈ frontier H₁ ∩ euclidBall3 0 (r₀ / 2) :=
    ⟨h0_fr, (mem_euclidBall3_iff_norm (half_pos hr₀_pos)).mpr
      (by rw [sub_zero, (euclidNorm3_eq_zero_iff 0).mpr rfl]; exact half_pos hr₀_pos)⟩
  -- Step 1: Sequential compactness gives `δ₁ > 0` where every unit exterior normal has `ν 2 ≤ -c`
  have hex_δ₁ : ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ < min (r₀ / 2) r_amb ∧
      ∀ p ∈ frontier H₁ ∩ euclidBall3 0 δ₁,
        ∀ ν ∈ extNormalCone3 H₁ p, euclidSqFin 3 ν = 1 → ν 2 ≤ -c := by
    by_contra hno
    have hbad : ∀ k : ℕ,
        ∃ p_k ∈ frontier H₁ ∩ euclidBall3 0 (min (min (r₀ / 4) (r_amb / 2)) (1 / ((k : ℝ) + 1))),
        ∃ ν_k ∈ extNormalCone3 H₁ p_k, euclidSqFin 3 ν_k = 1 ∧ -c < ν_k 2 := by
      intro k
      let δ_k : ℝ := min (min (r₀ / 4) (r_amb / 2)) (1 / ((k : ℝ) + 1))
      have hδk_pos : 0 < δ_k := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
      have hδk_lt : δ_k < min (r₀ / 2) r_amb := by
        have h1 : δ_k ≤ min (r₀ / 4) (r_amb / 2) := min_le_left _ _
        have h2 : min (r₀ / 4) (r_amb / 2) < min (r₀ / 2) r_amb :=
          lt_min ((min_le_left _ _).trans_lt (by linarith only [hr₀_pos]))
            ((min_le_right _ _).trans_lt (half_lt_self hr_amb_pos))
        exact h1.trans_lt h2
      by_contra hall; push Not at hall
      exact hno ⟨δ_k, hδk_pos, hδk_lt, hall⟩
    choose p_seq hp_mem ν_seq hν_cone hν_sq hν_gt using hbad
    have hp_lim0 : Tendsto p_seq atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
      refine ⟨N, fun k hk => ?_⟩
      rw [dist_zero_right]
      have h1 := norm_pi_le_euclidNorm3 (p_seq k)
      have h2_pos : 0 < min (min (r₀ / 4) (r_amb / 2)) (1 / ((k : ℝ) + 1)) :=
        lt_min (lt_min (by positivity) (by positivity)) (by positivity)
      have h2 := (mem_euclidBall3_iff_norm h2_pos).mp (hp_mem k).2
      simp only [sub_zero] at h2
      have h3 : min (min (r₀ / 4) (r_amb / 2)) (1 / ((k : ℝ) + 1)) ≤ 1 / ((k : ℝ) + 1) :=
        min_le_right _ _
      have h4 : 1 / ((k : ℝ) + 1) < η := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
        have hk_ge : (N : ℝ) ≤ k := Nat.cast_le.mpr hk
        have hN' := (div_lt_iff₀ hη).mp hN
        nlinarith only [hN', hk_ge, hη]
      linarith only [h1, h2, h3, h4]
    obtain ⟨ν_lim, φ, hφ_mono, hν_lim_sq, hν_sub_lim⟩ := exists_subseq_unit_vec3 hν_sq
    have hν_lim_cone : ν_lim ∈ extNormalCone3 H₁ 0 := by
      refine hfed3 h0_r2 (p_seq ∘ φ) (ν_seq ∘ φ) ν_lim (fun k => ?_)
        (hp_lim0.comp hφ_mono.tendsto_atTop) hν_sub_lim
      have hm := hp_mem (φ k)
      have hpos : 0 < min (min (r₀ / 4) (r_amb / 2)) (1 / ((φ k : ℝ) + 1)) :=
        lt_min (lt_min (by positivity) (by positivity)) (by positivity)
      have hn := (mem_euclidBall3_iff_norm hpos).mp hm.2
      simp only [sub_zero] at hn
      have hle : min (min (r₀ / 4) (r_amb / 2)) (1 / ((φ k : ℝ) + 1)) ≤ r₀ / 4 :=
        (min_le_left _ _).trans (min_le_left _ _)
      refine ⟨⟨hm.1, (mem_euclidBall3_iff_norm (half_pos hr₀_pos)).mpr ?_⟩, hν_cone (φ k)⟩
      change euclidNorm3 (p_seq (φ k) - 0) < r₀ / 2
      simp only [sub_zero]; linarith only [hn, hle, hr₀_pos]
    have hcoord2_lim : Tendsto (fun k : ℕ => ν_seq (φ k) 2) atTop (𝓝 (ν_lim 2)) :=
      (continuous_apply (2 : Fin 3)).continuousAt.tendsto.comp hν_sub_lim
    have hge_mc : -c ≤ ν_lim 2 :=
      ge_of_tendsto hcoord2_lim (Eventually.of_forall fun k => (hν_gt (φ k)).le)
    have hlt_2mc := h0_lower ν_lim hν_lim_cone hν_lim_sq
    linarith only [hge_mc, hlt_2mc, hc_pos]
  obtain ⟨δ₁, hδ₁_pos, hδ₁_lt, hν2_le_mc⟩ := hex_δ₁
  have hδ₁_lt_r2 : δ₁ < r₀ / 2 := hδ₁_lt.trans_le (min_le_left _ _)
  let e₃ : Vec3 := splitVec3 0 1
  have he₃_norm : euclidNorm3 e₃ = 1 := by
    rw [euclidNorm3_eq_sqrt, euclidSq3_splitVec3, euclidSq2_zero]; norm_num
  -- Step 2: Upward vertical ray `p + t • e₃ ∈ H₁` for `p ∈ frontier H₁ ∩ euclidBall3 0 (δ₁ / 2)`
  have hup_ray :
      ∀ p ∈ frontier H₁ ∩ euclidBall3 0 (δ₁ / 2),
        ∀ t ∈ Set.Ioc (0 : ℝ) (min (δ₁ / 4) (c * R₀ / 4)),
          p + t • e₃ ∈ H₁ := by
    intro p ⟨hp_fr, hp_ball⟩ t ⟨ht_pos, ht_le⟩
    have hp_H₁ : p ∈ H₁ := by rw [← hH₁_closed.closure_eq]; exact hp_fr.1
    have hp_norm := (mem_euclidBall3_iff_norm (half_pos hδ₁_pos)).mp hp_ball
    simp only [sub_zero] at hp_norm
    by_contra hz_notH
    obtain ⟨q, ν_q, d, _, hq_fr, hd_pos, hd_le_zp, _, hνq_sq, hνq_cone, hz_eq⟩ :=
      frontier_and_unit_normal_of_nearest_proj3 hH₁_closed hp_H₁ hz_notH
    have hzp_norm : euclidNorm3 ((p + t • e₃) - p) = t := by
      have : (p + t • e₃) - p = t • e₃ := by abel
      rw [this, euclidNorm3_smul, abs_of_pos ht_pos, he₃_norm, mul_one]
    rw [hzp_norm] at hd_le_zp
    have hνq_norm : euclidNorm3 ν_q = 1 := by rw [euclidNorm3_eq_sqrt, hνq_sq, Real.sqrt_one]
    have hpq_eq : p - q = d • ν_q + (-t) • e₃ := by
      ext i
      have hi := congr_fun hz_eq i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      linarith only [hi]
    have hpq_norm : euclidNorm3 (p - q) ≤ 2 * t := by
      rw [hpq_eq]
      have h1 := euclidNorm3_add_le (d • ν_q) ((-t) • e₃)
      rw [euclidNorm3_smul, euclidNorm3_smul, abs_of_pos hd_pos, abs_neg, abs_of_pos ht_pos,
        hνq_norm, he₃_norm, mul_one, mul_one] at h1
      linarith only [h1, hd_le_zp]
    have hq_norm : euclidNorm3 q < δ₁ := by
      have hrew : q = p + (-(p - q)) := by abel
      have h1 := euclidNorm3_add_le p (-(p - q))
      rw [← hrew, euclidNorm3_neg] at h1
      have ht_δ : t ≤ δ₁ / 4 := ht_le.trans (min_le_left _ _)
      linarith only [h1, hp_norm, hpq_norm, ht_δ]
    have hq_δ₁ : q ∈ frontier H₁ ∩ euclidBall3 0 δ₁ :=
      ⟨hq_fr, (mem_euclidBall3_iff_norm hδ₁_pos).mpr (by simpa only [sub_zero] using hq_norm)⟩
    have hq_r2 : q ∈ frontier H₁ ∩ euclidBall3 0 (r₀ / 2) :=
      ⟨hq_fr, (mem_euclidBall3_iff_norm (half_pos hr₀_pos)).mpr
        (by simp only [sub_zero]; linarith only [hq_norm, hδ₁_lt_r2])⟩
    have hνq2 : ν_q 2 ≤ -c := hν2_le_mc q hq_δ₁ ν_q hνq_cone hνq_sq
    have hineq := ((hfed1 q hq_r2 ν_q hνq_sq).2 hνq_cone) p hp_H₁
    have hdot_lo : c * t < euclidDot3 ν_q (p - q) := by
      have hexp : euclidDot3 ν_q (p - q) = d * euclidDot3 ν_q ν_q + (-t) * euclidDot3 ν_q e₃ := by
        rw [hpq_eq]; unfold euclidDot3
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      have he3_dot : euclidDot3 ν_q e₃ = ν_q 2 := by
        dsimp [e₃, splitVec3]; unfold euclidDot3; simp [Fin.sum_univ_three]
      rw [hexp, euclidDot3_self, hνq_sq, mul_one, he3_dot]
      have hm := mul_le_mul_of_nonneg_right (by linarith only [hνq2] : c ≤ -ν_q 2) ht_pos.le
      linarith only [hm, hd_pos, (by ring : (-t) * ν_q 2 = (-ν_q 2) * t)]
    have hrhs_hi : (1 / (2 * R₀)) * euclidSqFin 3 (p - q) ≤ (c / 2) * t := by
      rw [← sq_euclidNorm3']
      have hsq : (euclidNorm3 (p - q)) ^ 2 ≤ 4 * t ^ 2 := by
        have hm := mul_self_le_mul_self (euclidNorm3_nonneg _) hpq_norm
        linarith only [hm, (by ring : (euclidNorm3 (p - q)) * (euclidNorm3 (p - q)) =
          (euclidNorm3 (p - q)) ^ 2), (by ring : (2 * t) * (2 * t) = 4 * t ^ 2)]
      have h1 := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 1 / (2 * R₀))
      have ht_cR : t ≤ c * R₀ / 4 := ht_le.trans (min_le_right _ _)
      have h2 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right ht_cR ht_pos.le) (by positivity : 0 ≤ 2 / R₀)
      have halg1 : (1 / (2 * R₀)) * (4 * t ^ 2) = (2 / R₀) * (t * t) := by
        field_simp [ne_of_gt hR₀_pos]; ring
      have halg2 : (2 / R₀) * ((c * R₀ / 4) * t) = (c / 2) * t := by
        field_simp [ne_of_gt hR₀_pos]; ring
      linarith only [h1, h2, halg1, halg2]
    have hct_pos : 0 < c * t := mul_pos hc_pos ht_pos
    linarith only [hineq, hdot_lo, hrhs_hi, hct_pos]
  -- Step 3: Box sizes `δ_s, ρ_x` and lower/upper barriers on `euclidBall2 0 ρ_x`
  let δ_s : ℝ := min (min (δ₁ / 8) (r_amb / 4)) (c * R₀ / 16)
  have hδ_s_pos : 0 < δ_s := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hδ_s_le_δ₁ : δ_s ≤ δ₁ / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_s_le_amb : δ_s ≤ r_amb / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_s_le_cR : δ_s ≤ c * R₀ / 16 := min_le_right _ _
  let ρ_x : ℝ := (c / 4) * δ_s
  have hρ_x_pos : 0 < ρ_x := mul_pos (by positivity) hδ_s_pos
  have hρ_le_δs4 : ρ_x ≤ δ_s / 4 := by
    dsimp [ρ_x]
    have hm := mul_le_mul_of_nonneg_right hc_le1 hδ_s_pos.le
    linarith only [hm]
  have hbox_in_amb :
      ∀ x ∈ euclidBall2 0 ρ_x, ∀ s ∈ Set.Ioo (-δ_s) δ_s,
        splitVec3 x s ∈ euclidBall3 0 r_amb := by
    intro x hx s hs
    refine ⟨hr_amb_pos, ?_⟩
    simp only [sub_zero, euclidSq3_splitVec3]
    have hxn := (mem_euclidBall2_iff_norm hρ_x_pos).mp hx
    simp only [sub_zero] at hxn
    have h1 : euclidSqFin 2 x < (r_amb / 4) ^ 2 := by
      rw [← sq_euclidNorm2]
      exact sq_lt_sq' (by linarith only [euclidNorm2_nonneg x, hr_amb_pos])
        (by linarith only [hxn, hρ_le_δs4, hδ_s_le_amb, hr_amb_pos])
    have h2 : s ^ 2 < (r_amb / 4) ^ 2 :=
      sq_lt_sq' (by linarith only [hs.1, hδ_s_le_amb, hr_amb_pos])
        (by linarith only [hs.2, hδ_s_le_amb, hr_amb_pos])
    nlinarith only [h1, h2, hr_amb_pos]
  obtain ⟨ν₀, hν₀_cone, hν₀_sq⟩ := hfed2 0 h0_r2
  have hν₀_2 : ν₀ 2 ≤ -c :=
    hν2_le_mc 0 ⟨h0_fr, (mem_euclidBall3_iff_norm hδ₁_pos).mpr
      (by simp [(euclidNorm3_eq_zero_iff 0).mpr rfl]; exact hδ₁_pos)⟩ ν₀ hν₀_cone hν₀_sq
  have hlow_barrier :
      ∀ x ∈ euclidBall2 0 ρ_x, ∀ t ∈ Set.Icc (δ_s / 2) δ_s,
        splitVec3 x (-t) ∉ H₁ := by
    intro x hx t ⟨ht_lo, ht_hi⟩ hmem
    have hineq := ((hfed1 0 h0_r2 ν₀ hν₀_sq).2 hν₀_cone) (splitVec3 x (-t)) hmem
    simp only [sub_zero] at hineq
    conv at hineq => lhs; rw [← splitVec3_projVec2 ν₀]
    rw [euclidDot3_splitVec3, euclidSq3_splitVec3] at hineq
    have hxn := (mem_euclidBall2_iff_norm hρ_x_pos).mp hx
    simp only [sub_zero] at hxn
    have hproj_le1 : euclidNorm2 (projVec2 ν₀) ≤ 1 := by
      have h3 := hν₀_sq
      unfold euclidSqFin at h3
      have h2 : euclidSqFin 2 (projVec2 ν₀) ≤ 1 := by
        unfold euclidSqFin projVec2
        simp only [Fin.sum_univ_three, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one] at h3 ⊢
        linarith only [h3, sq_nonneg (ν₀ 2)]
      unfold euclidNorm2; exact (Real.sqrt_le_sqrt h2).trans_eq Real.sqrt_one
    have hdot_lo : -ρ_x ≤ euclidDot2 (projVec2 ν₀) x := by
      have h1 := (neg_le_abs _).trans (abs_euclidDot2_le (projVec2 ν₀) x)
      have h2 := mul_le_mul hproj_le1 hxn.le (euclidNorm2_nonneg x) zero_le_one
      linarith only [h1, h2]
    have ht_pos : 0 < t := by linarith only [hδ_s_pos, ht_lo]
    have hνt_lo : c * t ≤ ν₀ 2 * (-t) := by
      have : ν₀ 2 * (-t) = (-ν₀ 2) * t := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith only [hν₀_2]) ht_pos.le
    have hρ_ct : ρ_x ≤ (c / 2) * t := by
      dsimp [ρ_x]
      have hm := mul_le_mul_of_nonneg_left ht_lo (by positivity : 0 ≤ c / 2)
      linarith only [hm]
    have hx2_le_t2 : euclidSqFin 2 x ≤ t ^ 2 := by
      rw [← sq_euclidNorm2]
      have hle_t : euclidNorm2 x ≤ t := by linarith only [hxn, hρ_le_δs4, ht_lo, hδ_s_pos]
      exact sq_le_sq' (by linarith only [euclidNorm2_nonneg x, ht_pos]) hle_t
    have hrhs_hi : (1 / (2 * R₀)) * (euclidSqFin 2 x + (-t) ^ 2) ≤ (c / 16) * t := by
      rw [neg_sq]
      have h1 := mul_le_mul_of_nonneg_left
        (add_le_add_right hx2_le_t2 (t ^ 2)) (by positivity : 0 ≤ 1 / (2 * R₀))
      have ht_cR : t ≤ c * R₀ / 16 := ht_hi.trans hδ_s_le_cR
      have h2 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right ht_cR ht_pos.le) (by positivity : 0 ≤ 1 / R₀)
      have halg1 : (1 / (2 * R₀)) * (t ^ 2 + t ^ 2) = (1 / R₀) * (t * t) := by
        field_simp [ne_of_gt hR₀_pos]; ring
      have halg2 : (1 / R₀) * ((c * R₀ / 16) * t) = (c / 16) * t := by
        field_simp [ne_of_gt hR₀_pos]
      linarith only [h1, h2, halg1, halg2]
    have hct_pos : 0 < c * t := mul_pos hc_pos ht_pos
    linarith only [hineq, hdot_lo, hνt_lo, hρ_ct, hrhs_hi, hct_pos]
  have hhigh_barrier : ∀ x ∈ euclidBall2 0 ρ_x, splitVec3 x (δ_s / 2) ∈ H₁ := by
    intro x hx
    let z_hi : Vec3 := splitVec3 x (δ_s / 2)
    by_contra hnotH
    obtain ⟨q, ν_q, d, _, hq_fr, hd_pos, hd_le_z0, _, hνq_sq, hνq_cone, hz_eq⟩ :=
      frontier_and_unit_normal_of_nearest_proj3 hH₁_closed h0_H₁ hnotH
    simp only [sub_zero] at hd_le_z0
    have hxn := (mem_euclidBall2_iff_norm hρ_x_pos).mp hx
    simp only [sub_zero] at hxn
    have hz_norm : euclidNorm3 z_hi < δ_s := by
      rw [euclidNorm3_eq_sqrt, euclidSq3_splitVec3, ← sq_euclidNorm2]
      have hx_sq : (euclidNorm2 x) ^ 2 < (δ_s / 4) ^ 2 :=
        sq_lt_sq' (by linarith only [euclidNorm2_nonneg x, hδ_s_pos])
          (hxn.trans_le hρ_le_δs4)
      refine (Real.sqrt_lt_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)) ?_).trans_eq
        (Real.sqrt_sq hδ_s_pos.le)
      nlinarith only [hx_sq, hδ_s_pos]
    have hd_lt_δs : d < δ_s := hd_le_z0.trans_lt hz_norm
    have hνq_norm : euclidNorm3 ν_q = 1 := by rw [euclidNorm3_eq_sqrt, hνq_sq, Real.sqrt_one]
    have h0q_eq : (0 : Vec3) - q = d • ν_q + (-z_hi) := by
      ext i
      have hi := congr_fun hz_eq i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply,
        smul_eq_mul] at hi ⊢
      linarith only [hi]
    have h0q_norm : euclidNorm3 ((0 : Vec3) - q) < 2 * δ_s := by
      rw [h0q_eq]
      have h1 := euclidNorm3_add_le (d • ν_q) (-z_hi)
      rw [euclidNorm3_smul, abs_of_pos hd_pos, hνq_norm, mul_one, euclidNorm3_neg] at h1
      linarith only [h1, hd_lt_δs, hz_norm]
    have hq_norm : euclidNorm3 q < 2 * δ_s := by
      simpa only [zero_sub, euclidNorm3_neg] using h0q_norm
    have hq_δ₁ : q ∈ frontier H₁ ∩ euclidBall3 0 δ₁ :=
      ⟨hq_fr, (mem_euclidBall3_iff_norm hδ₁_pos).mpr
        (by simp only [sub_zero]; linarith only [hq_norm, hδ_s_le_δ₁, hδ₁_pos])⟩
    have hq_r2 : q ∈ frontier H₁ ∩ euclidBall3 0 (r₀ / 2) :=
      ⟨hq_fr, (mem_euclidBall3_iff_norm (half_pos hr₀_pos)).mpr
        (by simp only [sub_zero]; linarith only [hq_norm, hδ_s_le_δ₁, hδ₁_pos, hδ₁_lt_r2])⟩
    have hνq2 : ν_q 2 ≤ -c := hν2_le_mc q hq_δ₁ ν_q hνq_cone hνq_sq
    have hineq := ((hfed1 q hq_r2 ν_q hνq_sq).2 hνq_cone) 0 h0_H₁
    have hproj_le1 : euclidNorm2 (projVec2 ν_q) ≤ 1 := by
      have h3 := hνq_sq
      unfold euclidSqFin at h3
      have h2 : euclidSqFin 2 (projVec2 ν_q) ≤ 1 := by
        unfold euclidSqFin projVec2
        simp only [Fin.sum_univ_three, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one] at h3 ⊢
        linarith only [h3, sq_nonneg (ν_q 2)]
      unfold euclidNorm2; exact (Real.sqrt_le_sqrt h2).trans_eq Real.sqrt_one
    have hdot_lo : (c / 4) * δ_s < euclidDot3 ν_q ((0 : Vec3) - q) := by
      have hexp : euclidDot3 ν_q ((0 : Vec3) - q) =
          d * euclidDot3 ν_q ν_q - euclidDot3 ν_q z_hi := by
        rw [h0q_eq]; unfold euclidDot3
        simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      rw [hexp, euclidDot3_self, hνq_sq, mul_one]
      have hz_dot : euclidDot3 ν_q z_hi =
          euclidDot2 (projVec2 ν_q) x + ν_q 2 * (δ_s / 2) := by
        dsimp [z_hi]; conv_lhs => rw [← splitVec3_projVec2 ν_q]
        exact euclidDot3_splitVec3 (projVec2 ν_q) x (ν_q 2) (δ_s / 2)
      rw [hz_dot]
      have hdx_hi : euclidDot2 (projVec2 ν_q) x ≤ ρ_x := by
        have h1 := (le_abs_self _).trans (abs_euclidDot2_le (projVec2 ν_q) x)
        have h2 := mul_le_mul hproj_le1 hxn.le (euclidNorm2_nonneg x) zero_le_one
        linarith only [h1, h2]
      have hνs_lo : (c / 2) * δ_s ≤ -(ν_q 2 * (δ_s / 2)) := by
        have hm := mul_le_mul_of_nonneg_right (by linarith only [hνq2] : c ≤ -ν_q 2)
          (half_pos hδ_s_pos).le
        linarith only [hm, (by ring : -(ν_q 2 * (δ_s / 2)) = (-ν_q 2) * (δ_s / 2)),
          (by ring : c * (δ_s / 2) = (c / 2) * δ_s)]
      have hρ_def : ρ_x = (c / 4) * δ_s := rfl
      linarith only [hd_pos, hdx_hi, hνs_lo, hρ_def]
    have hrhs_hi : (1 / (2 * R₀)) * euclidSqFin 3 ((0 : Vec3) - q) ≤ (c / 8) * δ_s := by
      rw [← sq_euclidNorm3']
      have hsq : (euclidNorm3 ((0 : Vec3) - q)) ^ 2 ≤ 4 * δ_s ^ 2 := by
        have hm := mul_self_le_mul_self (euclidNorm3_nonneg _) h0q_norm.le
        linarith only [hm,
          (by ring : euclidNorm3 ((0 : Vec3) - q) * euclidNorm3 ((0 : Vec3) - q) =
            (euclidNorm3 ((0 : Vec3) - q)) ^ 2),
          (by ring : (2 * δ_s) * (2 * δ_s) = 4 * δ_s ^ 2)]
      have h1 := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 1 / (2 * R₀))
      have h2 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hδ_s_le_cR hδ_s_pos.le) (by positivity : 0 ≤ 2 / R₀)
      have halg1 : (1 / (2 * R₀)) * (4 * δ_s ^ 2) = (2 / R₀) * (δ_s * δ_s) := by
        field_simp [ne_of_gt hR₀_pos]; ring
      have halg2 : (2 / R₀) * ((c * R₀ / 16) * δ_s) = (c / 8) * δ_s := by
        field_simp [ne_of_gt hR₀_pos]; ring
      linarith only [h1, h2, halg1, halg2]
    have hcδ_pos : 0 < c * δ_s := mul_pos hc_pos hδ_s_pos
    linarith only [hineq, hdot_lo, hrhs_hi, hcδ_pos]
  -- Step 4: Define `v x = sInf {s ∈ [-δ_s, δ_s] | (x, s) ∈ H₁}` on `euclidBall2 0 ρ_x`
  let S_slice : Vec2 → Set ℝ := fun x => {s ∈ Set.Icc (-δ_s) δ_s | splitVec3 x s ∈ H₁}
  let v : Vec2 → ℝ := fun x => sInf (S_slice x)
  have hv_props : ∀ x ∈ euclidBall2 0 ρ_x,
      |v x| ≤ δ_s / 2 ∧
      splitVec3 x (v x) ∈ H₁ ∧
      splitVec3 x (v x) ∈ frontier H₁ ∧
      (∀ s ∈ Set.Ioo (-δ_s) δ_s, (splitVec3 x s ∈ H₁ ↔ v x ≤ s)) := by
    intro x hx
    have hS_closed : IsClosed (S_slice x) := by
      have hc : Continuous (fun s : ℝ => splitVec3 x s) :=
        continuous_splitVec3.comp (continuous_const.prodMk continuous_id)
      exact isClosed_Icc.inter (hH₁_closed.preimage hc)
    have hS_bdd : BddBelow (S_slice x) := ⟨-δ_s, fun _ hs => hs.1.1⟩
    have hhi_mem : δ_s / 2 ∈ S_slice x :=
      ⟨⟨by linarith only [hδ_s_pos], by linarith only [hδ_s_pos]⟩, hhigh_barrier x hx⟩
    have hS_ne : (S_slice x).Nonempty := ⟨δ_s / 2, hhi_mem⟩
    have hv_mem : v x ∈ S_slice x := hS_closed.csInf_mem hS_ne hS_bdd
    have hv_le_half : v x ≤ δ_s / 2 := csInf_le hS_bdd hhi_mem
    have hhalf_le_v : -(δ_s / 2) ≤ v x := by
      refine le_csInf hS_ne fun s hs => ?_
      by_contra hlt; push Not at hlt
      have ht_mem : -s ∈ Set.Icc (δ_s / 2) δ_s :=
        ⟨by linarith only [hlt], by linarith only [hs.1.1]⟩
      have hnot := hlow_barrier x hx (-s) ht_mem
      rw [neg_neg] at hnot
      exact hnot hs.2
    have hv_abs : |v x| ≤ δ_s / 2 := abs_le.mpr ⟨hhalf_le_v, hv_le_half⟩
    have hv_fr : splitVec3 x (v x) ∈ frontier H₁ := by
      refine mem_frontier_of_vertical_exterior_ray3 hH₁_closed hv_mem.2 (half_pos hδ_s_pos)
        (by norm_num : |(-1 : ℝ)| = 1) fun t ⟨ht_pos, ht_le⟩ => ?_
      intro hmem
      have hs_Icc : v x + (-1) * t ∈ Set.Icc (-δ_s) δ_s :=
        ⟨by linarith only [hhalf_le_v, ht_le], by linarith only [hv_le_half, ht_pos, hδ_s_pos]⟩
      have hle := csInf_le hS_bdd ⟨hs_Icc, hmem⟩
      change v x ≤ v x + (-1) * t at hle
      linarith only [hle, ht_pos]
    refine ⟨hv_abs, hv_mem.2, hv_fr, fun s hs => ?_⟩
    constructor
    · intro hsH
      exact csInf_le hS_bdd ⟨⟨hs.1.le, hs.2.le⟩, hsH⟩
    · intro hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact hv_mem.2
      · have hp_ball : splitVec3 x (v x) ∈ euclidBall3 0 (δ₁ / 2) := by
          refine ⟨half_pos hδ₁_pos, ?_⟩
          simp only [sub_zero, euclidSq3_splitVec3]
          have hxn := (mem_euclidBall2_iff_norm hρ_x_pos).mp hx
          simp only [sub_zero] at hxn
          have h1 : euclidSqFin 2 x < (δ₁ / 8) ^ 2 := by
            rw [← sq_euclidNorm2]
            exact sq_lt_sq' (by linarith only [euclidNorm2_nonneg x, hδ₁_pos])
              (by linarith only [hxn, hρ_le_δs4, hδ_s_le_δ₁, hδ₁_pos])
          have h2 : (v x) ^ 2 ≤ (δ₁ / 8) ^ 2 := by
            rw [← sq_abs (v x)]
            exact sq_le_sq' (by linarith only [abs_nonneg (v x), hδ₁_pos])
              (by linarith only [hv_abs, hδ_s_le_δ₁, hδ₁_pos])
          nlinarith only [h1, h2, hδ₁_pos]
        have ht_mem : s - v x ∈ Set.Ioc (0 : ℝ) (min (δ₁ / 4) (c * R₀ / 4)) := by
          refine ⟨sub_pos.mpr hlt, le_min ?_ ?_⟩
          · linarith only [hs.2, hhalf_le_v, hδ_s_le_δ₁, hδ₁_pos]
          · have hcR_pos : 0 < c * R₀ := mul_pos hc_pos hR₀_pos
            linarith only [hs.2, hhalf_le_v, hδ_s_le_cR, hcR_pos]
        have hup := hup_ray (splitVec3 x (v x)) ⟨hv_fr, hp_ball⟩ (s - v x) ht_mem
        have hrew : splitVec3 x (v x) + (s - v x) • e₃ = splitVec3 x s := by
          dsimp [e₃]; rw [splitVec3_smul, splitVec3_add]; simp
        rwa [hrew] at hup
  -- Step 5: Apply `lipschitz_and_semiconvex_of_lower_normal_bound`
  have hcR_pos : 0 < c * R₀ := mul_pos hc_pos hR₀_pos
  have h2ρ_le : 2 * ρ_x ≤ c * R₀ / 4 := by
    have h1 : 2 * ρ_x ≤ δ_s := by linarith only [hρ_le_δs4, hδ_s_pos]
    linarith only [h1, hδ_s_le_cR, hcR_pos]
  have hδ2_le : δ_s / 2 ≤ c * R₀ / 4 := by
    linarith only [hδ_s_le_cR, hcR_pos, hδ_s_pos]
  have hnorm_v : ∀ x ∈ euclidBall2 0 ρ_x, ∃ ν : Vec3,
      euclidSqFin 3 ν = 1 ∧ ν 2 ≤ -c ∧
      ∀ y ∈ euclidBall2 0 ρ_x,
        euclidDot3 ν (splitVec3 y (v y) - splitVec3 x (v x)) ≤
          (1 / (2 * R₀)) * euclidSqFin 3 (splitVec3 y (v y) - splitVec3 x (v x)) := by
    intro x hx
    have hpx_fr := (hv_props x hx).2.2.1
    have hpx_abs := (hv_props x hx).1
    have hxn := (mem_euclidBall2_iff_norm hρ_x_pos).mp hx
    simp only [sub_zero] at hxn
    have hpx_δ₁ : splitVec3 x (v x) ∈ frontier H₁ ∩ euclidBall3 0 δ₁ := by
      refine ⟨hpx_fr, ⟨hδ₁_pos, ?_⟩⟩
      simp only [sub_zero, euclidSq3_splitVec3, ← sq_euclidNorm2]
      have h1 : (euclidNorm2 x) ^ 2 < (δ₁ / 4) ^ 2 :=
        sq_lt_sq' (by linarith only [euclidNorm2_nonneg x, hδ₁_pos])
          (by linarith only [hxn, hρ_le_δs4, hδ_s_le_δ₁, hδ₁_pos])
      have h2 : (v x) ^ 2 < (δ₁ / 4) ^ 2 := by
        rw [← sq_abs (v x)]
        exact sq_lt_sq' (by linarith only [abs_nonneg (v x), hδ₁_pos])
          (by linarith only [hpx_abs, hδ_s_le_δ₁, hδ₁_pos])
      nlinarith only [h1, h2, hδ₁_pos]
    have hpx_r2 : splitVec3 x (v x) ∈ frontier H₁ ∩ euclidBall3 0 (r₀ / 2) := by
      refine ⟨hpx_fr, (mem_euclidBall3_iff_norm (half_pos hr₀_pos)).mpr ?_⟩
      have hn := (mem_euclidBall3_iff_norm hδ₁_pos).mp hpx_δ₁.2
      linarith only [hn, hδ₁_lt_r2]
    obtain ⟨ν, hν_cone, hν_sq⟩ := hfed2 _ hpx_r2
    exact ⟨ν, hν_sq, hν2_le_mc _ hpx_δ₁ ν hν_cone hν_sq,
      fun y hy => ((hfed1 _ hpx_r2 ν hν_sq).2 hν_cone) _ (hv_props y hy).2.1⟩
  obtain ⟨hC'_nn, hlip, hconv⟩ :=
    lipschitz_and_semiconvex_of_lower_normal_bound hR₀_pos hc_pos hc_le1 hρ_x_pos
      h2ρ_le hδ2_le (fun x hx => (hv_props x hx).1) hnorm_v
  -- Step 6: Continuity of `v` on `euclidBall2 0 ρ_x`, exact frontier characterization, and `v 0 = 0`
  have hv_cont : ContinuousOn v (euclidBall2 0 ρ_x) := by
    intro x hx
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨ε / (2 * (2 / c) + 1), by positivity, fun y hy hyd => ?_⟩
    rw [Real.dist_eq]
    rw [dist_eq_norm] at hyd
    have h1 := hlip x hx y hy
    have h2 := euclidSq2_le_two_mul_norm_sq (y - x)
    have h3 : euclidNorm2 (y - x) ≤ 2 * ‖y - x‖ := by
      rw [← Real.sqrt_sq (mul_nonneg (by norm_num) (norm_nonneg (y - x)))]
      unfold euclidNorm2
      refine Real.sqrt_le_sqrt ?_
      nlinarith only [h2, sq_nonneg ‖y - x‖]
    have h4 : (2 / c) * euclidNorm2 (y - x) ≤ (2 * (2 / c)) * ‖y - x‖ := by
      have hm := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 / c)
      linarith only [hm]
    have h5 : (2 * (2 / c)) * ‖y - x‖ < ε := by
      have hm := mul_le_mul_of_nonneg_left hyd.le (by positivity : 0 ≤ 2 * (2 / c))
      have hlt : (2 * (2 / c)) * (ε / (2 * (2 / c + 0) + 1)) <
          (2 * (2 / c) + 1) * (ε / (2 * (2 / c) + 1)) := by
        simpa only [add_zero] using
          mul_lt_mul_of_pos_right (by linarith only : 2 * (2 / c) < 2 * (2 / c) + 1)
            (by positivity : 0 < ε / (2 * (2 / c) + 1))
      rw [add_zero] at hlt
      have halg : (2 * (2 / c) + 1) * (ε / (2 * (2 / c) + 1)) = ε :=
        mul_div_cancel₀ ε (by positivity)
      linarith only [hm, hlt, halg]
    linarith only [h1, h4, h5]
  have hfr_eq :
      ∀ x ∈ euclidBall2 0 ρ_x, ∀ s ∈ Set.Ioo (-δ_s) δ_s,
        (splitVec3 x s ∈ frontier H₁ ↔ s = v x) := by
    let U_box : Set Vec3 :=
      (projVec2 ⁻¹' euclidBall2 0 ρ_x) ∩ ((fun z : Vec3 => z 2) ⁻¹' Set.Ioo (-δ_s) δ_s)
    have hUbox_open : IsOpen U_box :=
      ((isOpen_euclidBall2 0 ρ_x).preimage continuous_projVec2).inter
        (isOpen_Ioo.preimage (continuous_apply (2 : Fin 3)))
    have hdiff_cont : ContinuousOn (fun z : Vec3 => z 2 - v (projVec2 z)) U_box :=
      (continuous_apply (2 : Fin 3)).continuousOn.sub
        (hv_cont.comp continuous_projVec2.continuousOn fun _ hz => hz.1)
    let U_lo : Set Vec3 := U_box ∩ (fun z : Vec3 => z 2 - v (projVec2 z)) ⁻¹' Set.Iio (0 : ℝ)
    let U_hi : Set Vec3 := U_box ∩ (fun z : Vec3 => z 2 - v (projVec2 z)) ⁻¹' Set.Ioi (0 : ℝ)
    have hUlo_open : IsOpen U_lo := hdiff_cont.isOpen_inter_preimage hUbox_open isOpen_Iio
    have hUhi_open : IsOpen U_hi := hdiff_cont.isOpen_inter_preimage hUbox_open isOpen_Ioi
    intro x hx s hs
    have hz_box : splitVec3 x s ∈ U_box := by
      refine ⟨?_, hs⟩
      change projVec2 (splitVec3 x s) ∈ euclidBall2 0 ρ_x
      rwa [projVec2_splitVec3]
    constructor
    · intro hfr
      rcases lt_trichotomy s (v x) with hlt | heq | hgt
      · exfalso
        have hz_lo : splitVec3 x s ∈ U_lo := by
          refine ⟨hz_box, ?_⟩
          change s - v (projVec2 (splitVec3 x s)) < 0
          rw [projVec2_splitVec3]; linarith only [hlt]
        obtain ⟨w, hw_lo, hw_H₁⟩ := _root_.mem_closure_iff.mp hfr.1 U_lo hUlo_open hz_lo
        have hw_lt : w 2 < v (projVec2 w) := sub_neg.mp hw_lo.2
        have hw_ge : v (projVec2 w) ≤ w 2 := by
          have h1 : splitVec3 (projVec2 w) (w 2) ∈ H₁ := by rwa [splitVec3_projVec2]
          exact ((hv_props (projVec2 w) hw_lo.1.1).2.2.2 (w 2) hw_lo.1.2).mp h1
        linarith only [hw_lt, hw_ge]
      · exact heq
      · exfalso
        have hz_hi : splitVec3 x s ∈ U_hi := by
          refine ⟨hz_box, ?_⟩
          change 0 < s - v (projVec2 (splitVec3 x s))
          rw [projVec2_splitVec3]; linarith only [hgt]
        have hsub_H₁ : U_hi ⊆ H₁ := fun w hw => by
          have hw_gt : v (projVec2 w) < w 2 := sub_pos.mp hw.2
          have h1 := ((hv_props (projVec2 w) hw.1.1).2.2.2 (w 2) hw.1.2).mpr hw_gt.le
          rwa [splitVec3_projVec2] at h1
        exact hfr.2 (mem_interior.mpr ⟨U_hi, hsub_H₁, hUhi_open, hz_hi⟩)
    · rintro rfl; exact (hv_props x hx).2.2.1
  have hv0 : v 0 = 0 := by
    have h0_B : (0 : Vec2) ∈ euclidBall2 0 ρ_x :=
      (mem_euclidBall2_iff_norm hρ_x_pos).mpr
        (by simp [euclidNorm2_zero]; exact hρ_x_pos)
    have h0_I : (0 : ℝ) ∈ Set.Ioo (-δ_s) δ_s := ⟨by linarith only [hδ_s_pos], hδ_s_pos⟩
    have h0_split : splitVec3 0 0 ∈ frontier H₁ := by rwa [splitVec3_zero]
    exact ((hfr_eq 0 h0_B 0 h0_I).mp h0_split).symm
  exact ⟨ρ_x, δ_s, (1 + (2 / c) ^ 2) / (2 * c * R₀), 2 / c, v,
    hρ_x_pos, hδ_s_pos, hC'_nn, by positivity, hbox_in_amb, hv0,
    fun x hx => (hv_props x hx).1, hlip, hconv,
    fun x hx s hs => (hv_props x hx).2.2.2 s hs, hfr_eq⟩

/-- **Positive-Reach Two-Sided Slab Theorem `(4.39)–(4.41)`** (geometric core of Radu Lemma 4.5(ii)):
if `H₁ ⊆ ℝ³` is closed with `0 ∈ frontier H₁`, has positive local reach `R₀` on
`euclidBall3 0 (r₀ / 2)` (`4 * R₀ < r₀`), and `extNormalCone3 H₁ 0 = ℝ · ![0, 0, 1]`, then near `0`
the set `H₁` has the form `{a(x) ≤ s ≤ b(x)}` where `a(0) = b(0) = 0`, `Da(0) = Db(0) = 0`,
`-δ_s / 2 ≤ a(x) ≤ b(x) ≤ δ_s / 2`, `|a(x)| + |b(x)| ≤ C' |x|²`, `a` and `b` are `4`-Lipschitz,
and both `a(x) + C' |x|²` and `-b(x) + C' |x|²` are convex. -/
lemma positive_reach_semiconvex_slab_of_line_cone3
    {H₁ : Set Vec3} (hH₁_closed : IsClosed H₁) (h0_fr : (0 : Vec3) ∈ frontier H₁)
    {r₀ R₀ r_amb : ℝ} (hr₀_pos : 0 < r₀) (hR₀_pos : 0 < R₀) (_h4R₀_lt : 4 * R₀ < r₀)
    (hr_amb_pos : 0 < r_amb)
    (hfed1 : ∀ p ∈ frontier H₁ ∩ euclidBall3 0 (r₀ / 2), ∀ ν : Vec3, euclidSqFin 3 ν = 1 →
      (ν ∈ extNormalCone3 H₁ p ↔ ∀ y ∈ H₁, R₀ ^ 2 ≤ euclidSqFin 3 (y - (p + R₀ • ν))) ∧
      (ν ∈ extNormalCone3 H₁ p →
        ∀ y ∈ H₁, euclidDot3 ν (y - p) ≤ (1 / (2 * R₀)) * euclidSqFin 3 (y - p)))
    (_hfed2 : ∀ p ∈ frontier H₁ ∩ euclidBall3 0 (r₀ / 2),
      ∃ ν ∈ extNormalCone3 H₁ p, euclidSqFin 3 ν = 1)
    (hfed3 : ∀ {p : Vec3}, p ∈ frontier H₁ ∩ euclidBall3 0 (r₀ / 2) →
      ∀ (p_seq α_seq : ℕ → Vec3) (α : Vec3),
        (∀ k : ℕ, p_seq k ∈ frontier H₁ ∩ euclidBall3 0 (r₀ / 2) ∧
          α_seq k ∈ extNormalCone3 H₁ (p_seq k)) →
        Tendsto p_seq atTop (𝓝 p) → Tendsto α_seq atTop (𝓝 α) →
        α ∈ extNormalCone3 H₁ p)
    (he3_pos : splitVec3 0 1 ∈ extNormalCone3 H₁ 0)
    (he3_neg : -(splitVec3 0 1) ∈ extNormalCone3 H₁ 0)
    (h0_abs1 : ∀ ν ∈ extNormalCone3 H₁ 0, euclidSqFin 3 ν = 1 → |ν 2| = 1) :
    ∃ (ρ_x δ_s C' : ℝ) (a b : Vec2 → ℝ),
      0 < ρ_x ∧ 0 < δ_s ∧ 0 ≤ C' ∧
      (∀ x ∈ euclidBall2 0 ρ_x, ∀ s ∈ Set.Ioo (-δ_s) δ_s,
        splitVec3 x s ∈ euclidBall3 0 r_amb) ∧
      a 0 = 0 ∧ b 0 = 0 ∧
      HasFDerivAt a (0 : Vec2 →L[ℝ] ℝ) 0 ∧
      HasFDerivAt b (0 : Vec2 →L[ℝ] ℝ) 0 ∧
      (∀ x ∈ euclidBall2 0 ρ_x, -δ_s / 2 ≤ a x ∧ a x ≤ b x ∧ b x ≤ δ_s / 2) ∧
      (∀ x ∈ euclidBall2 0 ρ_x, |a x| + |b x| ≤ C' * euclidSqFin 2 x) ∧
      (∀ x ∈ euclidBall2 0 ρ_x, ∀ y ∈ euclidBall2 0 ρ_x,
        |a y - a x| ≤ 4 * euclidNorm2 (y - x) ∧ |b y - b x| ≤ 4 * euclidNorm2 (y - x)) ∧
      ConvexOn ℝ (euclidBall2 0 ρ_x) (fun x => a x + C' * euclidSqFin 2 x) ∧
      ConvexOn ℝ (euclidBall2 0 ρ_x) (fun x => -b x + C' * euclidSqFin 2 x) ∧
      (∀ x ∈ euclidBall2 0 ρ_x, ∀ s ∈ Set.Ioo (-δ_s) δ_s,
        (splitVec3 x s ∈ H₁ ↔ a x ≤ s ∧ s ≤ b x)) ∧
      (∀ x ∈ euclidBall2 0 ρ_x,
        splitVec3 x (a x) ∈ frontier H₁ ∧ splitVec3 x (b x) ∈ frontier H₁) := by
  have h0_H₁ : (0 : Vec3) ∈ H₁ := by rw [← hH₁_closed.closure_eq]; exact h0_fr.1
  have h0_r2 : (0 : Vec3) ∈ frontier H₁ ∩ euclidBall3 0 (r₀ / 2) :=
    ⟨h0_fr, (mem_euclidBall3_iff_norm (half_pos hr₀_pos)).mpr
      (by rw [sub_zero, (euclidNorm3_eq_zero_iff 0).mpr rfl]; exact half_pos hr₀_pos)⟩
  let e₃ : Vec3 := splitVec3 0 1
  have he₃_sq : euclidSqFin 3 e₃ = 1 := by
    dsimp [e₃]; rw [euclidSq3_splitVec3, euclidSq2_zero]; norm_num
  have hne₃_sq : euclidSqFin 3 (-e₃) = 1 := by
    unfold euclidSqFin at he₃_sq ⊢; simpa using he₃_sq
  have he₃_norm : euclidNorm3 e₃ = 1 := by rw [euclidNorm3_eq_sqrt, he₃_sq, Real.sqrt_one]
  -- Step 1: Sequential compactness gives `δ₁ > 0` where every unit exterior normal has `|ν 2| ≥ 1 / 2`
  have hex_δ₁ : ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ < min (r₀ / 2) r_amb ∧
      ∀ p ∈ frontier H₁ ∩ euclidBall3 0 δ₁,
        ∀ ν ∈ extNormalCone3 H₁ p, euclidSqFin 3 ν = 1 → (1 / 2 : ℝ) ≤ |ν 2| := by
    by_contra hno
    have hbad : ∀ k : ℕ,
        ∃ p_k ∈ frontier H₁ ∩ euclidBall3 0 (min (min (r₀ / 4) (r_amb / 2)) (1 / ((k : ℝ) + 1))),
        ∃ ν_k ∈ extNormalCone3 H₁ p_k, euclidSqFin 3 ν_k = 1 ∧ |ν_k 2| < 1 / 2 := by
      intro k
      let δ_k : ℝ := min (min (r₀ / 4) (r_amb / 2)) (1 / ((k : ℝ) + 1))
      have hδk_pos : 0 < δ_k := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
      have hδk_lt : δ_k < min (r₀ / 2) r_amb := by
        have h1 : δ_k ≤ min (r₀ / 4) (r_amb / 2) := min_le_left _ _
        have h2 : min (r₀ / 4) (r_amb / 2) < min (r₀ / 2) r_amb :=
          lt_min ((min_le_left _ _).trans_lt (by linarith only [hr₀_pos]))
            ((min_le_right _ _).trans_lt (half_lt_self hr_amb_pos))
        exact h1.trans_lt h2
      by_contra hall; push Not at hall
      exact hno ⟨δ_k, hδk_pos, hδk_lt, hall⟩
    choose p_seq hp_mem ν_seq hν_cone hν_sq hν_lt using hbad
    have hp_lim0 : Tendsto p_seq atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
      refine ⟨N, fun k hk => ?_⟩
      rw [dist_zero_right]
      have h1 := norm_pi_le_euclidNorm3 (p_seq k)
      have h2_pos : 0 < min (min (r₀ / 4) (r_amb / 2)) (1 / ((k : ℝ) + 1)) :=
        lt_min (lt_min (by positivity) (by positivity)) (by positivity)
      have h2 := (mem_euclidBall3_iff_norm h2_pos).mp (hp_mem k).2
      simp only [sub_zero] at h2
      have h3 : min (min (r₀ / 4) (r_amb / 2)) (1 / ((k : ℝ) + 1)) ≤ 1 / ((k : ℝ) + 1) :=
        min_le_right _ _
      have h4 : 1 / ((k : ℝ) + 1) < η := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
        have hk_ge : (N : ℝ) ≤ k := Nat.cast_le.mpr hk
        have hN' := (div_lt_iff₀ hη).mp hN
        nlinarith only [hN', hk_ge, hη]
      linarith only [h1, h2, h3, h4]
    obtain ⟨ν_lim, φ, hφ_mono, hν_lim_sq, hν_sub_lim⟩ := exists_subseq_unit_vec3 hν_sq
    have hν_lim_cone : ν_lim ∈ extNormalCone3 H₁ 0 := by
      refine hfed3 h0_r2 (p_seq ∘ φ) (ν_seq ∘ φ) ν_lim (fun k => ?_)
        (hp_lim0.comp hφ_mono.tendsto_atTop) hν_sub_lim
      have hm := hp_mem (φ k)
      have hpos : 0 < min (min (r₀ / 4) (r_amb / 2)) (1 / ((φ k : ℝ) + 1)) :=
        lt_min (lt_min (by positivity) (by positivity)) (by positivity)
      have hn := (mem_euclidBall3_iff_norm hpos).mp hm.2
      simp only [sub_zero] at hn
      have hle : min (min (r₀ / 4) (r_amb / 2)) (1 / ((φ k : ℝ) + 1)) ≤ r₀ / 4 :=
        (min_le_left _ _).trans (min_le_left _ _)
      refine ⟨⟨hm.1, (mem_euclidBall3_iff_norm (half_pos hr₀_pos)).mpr ?_⟩, hν_cone (φ k)⟩
      change euclidNorm3 (p_seq (φ k) - 0) < r₀ / 2
      simp only [sub_zero]; linarith only [hn, hle, hr₀_pos]
    have habs_lim : Tendsto (fun k : ℕ => |ν_seq (φ k) 2|) atTop (𝓝 |ν_lim 2|) :=
      (continuous_abs.comp (continuous_apply (2 : Fin 3))).continuousAt.tendsto.comp hν_sub_lim
    have hle_half : |ν_lim 2| ≤ 1 / 2 :=
      le_of_tendsto habs_lim (Eventually.of_forall fun k => (hν_lt (φ k)).le)
    have heq1 := h0_abs1 ν_lim hν_lim_cone hν_lim_sq
    linarith only [hle_half, heq1]
  obtain ⟨δ₁, hδ₁_pos, hδ₁_lt, hν2_abs_ge⟩ := hex_δ₁
  have hδ₁_lt_r2 : δ₁ < r₀ / 2 := hδ₁_lt.trans_le (min_le_left _ _)
  -- Step 2: Quadratic pinch `(4.39)`: `|s| ≤ (1 / R₀) * |x|²` when `(x, s) ∈ H₁` and `|s| ≤ R₀ / 16`
  have hpinch_raw : ∀ (x : Vec2) (s : ℝ), splitVec3 x s ∈ H₁ →
      |s| ≤ (1 / (2 * R₀)) * (euclidSqFin 2 x + s ^ 2) := by
    intro x s hmem
    have hpos := ((hfed1 0 h0_r2 e₃ he₃_sq).2 he3_pos) (splitVec3 x s) hmem
    have hneg := ((hfed1 0 h0_r2 (-e₃) hne₃_sq).2 he3_neg) (splitVec3 x s) hmem
    simp only [sub_zero, euclidSq3_splitVec3] at hpos hneg
    have hd1 : euclidDot3 e₃ (splitVec3 x s) = s := by
      dsimp [e₃]; rw [euclidDot3_splitVec3]; unfold euclidDot2; simp
    have hd2 : euclidDot3 (-e₃) (splitVec3 x s) = -s := by
      dsimp [e₃]; unfold euclidDot3 splitVec3; simp [Fin.sum_univ_three]
    rw [hd1] at hpos; rw [hd2] at hneg
    exact abs_le.mpr ⟨by linarith only [hneg], hpos⟩
  let δ_s : ℝ := min (min (δ₁ / 4) (r_amb / 4)) (R₀ / 16)
  have hδ_s_pos : 0 < δ_s := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hδ_s_le_δ₁ : δ_s ≤ δ₁ / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_s_le_amb : δ_s ≤ r_amb / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_s_le_R : δ_s ≤ R₀ / 16 := min_le_right _ _
  have hpinch : ∀ (x : Vec2) (s : ℝ), splitVec3 x s ∈ H₁ → |s| ≤ δ_s →
      |s| ≤ (1 / R₀) * euclidSqFin 2 x := by
    intro x s hmem hs_abs
    have hraw := hpinch_raw x s hmem
    have hs2_le : (1 / (2 * R₀)) * s ^ 2 ≤ (1 / 2) * |s| := by
      rw [← sq_abs s, sq]
      have h1 : |s| ≤ R₀ := by linarith only [hs_abs, hδ_s_le_R, hR₀_pos]
      have hm := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h1 (abs_nonneg s)) (by positivity : 0 ≤ 1 / (2 * R₀))
      have halg : (1 / (2 * R₀)) * (R₀ * |s|) = (1 / 2) * |s| := by
        field_simp [ne_of_gt hR₀_pos]
      linarith only [hm, halg]
    have hexp : (1 / (2 * R₀)) * (euclidSqFin 2 x + s ^ 2) =
        (1 / (2 * R₀)) * euclidSqFin 2 x + (1 / (2 * R₀)) * s ^ 2 := by ring
    have hhalf : (1 / 2) * |s| ≤ (1 / (2 * R₀)) * euclidSqFin 2 x := by
      linarith only [hraw, hs2_le, hexp]
    linarith only [hhalf, (by ring : 2 * ((1 / (2 * R₀)) * euclidSqFin 2 x) =
      (1 / R₀) * euclidSqFin 2 x)]
  let R_x : ℝ := min (min (δ₁ / 4) (r_amb / 4)) (min (R₀ / 4) (Real.sqrt (R₀ * δ_s / 2)))
  have hR_x_pos : 0 < R_x :=
    lt_min (lt_min (by positivity) (by positivity))
      (lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity)))
  have hRx_le_δ₁ : R_x ≤ δ₁ / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hRx_le_amb : R_x ≤ r_amb / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hRx_le_R4 : R_x ≤ R₀ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hRx_sq_le : R_x ^ 2 ≤ R₀ * δ_s / 2 := by
    have h1 : R_x ≤ Real.sqrt (R₀ * δ_s / 2) := (min_le_right _ _).trans (min_le_right _ _)
    have hm := mul_self_le_mul_self hR_x_pos.le h1
    have hsq := Real.sq_sqrt (by positivity : 0 ≤ R₀ * δ_s / 2)
    linarith only [hm, hsq, (by ring : R_x * R_x = R_x ^ 2),
      (by ring : Real.sqrt (R₀ * δ_s / 2) * Real.sqrt (R₀ * δ_s / 2) =
        (Real.sqrt (R₀ * δ_s / 2)) ^ 2)]
  let ρ_x : ℝ := R_x / 4
  have hρ_x_pos : 0 < ρ_x := by dsimp [ρ_x]; positivity
  have hbox_in_amb :
      ∀ x ∈ euclidBall2 0 ρ_x, ∀ s ∈ Set.Ioo (-δ_s) δ_s,
        splitVec3 x s ∈ euclidBall3 0 r_amb := by
    intro x hx s hs
    refine ⟨hr_amb_pos, ?_⟩
    simp only [sub_zero, euclidSq3_splitVec3]
    have hxn := (mem_euclidBall2_iff_norm hρ_x_pos).mp hx
    simp only [sub_zero] at hxn
    have h1 : euclidSqFin 2 x < (r_amb / 4) ^ 2 := by
      rw [← sq_euclidNorm2]
      exact sq_lt_sq' (by linarith only [euclidNorm2_nonneg x, hr_amb_pos])
        (by dsimp [ρ_x] at hxn; linarith only [hxn, hRx_le_amb, hR_x_pos, hr_amb_pos])
    have h2 : s ^ 2 < (r_amb / 4) ^ 2 :=
      sq_lt_sq' (by linarith only [hs.1, hδ_s_le_amb, hr_amb_pos])
        (by linarith only [hs.2, hδ_s_le_amb, hr_amb_pos])
    nlinarith only [h1, h2, hr_amb_pos]
  -- Step 3: Every vertical segment `{x = x₀, |s| ≤ δ_s}` with `x₀ ∈ euclidBall2 0 ρ_x` meets `H₁`
  have hvert_nonempty :
      ∀ x₀ ∈ euclidBall2 0 ρ_x, ∃ s ∈ Set.Icc (-δ_s) δ_s, splitVec3 x₀ s ∈ H₁ := by
    intro x₀ hx₀
    let K_cyl : Set Vec3 :=
      H₁ ∩ {z : Vec3 | euclidSqFin 2 (projVec2 z) ≤ R_x ^ 2 ∧ |z 2| ≤ δ_s}
    have hK_closed : IsClosed K_cyl :=
      hH₁_closed.inter ((isClosed_le ((contDiff_euclidSqFin_sub 2 0).continuous.comp
        continuous_projVec2 |>.congr fun z => by simp) continuous_const).inter
        (isClosed_le (continuous_abs.comp (continuous_apply (2 : Fin 3))) continuous_const))
    have hK_sub : K_cyl ⊆ euclidClosedBall3 0 (R_x + δ_s) := by
      rintro z ⟨_, hz_x, hz_s⟩
      refine ⟨by positivity, ?_⟩
      simp only [sub_zero]
      rw [← splitVec3_projVec2 z, euclidSq3_splitVec3]
      have hs2 : (z 2) ^ 2 ≤ δ_s ^ 2 := by
        rw [← sq_abs (z 2)]; exact sq_le_sq' (by linarith only [abs_nonneg (z 2), hδ_s_pos]) hz_s
      nlinarith only [hz_x, hs2, hR_x_pos, hδ_s_pos]
    have hK_cpt : IsCompact K_cyl :=
      (isCompact_euclidClosedBall3 0 (R_x + δ_s)).of_isClosed_subset hK_closed hK_sub
    have h0_K : (0 : Vec3) ∈ K_cyl := by
      refine ⟨h0_H₁, ?_, ?_⟩
      · have h0p : projVec2 0 = 0 := by ext a; fin_cases a <;> rfl
        rw [h0p, euclidSq2_zero]; positivity
      · show |(0 : ℝ)| ≤ δ_s; simp [hδ_s_pos.le]
    have hf_cont : Continuous (fun z : Vec3 => euclidSqFin 2 (projVec2 z - x₀)) :=
      (contDiff_euclidSqFin_sub 2 x₀).continuous.comp continuous_projVec2
    obtain ⟨q, hq_K, hq_min⟩ := hK_cpt.exists_isMinOn ⟨0, h0_K⟩ hf_cont.continuousOn
    by_cases hxq : projVec2 q = x₀
    · refine ⟨q 2, abs_le.mp hq_K.2.2, ?_⟩
      have h1 : splitVec3 (projVec2 q) (q 2) = q := splitVec3_projVec2 q
      rw [hxq] at h1; rw [h1]; exact hq_K.1
    · exfalso
      let x_q : Vec2 := projVec2 q
      let s_q : ℝ := q 2
      have hq_split : splitVec3 x_q s_q = q := splitVec3_projVec2 q
      have hd_pos : 0 < euclidNorm2 (x₀ - x_q) :=
        lt_of_le_of_ne (euclidNorm2_nonneg _) fun h0 =>
          hxq (sub_eq_zero.mp ((euclidNorm2_eq_zero_iff _).mp h0.symm)).symm
      have hd_le_x₀ : euclidNorm2 (x_q - x₀) ≤ euclidNorm2 x₀ := by
        have hmin0 : euclidSqFin 2 (x_q - x₀) ≤ euclidSqFin 2 (projVec2 (0 : Vec3) - x₀) :=
          hq_min h0_K
        have h0p : projVec2 (0 : Vec3) - x₀ = -x₀ := by ext a; fin_cases a <;> simp [projVec2]
        rw [h0p, ← sq_euclidNorm2 (-x₀), euclidNorm2_neg] at hmin0
        unfold euclidNorm2
        exact (Real.sqrt_le_sqrt hmin0).trans_eq (Real.sqrt_sq (euclidNorm2_nonneg x₀))
      have hx₀_n := (mem_euclidBall2_iff_norm hρ_x_pos).mp hx₀
      simp only [sub_zero] at hx₀_n
      have hxq_lt : euclidNorm2 x_q < R_x / 2 := by
        have hrew : x_q = (x_q - x₀) + x₀ := by abel
        have htri := euclidNorm2_add_le (x_q - x₀) x₀
        rw [← hrew] at htri
        dsimp [ρ_x] at hx₀_n
        linarith only [htri, hd_le_x₀, hx₀_n]
      have hxq_sq_lt : euclidSqFin 2 x_q < (R_x / 2) ^ 2 := by
        rw [← sq_euclidNorm2]
        exact sq_lt_sq' (by linarith only [euclidNorm2_nonneg x_q, hR_x_pos]) hxq_lt
      have hsq_abs_lt : |s_q| < δ_s / 2 := by
        have hp_q := hpinch x_q s_q (by rw [hq_split]; exact hq_K.1) hq_K.2.2
        have h1 : (1 / R₀) * euclidSqFin 2 x_q < (1 / R₀) * (R₀ * δ_s / 2) := by
          refine mul_lt_mul_of_pos_left ?_ (by positivity)
          nlinarith only [hxq_sq_lt, hRx_sq_le, hR_x_pos]
        have halg : (1 / R₀) * (R₀ * δ_s / 2) = δ_s / 2 := by field_simp [ne_of_gt hR₀_pos]
        linarith only [hp_q, h1, halg]
      -- Open neighborhood `U_q` around `q` contained in the cylinder `|x| < R_x, |s| < δ_s`
      let r_q : ℝ := min (R_x / 2) (δ_s / 2)
      have hr_q_pos : 0 < r_q := lt_min (half_pos hR_x_pos) (half_pos hδ_s_pos)
      have hball_in_K : ∀ y ∈ H₁ ∩ euclidBall3 q r_q, y ∈ K_cyl := by
        rintro y ⟨hyH, hyB⟩
        have hyn := (mem_euclidBall3_iff_norm hr_q_pos).mp hyB
        have hxy_n : euclidNorm2 (projVec2 y - x_q) ≤ euclidNorm3 (y - q) := by
          rw [euclidNorm3_eq_sqrt]; unfold euclidNorm2
          refine Real.sqrt_le_sqrt ?_
          rw [← splitVec3_projVec2 (y - q), euclidSq3_splitVec3]
          have hpr : projVec2 (y - q) = projVec2 y - x_q := by ext a; fin_cases a <;> rfl
          rw [hpr]; linarith only [sq_nonneg ((y - q) 2)]
        have hy_x_lt : euclidNorm2 (projVec2 y) < R_x := by
          have hrew : projVec2 y = (projVec2 y - x_q) + x_q := by abel
          have htri := euclidNorm2_add_le (projVec2 y - x_q) x_q
          rw [← hrew] at htri
          have hr1 : r_q ≤ R_x / 2 := min_le_left _ _
          linarith only [htri, hxy_n, hyn, hr1, hxq_lt]
        have hy_s_lt : |y 2| < δ_s := by
          have hs_diff : |y 2 - s_q| ≤ euclidNorm3 (y - q) := by
            have h1 : |y 2 - s_q| ≤ ‖y - q‖ := by
              simpa [Real.norm_eq_abs] using norm_le_pi_norm (y - q) (2 : Fin 3)
            exact h1.trans (norm_pi_le_euclidNorm3 (y - q))
          have htri_s : |y 2| ≤ |y 2 - s_q| + |s_q| := by
            have h := abs_add_le (y 2 - s_q) s_q
            simpa only [sub_add_cancel] using h
          have hr2 : r_q ≤ δ_s / 2 := min_le_right _ _
          linarith only [htri_s, hs_diff, hyn, hr2, hsq_abs_lt]
        refine ⟨hyH, ?_, hy_s_lt.le⟩
        rw [← sq_euclidNorm2]
        exact (sq_lt_sq' (by linarith only [euclidNorm2_nonneg (projVec2 y), hR_x_pos]) hy_x_lt).le
      -- Show `q ∈ frontier H₁` and `ν_h = d⁻¹ • (x₀ - x_q, 0) ∈ extNormalCone3 H₁ q`
      have hq_fr : q ∈ frontier H₁ := by
        rw [frontier_eq_closure_inter_closure, hH₁_closed.closure_eq]
        refine ⟨hq_K.1, _root_.mem_closure_iff.mpr fun U hU hqU => ?_⟩
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU q hqU
        let t : ℝ := min (1 / 2) (min (r_q / (2 * (euclidNorm2 (x₀ - x_q) + 1)))
          (ε / (2 * (euclidNorm2 (x₀ - x_q) + 1))))
        have ht_pos : 0 < t :=
          lt_min (by norm_num) (lt_min (by positivity) (by positivity))
        have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
        let z_t : Vec3 := q + t • splitVec3 (x₀ - x_q) 0
        have hzt_diff : euclidNorm3 (z_t - q) = t * euclidNorm2 (x₀ - x_q) := by
          have : z_t - q = t • splitVec3 (x₀ - x_q) 0 := by dsimp [z_t]; abel
          rw [this, euclidNorm3_smul, abs_of_pos ht_pos, euclidNorm3_eq_sqrt,
            euclidSq3_splitVec3, zero_pow two_ne_zero, add_zero]; rfl
        have hzt_U : z_t ∈ U := by
          apply hball
          rw [mem_ball, dist_eq_norm]
          have h1 := norm_pi_le_euclidNorm3 (z_t - q)
          rw [hzt_diff] at h1
          have ht_ε : t ≤ ε / (2 * (euclidNorm2 (x₀ - x_q) + 1)) :=
            (min_le_right _ _).trans (min_le_right _ _)
          have hm := mul_le_mul_of_nonneg_right ht_ε (euclidNorm2_nonneg (x₀ - x_q))
          have hlt : (ε / (2 * (euclidNorm2 (x₀ - x_q) + 1))) * euclidNorm2 (x₀ - x_q) < ε := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            nlinarith only [hε, hd_pos]
          linarith only [h1, hm, hlt]
        have hzt_notH : z_t ∉ H₁ := by
          intro hztH
          have hzt_rq : z_t ∈ euclidBall3 q r_q := by
            rw [mem_euclidBall3_iff_norm hr_q_pos, hzt_diff]
            have ht_r : t ≤ r_q / (2 * (euclidNorm2 (x₀ - x_q) + 1)) :=
              (min_le_right _ _).trans (min_le_left _ _)
            have hm := mul_le_mul_of_nonneg_right ht_r (euclidNorm2_nonneg (x₀ - x_q))
            have hlt : (r_q / (2 * (euclidNorm2 (x₀ - x_q) + 1))) * euclidNorm2 (x₀ - x_q) < r_q := by
              rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
              nlinarith only [hr_q_pos, hd_pos]
            linarith only [hm, hlt]
          have hzt_K := hball_in_K z_t ⟨hztH, hzt_rq⟩
          have hge : euclidSqFin 2 (x_q - x₀) ≤ euclidSqFin 2 (projVec2 z_t - x₀) :=
            hq_min hzt_K
          have hpr_zt : projVec2 z_t - x₀ = (1 - t) • (x_q - x₀) := by
            dsimp [z_t, x_q]; ext a
            fin_cases a <;> simp [projVec2, splitVec3, Matrix.vecHead, Matrix.vecTail] <;> ring
          rw [hpr_zt, ← sq_euclidNorm2 ((1 - t) • (x_q - x₀)), euclidNorm2_smul,
            abs_of_nonneg (by linarith only [ht_le_half]), mul_pow, sq_euclidNorm2] at hge
          have hsq_pos : 0 < euclidSqFin 2 (x_q - x₀) := by
            have : x_q - x₀ = -(x₀ - x_q) := by abel
            rw [this, ← sq_euclidNorm2, euclidNorm2_neg]
            exact sq_pos_of_pos hd_pos
          have h1t : (1 - t) ^ 2 < 1 := by nlinarith only [ht_pos, ht_le_half]
          have hlt := mul_lt_of_lt_one_left hsq_pos h1t
          linarith only [hge, hlt]
        exact ⟨z_t, hzt_U, hzt_notH⟩
      let d₀ : ℝ := euclidNorm2 (x₀ - x_q)
      have hd₀_pos : 0 < d₀ := hd_pos
      have hd₀_ne : d₀ ≠ 0 := ne_of_gt hd₀_pos
      let ν_h : Vec3 := d₀⁻¹ • splitVec3 (x₀ - x_q) 0
      have hνh_sq : euclidSqFin 3 ν_h = 1 := by
        dsimp [ν_h]; rw [euclidSq3_smul, euclidSq3_splitVec3, zero_pow two_ne_zero, add_zero,
          ← sq_euclidNorm2]
        have hd_def : euclidNorm2 (x₀ - x_q) = d₀ := rfl
        rw [hd_def]; field_simp [hd₀_ne]
      have hνh_2 : ν_h 2 = 0 := by dsimp [ν_h, splitVec3]; simp
      have hνh_cone : ν_h ∈ extNormalCone3 H₁ q := by
        refine ⟨r_q, 1 / (2 * d₀), hr_q_pos, by positivity, fun y hy => ?_⟩
        have hy_K := hball_in_K y hy
        have hmin_y : euclidSqFin 2 (x_q - x₀) ≤ euclidSqFin 2 (projVec2 y - x₀) := hq_min hy_K
        have hexp : euclidSqFin 2 (projVec2 y - x₀) =
            euclidSqFin 2 (projVec2 y - x_q) - 2 * euclidDot2 (x₀ - x_q) (projVec2 y - x_q) +
            euclidSqFin 2 (x_q - x₀) := by
          unfold euclidSqFin euclidDot2
          simp only [Pi.sub_apply, Fin.sum_univ_two]; ring
        have hdot2 : 2 * euclidDot2 (x₀ - x_q) (projVec2 y - x_q) ≤
            euclidSqFin 2 (projVec2 y - x_q) := by linarith only [hmin_y, hexp]
        have h2_le_3 : euclidSqFin 2 (projVec2 y - x_q) ≤ euclidSqFin 3 (y - q) := by
          rw [← splitVec3_projVec2 (y - q), euclidSq3_splitVec3]
          have hpr : projVec2 (y - q) = projVec2 y - x_q := by ext a; fin_cases a <;> rfl
          rw [hpr]; linarith only [sq_nonneg ((y - q) 2)]
        have hdot3 : euclidDot3 ν_h (y - q) = d₀⁻¹ * euclidDot2 (x₀ - x_q) (projVec2 y - x_q) := by
          dsimp [ν_h]; rw [euclidDot3_smul_left]
          congr 1
          conv_rhs => rw [show projVec2 y - x_q = projVec2 (y - q) from by ext a; fin_cases a <;> rfl]
          conv_lhs => rw [← splitVec3_projVec2 (y - q)]
          rw [euclidDot3_splitVec3, zero_mul, add_zero]
        rw [hdot3, one_div_mul_eq_div, le_div_iff₀ (by positivity : 0 < 2 * d₀)]
        have halg2 : (d₀⁻¹ * euclidDot2 (x₀ - x_q) (projVec2 y - x_q)) * (2 * d₀) =
            2 * euclidDot2 (x₀ - x_q) (projVec2 y - x_q) := by
          field_simp [hd₀_ne]
        rw [halg2]
        exact hdot2.trans h2_le_3
      have hq_δ₁ : q ∈ frontier H₁ ∩ euclidBall3 0 δ₁ := by
        refine ⟨hq_fr, ⟨hδ₁_pos, ?_⟩⟩
        simp only [sub_zero]
        rw [← hq_split, euclidSq3_splitVec3]
        have h1 : euclidSqFin 2 x_q < (δ₁ / 2) ^ 2 := by
          rw [← sq_euclidNorm2]
          exact sq_lt_sq' (by linarith only [euclidNorm2_nonneg x_q, hδ₁_pos])
            (by linarith only [hxq_lt, hRx_le_δ₁, hδ₁_pos])
        have h2 : s_q ^ 2 < (δ₁ / 2) ^ 2 := by
          rw [← sq_abs s_q]
          exact sq_lt_sq' (by linarith only [abs_nonneg s_q, hδ₁_pos])
            (by linarith only [hsq_abs_lt, hδ_s_le_δ₁, hδ₁_pos])
        nlinarith only [h1, h2, hδ₁_pos]
      have habs_ge := hν2_abs_ge q hq_δ₁ ν_h hνh_cone hνh_sq
      rw [hνh_2, abs_zero] at habs_ge
      norm_num at habs_ge
  -- Step 4: Boundary normal sign lemma `(4.40)` for vertical exterior rays `q + (σ * t) • e₃ ∉ H₁`
  have hex_normal_of_vertical_ext_ray :
      ∀ {q : Vec3} {σ δ_ext : ℝ},
        q ∈ H₁ → q ∈ euclidBall3 0 (δ₁ / 2) →
        |σ| = 1 → 0 < δ_ext →
        (∀ t ∈ Set.Ioc (0 : ℝ) δ_ext, q + (σ * t) • e₃ ∉ H₁) →
        q ∈ frontier H₁ ∧
        ∃ ν ∈ extNormalCone3 H₁ q, euclidSqFin 3 ν = 1 ∧ (1 / 2 : ℝ) ≤ σ * (ν 2) := by
    intro q σ δ_ext hq_H₁ hq_ball hσ_abs hδ_ext hext
    have hq_norm := (mem_euclidBall3_iff_norm (half_pos hδ₁_pos)).mp hq_ball
    simp only [sub_zero] at hq_norm
    have hq_fr : q ∈ frontier H₁ := by
      have hsplit : splitVec3 (projVec2 q) (q 2) ∈ frontier H₁ := by
        refine mem_frontier_of_vertical_exterior_ray3 hH₁_closed
          (by rw [splitVec3_projVec2]; exact hq_H₁) hδ_ext hσ_abs fun t ht => ?_
        have hrew : splitVec3 (projVec2 q) (q 2 + σ * t) = q + (σ * t) • e₃ := by
          dsimp [e₃]; conv_rhs => rw [← splitVec3_projVec2 q]
          rw [splitVec3_smul, splitVec3_add]; simp
        rw [hrew]; exact hext t ht
      rwa [splitVec3_projVec2] at hsplit
    let step : ℝ := min δ_ext (δ₁ / 8)
    have hstep_pos : 0 < step := lt_min hδ_ext (by positivity)
    let t_seq : ℕ → ℝ := fun k => step / ((k : ℝ) + 2)
    have ht_pos : ∀ k : ℕ, 0 < t_seq k := fun k => by dsimp [t_seq]; positivity
    have ht_le : ∀ k : ℕ, t_seq k ≤ step := fun k => by
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      exact div_le_self hstep_pos.le (by linarith only [hk_nn])
    have hproj_k : ∀ k : ℕ, ∃ (q_k ν_k : Vec3) (d_k : ℝ),
        q_k ∈ frontier H₁ ∧ 0 < d_k ∧ d_k ≤ t_seq k ∧
        euclidSqFin 3 ν_k = 1 ∧ ν_k ∈ extNormalCone3 H₁ q_k ∧
        q + (σ * t_seq k) • e₃ = q_k + d_k • ν_k := by
      intro k
      have hnot := hext (t_seq k) ⟨ht_pos k, (ht_le k).trans (min_le_left _ _)⟩
      obtain ⟨q_k, ν_k, d_k, _, hqfr, hdp, hdl, _, hνs, hνc, hzeq⟩ :=
        frontier_and_unit_normal_of_nearest_proj3 hH₁_closed hq_H₁ hnot
      have hzn : euclidNorm3 ((q + (σ * t_seq k) • e₃) - q) = t_seq k := by
        have : (q + (σ * t_seq k) • e₃) - q = (σ * t_seq k) • e₃ := by abel
        rw [this, euclidNorm3_smul, abs_mul, hσ_abs, one_mul, abs_of_pos (ht_pos k),
          he₃_norm, mul_one]
      rw [hzn] at hdl
      exact ⟨q_k, ν_k, d_k, hqfr, hdp, hdl, hνs, hνc, hzeq⟩
    choose q_seq ν_seq d_seq hqk_fr hdk_pos hdk_le hνk_sq hνk_cone hzk_eq using hproj_k
    have hqqk_le : ∀ k : ℕ, euclidNorm3 (q - q_seq k) ≤ 2 * t_seq k := fun k => by
      have heq : q - q_seq k = d_seq k • ν_seq k + (-(σ * t_seq k)) • e₃ := by
        ext i; have hi := congr_fun (hzk_eq k) i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
        linarith only [hi]
      rw [heq]
      have h1 := euclidNorm3_add_le (d_seq k • ν_seq k) ((-(σ * t_seq k)) • e₃)
      have hνn : euclidNorm3 (ν_seq k) = 1 := by
        rw [euclidNorm3_eq_sqrt, hνk_sq k, Real.sqrt_one]
      rw [euclidNorm3_smul, euclidNorm3_smul, abs_of_pos (hdk_pos k), hνn, mul_one,
        abs_neg, abs_mul, hσ_abs, one_mul, abs_of_pos (ht_pos k), he₃_norm, mul_one] at h1
      have hdl := hdk_le k
      linarith only [h1, hdl]
    have ht_lim0 : Tendsto t_seq atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 2)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa [t_seq, div_eq_mul_inv] using
        (tendsto_const_nhds (x := step)).mul h1.inv_tendsto_atTop
    have hqk_lim : Tendsto q_seq atTop (𝓝 q) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht_lim0) (η / 3) (by positivity)
      refine ⟨N, fun k hk => ?_⟩
      rw [dist_eq_norm]
      have h1 := norm_pi_le_euclidNorm3 (q_seq k - q)
      rw [euclidNorm3_sub_comm] at h1
      have h2 := hqqk_le k
      have h3 := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_pos (ht_pos k)] at h3
      linarith only [h1, h2, h3, hη]
    have hqk_r2 : ∀ k : ℕ, q_seq k ∈ frontier H₁ ∩ euclidBall3 0 (r₀ / 2) := fun k => by
      refine ⟨hqk_fr k, (mem_euclidBall3_iff_norm (half_pos hr₀_pos)).mpr ?_⟩
      simp only [sub_zero]
      have hrew : q_seq k = q + (-(q - q_seq k)) := by abel
      have h1 := euclidNorm3_add_le q (-(q - q_seq k))
      rw [← hrew, euclidNorm3_neg] at h1
      have h2 := hqqk_le k
      have h3 := (ht_le k).trans (min_le_right _ _)
      linarith only [h1, h2, h3, hq_norm, hδ₁_pos, hδ₁_lt_r2]
    have hσν_lo : ∀ k : ℕ, -(2 / R₀) * t_seq k ≤ σ * (ν_seq k 2) := fun k => by
      have hineq := ((hfed1 (q_seq k) (hqk_r2 k) (ν_seq k) (hνk_sq k)).2 (hνk_cone k)) q hq_H₁
      have heq : q - q_seq k = d_seq k • ν_seq k + (-(σ * t_seq k)) • e₃ := by
        ext i; have hi := congr_fun (hzk_eq k) i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
        linarith only [hi]
      have hdot : euclidDot3 (ν_seq k) (q - q_seq k) =
          d_seq k - t_seq k * (σ * (ν_seq k 2)) := by
        rw [heq]
        have h1 : euclidDot3 (ν_seq k) (d_seq k • ν_seq k + (-(σ * t_seq k)) • e₃) =
            d_seq k * euclidDot3 (ν_seq k) (ν_seq k) + (-(σ * t_seq k)) * euclidDot3 (ν_seq k) e₃ := by
          unfold euclidDot3
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
        have h2 : euclidDot3 (ν_seq k) e₃ = ν_seq k 2 := by
          dsimp [e₃, splitVec3]; unfold euclidDot3; simp [Fin.sum_univ_three]
        rw [h1, euclidDot3_self, hνk_sq k, mul_one, h2]; ring
      have hrhs : (1 / (2 * R₀)) * euclidSqFin 3 (q - q_seq k) ≤ (2 / R₀) * (t_seq k) ^ 2 := by
        rw [← sq_euclidNorm3']
        have hm := mul_self_le_mul_self (euclidNorm3_nonneg _) (hqqk_le k)
        have hsq : (euclidNorm3 (q - q_seq k)) ^ 2 ≤ 4 * (t_seq k) ^ 2 := by
          linarith only [hm,
            (by ring : euclidNorm3 (q - q_seq k) * euclidNorm3 (q - q_seq k) =
              (euclidNorm3 (q - q_seq k)) ^ 2),
            (by ring : (2 * t_seq k) * (2 * t_seq k) = 4 * (t_seq k) ^ 2)]
        have hm2 := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 1 / (2 * R₀))
        have halg : (1 / (2 * R₀)) * (4 * (t_seq k) ^ 2) = (2 / R₀) * (t_seq k) ^ 2 := by
          field_simp [ne_of_gt hR₀_pos]; ring
        linarith only [hm2, halg]
      rw [hdot] at hineq
      have h1 : -(t_seq k * (σ * (ν_seq k 2))) ≤ (2 / R₀) * (t_seq k) ^ 2 := by
        linarith only [hineq, hrhs, hdk_pos k]
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (ht_pos k).le)
      have htk_ne : t_seq k ≠ 0 := ne_of_gt (ht_pos k)
      have halg_l : (t_seq k)⁻¹ * (-(t_seq k * (σ * (ν_seq k 2)))) = -(σ * (ν_seq k 2)) := by
        field_simp [htk_ne]
      have halg_r : (t_seq k)⁻¹ * ((2 / R₀) * (t_seq k) ^ 2) = (2 / R₀) * t_seq k := by
        field_simp [htk_ne]
      linarith only [h2, halg_l, halg_r]
    obtain ⟨ν_lim, φ, hφ_mono, hν_lim_sq, hν_sub_lim⟩ := exists_subseq_unit_vec3 hνk_sq
    have hq_r2 : q ∈ frontier H₁ ∩ euclidBall3 0 (r₀ / 2) :=
      ⟨hq_fr, (mem_euclidBall3_iff_norm (half_pos hr₀_pos)).mpr
        (by simp only [sub_zero]; linarith only [hq_norm, hδ₁_pos, hδ₁_lt_r2])⟩
    have hν_lim_cone : ν_lim ∈ extNormalCone3 H₁ q :=
      hfed3 hq_r2 (q_seq ∘ φ) (ν_seq ∘ φ) ν_lim (fun k => ⟨hqk_r2 (φ k), hνk_cone (φ k)⟩)
        (hqk_lim.comp hφ_mono.tendsto_atTop) hν_sub_lim
    have hσ_lim : Tendsto (fun k : ℕ => σ * (ν_seq (φ k) 2)) atTop (𝓝 (σ * (ν_lim 2))) :=
      (continuous_const.mul (continuous_apply (2 : Fin 3))).continuousAt.tendsto.comp hν_sub_lim
    have hlhs_lim : Tendsto (fun k : ℕ => -(2 / R₀) * t_seq (φ k)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := -(2 / R₀))).mul (ht_lim0.comp hφ_mono.tendsto_atTop)
    have hσν_nn : 0 ≤ σ * (ν_lim 2) :=
      le_of_tendsto_of_tendsto hlhs_lim hσ_lim (Eventually.of_forall fun k => hσν_lo (φ k))
    have hq_δ₁ : q ∈ frontier H₁ ∩ euclidBall3 0 δ₁ :=
      ⟨hq_fr, (mem_euclidBall3_iff_norm hδ₁_pos).mpr
        (by simp only [sub_zero]; linarith only [hq_norm, hδ₁_pos])⟩
    have habs_ge := hν2_abs_ge q hq_δ₁ ν_lim hν_lim_cone hν_lim_sq
    have hprod_abs : |σ * (ν_lim 2)| = |ν_lim 2| := by rw [abs_mul, hσ_abs, one_mul]
    rw [← hprod_abs, abs_of_nonneg hσν_nn] at habs_ge
    exact ⟨hq_fr, ν_lim, hν_lim_cone, hν_lim_sq, habs_ge⟩
  -- Step 5: Define `a x = sInf S_x` and `b x = sSup S_x` on `euclidBall2 0 ρ_x`
  let S_slice : Vec2 → Set ℝ := fun x => {s ∈ Set.Icc (-δ_s) δ_s | splitVec3 x s ∈ H₁}
  let a : Vec2 → ℝ := fun x => sInf (S_slice x)
  let b : Vec2 → ℝ := fun x => sSup (S_slice x)
  have hab_props : ∀ x ∈ euclidBall2 0 ρ_x,
      -δ_s / 2 ≤ a x ∧ a x ≤ b x ∧ b x ≤ δ_s / 2 ∧
      |a x| ≤ (1 / R₀) * euclidSqFin 2 x ∧
      |b x| ≤ (1 / R₀) * euclidSqFin 2 x ∧
      splitVec3 x (a x) ∈ H₁ ∧ splitVec3 x (b x) ∈ H₁ ∧
      splitVec3 x (a x) ∈ frontier H₁ ∧ splitVec3 x (b x) ∈ frontier H₁ ∧
      (∃ ν_a ∈ extNormalCone3 H₁ (splitVec3 x (a x)),
        euclidSqFin 3 ν_a = 1 ∧ ν_a 2 ≤ -(1 / 2 : ℝ)) ∧
      (∃ ν_b ∈ extNormalCone3 H₁ (splitVec3 x (b x)),
        euclidSqFin 3 ν_b = 1 ∧ (1 / 2 : ℝ) ≤ ν_b 2) ∧
      (∀ s ∈ Set.Ioo (-δ_s) δ_s, (splitVec3 x s ∈ H₁ ↔ a x ≤ s ∧ s ≤ b x)) := by
    intro x hx
    have hS_closed : IsClosed (S_slice x) := by
      have hc : Continuous (fun s : ℝ => splitVec3 x s) :=
        continuous_splitVec3.comp (continuous_const.prodMk continuous_id)
      exact isClosed_Icc.inter (hH₁_closed.preimage hc)
    have hS_bdd_lo : BddBelow (S_slice x) := ⟨-δ_s, fun _ hs => hs.1.1⟩
    have hS_bdd_hi : BddAbove (S_slice x) := ⟨δ_s, fun _ hs => hs.1.2⟩
    obtain ⟨s_w, hs_w_Icc, hs_w_H₁⟩ := hvert_nonempty x hx
    have hS_ne : (S_slice x).Nonempty := ⟨s_w, hs_w_Icc, hs_w_H₁⟩
    have ha_mem : a x ∈ S_slice x := hS_closed.csInf_mem hS_ne hS_bdd_lo
    have hb_mem : b x ∈ S_slice x := hS_closed.csSup_mem hS_ne hS_bdd_hi
    have ha_le_b : a x ≤ b x := csInf_le hS_bdd_lo hb_mem
    have ha_quad : |a x| ≤ (1 / R₀) * euclidSqFin 2 x :=
      hpinch x (a x) ha_mem.2 (abs_le.mpr ha_mem.1)
    have hb_quad : |b x| ≤ (1 / R₀) * euclidSqFin 2 x :=
      hpinch x (b x) hb_mem.2 (abs_le.mpr hb_mem.1)
    have hxn := (mem_euclidBall2_iff_norm hρ_x_pos).mp hx
    simp only [sub_zero] at hxn
    have hquad_half : (1 / R₀) * euclidSqFin 2 x < δ_s / 2 := by
      have hx2 : euclidSqFin 2 x < R_x ^ 2 := by
        rw [← sq_euclidNorm2]
        exact sq_lt_sq' (by linarith only [euclidNorm2_nonneg x, hR_x_pos])
          (by dsimp [ρ_x] at hxn; linarith only [hxn, hR_x_pos])
      have h1 := mul_lt_mul_of_pos_left (hx2.trans_le hRx_sq_le) (by positivity : 0 < 1 / R₀)
      have halg : (1 / R₀) * (R₀ * δ_s / 2) = δ_s / 2 := by field_simp [ne_of_gt hR₀_pos]
      linarith only [h1, halg]
    have ha_half : -δ_s / 2 ≤ a x := by
      have := (abs_le.mp (ha_quad.trans hquad_half.le)).1; linarith only [this]
    have hb_half : b x ≤ δ_s / 2 := (abs_le.mp (hb_quad.trans hquad_half.le)).2
    have h_in_δ₁2 : ∀ s : ℝ, |s| ≤ δ_s / 2 → splitVec3 x s ∈ euclidBall3 0 (δ₁ / 2) := by
      intro s hs_abs
      refine ⟨half_pos hδ₁_pos, ?_⟩
      simp only [sub_zero, euclidSq3_splitVec3, ← sq_euclidNorm2]
      have h1 : (euclidNorm2 x) ^ 2 < (δ₁ / 16) ^ 2 :=
        sq_lt_sq' (by linarith only [euclidNorm2_nonneg x, hδ₁_pos])
          (by dsimp [ρ_x] at hxn; linarith only [hxn, hRx_le_δ₁, hδ₁_pos])
      have h2 : s ^ 2 ≤ (δ₁ / 8) ^ 2 := by
        rw [← sq_abs s]
        exact sq_le_sq' (by linarith only [abs_nonneg s, hδ₁_pos])
          (by linarith only [hs_abs, hδ_s_le_δ₁, hδ₁_pos])
      nlinarith only [h1, h2, hδ₁_pos]
    -- Apply Step 4 at `a x` (`σ = -1`) and `b x` (`σ = 1`)
    have ha_abs_half : |a x| ≤ δ_s / 2 := (ha_quad.trans hquad_half.le)
    have hb_abs_half : |b x| ≤ δ_s / 2 := (hb_quad.trans hquad_half.le)
    obtain ⟨ha_fr, ν_a, hνa_cone, hνa_sq, hνa_le⟩ :=
      hex_normal_of_vertical_ext_ray ha_mem.2 (h_in_δ₁2 (a x) ha_abs_half)
        (by norm_num : |(-1 : ℝ)| = 1) (half_pos hδ_s_pos) fun t ⟨ht_pos, ht_le⟩ => by
          intro hmem
          have hrew : splitVec3 x (a x) + ((-1) * t) • e₃ = splitVec3 x (a x - t) := by
            dsimp [e₃]; rw [splitVec3_smul, splitVec3_add]; simp [sub_eq_add_neg]
          rw [hrew] at hmem
          have hs_Icc : a x - t ∈ Set.Icc (-δ_s) δ_s :=
            ⟨by linarith only [ha_half, ht_le],
             by linarith only [ (abs_le.mp ha_abs_half).2, ht_pos, hδ_s_pos]⟩
          have hle := csInf_le hS_bdd_lo ⟨hs_Icc, hmem⟩
          linarith only [hle, ht_pos]
    obtain ⟨hb_fr, ν_b, hνb_cone, hνb_sq, hνb_ge⟩ :=
      hex_normal_of_vertical_ext_ray hb_mem.2 (h_in_δ₁2 (b x) hb_abs_half)
        (by norm_num : |(1 : ℝ)| = 1) (half_pos hδ_s_pos) fun t ⟨ht_pos, ht_le⟩ => by
          intro hmem
          have hrew : splitVec3 x (b x) + (1 * t) • e₃ = splitVec3 x (b x + t) := by
            dsimp [e₃]; rw [splitVec3_smul, splitVec3_add]; simp
          rw [hrew] at hmem
          have hs_Icc : b x + t ∈ Set.Icc (-δ_s) δ_s :=
            ⟨by linarith only [(abs_le.mp hb_abs_half).1, ht_pos, hδ_s_pos],
             by linarith only [hb_half, ht_le]⟩
          have hge := le_csSup hS_bdd_hi ⟨hs_Icc, hmem⟩
          linarith only [hge, ht_pos]
    refine ⟨ha_half, ha_le_b, hb_half, ha_quad, hb_quad, ha_mem.2, hb_mem.2,
      ha_fr, hb_fr,
      ⟨ν_a, hνa_cone, hνa_sq, by linarith only [hνa_le]⟩,
      ⟨ν_b, hνb_cone, hνb_sq, by linarith only [hνb_ge]⟩,
      fun s hs => ?_⟩
    constructor
    · intro hsH
      exact ⟨csInf_le hS_bdd_lo ⟨⟨hs.1.le, hs.2.le⟩, hsH⟩,
        le_csSup hS_bdd_hi ⟨⟨hs.1.le, hs.2.le⟩, hsH⟩⟩
    · rintro ⟨has, hsb⟩
      by_contra hs_notH
      have hlt_a : a x < s := lt_of_le_of_ne has fun h0 => hs_notH (h0 ▸ ha_mem.2)
      have hlt_b : s < b x := lt_of_le_of_ne hsb fun h0 => hs_notH (h0 ▸ hb_mem.2)
      let S_low : Set ℝ := {u ∈ Set.Icc (a x) s | splitVec3 x u ∈ H₁}
      have hSlow_closed : IsClosed S_low := by
        have hc : Continuous (fun u : ℝ => splitVec3 x u) :=
          continuous_splitVec3.comp (continuous_const.prodMk continuous_id)
        exact isClosed_Icc.inter (hH₁_closed.preimage hc)
      have hSlow_bdd : BddAbove S_low := ⟨s, fun _ hu => hu.1.2⟩
      have hSlow_ne : S_low.Nonempty := ⟨a x, ⟨le_rfl, hlt_a.le⟩, ha_mem.2⟩
      let s₁ : ℝ := sSup S_low
      have hs₁_mem : s₁ ∈ S_low := hSlow_closed.csSup_mem hSlow_ne hSlow_bdd
      have hs₁_lt_s : s₁ < s := lt_of_le_of_ne hs₁_mem.1.2 fun h0 => hs_notH (h0 ▸ hs₁_mem.2)
      have hs₁_abs : |s₁| ≤ δ_s / 2 :=
        abs_le.mpr ⟨by linarith only [ha_half, hs₁_mem.1.1],
          by linarith only [hb_half, hs₁_lt_s, hlt_b]⟩
      obtain ⟨hs₁_fr, ν₁, hν₁_cone, hν₁_sq, hν₁_ge⟩ :=
        hex_normal_of_vertical_ext_ray hs₁_mem.2 (h_in_δ₁2 s₁ hs₁_abs)
          (by norm_num : |(1 : ℝ)| = 1) (sub_pos.mpr hs₁_lt_s) fun t ⟨ht_pos, ht_le⟩ => by
            intro hmem
            have hrew : splitVec3 x s₁ + (1 * t) • e₃ = splitVec3 x (s₁ + t) := by
              dsimp [e₃]; rw [splitVec3_smul, splitVec3_add]; simp
            rw [hrew] at hmem
            have hu_Icc : s₁ + t ∈ Set.Icc (a x) s :=
              ⟨by linarith only [hs₁_mem.1.1, ht_pos], by linarith only [ht_le]⟩
            have hge := le_csSup hSlow_bdd ⟨hu_Icc, hmem⟩
            change s₁ + t ≤ s₁ at hge
            linarith only [hge, ht_pos]
      have hq₁_r2 : splitVec3 x s₁ ∈ frontier H₁ ∩ euclidBall3 0 (r₀ / 2) := by
        refine ⟨hs₁_fr, (mem_euclidBall3_iff_norm (half_pos hr₀_pos)).mpr ?_⟩
        have hn := (mem_euclidBall3_iff_norm (half_pos hδ₁_pos)).mp (h_in_δ₁2 s₁ hs₁_abs)
        linarith only [hn, hδ₁_pos, hδ₁_lt_r2]
      have hineq := ((hfed1 _ hq₁_r2 ν₁ hν₁_sq).2 hν₁_cone) (splitVec3 x (b x)) hb_mem.2
      rw [splitVec3_sub, sub_self, euclidSq3_splitVec3, euclidSq2_zero, zero_add] at hineq
      conv at hineq => lhs; rw [← splitVec3_projVec2 ν₁]
      rw [euclidDot3_splitVec3] at hineq
      have hd0 : euclidDot2 (projVec2 ν₁) 0 = 0 := by unfold euclidDot2; simp
      rw [hd0, zero_add] at hineq
      have hbs₁_pos : 0 < b x - s₁ := by linarith only [hs₁_lt_s, hlt_b]
      have hbs₁_le : b x - s₁ ≤ R₀ / 16 := by
        linarith only [hb_half, (abs_le.mp hs₁_abs).1, hδ_s_le_R]
      have hlhs : (1 / 2) * (b x - s₁) ≤ ν₁ 2 * (b x - s₁) :=
        mul_le_mul_of_nonneg_right (by linarith only [hν₁_ge]) hbs₁_pos.le
      have hrhs : (1 / (2 * R₀)) * (b x - s₁) ^ 2 ≤ (1 / 32) * (b x - s₁) := by
        rw [sq]
        have hm := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hbs₁_le hbs₁_pos.le) (by positivity : 0 ≤ 1 / (2 * R₀))
        have halg : (1 / (2 * R₀)) * ((R₀ / 16) * (b x - s₁)) = (1 / 32) * (b x - s₁) := by
          field_simp [ne_of_gt hR₀_pos]; ring
        linarith only [hm, halg]
      linarith only [hineq, hlhs, hrhs, hbs₁_pos]
  -- Step 6: Apply `lipschitz_and_semiconvex_of_lower_normal_bound` to `a` and `-b` (`c = 1 / 2`)
  have h2ρ_le : 2 * ρ_x ≤ (1 / 2 : ℝ) * R₀ / 4 := by
    dsimp [ρ_x]; linarith only [hRx_le_R4]
  have hδ2_le : δ_s / 2 ≤ (1 / 2 : ℝ) * R₀ / 4 := by
    linarith only [hδ_s_le_R, hR₀_pos, hδ_s_pos]
  have hq_r2_of_half : ∀ x ∈ euclidBall2 0 ρ_x, ∀ s : ℝ, |s| ≤ δ_s / 2 →
      splitVec3 x s ∈ euclidBall3 0 (r₀ / 2) := by
    intro x hx s hs_abs
    refine ⟨half_pos hr₀_pos, ?_⟩
    simp only [sub_zero, euclidSq3_splitVec3, ← sq_euclidNorm2]
    have hxn := (mem_euclidBall2_iff_norm hρ_x_pos).mp hx
    simp only [sub_zero] at hxn
    have h1 : (euclidNorm2 x) ^ 2 < (δ₁ / 4) ^ 2 :=
      sq_lt_sq' (by linarith only [euclidNorm2_nonneg x, hδ₁_pos])
        (by dsimp [ρ_x] at hxn; linarith only [hxn, hRx_le_δ₁, hδ₁_pos])
    have h2 : s ^ 2 ≤ (δ₁ / 4) ^ 2 := by
      rw [← sq_abs s]
      exact sq_le_sq' (by linarith only [abs_nonneg s, hδ₁_pos])
        (by linarith only [hs_abs, hδ_s_le_δ₁, hδ₁_pos])
    nlinarith only [h1, h2, hδ₁_pos, hδ₁_lt_r2]
  have ha_abs_bd : ∀ x ∈ euclidBall2 0 ρ_x, |a x| ≤ δ_s / 2 := fun x hx =>
    abs_le.mpr ⟨by linarith only [(hab_props x hx).1],
      (hab_props x hx).2.1.trans (hab_props x hx).2.2.1⟩
  have hb_abs_bd : ∀ x ∈ euclidBall2 0 ρ_x, |b x| ≤ δ_s / 2 := fun x hx =>
    abs_le.mpr ⟨by linarith only [(hab_props x hx).1, (hab_props x hx).2.1],
      (hab_props x hx).2.2.1⟩
  obtain ⟨hC₀_nn, ha_lip_raw, ha_conv₀⟩ :=
    lipschitz_and_semiconvex_of_lower_normal_bound hR₀_pos (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num) hρ_x_pos h2ρ_le hδ2_le ha_abs_bd fun x hx => by
        obtain ⟨ν_a, hνa_cone, hνa_sq, hνa_le⟩ :=
          (hab_props x hx).2.2.2.2.2.2.2.2.2.1
        have hpr2 : splitVec3 x (a x) ∈ frontier H₁ ∩ euclidBall3 0 (r₀ / 2) :=
          ⟨(hab_props x hx).2.2.2.2.2.2.2.1, hq_r2_of_half x hx (a x) (ha_abs_bd x hx)⟩
        exact ⟨ν_a, hνa_sq, hνa_le, fun y hy =>
          ((hfed1 _ hpr2 ν_a hνa_sq).2 hνa_cone) _ (hab_props y hy).2.2.2.2.2.1⟩
  obtain ⟨_, hmb_lip_raw, hmb_conv₀⟩ :=
    lipschitz_and_semiconvex_of_lower_normal_bound (v := fun x => -b x)
      hR₀_pos (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hρ_x_pos h2ρ_le hδ2_le
      (fun x hx => by rw [abs_neg]; exact hb_abs_bd x hx) fun x hx => by
        obtain ⟨ν_b, hνb_cone, hνb_sq, hνb_ge⟩ :=
          (hab_props x hx).2.2.2.2.2.2.2.2.2.2.1
        have hpr2 : splitVec3 x (b x) ∈ frontier H₁ ∩ euclidBall3 0 (r₀ / 2) :=
          ⟨(hab_props x hx).2.2.2.2.2.2.2.2.1, hq_r2_of_half x hx (b x) (hb_abs_bd x hx)⟩
        let ν_refl : Vec3 := splitVec3 (projVec2 ν_b) (-ν_b 2)
        have hrefl_sq : euclidSqFin 3 ν_refl = 1 := by
          dsimp [ν_refl]
          rw [euclidSq3_splitVec3, neg_sq, ← euclidSq3_splitVec3, splitVec3_projVec2]
          exact hνb_sq
        refine ⟨ν_refl, hrefl_sq, ?_, fun y hy => ?_⟩
        · show -ν_b 2 ≤ -(1 / 2 : ℝ); linarith only [hνb_ge]
        · have hineq := ((hfed1 _ hpr2 ν_b hνb_sq).2 hνb_cone) _ (hab_props y hy).2.2.2.2.2.2.1
          conv at hineq => lhs; rw [← splitVec3_projVec2 ν_b]
          rw [splitVec3_sub, euclidDot3_splitVec3, euclidSq3_splitVec3] at hineq
          dsimp [ν_refl]
          rw [splitVec3_sub, euclidDot3_splitVec3, euclidSq3_splitVec3]
          have h1 : (-ν_b 2) * (-b y - -b x) = ν_b 2 * (b y - b x) := by ring
          have h2 : (-b y - -b x) ^ 2 = (b y - b x) ^ 2 := by ring
          rw [h1, h2]; exact hineq
  -- Combine `C₀` and `2 / R₀` into a single constant `C' = max C₀ (2 / R₀)`
  let C₀ : ℝ := (1 + (2 / (1 / 2 : ℝ)) ^ 2) / (2 * (1 / 2 : ℝ) * R₀)
  let C' : ℝ := max C₀ (2 / R₀)
  have hC'_nn : 0 ≤ C' := hC₀_nn.trans (le_max_left _ _)
  have ha_conv : ConvexOn ℝ (euclidBall2 0 ρ_x) (fun x => a x + C' * euclidSqFin 2 x) := by
    change ConvexOn ℝ (euclidBall2 0 ρ_x) (fun x => a x + C₀ * euclidSqFin 2 x) at ha_conv₀
    have hc1 := convexOn_add_nonneg_euclidSq2 ha_conv₀ (sub_nonneg.mpr (le_max_left C₀ (2 / R₀)))
    have hfn : (fun x : Vec2 => (a x + C₀ * euclidSqFin 2 x) + (C' - C₀) * euclidSqFin 2 x) =
        fun x : Vec2 => a x + C' * euclidSqFin 2 x := by
      ext x; ring
    rwa [hfn] at hc1
  have hmb_conv : ConvexOn ℝ (euclidBall2 0 ρ_x) (fun x => -b x + C' * euclidSqFin 2 x) := by
    change ConvexOn ℝ (euclidBall2 0 ρ_x) (fun x => -b x + C₀ * euclidSqFin 2 x) at hmb_conv₀
    have hc1 := convexOn_add_nonneg_euclidSq2 hmb_conv₀ (sub_nonneg.mpr (le_max_left C₀ (2 / R₀)))
    have hfn : (fun x : Vec2 => (-b x + C₀ * euclidSqFin 2 x) + (C' - C₀) * euclidSqFin 2 x) =
        fun x : Vec2 => -b x + C' * euclidSqFin 2 x := by
      ext x; ring
    rwa [hfn] at hc1
  have h0_B : (0 : Vec2) ∈ euclidBall2 0 ρ_x :=
    (mem_euclidBall2_iff_norm hρ_x_pos).mpr (by simp [euclidNorm2_zero]; exact hρ_x_pos)
  have ha0 : a 0 = 0 := by
    have hq := (hab_props 0 h0_B).2.2.2.1
    rw [euclidSq2_zero, mul_zero] at hq
    exact abs_eq_zero.mp (le_antisymm hq (abs_nonneg _))
  have hb0 : b 0 = 0 := by
    have hq := (hab_props 0 h0_B).2.2.2.2.1
    rw [euclidSq2_zero, mul_zero] at hq
    exact abs_eq_zero.mp (le_antisymm hq (abs_nonneg _))
  have hda0 : HasFDerivAt a (0 : Vec2 →L[ℝ] ℝ) 0 :=
    hasFDerivAt_zero_of_abs_le_euclidSq2 hρ_x_pos (by positivity : 0 ≤ 1 / R₀) ha0
      fun x hx => (hab_props x hx).2.2.2.1
  have hdb0 : HasFDerivAt b (0 : Vec2 →L[ℝ] ℝ) 0 :=
    hasFDerivAt_zero_of_abs_le_euclidSq2 hρ_x_pos (by positivity : 0 ≤ 1 / R₀) hb0
      fun x hx => (hab_props x hx).2.2.2.2.1
  have hab_sum_quad : ∀ x ∈ euclidBall2 0 ρ_x, |a x| + |b x| ≤ C' * euclidSqFin 2 x := by
    intro x hx
    have h1 := (hab_props x hx).2.2.2.1
    have h2 := (hab_props x hx).2.2.2.2.1
    have h3 : (2 / R₀) * euclidSqFin 2 x ≤ C' * euclidSqFin 2 x :=
      mul_le_mul_of_nonneg_right (le_max_right C₀ (2 / R₀)) (euclidSqFin_nonneg 2 x)
    linarith only [h1, h2, h3,
      (by ring : (1 / R₀) * euclidSqFin 2 x + (1 / R₀) * euclidSqFin 2 x =
        (2 / R₀) * euclidSqFin 2 x)]
  have hab_lip4 : ∀ x ∈ euclidBall2 0 ρ_x, ∀ y ∈ euclidBall2 0 ρ_x,
      |a y - a x| ≤ 4 * euclidNorm2 (y - x) ∧ |b y - b x| ≤ 4 * euclidNorm2 (y - x) := by
    intro x hx y hy
    have h4 : (2 / (1 / 2 : ℝ)) = 4 := by norm_num
    have ha1 := ha_lip_raw x hx y hy
    have hb1 := hmb_lip_raw x hx y hy
    rw [h4] at ha1 hb1
    have hb_abs : |-b y - -b x| = |b y - b x| := by
      rw [show -b y - -b x = -(b y - b x) by ring, abs_neg]
    rw [hb_abs] at hb1
    exact ⟨ha1, hb1⟩
  exact ⟨ρ_x, δ_s, C', a, b, hρ_x_pos, hδ_s_pos, hC'_nn, hbox_in_amb,
    ha0, hb0, hda0, hdb0,
    fun x hx => ⟨(hab_props x hx).1, (hab_props x hx).2.1, (hab_props x hx).2.2.1⟩,
    hab_sum_quad, hab_lip4, ha_conv, hmb_conv,
    fun x hx s hs => (hab_props x hx).2.2.2.2.2.2.2.2.2.2.2 s hs,
    fun x hx => ⟨(hab_props x hx).2.2.2.2.2.2.2.1, (hab_props x hx).2.2.2.2.2.2.2.2.1⟩⟩



/-- Transfer Federer's positive-reach exterior normal-cone package `(hfed1, hfed2, hfed3)` from
`H₀ ⊆ ℝ³` to the orthogonally rotated preimage `H₁ = {z : Vec3 | Q *ᵥ z ∈ H₀}` (`Qᵀ * Q = 1`,
`Q * Qᵀ = 1`, `IsUnit Q.det`). -/
lemma orthMatrix3_transfer_positive_reach3
    {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQtQ : Q.transpose * Q = 1) (hQQt : Q * Q.transpose = 1) (hQdet : IsUnit Q.det)
    {H₀ : Set Vec3} {r₀ R₀ : ℝ}
    (h0_fr₀ : (0 : Vec3) ∈ frontier H₀)
    (hfed1_0 : ∀ p ∈ frontier H₀ ∩ euclidBall3 0 (r₀ / 2), ∀ ν : Vec3, euclidSqFin 3 ν = 1 →
      (ν ∈ extNormalCone3 H₀ p ↔ ∀ y ∈ H₀, R₀ ^ 2 ≤ euclidSqFin 3 (y - (p + R₀ • ν))) ∧
      (ν ∈ extNormalCone3 H₀ p →
        ∀ y ∈ H₀, euclidDot3 ν (y - p) ≤ (1 / (2 * R₀)) * euclidSqFin 3 (y - p)))
    (hfed2_0 : ∀ p ∈ frontier H₀ ∩ euclidBall3 0 (r₀ / 2),
      ∃ ν ∈ extNormalCone3 H₀ p, euclidSqFin 3 ν = 1)
    (hfed3_0 : ∀ {p : Vec3}, p ∈ frontier H₀ ∩ euclidBall3 0 (r₀ / 2) →
      ∀ (p_seq α_seq : ℕ → Vec3) (α : Vec3),
        (∀ k : ℕ, p_seq k ∈ frontier H₀ ∩ euclidBall3 0 (r₀ / 2) ∧
          α_seq k ∈ extNormalCone3 H₀ (p_seq k)) →
        Tendsto p_seq atTop (𝓝 p) → Tendsto α_seq atTop (𝓝 α) →
        α ∈ extNormalCone3 H₀ p) :
    let H₁ : Set Vec3 := {z : Vec3 | Q.mulVec z ∈ H₀}
    (0 : Vec3) ∈ frontier H₁ ∧
    (∀ p ∈ frontier H₁ ∩ euclidBall3 0 (r₀ / 2), ∀ ν : Vec3, euclidSqFin 3 ν = 1 →
      (ν ∈ extNormalCone3 H₁ p ↔ ∀ y ∈ H₁, R₀ ^ 2 ≤ euclidSqFin 3 (y - (p + R₀ • ν))) ∧
      (ν ∈ extNormalCone3 H₁ p →
        ∀ y ∈ H₁, euclidDot3 ν (y - p) ≤ (1 / (2 * R₀)) * euclidSqFin 3 (y - p))) ∧
    (∀ p ∈ frontier H₁ ∩ euclidBall3 0 (r₀ / 2),
      ∃ ν ∈ extNormalCone3 H₁ p, euclidSqFin 3 ν = 1) ∧
    (∀ {p : Vec3}, p ∈ frontier H₁ ∩ euclidBall3 0 (r₀ / 2) →
      ∀ (p_seq α_seq : ℕ → Vec3) (α : Vec3),
        (∀ k : ℕ, p_seq k ∈ frontier H₁ ∩ euclidBall3 0 (r₀ / 2) ∧
          α_seq k ∈ extNormalCone3 H₁ (p_seq k)) →
        Tendsto p_seq atTop (𝓝 p) → Tendsto α_seq atTop (𝓝 α) →
        α ∈ extNormalCone3 H₁ p) := by
  intro H₁
  obtain ⟨hdot, hsq, _, hball, hfr, hcone⟩ :=
    orthMatrix3_euclid_and_cone_invariance hQtQ hQQt hQdet
  have hQ0 : Q.mulVec 0 = 0 := (by simp)
  have h0_fr₁ : (0 : Vec3) ∈ frontier H₁ := by
    rw [hfr H₀ 0, hQ0]; exact h0_fr₀
  have hp_map : ∀ {p : Vec3},
      p ∈ frontier H₁ ∩ euclidBall3 0 (r₀ / 2) →
      Q.mulVec p ∈ frontier H₀ ∩ euclidBall3 0 (r₀ / 2) := by
    intro p ⟨hp_fr, hp_b⟩
    refine ⟨(hfr H₀ p).mp hp_fr, ?_⟩
    rw [← hQ0]; exact (hball 0 p (r₀ / 2)).mpr hp_b
  have hQ_cont : Continuous Q.mulVec :=
    continuous_pi fun i => by
      have hfn : (fun v : Vec3 => (Q.mulVec v) i) =
          fun v : Vec3 => ∑ j : Fin 3, Q i j * v j := by
        ext v; simp [Matrix.mulVec, dotProduct]
      rw [hfn]
      exact continuous_finsetSum Finset.univ fun j _ => continuous_const.mul (continuous_apply j)
  refine ⟨h0_fr₁, ?_, ?_, ?_⟩
  · intro p hp ν hν_sq
    have hQp := hp_map hp
    have hQν_sq : euclidSqFin 3 (Q.mulVec ν) = 1 := by rw [hsq ν, hν_sq]
    obtain ⟨hf1, hf2⟩ := hfed1_0 (Q.mulVec p) hQp (Q.mulVec ν) hQν_sq
    refine ⟨?_, fun hν_c y hy => ?_⟩
    · rw [hcone H₀ p ν, hf1]
      constructor
      · intro hall y hy
        have h := hall (Q.mulVec y) hy
        have hrew : Q.mulVec y - (Q.mulVec p + R₀ • Q.mulVec ν) =
            Q.mulVec (y - (p + R₀ • ν)) := by
          rw [← Matrix.mulVec_smul, ← Matrix.mulVec_add, ← Matrix.mulVec_sub]
        rwa [hrew, hsq] at h
      · intro hall w hw
        let y : Vec3 := Q.transpose.mulVec w
        have hQy : Q.mulVec y = w := by
          dsimp [y]; rw [Matrix.mulVec_mulVec, hQQt, Matrix.one_mulVec]
        have hy : y ∈ H₁ := by show Q.mulVec y ∈ H₀; rwa [hQy]
        have h := hall y hy
        have hrew : Q.mulVec (y - (p + R₀ • ν)) =
            w - (Q.mulVec p + R₀ • Q.mulVec ν) := by
          rw [Matrix.mulVec_sub, hQy, Matrix.mulVec_add, Matrix.mulVec_smul]
        rwa [← hsq (y - (p + R₀ • ν)), hrew] at h
    · have hQν_c : Q.mulVec ν ∈ extNormalCone3 H₀ (Q.mulVec p) := (hcone H₀ p ν).mp hν_c
      have h := hf2 hQν_c (Q.mulVec y) hy
      rw [← Matrix.mulVec_sub, hdot, hsq] at h
      exact h
  · intro p hp
    obtain ⟨μ, hμ_c, hμ_sq⟩ := hfed2_0 (Q.mulVec p) (hp_map hp)
    let ν : Vec3 := Q.transpose.mulVec μ
    have hQν : Q.mulVec ν = μ := by
      dsimp [ν]; rw [Matrix.mulVec_mulVec, hQQt, Matrix.one_mulVec]
    refine ⟨ν, (hcone H₀ p ν).mpr (by rwa [hQν]), ?_⟩
    rw [← hsq ν, hQν, hμ_sq]
  · intro p hp p_seq α_seq α hseq hp_lim hα_lim
    rw [hcone H₀ p α]
    exact hfed3_0 (hp_map hp) (fun k => Q.mulVec (p_seq k)) (fun k => Q.mulVec (α_seq k))
      (Q.mulVec α)
      (fun k => ⟨hp_map (hseq k).1, (hcone H₀ (p_seq k) (α_seq k)).mp (hseq k).2⟩)
      ((hQ_cont.tendsto p).comp hp_lim) ((hQ_cont.tendsto α).comp hα_lim)

/-- **Radu Lemma 4.5(i)** (`arXiv:2609.23872v3`, pages 38–39, `(4.37)–(4.38)`):
if `(H, Z, Φ) ∈ ℱ` (`0 < ε₀`) and `q₀ ∈ frontier H ∩ S.openErgoregion3` has a pointed exterior
normal cone (`N_H(q₀) ∩ (-N_H(q₀)) = {0}`), then there exist a linear chart
`(x, s) ↦ q₀ + L *ᵥ (x, s)` (`IsUnit L.det`) centered at `q₀` (`(0, 0) ↦ q₀`), open box radii
`ρ_x, δ_s > 0`, constants `C' ≥ 0`, `K_lip > 0`, and a `K_lip`-Lipschitz function
`v : Vec2 → ℝ` (`v 0 = 0`, `|v x| ≤ δ_s / 2`) such that `x ↦ v x + C' * |x|²` is convex on
`euclidBall2 0 ρ_x`, the chart box lies in `S.openErgoregion3 \ closure P.C_minus` with exterior
in `extDomain3 S P H`, `H` in the box is `{s ≥ v(x)}`, and `frontier H` in the box is `{s = v(x)}`. -/
theorem maximal_ext_local_semiconvex_graph_pointed
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ)
    {q₀ : Vec3} (hq₀ : q₀ ∈ frontier H ∩ S.openErgoregion3)
    (hpointed : ∀ α ∈ extNormalCone3 H q₀, -α ∈ extNormalCone3 H q₀ → α = 0) :
    ∃ (L : Matrix (Fin 3) (Fin 3) ℝ) (ρ_x δ_s C' K_lip : ℝ) (v : Vec2 → ℝ),
      IsUnit L.det ∧ 0 < ρ_x ∧ 0 < δ_s ∧ 0 ≤ C' ∧ 0 < K_lip ∧
      (∀ x ∈ euclidBall2 0 ρ_x, ∀ s ∈ Set.Ioo (-δ_s) δ_s,
        q₀ + L.mulVec (splitVec3 x s) ∈ S.openErgoregion3 \ closure P.C_minus) ∧
      (∀ x ∈ euclidBall2 0 ρ_x, ∀ s ∈ Set.Ioo (-δ_s) δ_s,
        (q₀ + L.mulVec (splitVec3 x s) ∉ H ↔
          q₀ + L.mulVec (splitVec3 x s) ∈ extDomain3 S P H)) ∧
      v 0 = 0 ∧
      (∀ x ∈ euclidBall2 0 ρ_x, |v x| ≤ δ_s / 2) ∧
      (∀ x ∈ euclidBall2 0 ρ_x, ∀ y ∈ euclidBall2 0 ρ_x,
        |v y - v x| ≤ K_lip * euclidNorm2 (y - x)) ∧
      ConvexOn ℝ (euclidBall2 0 ρ_x) (fun x => v x + C' * euclidSqFin 2 x) ∧
      (∀ x ∈ euclidBall2 0 ρ_x, ∀ s ∈ Set.Ioo (-δ_s) δ_s,
        (q₀ + L.mulVec (splitVec3 x s) ∈ H ↔ v x ≤ s)) ∧
      (∀ x ∈ euclidBall2 0 ρ_x, ∀ s ∈ Set.Ioo (-δ_s) δ_s,
        (q₀ + L.mulVec (splitVec3 x s) ∈ frontier H ↔ s = v x)) := by
  -- Pointedness rules out `IsLineCone3 (extNormalCone3 H q₀)`
  have hnot_line : ¬ IsLineCone3 (extNormalCone3 H q₀) := by
    rintro ⟨e, he_ne, hC⟩
    have he1 : e ∈ extNormalCone3 H q₀ := by rw [hC]; exact ⟨1, (one_smul ℝ e).symm⟩
    have he2 : -e ∈ extNormalCone3 H q₀ := by rw [hC]; exact ⟨-1, by simp⟩
    exact he_ne (hpointed e he1 he2)
  -- Extract positive local reach `(L₀, r₀, R₀)` from Lemma 4.3 and `Z_q₀ ⊥ N_H(q₀)` from Lemma 4.4
  obtain ⟨L₀, U_amb₀, r₀, R₀, _, hL₀, _, hU_amb₀_open, hq₀_Uamb₀, hU_amb₀_erg, hU_amb₀_sdiff,
    hr₀_pos, hR₀_pos, h4R₀_lt, _, _, h0_frHL₀, _, _, _, _, hfed1_L₀, hfed2_L₀, hfed3_L₀⟩ :=
    maximal_ext_positive_local_reach hε₀ hfam hq₀
  obtain ⟨V_jet, _, c_jet, J_loc, _, hq₀_Vjet, _, _, _, hc_jet_pos, _, _, _, _, hjet_q₀⟩ :=
    maximal_ext_local_jet_bounds_and_limit hε₀ hfam hq₀
  obtain ⟨_, _, hZq₀_quad, hZq₀_orth, _⟩ := hjet_q₀ q₀ ⟨hq₀.1, hq₀_Vjet⟩ hnot_line
  let Z_q₀ : Vec3 := spatialProj4 (vecFromKillJet4 S.g (spacetimePoint4 0 q₀) (J_loc q₀))
  have hZq₀_ne : Z_q₀ ≠ 0 := by
    intro h0
    have hq0 : quadForm3 (quotientMetric3 S q₀) Z_q₀ = 0 := by
      rw [h0]; unfold quadForm3 bilinForm3; simp
    have hneg : -(c_jet ^ 2) < 0 := neg_neg_of_pos (sq_pos_of_pos hc_jet_pos)
    linarith only [hZq₀_quad, hq0, hneg]
  let H_L₀ : Set Vec3 := {w : Vec3 | q₀ + L₀.mulVec w ∈ H}
  let C₀ : Set Vec3 := extNormalCone3 H_L₀ 0
  have hmul_L₀ : L₀⁻¹ * L₀ = 1 := Matrix.nonsing_inv_mul L₀ hL₀
  have hinv_L₀ : L₀ * L₀⁻¹ = 1 := Matrix.mul_nonsing_inv L₀ hL₀
  have hL₀t_inv : L₀.transpose * (L₀⁻¹).transpose = 1 := by
    rw [← Matrix.transpose_mul, hmul_L₀, Matrix.transpose_one]
  have hC₀_iff : ∀ β : Vec3, β ∈ C₀ ↔ (L₀⁻¹).transpose.mulVec β ∈ extNormalCone3 H q₀ := by
    intro β
    have h := @mem_extNormalCone3_linearChart_iff H q₀ L₀ hL₀ 0 ((L₀⁻¹).transpose.mulVec β)
    simp only [Matrix.mulVec_zero, add_zero, Matrix.mulVec_mulVec, hL₀t_inv,
      Matrix.one_mulVec] at h
    exact h.symm
  have hC₀_pointed : ∀ β ∈ C₀, -β ∈ C₀ → β = 0 := by
    intro β hβ hnβ
    have hα := (hC₀_iff β).mp hβ
    have hnα : -((L₀⁻¹).transpose.mulVec β) ∈ extNormalCone3 H q₀ := by
      rw [← Matrix.mulVec_neg]; exact (hC₀_iff (-β)).mp hnβ
    have h0 := hpointed _ hα hnα
    have := congr_arg L₀.transpose.mulVec h0
    rwa [Matrix.mulVec_mulVec, hL₀t_inv, Matrix.one_mulVec, Matrix.mulVec_zero] at this
  let V₀ : Vec3 := L₀⁻¹.mulVec Z_q₀
  have hV₀_ne : V₀ ≠ 0 := by
    intro h0; apply hZq₀_ne
    have := congr_arg L₀.mulVec h0
    rwa [Matrix.mulVec_mulVec, hinv_L₀, Matrix.one_mulVec, Matrix.mulVec_zero] at this
  have hV₀_orth : ∀ β ∈ C₀, euclidDot3 β V₀ = 0 := by
    intro β hβ
    have hα := hZq₀_orth _ ((hC₀_iff β).mp hβ)
    change euclidDot3 ((L₀⁻¹).transpose.mulVec β) Z_q₀ = 0 at hα
    have hid : euclidDot3 ((L₀⁻¹).transpose.mulVec β) Z_q₀ = euclidDot3 β V₀ := by
      dsimp [V₀]; unfold euclidDot3
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three]; ring
    rwa [← hid]
  have h0_r2_L₀ : (0 : Vec3) ∈ frontier H_L₀ ∩ euclidBall3 0 (r₀ / 2) :=
    ⟨h0_frHL₀, (mem_euclidBall3_iff_norm (half_pos hr₀_pos)).mpr
      (by rw [sub_zero, (euclidNorm3_eq_zero_iff 0).mpr rfl]; exact half_pos hr₀_pos)⟩
  have hSC₀_closed : IsClosed {ν ∈ C₀ | euclidSqFin 3 ν = 1} := by
    have heq : {ν ∈ C₀ | euclidSqFin 3 ν = 1} =
        {ν : Vec3 | euclidSqFin 3 (ν - 0) = 1} ∩
        ⋂ y ∈ H_L₀, {ν : Vec3 | R₀ ^ 2 ≤ euclidSqFin 3 (y - R₀ • ν)} := by
      ext ν
      constructor
      · rintro ⟨hνC, hν1⟩
        refine ⟨?_, Set.mem_iInter.mpr fun y => Set.mem_iInter.mpr fun hy => ?_⟩
        · show euclidSqFin 3 (ν - 0) = 1
          simpa only [sub_zero] using hν1
        · show R₀ ^ 2 ≤ euclidSqFin 3 (y - R₀ • ν)
          have h := ((hfed1_L₀ 0 h0_r2_L₀ ν hν1).1.mp hνC) y hy
          simpa only [zero_add] using h
      · rintro ⟨hν1_sub, hall⟩
        have hν1_raw : euclidSqFin 3 (ν - 0) = 1 := hν1_sub
        have hν1 : euclidSqFin 3 ν = 1 := by simpa only [sub_zero] using hν1_raw
        refine ⟨(hfed1_L₀ 0 h0_r2_L₀ ν hν1).1.mpr fun y hy => ?_, hν1⟩
        have h : R₀ ^ 2 ≤ euclidSqFin 3 (y - R₀ • ν) :=
          (Set.mem_iInter.mp (Set.mem_iInter.mp hall y) hy)
        simpa only [zero_add] using h
    rw [heq]
    refine (isClosed_eq (contDiff_euclidSqFin_sub 3 0).continuous continuous_const).inter ?_
    refine isClosed_biInter fun y _ => isClosed_le continuous_const ?_
    have hc : Continuous (fun ν : Vec3 => y - R₀ • ν) :=
      (continuous_const (y := y)).sub
        ((continuous_const (y := R₀)).smul (continuous_id (X := Vec3)))
    have hcomp : Continuous (fun ν : Vec3 => euclidSqFin 3 ((y - R₀ • ν) - 0)) :=
      (contDiff_euclidSqFin_sub 3 0).continuous.comp hc
    simpa only [sub_zero] using hcomp
  obtain ⟨ν₀_seed, hν₀_C₀, hν₀_sq⟩ := hfed2_L₀ 0 h0_r2_L₀
  obtain ⟨E₀, c, hE₀_sq, hc_pos, hc_le, hE₀_sep⟩ :=
    exists_separating_unit_of_pointed_orth_cone3
      (fun {α β} h1 h2 => extNormalCone3_add h1 h2)
      (fun {α} h1 {t} ht => extNormalCone3_smul h1 ht)
      hC₀_pointed hV₀_ne hV₀_orth hSC₀_closed hν₀_C₀ hν₀_sq
  have hnE₀_sq : euclidSqFin 3 (-E₀) = 1 := by
    unfold euclidSqFin at hE₀_sq ⊢; simpa using hE₀_sq
  obtain ⟨Q_rot, hQtQ, hQQt, hQdet, _, hQ_e3⟩ := exists_orthMatrix3_col2 hnE₀_sq
  let L : Matrix (Fin 3) (Fin 3) ℝ := L₀ * Q_rot
  have hL : IsUnit L.det := by rw [Matrix.det_mul]; exact hL₀.mul hQdet
  let H₁ : Set Vec3 := {z : Vec3 | Q_rot.mulVec z ∈ H_L₀}
  have hH₁_eq : H₁ = {z : Vec3 | q₀ + L.mulVec z ∈ H} := by
    ext z; dsimp [H₁, H_L₀, L]; rw [Matrix.mulVec_mulVec]
  let e_chart := linearChartHomeomorph3 q₀ L hL
  have hH₁_closed : IsClosed H₁ := by
    rw [hH₁_eq]; exact hfam.H_compact.isClosed.preimage e_chart.continuous
  -- Ambient open neighborhood `U_amb = U_amb₀ \ closure P.C_minus` around `q₀`
  have hq₀_H : q₀ ∈ H := by rw [← hfam.H_compact.isClosed.closure_eq]; exact hq₀.1.1
  have hq₀_not_clCm : q₀ ∉ closure P.C_minus := fun hcl =>
    (hfam.H_sub_H0 hq₀_H).2 (P.closure_C_minus_sub ⟨hcl, hq₀.2.1⟩)
  let U_amb : Set Vec3 := U_amb₀ \ closure P.C_minus
  have hU_amb_open : IsOpen U_amb := hU_amb₀_open.sdiff isClosed_closure
  have h0_preU : (0 : Vec3) ∈ e_chart ⁻¹' U_amb := by
    show q₀ + L.mulVec 0 ∈ U_amb
    rw [Matrix.mulVec_zero, add_zero]
    exact ⟨hq₀_Uamb₀, hq₀_not_clCm⟩
  obtain ⟨r_m, hr_m_pos, hr_m_sub⟩ :=
    Metric.isOpen_iff.mp (hU_amb_open.preimage e_chart.continuous) 0 h0_preU
  let r_amb : ℝ := r_m / 2
  have hr_amb_pos : 0 < r_amb := half_pos hr_m_pos
  have hr_amb_U : ∀ z ∈ euclidBall3 0 r_amb, q₀ + L.mulVec z ∈ U_amb := by
    intro z hz
    have hzn := (mem_euclidBall3_iff_norm hr_amb_pos).mp hz
    simp only [sub_zero] at hzn
    apply hr_m_sub
    rw [mem_ball, dist_zero_right]
    have h1 := norm_pi_le_euclidNorm3 z
    dsimp [r_amb] at hzn
    linarith only [h1, hzn, hr_m_pos]
  -- Transfer positive reach to `H₁` and verify `ν 2 < -2 * c` at `0`
  obtain ⟨h0_fr₁, hfed1_1, hfed2_1, hfed3_1⟩ :=
    orthMatrix3_transfer_positive_reach3 hQtQ hQQt hQdet h0_frHL₀ hfed1_L₀ hfed2_L₀ hfed3_L₀
  obtain ⟨hdot_Q, hsq_Q, _, _, _, hcone_Q⟩ :=
    orthMatrix3_euclid_and_cone_invariance hQtQ hQQt hQdet
  have h0_lower : ∀ ν ∈ extNormalCone3 H₁ 0, euclidSqFin 3 ν = 1 → ν 2 < -2 * c := by
    intro ν hν_c hν_sq
    have hQν_c : Q_rot.mulVec ν ∈ C₀ := by
      have h := (hcone_Q H_L₀ 0 ν).mp hν_c
      rwa [Matrix.mulVec_zero] at h
    have hQν_sq : euclidSqFin 3 (Q_rot.mulVec ν) = 1 := by rw [hsq_Q ν, hν_sq]
    have hsep := hE₀_sep (Q_rot.mulVec ν) hQν_c hQν_sq
    have hdot_e3 : euclidDot3 (Q_rot.mulVec ν) E₀ = -(ν 2) := by
      have h1 : E₀ = -(Q_rot.mulVec (splitVec3 0 1)) := by rw [hQ_e3, neg_neg]
      rw [h1, euclidDot3_neg_right, hdot_Q ν (splitVec3 0 1)]
      unfold euclidDot3 splitVec3; simp [Fin.sum_univ_three]
    linarith only [hsep, hdot_e3]
  obtain ⟨ρ_x, δ_s, C', K_lip, v, hρ_x_pos, hδ_s_pos, hC'_nn, hK_pos, hbox_amb,
    hv0, hv_abs, hv_lip, hv_conv, hv_mem_iff, hv_fr_iff⟩ :=
    positive_reach_semiconvex_graph_of_lower_normals3 hH₁_closed h0_fr₁ hr₀_pos hR₀_pos h4R₀_lt
      hc_pos hc_le hr_amb_pos hfed1_1 hfed2_1 hfed3_1 h0_lower
  have hfr_L_iff := fun z : Vec3 => @mem_frontier_linearChart_iff H q₀ L hL z
  refine ⟨L, ρ_x, δ_s, C', K_lip, v, hL, hρ_x_pos, hδ_s_pos, hC'_nn, hK_pos,
    fun x hx s hs => ?_, fun x hx s hs => ?_,
    hv0, hv_abs, hv_lip, hv_conv,
    fun x hx s hs => ?_, fun x hx s hs => ?_⟩
  · have hu := hr_amb_U (splitVec3 x s) (hbox_amb x hx s hs)
    exact ⟨hU_amb₀_erg hu.1, hu.2⟩
  · have hu := hr_amb_U (splitVec3 x s) (hbox_amb x hx s hs)
    constructor
    · intro hnotH
      have hqs : q₀ + L.mulVec (splitVec3 x s) ∈ U_amb₀ \ H := ⟨hu.1, hnotH⟩
      rw [hU_amb₀_sdiff] at hqs
      exact hqs.2
    · intro hW hH
      exact disjoint_extDomain3_of_subset_collarH0 hfam.H_sub_H0 _ hH hW
  · have h := hv_mem_iff x hx s hs
    rw [hH₁_eq] at h; exact h
  · have h := hv_fr_iff x hx s hs
    rw [hH₁_eq] at h
    exact (hfr_L_iff (splitVec3 x s)).symm.trans h

/-- **Radu Lemma 4.5(ii)** (`arXiv:2609.23872v3`, pages 38–39, `(4.39)–(4.41)`):
if `(H, Z, Φ) ∈ ℱ` (`0 < ε₀`) and `q₀ ∈ frontier H ∩ S.openErgoregion3` has a `1`-dimensional line
exterior normal cone (`IsLineCone3 (extNormalCone3 H q₀)`), then there exist a linear chart
`(x, s) ↦ q₀ + L *ᵥ (x, s)` (`IsUnit L.det`) centered at `q₀` (`(0, 0) ↦ q₀`), open box radii
`ρ_x, δ_s > 0`, a constant `C' ≥ 0`, and `4`-Lipschitz functions `a, b : Vec2 → ℝ` with
`a 0 = b 0 = 0`, `Da(0) = Db(0) = 0`, `-δ_s / 2 ≤ a x ≤ b x ≤ δ_s / 2`, and
`|a x| + |b x| ≤ C' * |x|²` such that both `a(x) + C' |x|²` and `-b(x) + C' |x|²` are convex on
`euclidBall2 0 ρ_x`, `H` in the box is `{a(x) ≤ s ≤ b(x)}`, and both graphs `{s = a(x)}` and
`{s = b(x)}` lie in `frontier H`. -/
theorem maximal_ext_local_semiconvex_graph_line
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ)
    {q₀ : Vec3} (hq₀ : q₀ ∈ frontier H ∩ S.openErgoregion3)
    (hline : IsLineCone3 (extNormalCone3 H q₀)) :
    ∃ (L : Matrix (Fin 3) (Fin 3) ℝ) (ρ_x δ_s C' : ℝ) (a b : Vec2 → ℝ),
      IsUnit L.det ∧ 0 < ρ_x ∧ 0 < δ_s ∧ 0 ≤ C' ∧
      (∀ x ∈ euclidBall2 0 ρ_x, ∀ s ∈ Set.Ioo (-δ_s) δ_s,
        q₀ + L.mulVec (splitVec3 x s) ∈ S.openErgoregion3 \ closure P.C_minus) ∧
      (∀ x ∈ euclidBall2 0 ρ_x, ∀ s ∈ Set.Ioo (-δ_s) δ_s,
        (q₀ + L.mulVec (splitVec3 x s) ∉ H ↔
          q₀ + L.mulVec (splitVec3 x s) ∈ extDomain3 S P H)) ∧
      a 0 = 0 ∧ b 0 = 0 ∧
      HasFDerivAt a (0 : Vec2 →L[ℝ] ℝ) 0 ∧
      HasFDerivAt b (0 : Vec2 →L[ℝ] ℝ) 0 ∧
      (∀ x ∈ euclidBall2 0 ρ_x, -δ_s / 2 ≤ a x ∧ a x ≤ b x ∧ b x ≤ δ_s / 2) ∧
      (∀ x ∈ euclidBall2 0 ρ_x, |a x| + |b x| ≤ C' * euclidSqFin 2 x) ∧
      (∀ x ∈ euclidBall2 0 ρ_x, ∀ y ∈ euclidBall2 0 ρ_x,
        |a y - a x| ≤ 4 * euclidNorm2 (y - x) ∧ |b y - b x| ≤ 4 * euclidNorm2 (y - x)) ∧
      ConvexOn ℝ (euclidBall2 0 ρ_x) (fun x => a x + C' * euclidSqFin 2 x) ∧
      ConvexOn ℝ (euclidBall2 0 ρ_x) (fun x => -b x + C' * euclidSqFin 2 x) ∧
      (∀ x ∈ euclidBall2 0 ρ_x, ∀ s ∈ Set.Ioo (-δ_s) δ_s,
        (q₀ + L.mulVec (splitVec3 x s) ∈ H ↔ a x ≤ s ∧ s ≤ b x)) ∧
      (∀ x ∈ euclidBall2 0 ρ_x,
        q₀ + L.mulVec (splitVec3 x (a x)) ∈ frontier H ∧
        q₀ + L.mulVec (splitVec3 x (b x)) ∈ frontier H) := by
  obtain ⟨L₀, U_amb₀, r₀, R₀, _, hL₀, _, hU_amb₀_open, hq₀_Uamb₀, hU_amb₀_erg, hU_amb₀_sdiff,
    hr₀_pos, hR₀_pos, h4R₀_lt, _, _, h0_frHL₀, _, _, _, _, hfed1_L₀, hfed2_L₀, hfed3_L₀⟩ :=
    maximal_ext_positive_local_reach hε₀ hfam hq₀
  let H_L₀ : Set Vec3 := {w : Vec3 | q₀ + L₀.mulVec w ∈ H}
  have hline_L₀ : IsLineCone3 (extNormalCone3 H_L₀ 0) := by
    have h := @isLineCone3_linearChart_iff H q₀ L₀ hL₀ 0
    simp only [Matrix.mulVec_zero, add_zero] at h
    exact h.mp hline
  rcases hline_L₀ with ⟨w_line, hw_ne, hC₀_eq⟩
  have hw_pos : 0 < euclidNorm3 w_line :=
    lt_of_le_of_ne (euclidNorm3_nonneg w_line) fun h0 =>
      hw_ne ((euclidNorm3_eq_zero_iff w_line).mp h0.symm)
  let e_line : Vec3 := (euclidNorm3 w_line)⁻¹ • w_line
  have he_line_sq : euclidSqFin 3 e_line = 1 := by
    dsimp [e_line]; rw [euclidSq3_smul, ← sq_euclidNorm3']
    have hne : euclidNorm3 w_line ≠ 0 := ne_of_gt hw_pos
    field_simp [hne]
  obtain ⟨Q_rot, hQtQ, hQQt, hQdet, _, hQ_e3⟩ := exists_orthMatrix3_col2 he_line_sq
  let L : Matrix (Fin 3) (Fin 3) ℝ := L₀ * Q_rot
  have hL : IsUnit L.det := by rw [Matrix.det_mul]; exact hL₀.mul hQdet
  let H₁ : Set Vec3 := {z : Vec3 | Q_rot.mulVec z ∈ H_L₀}
  have hH₁_eq : H₁ = {z : Vec3 | q₀ + L.mulVec z ∈ H} := by
    ext z; dsimp [H₁, H_L₀, L]; rw [Matrix.mulVec_mulVec]
  let e_chart := linearChartHomeomorph3 q₀ L hL
  have hH₁_closed : IsClosed H₁ := by
    rw [hH₁_eq]; exact hfam.H_compact.isClosed.preimage e_chart.continuous
  -- Ambient open neighborhood `U_amb = U_amb₀ \ closure P.C_minus` around `q₀`
  have hq₀_H : q₀ ∈ H := by rw [← hfam.H_compact.isClosed.closure_eq]; exact hq₀.1.1
  have hq₀_not_clCm : q₀ ∉ closure P.C_minus := fun hcl =>
    (hfam.H_sub_H0 hq₀_H).2 (P.closure_C_minus_sub ⟨hcl, hq₀.2.1⟩)
  let U_amb : Set Vec3 := U_amb₀ \ closure P.C_minus
  have hU_amb_open : IsOpen U_amb := hU_amb₀_open.sdiff isClosed_closure
  have h0_preU : (0 : Vec3) ∈ e_chart ⁻¹' U_amb := by
    show q₀ + L.mulVec 0 ∈ U_amb
    rw [Matrix.mulVec_zero, add_zero]
    exact ⟨hq₀_Uamb₀, hq₀_not_clCm⟩
  obtain ⟨r_m, hr_m_pos, hr_m_sub⟩ :=
    Metric.isOpen_iff.mp (hU_amb_open.preimage e_chart.continuous) 0 h0_preU
  let r_amb : ℝ := r_m / 2
  have hr_amb_pos : 0 < r_amb := half_pos hr_m_pos
  have hr_amb_U : ∀ z ∈ euclidBall3 0 r_amb, q₀ + L.mulVec z ∈ U_amb := by
    intro z hz
    have hzn := (mem_euclidBall3_iff_norm hr_amb_pos).mp hz
    simp only [sub_zero] at hzn
    apply hr_m_sub
    rw [mem_ball, dist_zero_right]
    have h1 := norm_pi_le_euclidNorm3 z
    dsimp [r_amb] at hzn
    linarith only [h1, hzn, hr_m_pos]
  -- Transfer positive reach to `H₁` and verify `extNormalCone3 H₁ 0 = ℝ · splitVec3 0 1`
  obtain ⟨h0_fr₁, hfed1_1, hfed2_1, hfed3_1⟩ :=
    orthMatrix3_transfer_positive_reach3 hQtQ hQQt hQdet h0_frHL₀ hfed1_L₀ hfed2_L₀ hfed3_L₀
  obtain ⟨_, _, _, _, _, hcone_Q⟩ :=
    orthMatrix3_euclid_and_cone_invariance hQtQ hQQt hQdet
  have he3_pos : splitVec3 0 1 ∈ extNormalCone3 H₁ 0 := by
    rw [hcone_Q H_L₀ 0 (splitVec3 0 1), Matrix.mulVec_zero, hQ_e3, hC₀_eq]
    exact ⟨(euclidNorm3 w_line)⁻¹, rfl⟩
  have he3_neg : -(splitVec3 0 1) ∈ extNormalCone3 H₁ 0 := by
    rw [hcone_Q H_L₀ 0 (-(splitVec3 0 1)), Matrix.mulVec_zero, Matrix.mulVec_neg, hQ_e3, hC₀_eq]
    exact ⟨-((euclidNorm3 w_line)⁻¹), by dsimp [e_line]; rw [neg_smul]⟩
  have h0_abs1 : ∀ ν ∈ extNormalCone3 H₁ 0, euclidSqFin 3 ν = 1 → |ν 2| = 1 := by
    intro ν hν_c hν_sq
    have hQν : Q_rot.mulVec ν ∈ extNormalCone3 H_L₀ 0 := by
      have h := (hcone_Q H_L₀ 0 ν).mp hν_c
      rwa [Matrix.mulVec_zero] at h
    rw [hC₀_eq] at hQν
    rcases hQν with ⟨t, ht⟩
    have hrel : Q_rot.mulVec ν = Q_rot.mulVec ((t * euclidNorm3 w_line) • splitVec3 0 1) := by
      rw [Matrix.mulVec_smul, hQ_e3]
      dsimp [e_line]
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ (ne_of_gt hw_pos), mul_one, ht]
    have hν_eq : ν = (t * euclidNorm3 w_line) • splitVec3 0 1 := by
      have := congr_arg Q_rot.transpose.mulVec hrel
      simpa only [Matrix.mulVec_mulVec, hQtQ, Matrix.one_mulVec] using this
    have hν2_eq : ν 2 = t * euclidNorm3 w_line := by
      rw [hν_eq]; simp [splitVec3]
    have hsq_eq : (ν 2) ^ 2 = 1 := by
      rw [hν_eq, euclidSq3_smul, euclidSq3_splitVec3, euclidSq2_zero, zero_add,
        one_pow, mul_one] at hν_sq
      rw [hν2_eq]; exact hν_sq
    rw [← Real.sqrt_sq_eq_abs, hsq_eq, Real.sqrt_one]
  obtain ⟨ρ_x, δ_s, C', a, b, hρ_x_pos, hδ_s_pos, hC'_nn, hbox_amb,
    ha0, hb0, hda0, hdb0, hab_half, hab_quad, hab_lip, ha_conv, hmb_conv,
    hab_mem_iff, hab_fr⟩ :=
    positive_reach_semiconvex_slab_of_line_cone3 hH₁_closed h0_fr₁ hr₀_pos hR₀_pos h4R₀_lt
      hr_amb_pos hfed1_1 hfed2_1 hfed3_1 he3_pos he3_neg h0_abs1
  have hfr_L_iff := fun z : Vec3 => @mem_frontier_linearChart_iff H q₀ L hL z
  refine ⟨L, ρ_x, δ_s, C', a, b, hL, hρ_x_pos, hδ_s_pos, hC'_nn,
    fun x hx s hs => ?_, fun x hx s hs => ?_,
    ha0, hb0, hda0, hdb0, hab_half, hab_quad, hab_lip, ha_conv, hmb_conv,
    fun x hx s hs => ?_, fun x hx => ?_⟩
  · have hu := hr_amb_U (splitVec3 x s) (hbox_amb x hx s hs)
    exact ⟨hU_amb₀_erg hu.1, hu.2⟩
  · have hu := hr_amb_U (splitVec3 x s) (hbox_amb x hx s hs)
    constructor
    · intro hnotH
      have hqs : q₀ + L.mulVec (splitVec3 x s) ∈ U_amb₀ \ H := ⟨hu.1, hnotH⟩
      rw [hU_amb₀_sdiff] at hqs
      exact hqs.2
    · intro hW hH
      exact disjoint_extDomain3_of_subset_collarH0 hfam.H_sub_H0 _ hH hW
  · have h := hab_mem_iff x hx s hs
    rw [hH₁_eq] at h; exact h
  · obtain ⟨hfa, hfb⟩ := hab_fr x hx
    rw [hH₁_eq] at hfa hfb
    exact ⟨(hfr_L_iff _).mp hfa, (hfr_L_iff _).mp hfb⟩

end TruthMines.DegenerateErgoregionKillingExtension
