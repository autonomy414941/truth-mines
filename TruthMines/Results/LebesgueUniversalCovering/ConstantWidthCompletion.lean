module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Order.Zorn
public import TruthMines.Results.LebesgueUniversalCovering.Defs

/-!
# Planar Constant-Width Completion and Unique Boundary Contact

Every planar subset `S ⊆ ℝ²` of diameter at most `1` is contained in a compact convex planar body
`K` of constant width `1` (`IsConstantWidthOne K`). Moreover, at every unit direction `u`, any body
of constant width `1` admits a unique boundary contact point `p ∈ K` maximizing `⟪·, u⟫`, and its
antipodal contact point in direction `-u` is `p - u ∈ K`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.LebesgueUniversalCovering

open Set
open scoped RealInnerProductSpace

/-! ## Orthogonal Unit Decomposition in `Plane` -/

/-- Counterclockwise `90°` rotation of a vector in `Plane`. -/
noncomputable def perpVec (u : Plane) : Plane :=
  mkPt (-u 1) (u 0)

lemma inner_perpVec_self (u : Plane) : ⟪u, perpVec u⟫ = 0 := by
  rw [inner_eq_coords]; dsimp [perpVec]; ring

lemma norm_perpVec (u : Plane) : ‖perpVec u‖ = ‖u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_coords, norm_sq_eq_coords]
  dsimp [perpVec]; ring

lemma norm_sq_decomp_perpVec {u : Plane} (hu : ‖u‖ = 1) {sgn : ℝ} (hsgn : sgn ^ 2 = 1)
    (q : Plane) :
    ‖q‖ ^ 2 = ⟪q, u⟫ ^ 2 + ⟪q, sgn • perpVec u⟫ ^ 2 := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have := norm_sq_eq_coords u; rw [hu] at this; linarith
  have hsv0 : (sgn • perpVec u) 0 = -(sgn * u 1) := by
    change sgn * (perpVec u 0) = -(sgn * u 1); dsimp [perpVec]; ring
  have hsv1 : (sgn • perpVec u) 1 = sgn * u 0 := by
    change sgn * (perpVec u 1) = sgn * u 0; dsimp [perpVec]
  rw [norm_sq_eq_coords, inner_eq_coords, inner_eq_coords, hsv0, hsv1]
  calc q 0 ^ 2 + q 1 ^ 2
    _ = (q 0 ^ 2 + q 1 ^ 2) * (u 0 ^ 2 + u 1 ^ 2) := by rw [hu2]; ring
    _ = (q 0 * u 0 + q 1 * u 1) ^ 2 + sgn ^ 2 * (-(q 0 * u 1) + q 1 * u 0) ^ 2 := by
      rw [hsgn]; ring
    _ = (q 0 * u 0 + q 1 * u 1) ^ 2 + (q 0 * -(sgn * u 1) + q 1 * (sgn * u 0)) ^ 2 := by ring

/-! ## The Disk of Radius `1 / 2` Has Constant Width `1` -/

lemma isConstantWidthOne_closedBall_half :
    IsConstantWidthOne (Metric.closedBall (0 : Plane) (1 / 2)) := by
  have hne : (Metric.closedBall (0 : Plane) (1 / 2)).Nonempty := ⟨0, by simp⟩
  have hcomp : IsCompact (Metric.closedBall (0 : Plane) (1 / 2)) :=
    isCompact_closedBall (0 : Plane) (1 / 2)
  have hsup : ∀ v : Plane, ‖v‖ = 1 →
      supportFun (Metric.closedBall (0 : Plane) (1 / 2)) v = 1 / 2 := by
    intro v hv
    apply le_antisymm
    · rw [supportFun_le_iff hne hcomp]
      intro x hx
      have hx_norm : ‖x‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      calc ⟪x, v⟫ ≤ ‖x‖ * ‖v‖ := real_inner_le_norm x v
        _ = ‖x‖ := by rw [hv, mul_one]
        _ ≤ 1 / 2 := hx_norm
    · have hmem : (1 / 2 : ℝ) • v ∈ Metric.closedBall (0 : Plane) (1 / 2) := by
        simp [Metric.mem_closedBall, dist_zero_right, norm_smul, hv]
      have hval : ⟪(1 / 2 : ℝ) • v, v⟫ = 1 / 2 := by
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hv]; norm_num
      have hle := le_supportFun hcomp hmem v
      linarith
  refine
    { nonempty := hne
      isCompact := hcomp
      convex := convex_closedBall (0 : Plane) (1 / 2)
      diam_le_one := fun x hx y hy => by
        have hx' : dist x 0 ≤ 1 / 2 := hx
        have hy' : dist 0 y ≤ 1 / 2 := by rw [dist_comm]; exact hy
        linarith [dist_triangle x (0 : Plane) y]
      width_one := fun u hu => by
        have hnu : ‖-u‖ = 1 := by rw [norm_neg, hu]
        rw [hsup u hu, hsup (-u) hnu]; ring }

/-! ## Maximal Ball-Intersection Antipodal Lemma -/

private lemma antipodal_mem_of_ball_characterization
    {K : Set Plane} (hK_compact : IsCompact K)
    (hK_diam : IsDiameterAtMostOne K)
    (hK_ball_iff : ∀ w : Plane, w ∈ K ↔ ∀ z ∈ K, dist w z ≤ 1)
    {u : Plane} (hu : ‖u‖ = 1) {p : Plane} (hp : p ∈ K)
    (hp_sup : ⟪p, u⟫ = supportFun K u) :
    p - u ∈ K := by
  by_contra hnot
  have hex_far : ∃ w ∈ K, 1 < dist (p - u) w := by
    by_contra hall
    push Not at hall
    exact hnot ((hK_ball_iff (p - u)).mpr hall)
  rcases hex_far with ⟨w, hwK, hw_dist⟩
  have hw_sq : 1 < ‖(w - p) + u‖ ^ 2 := by
    have hd : dist (p - u) w = ‖(w - p) + u‖ := by
      rw [dist_comm, dist_eq_norm]; congr 1; abel
    rw [← hd]
    have h0 : 0 ≤ dist (p - u) w := dist_nonneg
    nlinarith
  let v₀ := perpVec u
  have hξw_le : ⟪w - p, u⟫ ≤ 0 := by
    rw [inner_sub_left, hp_sup]
    linarith [le_supportFun hK_compact hwK u]
  have hw_norm_le : ‖w - p‖ ^ 2 ≤ 1 := by
    have hd : dist w p ≤ 1 := hK_diam w hwK p hp
    rw [← dist_eq_norm]
    have h0 : 0 ≤ dist w p := dist_nonneg
    nlinarith
  have hdecomp0 : ‖w - p‖ ^ 2 = ⟪w - p, u⟫ ^ 2 + ⟪w - p, v₀⟫ ^ 2 := by
    simpa using norm_sq_decomp_perpVec hu (sgn := 1) (by norm_num) (w - p)
  have hw_expand : ‖(w - p) + u‖ ^ 2 = ‖w - p‖ ^ 2 + 2 * ⟪w - p, u⟫ + 1 := by
    rw [norm_add_sq_real, hu]; ring
  have hη0_ne : ⟪w - p, v₀⟫ ≠ 0 := by
    intro hzero
    rw [hzero] at hdecomp0
    nlinarith [sq_nonneg (⟪w - p, u⟫ + 1)]
  let sgn : ℝ := if 0 < ⟪w - p, v₀⟫ then 1 else -1
  have hsgn2 : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  let v : Plane := sgn • v₀
  have huv : ⟪u, v⟫ = 0 := by
    dsimp [v]; rw [inner_smul_right, inner_perpVec_self, mul_zero]
  have hv_norm : ‖v‖ = 1 := by
    dsimp [v]; rw [norm_smul, norm_perpVec, hu, mul_one, Real.norm_eq_abs]
    dsimp [sgn]; split_ifs <;> norm_num
  have hηw_pos : 0 < ⟪w - p, v⟫ := by
    dsimp [v, sgn]; rw [inner_smul_right]
    split_ifs with hpos
    · linarith
    · have hlt : ⟪w - p, v₀⟫ < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hη0_ne
      linarith
  have hdecomp : ∀ q : Plane, ‖q‖ ^ 2 = ⟪q, u⟫ ^ 2 + ⟪q, v⟫ ^ 2 :=
    norm_sq_decomp_perpVec hu hsgn2
  have hstrict_on_neg : ∀ z ∈ K, ⟪z - p, v⟫ ≤ 0 → ‖z - p‖ ^ 2 < 1 := by
    intro z hzK hηz
    have hξz_le : ⟪z - p, u⟫ ≤ 0 := by
      rw [inner_sub_left, hp_sup]
      linarith [le_supportFun hK_compact hzK u]
    have hξz_ge : -1 ≤ ⟪z - p, u⟫ := by
      have hd : dist z p ≤ 1 := hK_diam z hzK p hp
      have hsq : ‖z - p‖ ^ 2 ≤ 1 := by
        rw [← dist_eq_norm]; nlinarith [dist_nonneg (x := z) (y := p)]
      have := hdecomp (z - p)
      nlinarith [sq_nonneg ⟪z - p, v⟫]
    have hwz_le : ‖w - z‖ ^ 2 ≤ 1 := by
      have hd : dist w z ≤ 1 := hK_diam w hwK z hzK
      rw [← dist_eq_norm]; nlinarith [dist_nonneg (x := w) (y := z)]
    have hwz_eq : ‖w - z‖ ^ 2 =
        ‖w - p‖ ^ 2 + ‖z - p‖ ^ 2 - 2 * ⟪w - p, u⟫ * ⟪z - p, u⟫ -
        2 * ⟪w - p, v⟫ * ⟪z - p, v⟫ := by
      have hsub : w - z = (w - p) - (z - p) := by abel
      have hu_sub : ⟪(w - p) - (z - p), u⟫ = ⟪w - p, u⟫ - ⟪z - p, u⟫ := inner_sub_left _ _ _
      have hv_sub : ⟪(w - p) - (z - p), v⟫ = ⟪w - p, v⟫ - ⟪z - p, v⟫ := inner_sub_left _ _ _
      rw [hsub, hdecomp ((w - p) - (z - p)), hu_sub, hv_sub, hdecomp (w - p), hdecomp (z - p)]
      ring
    have h1 : 0 ≤ (-2 * ⟪w - p, u⟫) * (1 + ⟪z - p, u⟫) :=
      mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ (2 * ⟪w - p, v⟫) * (-⟪z - p, v⟫) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  -- Uniform gap `δ₁ > 0` on `K_neg = K ∩ {z | ⟪z - p, v⟫ ≤ 0}`.
  let K_neg : Set Plane := K ∩ {z : Plane | ⟪z - p, v⟫ ≤ 0}
  have hK_neg_comp : IsCompact K_neg :=
    hK_compact.inter_right (isClosed_le ((continuous_id.sub continuous_const).inner continuous_const) continuous_const)
  have hex_δ₁ : ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ 1 ∧
      ∀ z ∈ K, ⟪z - p, v⟫ ≤ 0 → ‖z - p‖ ^ 2 ≤ 1 - δ₁ := by
    by_cases hne1 : K_neg.Nonempty
    · have hcont1 : ContinuousOn (fun z : Plane => 1 - ‖z - p‖ ^ 2) K_neg :=
        (continuous_const.sub (((continuous_id.sub continuous_const).norm).pow 2)).continuousOn
      rcases hK_neg_comp.exists_isMinOn hne1 hcont1 with ⟨z₁, hz₁, hmin₁⟩
      let d1 := min (1 - ‖z₁ - p‖ ^ 2) 1
      have hz₁_lt : ‖z₁ - p‖ ^ 2 < 1 := hstrict_on_neg z₁ hz₁.1 hz₁.2
      refine ⟨d1, lt_min (by linarith) zero_lt_one, min_le_right _ _, fun z hzK hηz => ?_⟩
      have hle : 1 - ‖z₁ - p‖ ^ 2 ≤ 1 - ‖z - p‖ ^ 2 := hmin₁ ⟨hzK, hηz⟩
      have hd1_le : d1 ≤ 1 - ‖z₁ - p‖ ^ 2 := min_le_left _ _
      linarith
    · refine ⟨1, zero_lt_one, le_rfl, fun z hzK hηz => ?_⟩
      exfalso; exact hne1 ⟨z, hzK, hηz⟩
  rcases hex_δ₁ with ⟨δ₁, hδ₁_pos, hδ₁_le1, hδ₁_bound⟩
  -- Uniform gap `δ₂ > 0` on `K_far = K ∩ {z | 1 - δ₁ / 2 ≤ ‖z - p‖ ^ 2}`.
  let K_far : Set Plane := K ∩ {z : Plane | 1 - δ₁ / 2 ≤ ‖z - p‖ ^ 2}
  have hK_far_comp : IsCompact K_far :=
    hK_compact.inter_right (isClosed_le continuous_const (((continuous_id.sub continuous_const).norm).pow 2))
  have hex_δ₂ : ∃ δ₂ : ℝ, 0 < δ₂ ∧ δ₂ ≤ 1 ∧
      ∀ z ∈ K, 1 - δ₁ / 2 ≤ ‖z - p‖ ^ 2 → δ₂ ≤ ⟪z - p, v⟫ := by
    by_cases hne2 : K_far.Nonempty
    · have hcont2 : ContinuousOn (fun z : Plane => ⟪z - p, v⟫) K_far :=
        ((continuous_id.sub continuous_const).inner continuous_const).continuousOn
      rcases hK_far_comp.exists_isMinOn hne2 hcont2 with ⟨z₂, hz₂, hmin₂⟩
      have hz₂_pos : 0 < ⟪z₂ - p, v⟫ := by
        by_contra hle0
        push Not at hle0
        have hb1 := hδ₁_bound z₂ hz₂.1 hle0
        have hb2 : 1 - δ₁ / 2 ≤ ‖z₂ - p‖ ^ 2 := hz₂.2
        linarith
      let d2 := min ⟪z₂ - p, v⟫ 1
      refine ⟨d2, lt_min hz₂_pos zero_lt_one, min_le_right _ _, fun z hzK hfar => ?_⟩
      exact le_trans (min_le_left _ _) (hmin₂ ⟨hzK, hfar⟩)
    · refine ⟨1, zero_lt_one, le_rfl, fun z hzK hfar => ?_⟩
      exfalso; exact hne2 ⟨z, hzK, hfar⟩
  rcases hex_δ₂ with ⟨δ₂, hδ₂_pos, hδ₂_le1, hδ₂_bound⟩
  let ε₂ : ℝ := min (δ₁ / 16) (δ₂ / 4)
  have hε₂_pos : 0 < ε₂ := lt_min (by linarith) (by linarith)
  have hε₂_le1 : ε₂ ≤ δ₁ / 16 := min_le_left _ _
  have hε₂_le2 : ε₂ ≤ δ₂ / 4 := min_le_right _ _
  let ε₁ : ℝ := ε₂ * δ₂ / 4
  have hε₁_pos : 0 < ε₁ := by positivity
  have hε₁_le_ε₂ : ε₁ ≤ ε₂ := by
    have : ε₂ * δ₂ ≤ ε₂ * 1 := mul_le_mul_of_nonneg_left hδ₂_le1 hε₂_pos.le
    dsimp [ε₁]; linarith
  let p' : Plane := p + ε₁ • u + ε₂ • v
  have hp'_in_K : p' ∈ K := by
    rw [hK_ball_iff]
    intro z hzK
    have hξz_le : ⟪z - p, u⟫ ≤ 0 := by
      rw [inner_sub_left, hp_sup]
      linarith [le_supportFun hK_compact hzK u]
    have hz_norm_le : ‖z - p‖ ^ 2 ≤ 1 := by
      have hd : dist z p ≤ 1 := hK_diam z hzK p hp
      rw [← dist_eq_norm]; nlinarith [dist_nonneg (x := z) (y := p)]
    have hξz_ge : -1 ≤ ⟪z - p, u⟫ := by
      have := hdecomp (z - p); nlinarith [sq_nonneg ⟪z - p, v⟫]
    have hηz_ge : -1 ≤ ⟪z - p, v⟫ := by
      have := hdecomp (z - p); nlinarith [sq_nonneg ⟪z - p, u⟫]
    have hpz_sq : ‖p' - z‖ ^ 2 =
        ‖z - p‖ ^ 2 - 2 * ε₁ * ⟪z - p, u⟫ - 2 * ε₂ * ⟪z - p, v⟫ + ε₁ ^ 2 + ε₂ ^ 2 := by
      have hsub : p' - z = (ε₁ • u + ε₂ • v) - (z - p) := by dsimp [p']; abel
      have hu_part : ⟪(ε₁ • u + ε₂ • v) - (z - p), u⟫ = ε₁ - ⟪z - p, u⟫ := by
        rw [inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left,
          real_inner_self_eq_norm_sq, hu, real_inner_comm u v, huv]
        simp
      have hv_part : ⟪(ε₁ • u + ε₂ • v) - (z - p), v⟫ = ε₂ - ⟪z - p, v⟫ := by
        rw [inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left,
          real_inner_self_eq_norm_sq, hv_norm, huv]
        simp
      rw [hsub, hdecomp ((ε₁ • u + ε₂ • v) - (z - p)), hu_part, hv_part, hdecomp (z - p)]
      ring
    have hsq_le_one : ‖p' - z‖ ^ 2 ≤ 1 := by
      by_cases hfar : 1 - δ₁ / 2 ≤ ‖z - p‖ ^ 2
      · have hη_lo := hδ₂_bound z hzK hfar
        have h1 : -2 * ε₁ * ⟪z - p, u⟫ ≤ 2 * ε₁ := by
          have := mul_nonneg (by positivity : 0 ≤ 2 * ε₁) (by linarith : 0 ≤ 1 + ⟪z - p, u⟫)
          linarith
        have h2 : -2 * ε₂ * ⟪z - p, v⟫ ≤ -2 * ε₂ * δ₂ := by
          have := mul_le_mul_of_nonneg_left hη_lo (by positivity : 0 ≤ 2 * ε₂)
          linarith
        have h3 : ε₁ ^ 2 + ε₂ ^ 2 ≤ 2 * ε₂ ^ 2 := by
          have : ε₁ ^ 2 ≤ ε₂ ^ 2 := sq_le_sq' (by linarith) hε₁_le_ε₂
          linarith
        have h4 : 2 * ε₂ ^ 2 ≤ ε₂ * δ₂ / 2 := by
          have := mul_le_mul_of_nonneg_left hε₂_le2 (by positivity : 0 ≤ 2 * ε₂)
          linarith
        have h5 : 2 * ε₁ = ε₂ * δ₂ / 2 := by dsimp [ε₁]; ring
        linarith
      · push Not at hfar
        have h1 : -2 * ε₁ * ⟪z - p, u⟫ ≤ 2 * ε₂ := by
          have := mul_nonneg (by positivity : 0 ≤ 2 * ε₁) (by linarith : 0 ≤ 1 + ⟪z - p, u⟫)
          linarith
        have h2 : -2 * ε₂ * ⟪z - p, v⟫ ≤ 2 * ε₂ := by
          have := mul_nonneg (by positivity : 0 ≤ 2 * ε₂) (by linarith : 0 ≤ 1 + ⟪z - p, v⟫)
          linarith
        have h3 : ε₁ ^ 2 + ε₂ ^ 2 ≤ 2 * ε₂ ^ 2 := by
          have : ε₁ ^ 2 ≤ ε₂ ^ 2 := sq_le_sq' (by linarith) hε₁_le_ε₂
          linarith
        have h4 : 2 * ε₂ ^ 2 ≤ ε₂ := by
          have hquarter : ε₂ ≤ 1 / 4 := by linarith
          have := mul_le_mul_of_nonneg_left hquarter (by positivity : 0 ≤ 2 * ε₂)
          linarith
        linarith only [hpz_sq, hfar, h1, h2, h3, h4, hε₂_le1, hε₂_pos]
    rw [dist_eq_norm]
    by_contra hgt
    push Not at hgt
    have hgt2 : 1 < ‖p' - z‖ ^ 2 := by nlinarith only [hgt]
    linarith only [hsq_le_one, hgt2]
  have hp'_inner : ⟪p', u⟫ = supportFun K u + ε₁ := by
    dsimp [p']
    rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
      real_inner_self_eq_norm_sq, hu, real_inner_comm u v, huv]
    simp [hp_sup]
  have hle_sup := le_supportFun hK_compact hp'_in_K u
  linarith only [hp'_inner, hle_sup, hε₁_pos]

/-! ## Constant-Width Completion Theorem -/

/-- **Planar Constant-Width Completion Theorem**:
Every subset `S ⊆ Plane` of Euclidean diameter at most `1` is contained in a compact convex planar
body `K` of constant width `1`. -/
theorem exists_constantWidthOne_superset (S : Set Plane) (hS : IsDiameterAtMostOne S) :
    ∃ K : Set Plane, S ⊆ K ∧ IsConstantWidthOne K := by
  by_cases hSne : S.Nonempty
  · rcases hSne with ⟨x₀, hx₀⟩
    let ℱ : Set (Set Plane) := {A : Set Plane | S ⊆ A ∧ IsDiameterAtMostOne A}
    have hℱ_chain : ∀ c ⊆ ℱ, IsChain (· ⊆ ·) c → c.Nonempty →
        ∃ ub ∈ ℱ, ∀ A ∈ c, A ⊆ ub := by
      intro c hc hchain hcne
      refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun A hA => subset_sUnion_of_mem hA⟩
      · rcases hcne with ⟨A₀, hA₀⟩
        exact (hc hA₀).1.trans (subset_sUnion_of_mem hA₀)
      · rintro x ⟨A₁, hA₁, hx₁⟩ y ⟨A₂, hA₂, hy₂⟩
        rcases hchain.total hA₁ hA₂ with h12 | h21
        · exact (hc hA₂).2 x (h12 hx₁) y hy₂
        · exact (hc hA₁).2 x hx₁ y (h21 hy₂)
    rcases zorn_subset_nonempty ℱ hℱ_chain S ⟨Subset.rfl, hS⟩ with ⟨K, hSK, hKmax⟩
    have hK_diam : IsDiameterAtMostOne K := hKmax.prop.2
    have hK_ne : K.Nonempty := ⟨x₀, hSK hx₀⟩
    have hK_ball_iff : ∀ w : Plane, w ∈ K ↔ ∀ z ∈ K, dist w z ≤ 1 := by
      intro w
      constructor
      · intro hw z hz; exact hK_diam w hw z hz
      · intro hw
        have hins_mem : insert w K ∈ ℱ := by
          refine ⟨hSK.trans (subset_insert w K), ?_⟩
          intro a ha b hb
          rcases mem_insert_iff.mp ha with rfl | haK <;>
          rcases mem_insert_iff.mp hb with rfl | hbK
          · simp
          · exact hw b hbK
          · rw [dist_comm]; exact hw a haK
          · exact hK_diam a haK b hbK
        exact hKmax.le_of_ge hins_mem (subset_insert w K) (mem_insert w K)
    have hK_eq_iInter : K = ⋂ z ∈ K, Metric.closedBall z 1 := by
      ext w; simp only [mem_iInter, Metric.mem_closedBall]; exact hK_ball_iff w
    have hK_closed : IsClosed K := by
      rw [hK_eq_iInter]; exact isClosed_biInter fun _ _ => Metric.isClosed_closedBall
    have hK_compact : IsCompact K := by
      refine (isCompact_closedBall x₀ 1).of_isClosed_subset hK_closed ?_
      intro w hw; exact Metric.mem_closedBall.mpr (hK_diam w hw x₀ (hSK hx₀))
    have hK_convex : Convex ℝ K := by
      rw [hK_eq_iInter]; exact convex_iInter fun z => convex_iInter fun _ => convex_closedBall z 1
    refine ⟨K, hSK,
      { nonempty := hK_ne
        isCompact := hK_compact
        convex := hK_convex
        diam_le_one := hK_diam
        width_one := fun u hu => by
          apply le_antisymm
          · rcases exists_mem_inner_eq_supportFun hK_ne hK_compact u with ⟨p, hp, hpeq⟩
            rcases exists_mem_inner_eq_supportFun hK_ne hK_compact (-u) with ⟨q, hq, hqeq⟩
            have hd : ‖p - q‖ ≤ 1 := by rw [← dist_eq_norm]; exact hK_diam p hp q hq
            have hin : ⟪p, u⟫ + ⟪q, -u⟫ = ⟪p - q, u⟫ := by
              rw [inner_sub_left, inner_neg_right]; ring
            have hcs : ⟪p - q, u⟫ ≤ ‖p - q‖ * ‖u‖ := real_inner_le_norm (p - q) u
            rw [hu, mul_one] at hcs
            linarith
          · rcases exists_mem_inner_eq_supportFun hK_ne hK_compact u with ⟨p, hp, hpeq⟩
            have hpu := antipodal_mem_of_ball_characterization hK_compact hK_diam hK_ball_iff hu hp hpeq
            have hle := le_supportFun hK_compact hpu (-u)
            have hval : ⟪p - u, -u⟫ = 1 - supportFun K u := by
              rw [inner_sub_left, inner_neg_right, inner_neg_right,
                real_inner_self_eq_norm_sq, hu, hpeq]
              ring
            linarith }⟩
  · refine ⟨Metric.closedBall (0 : Plane) (1 / 2), ?_, isConstantWidthOne_closedBall_half⟩
    rw [not_nonempty_iff_eq_empty.mp hSne]; exact empty_subset _

/-! ## Unique Boundary Contact and Antipodal Point Theorem for Constant-Width Bodies -/

/-- For any body `K` of constant width `1` and any unit vector `u`, if `p ∈ K` maximizes `⟪·, u⟫`
and `q ∈ K` maximizes `⟪·, -u⟫`, then `p - q = u` (so `q = p - u` and both contact points are
uniquely determined). -/
theorem sub_eq_unit_of_support_contacts {K : Set Plane} (hK : IsConstantWidthOne K)
    {u : Plane} (hu : ‖u‖ = 1)
    {p q : Plane} (hp : p ∈ K) (hp_eq : ⟪p, u⟫ = supportFun K u)
    (hq : q ∈ K) (hq_eq : ⟪q, -u⟫ = supportFun K (-u)) :
    p - q = u := by
  have hinner : ⟪p - q, u⟫ = 1 := by
    calc ⟪p - q, u⟫ = ⟪p, u⟫ + ⟪q, -u⟫ := by
          rw [inner_sub_left, inner_neg_right]; ring
      _ = supportFun K u + supportFun K (-u) := by rw [hp_eq, hq_eq]
      _ = 1 := hK.width_one u hu
  have hnorm_pq : ‖p - q‖ ≤ 1 := by
    rw [← dist_eq_norm]; exact hK.diam_le_one p hp q hq
  have hsq : ‖(p - q) - u‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, hinner, hu]
    nlinarith [norm_nonneg (p - q)]
  have hzero : ‖(p - q) - u‖ = 0 := by
    have h0 : 0 ≤ ‖(p - q) - u‖ := norm_nonneg _
    nlinarith [sq_nonneg ‖(p - q) - u‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- At every unit direction `u`, a constant-width-`1` body `K` has `p - u ∈ K` for its `u`-contact
point `p`, and `p` is the unique point of `K` achieving `⟪p, u⟫ = supportFun K u`. -/
theorem antipodal_mem_and_unique_contact {K : Set Plane} (hK : IsConstantWidthOne K)
    {u : Plane} (hu : ‖u‖ = 1)
    {p : Plane} (hp : p ∈ K) (hp_eq : ⟪p, u⟫ = supportFun K u) :
    p - u ∈ K ∧ ⟪p - u, -u⟫ = supportFun K (-u) ∧
    ∀ p' ∈ K, ⟪p', u⟫ = supportFun K u → p' = p := by
  rcases exists_mem_inner_eq_supportFun hK.nonempty hK.isCompact (-u) with ⟨q, hq, hq_eq⟩
  have hpq : p - q = u := sub_eq_unit_of_support_contacts hK hu hp hp_eq hq hq_eq
  have hq_val : p - u = q := by rw [← hpq]; abel
  refine ⟨hq_val.symm ▸ hq, hq_val.symm ▸ hq_eq, fun p' hp' hp'_eq => ?_⟩
  have hp'q : p' - q = u := sub_eq_unit_of_support_contacts hK hu hp' hp'_eq hq hq_eq
  exact sub_left_inj.mp (hp'q.trans hpq.symm)

/-- **Reduction of Lebesgue's Universal Covering Problem to Constant-Width Bodies**:
A subset `C ⊆ ℝ²` is a universal cover for all planar sets of diameter at most `1` if and only if
every compact convex planar body `K` of constant width `1` admits a rigid motion into `C`. -/
theorem isUniversalCover_iff_forall_constantWidthOne (C : Set Plane) :
    IsUniversalCover C ↔
      ∀ K : Set Plane, IsConstantWidthOne K → ∃ f : Plane ≃ᵢ Plane, f '' K ⊆ C := by
  constructor
  · intro hC K hK
    exact hC K hK.diam_le_one
  · intro hCW S hS
    rcases exists_constantWidthOne_superset S hS with ⟨K, hSK, hK⟩
    rcases hCW K hK with ⟨f, hf⟩
    exact ⟨f, (Set.image_mono hSK).trans hf⟩

end TruthMines.LebesgueUniversalCovering
