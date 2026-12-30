module

public import TruthMines.Results.BorsukLowDimension.ChebyshevJungStaircase

/-!
# Acute Plane-2 Chebyshev Core: Three-Witness Carathéodory Geometry and Chebyshev–Jung Inequality

In the acute Plane-2 Chebyshev regime `1 / 2 < ρ ≤ 1 / √3` on `H₃(1/3)` (`Admissible K`,
`IsPlane2ChebyshevDisk K c₂ c₃ ρ`), the Pythagorean Chebyshev law `c₂² + c₃² + ρ² ≤ 1 / 3`
(`ChebyshevJungStaircase.chebyshev_disk_pythagorean_le`) is no longer tight: as `ρ → 1 / √3`,
`c₂² + c₃² + ρ² ≤ 1 / 3` only forces `‖c_V‖ → 0` at a square-root rate, whereas the genuine
unit-diameter obstruction between three Chebyshev boundary witnesses forces `‖c_V‖ → 0`
*linearly* in `1 / √3 - ρ`.

This module establishes the exact trigonometry-free boundary geometry of any acute Plane-2
Chebyshev disk on `H₃(1/3)`:

1. **Directional No-Open-Halfplane Chebyshev Optimality
   (`chebyshev_disk_exists_boundary_witness_dot_nonneg`)**:
   For every admissible body `K`, every minimal-radius Plane-2 enclosing disk `(c₂, c₃, ρ)`,
   and every direction `(e₂, e₃) ∈ ℝ²`, there exists a Chebyshev boundary witness `w ∈ K`
   with `(w 2 - c₂)² + (w 3 - c₃)² = ρ²` and `0 ≤ (w 2 - c₂) e₂ + (w 3 - c₃) e₃`.
2. **Acute Three-Witness Carathéodory Theorem (`chebyshev_disk_nonempty_acute_three_witnesses`)**:
   When `1 / 2 < ρ`, setting `c_* := 1 / (2 ρ²) - 1 ∈ [1 / 2, 1)`, there exist an aligned
   Plane-2 unit vector `(u₂, u₃)` and three Chebyshev boundary witnesses `w₀, w₁, w₂ ∈ K`
   whose relative unit vectors `(1, 0), (x₁, y₁), (x₂, y₂)` satisfy `(c₂, c₃) ∈ conv{π₂(w₀),
   π₂(w₁), π₂(w₂)}`, `0 < y₁`, `y₂ < 0`, `0 ≤ x₁ y₂ - x₂ y₁`, and the sharp rational-in-`ρ²`
   spreading bounds `-c_* ≤ x_m ≤ 2 c_*² - 1` (`m ∈ {1, 2}`), `y₁ ≥ √(1 - c_*²)`,
   `y₂ ≤ -√(1 - c_*²)`, together with `ρ c_x ≥ √(c₂² + c₃²) √(ρ² - 1 / 4)` and
   `2 ρ |c_y| ≤ √(c₂² + c₃²)`.
3. **Sharp Acute Plane-2 Chebyshev–Jung Inequality (`acute_chebyshev_jung_le`)**:
   For every `Admissible K` and `IsPlane2ChebyshevDisk K c₂ c₃ ρ` with `1 / 2 ≤ ρ`,
   `√(c₂² + c₃²) + √(ρ² - 1 / 4) ≤ 1 / (2 √3)`, equivalently
   `ρ² ≤ 1 / 4 + (1 / (2 √3) - √(c₂² + c₃²))²`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.BorsukLowDimension.AcuteChebyshevCore

open Set
open DoubleTriangleSectors (contact)
open ThreeContactAdaptiveFrames (Admissible)

open TruthMines.Core.Geometry.QuaternionRotation (norm_sq_eq_four)

local notation "E" => EuclideanSpace ℝ (Fin 4)

noncomputable section

private lemma root_three_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

/-- `(c₂, c₃, ρ)` is a Plane-2 enclosing disk of `K ⊆ ℝ⁴`
(re-exported from `ChebyshevJungStaircase`). -/
abbrev IsPlane2EnclosingDisk (K : Set E) (c2 c3 rho : ℝ) : Prop :=
  ChebyshevJungStaircase.IsPlane2EnclosingDisk K c2 c3 rho

/-- `(c₂, c₃, ρ)` is a minimal-radius (Chebyshev) Plane-2 enclosing disk of `K ⊆ ℝ⁴`
(re-exported from `ChebyshevJungStaircase`). -/
abbrev IsPlane2ChebyshevDisk (K : Set E) (c2 c3 rho : ℝ) : Prop :=
  ChebyshevJungStaircase.IsPlane2ChebyshevDisk K c2 c3 rho

private lemma admissible_zero_enclosing_disk {K : Set E} (hK : Admissible K) :
    IsPlane2EnclosingDisk K 0 0 (1 / Real.sqrt 3) := by
  refine ⟨by positivity, ?_⟩
  intro x hx
  have hn : ‖x‖ ^ 2 ≤ 1 / 3 := hK.2.2.1 x hx
  rw [norm_sq_eq_four] at hn
  have hsq : (1 / Real.sqrt 3 : ℝ) ^ 2 = 1 / 3 := by
    rw [div_pow, one_pow, root_three_sq]
  rw [hsq]
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-- Every Plane-2 Chebyshev disk of an admissible body has radius `ρ ≤ 1 / √3` (`ρ² ≤ 1 / 3`). -/
theorem chebyshev_disk_radius_le_inv_sqrt_three {K : Set E} (hK : Admissible K)
    {c2 c3 rho : ℝ} (hcheb : IsPlane2ChebyshevDisk K c2 c3 rho) :
    rho ≤ 1 / Real.sqrt 3 :=
  hcheb.2 0 0 _ (admissible_zero_enclosing_disk hK)

theorem chebyshev_disk_radius_sq_le_1_over_3 {K : Set E} (hK : Admissible K)
    {c2 c3 rho : ℝ} (hcheb : IsPlane2ChebyshevDisk K c2 c3 rho) :
    rho ^ 2 ≤ 1 / 3 := by
  have htop := chebyshev_disk_radius_le_inv_sqrt_three hK hcheb
  have hmul := mul_le_mul htop htop hcheb.1.1 (by positivity)
  have hs : (1 / Real.sqrt 3 : ℝ) ^ 2 = 1 / 3 := by rw [div_pow, one_pow, root_three_sq]
  nlinarith

/-! ## Part I: Directional No-Open-Halfplane Chebyshev Optimality -/

/-- **Directional No-Open-Halfplane Chebyshev Optimality**:
For every admissible body `K`, every minimal-radius Plane-2 enclosing disk `(c₂, c₃, ρ)` of `K`,
and every direction `(e₂, e₃) ∈ ℝ²`, the Chebyshev boundary circle `(x 2 - c₂)² + (x 3 - c₃)² = ρ²`
meets `K` in the closed halfplane `0 ≤ (x 2 - c₂) e₂ + (x 3 - c₃) e₃`. -/
theorem chebyshev_disk_exists_boundary_witness_dot_nonneg {K : Set E} (hK : Admissible K)
    {c2 c3 rho : ℝ} (hcheb : IsPlane2ChebyshevDisk K c2 c3 rho) (e2 e3 : ℝ) :
    ∃ w ∈ K, (w 2 - c2) ^ 2 + (w 3 - c3) ^ 2 = rho ^ 2 ∧
      0 ≤ (w 2 - c2) * e2 + (w 3 - c3) * e3 := by
  have hKne : K.Nonempty := ⟨contact false 0, hK.2.2.2.1 0⟩
  let f : E → ℝ := fun x => (x 2 - c2) ^ 2 + (x 3 - c3) ^ 2
  have hf_cont : Continuous f := by
    have hc : ∀ l : Fin 4, Continuous (fun x : E => x l) := fun l =>
      PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) l
    dsimp [f]; fun_prop
  obtain ⟨x0, hx0K, hx0_max⟩ := hK.1.exists_isMaxOn hKne hf_cont.continuousOn
  have hR2_nn : 0 ≤ f x0 := by dsimp [f]; positivity
  have hR2_le : f x0 ≤ rho ^ 2 := hcheb.1.2 x0 hx0K
  have hdisk_x0 : IsPlane2EnclosingDisk K c2 c3 (Real.sqrt (f x0)) := by
    refine ⟨Real.sqrt_nonneg _, fun x hx => ?_⟩
    rw [Real.sq_sqrt hR2_nn]
    exact isMaxOn_iff.mp hx0_max x hx
  have hrho_le : rho ≤ Real.sqrt (f x0) := hcheb.2 c2 c3 (Real.sqrt (f x0)) hdisk_x0
  have hR2_eq : f x0 = rho ^ 2 := by
    have hsq : rho ^ 2 ≤ f x0 := by
      have := mul_le_mul hrho_le hrho_le hcheb.1.1 (Real.sqrt_nonneg _)
      nlinarith [Real.sq_sqrt hR2_nn]
    linarith
  by_cases hrho0 : rho ≤ 0
  · have hrho_eq : rho = 0 := le_antisymm hrho0 hcheb.1.1
    have hfx0_zero : f x0 = 0 := by rw [hR2_eq, hrho_eq]; ring
    have hx02 : x0 2 - c2 = 0 := by dsimp [f] at hfx0_zero; nlinarith [sq_nonneg (x0 3 - c3)]
    have hx03 : x0 3 - c3 = 0 := by dsimp [f] at hfx0_zero; nlinarith [sq_nonneg (x0 2 - c2)]
    exact ⟨x0, hx0K, hR2_eq, by rw [hx02, hx03]; ring_nf; norm_num⟩
  · push Not at hrho0
    by_cases he0 : e2 ^ 2 + e3 ^ 2 ≤ 0
    · have he2_z : e2 = 0 := by nlinarith [sq_nonneg e2, sq_nonneg e3]
      have he3_z : e3 = 0 := by nlinarith [sq_nonneg e2, sq_nonneg e3]
      exact ⟨x0, hx0K, hR2_eq, by rw [he2_z, he3_z]; ring_nf; norm_num⟩
    · push Not at he0
      have hrho2_pos : 0 < rho ^ 2 := sq_pos_of_pos hrho0
      let E2 : ℝ := e2 ^ 2 + e3 ^ 2
      have hE2_pos : 0 < E2 := he0
      let g : E → ℝ := fun x => (x 2 - c2) * e2 + (x 3 - c3) * e3
      have hg_cont : Continuous g := by
        have hc : ∀ l : Fin 4, Continuous (fun x : E => x l) := fun l =>
          PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) l
        dsimp [g]; fun_prop
      have hg_ub : ∀ x ∈ K, 2 * g x ≤ rho ^ 2 + E2 := by
        intro x hx
        have hfx : f x ≤ rho ^ 2 := hcheb.1.2 x hx
        dsimp [f, g, E2] at hfx ⊢
        nlinarith [sq_nonneg ((x 2 - c2) - e2), sq_nonneg ((x 3 - c3) - e3)]
      let M : Set E := K ∩ {x : E | f x = rho ^ 2}
      have hM_comp : IsCompact M :=
        hK.1.inter_right (isClosed_eq hf_cont continuous_const)
      have hM_ne : M.Nonempty := ⟨x0, hx0K, hR2_eq⟩
      by_contra hno
      push Not at hno
      obtain ⟨xm, hxmM, hxm_max⟩ := hM_comp.exists_isMaxOn hM_ne hg_cont.continuousOn
      have hgxm_neg : g xm < 0 := hno xm hxmM.1 hxmM.2
      let δ : ℝ := -g xm / 2
      have hδ_pos : 0 < δ := by dsimp [δ]; linarith
      have hM_lt : ∀ x ∈ M, g x < -δ := by
        intro x hxM
        have hle := isMaxOn_iff.mp hxm_max x hxM
        dsimp [δ]; linarith
      let K' : Set E := K ∩ {x : E | -δ ≤ g x}
      have hK'_comp : IsCompact K' :=
        hK.1.inter_right (isClosed_le continuous_const hg_cont)
      have hex_R1 : ∃ R1 : ℝ, R1 < rho ^ 2 ∧ ∀ x ∈ K', f x ≤ R1 := by
        by_cases hK'ne : K'.Nonempty
        · obtain ⟨x1, hx1K', hx1_max⟩ := hK'_comp.exists_isMaxOn hK'ne hf_cont.continuousOn
          have hfx1_le : f x1 ≤ rho ^ 2 := hcheb.1.2 x1 hx1K'.1
          have hfx1_ne : f x1 ≠ rho ^ 2 := by
            intro heq
            have hlt : g x1 < -δ := hM_lt x1 ⟨hx1K'.1, heq⟩
            have hge : -δ ≤ g x1 := hx1K'.2
            linarith
          exact ⟨f x1, lt_of_le_of_ne hfx1_le hfx1_ne, fun x hx => isMaxOn_iff.mp hx1_max x hx⟩
        · exact ⟨rho ^ 2 - 1, by linarith, fun x hx => (hK'ne ⟨x, hx⟩).elim⟩
      obtain ⟨R1, hR1_lt, hR1_ub⟩ := hex_R1
      let U : ℝ := rho ^ 2 + 2 * E2 + 1
      have hU_pos : 0 < U := by dsimp [U]; positivity
      let t : ℝ := min 1 (min (δ / E2) ((rho ^ 2 - R1) / (2 * U)))
      have ht_pos : 0 < t := by
        dsimp [t]
        refine lt_min (by norm_num) (lt_min (div_pos hδ_pos hE2_pos) (div_pos (by linarith) (by positivity)))
      have ht_one : t ≤ 1 := min_le_left _ _
      have ht_δ : t * E2 ≤ δ := by
        have hle : t ≤ δ / E2 := le_trans (min_le_right _ _) (min_le_left _ _)
        exact (le_div_iff₀ hE2_pos).mp hle
      have ht_R1 : 2 * U * t ≤ rho ^ 2 - R1 := by
        have hle : t ≤ (rho ^ 2 - R1) / (2 * U) := le_trans (min_le_right _ _) (min_le_right _ _)
        have h2U : 0 < 2 * U := by positivity
        have := (le_div_iff₀' h2U).mp hle
        linarith
      let B2 : ℝ := max 0 (max (rho ^ 2 - t * δ) (R1 + U * t))
      have hB2_nn : 0 ≤ B2 := le_max_left _ _
      have hB2_lt : B2 < rho ^ 2 := by
        dsimp [B2]
        refine max_lt hrho2_pos (max_lt ?_ ?_)
        · nlinarith
        · linarith
      have hpt_le : ∀ x ∈ K,
          (x 2 - (c2 - t * e2)) ^ 2 + (x 3 - (c3 - t * e3)) ^ 2 ≤ B2 := by
        intro x hxK
        have hid : (x 2 - (c2 - t * e2)) ^ 2 + (x 3 - (c3 - t * e3)) ^ 2 =
            f x + 2 * t * g x + t ^ 2 * E2 := by
          dsimp [f, g, E2]; ring
        rw [hid]
        by_cases hgx : -δ ≤ g x
        · have hfx_R1 : f x ≤ R1 := hR1_ub x ⟨hxK, hgx⟩
          have hgx_U : 2 * g x ≤ rho ^ 2 + E2 := hg_ub x hxK
          have ht2 : t ^ 2 ≤ t := by nlinarith
          have hstep : f x + 2 * t * g x + t ^ 2 * E2 ≤ R1 + U * t := by
            dsimp [U]; nlinarith
          exact le_trans hstep (le_trans (le_max_right _ _) (le_max_right _ _))
        · push Not at hgx
          have hfx_rho : f x ≤ rho ^ 2 := hcheb.1.2 x hxK
          have hstep : f x + 2 * t * g x + t ^ 2 * E2 ≤ rho ^ 2 - t * δ := by
            nlinarith
          exact le_trans hstep (le_trans (le_max_left _ _) (le_max_right _ _))
      have hdisk_t : IsPlane2EnclosingDisk K (c2 - t * e2) (c3 - t * e3) (Real.sqrt B2) := by
        refine ⟨Real.sqrt_nonneg _, fun x hx => ?_⟩
        rw [Real.sq_sqrt hB2_nn]
        exact hpt_le x hx
      have hmin_t : rho ≤ Real.sqrt B2 := hcheb.2 _ _ _ hdisk_t
      have hsq_ge : rho ^ 2 ≤ B2 := by
        have := mul_le_mul hmin_t hmin_t hcheb.1.1 (Real.sqrt_nonneg _)
        nlinarith [Real.sq_sqrt hB2_nn]
      linarith
theorem chebyshev_disk_pythagorean_le {K : Set E} (hK : Admissible K)
    {c2 c3 rho : ℝ} (hcheb : IsPlane2ChebyshevDisk K c2 c3 rho) :
    c2 ^ 2 + c3 ^ 2 + rho ^ 2 ≤ 1 / 3 := by
  obtain ⟨w, hwK, hwf, hwdot⟩ :=
    chebyshev_disk_exists_boundary_witness_dot_nonneg hK hcheb c2 c3
  have hnw : ‖w‖ ^ 2 ≤ 1 / 3 := hK.2.2.1 w hwK
  rw [norm_sq_eq_four] at hnw
  have hid : w 2 ^ 2 + w 3 ^ 2 =
      c2 ^ 2 + c3 ^ 2 + ((w 2 - c2) ^ 2 + (w 3 - c3) ^ 2) +
        2 * ((w 2 - c2) * c2 + (w 3 - c3) * c3) := by ring
  rw [hwf] at hid
  nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]

/-! ## Part II: Trigonometry-Free Half-Angle Weierstrass Geometry and Acute Three-Witness Theorem -/

/-- Trigonometry-free package of three Chebyshev boundary witnesses `w₀, w₁, w₂ ∈ K` for an
acute Plane-2 Chebyshev disk `(c₂, c₃, ρ)` (`1 / 2 < ρ ≤ 1 / √3`), expressed in the aligned
orthonormal Plane-2 basis `(u₂, u₃), (-u₃, u₂)` where `w₀` maximizes alignment with `(c₂, c₃)`. -/
structure AcuteThreeWitnesses (K : Set E) (c2 c3 rho : ℝ) where
  u2 : ℝ
  u3 : ℝ
  w0 : E
  w1 : E
  w2 : E
  x1 : ℝ
  y1 : ℝ
  x2 : ℝ
  y2 : ℝ
  lam0 : ℝ
  lam1 : ℝ
  lam2 : ℝ
  hu_unit : u2 ^ 2 + u3 ^ 2 = 1
  hw0_mem : w0 ∈ K
  hw1_mem : w1 ∈ K
  hw2_mem : w2 ∈ K
  hw0_coords : w0 2 - c2 = rho * u2 ∧ w0 3 - c3 = rho * u3
  hw1_coords :
    w1 2 - c2 = rho * (x1 * u2 - y1 * u3) ∧ w1 3 - c3 = rho * (x1 * u3 + y1 * u2)
  hw2_coords :
    w2 2 - c2 = rho * (x2 * u2 - y2 * u3) ∧ w2 3 - c3 = rho * (x2 * u3 + y2 * u2)
  hv1_unit : x1 ^ 2 + y1 ^ 2 = 1
  hv2_unit : x2 ^ 2 + y2 ^ 2 = 1
  hy1_pos : 0 < y1
  hy2_neg : y2 < 0
  hx1_lo : -(1 / (2 * rho ^ 2) - 1) ≤ x1
  hx1_hi : x1 ≤ 2 * (1 / (2 * rho ^ 2) - 1) ^ 2 - 1
  hx2_lo : -(1 / (2 * rho ^ 2) - 1) ≤ x2
  hx2_hi : x2 ≤ 2 * (1 / (2 * rho ^ 2) - 1) ^ 2 - 1
  hy1_ge : Real.sqrt (1 - (1 / (2 * rho ^ 2) - 1) ^ 2) ≤ y1
  hy2_le : y2 ≤ -Real.sqrt (1 - (1 / (2 * rho ^ 2) - 1) ^ 2)
  hdot12 : -(1 / (2 * rho ^ 2) - 1) ≤ x1 * x2 + y1 * y2
  hdet12 : 0 ≤ x1 * y2 - x2 * y1
  hlam_nonneg : 0 ≤ lam0 ∧ 0 ≤ lam1 ∧ 0 ≤ lam2
  hlam_sum : lam0 + lam1 + lam2 = 1
  hconv_c2 : lam0 * w0 2 + lam1 * w1 2 + lam2 * w2 2 = c2
  hconv_c3 : lam0 * w0 3 + lam1 * w1 3 + lam2 * w2 3 = c3
  hcx_nonneg : 0 ≤ c2 * u2 + c3 * u3
  hcx_lower :
    Real.sqrt (c2 ^ 2 + c3 ^ 2) * Real.sqrt (rho ^ 2 - 1 / 4) ≤ rho * (c2 * u2 + c3 * u3)
  hcy_upper :
    2 * rho * |-c2 * u3 + c3 * u2| ≤ Real.sqrt (c2 ^ 2 + c3 ^ 2)

private lemma weierstrass_coords {x y : ℝ} (hunit : x ^ 2 + y ^ 2 = 1) (hx : 0 < 1 + x) :
    let t := y / (1 + x)
    1 + t ^ 2 = 2 / (1 + x) ∧
    x = (1 - t ^ 2) / (1 + t ^ 2) ∧
    y = 2 * t / (1 + t ^ 2) := by
  dsimp only
  have hne : 1 + x ≠ 0 := ne_of_gt hx
  have h1t : 1 + (y / (1 + x)) ^ 2 = 2 / (1 + x) := by
    field_simp [hne]; nlinarith only [hunit]
  refine ⟨h1t, ?_, ?_⟩
  · rw [h1t]; field_simp [hne]; nlinarith only [hunit]
  · rw [h1t]; field_simp [hne]

private lemma weierstrass_cyclic_det_nonneg
    {x1 y1 x2 y2 vx vy : ℝ}
    (h1 : x1 ^ 2 + y1 ^ 2 = 1) (hx1 : 0 < 1 + x1)
    (h2 : x2 ^ 2 + y2 ^ 2 = 1) (hx2 : 0 < 1 + x2)
    (hv : vx ^ 2 + vy ^ 2 = 1) (hvx : 0 < 1 + vx)
    (ht2_le : y2 / (1 + x2) ≤ vy / (1 + vx))
    (ht_le1 : vy / (1 + vx) ≤ y1 / (1 + x1)) :
    (y2 - y1) * vx + (x1 - x2) * vy ≤ x1 * y2 - x2 * y1 := by
  set t1 : ℝ := y1 / (1 + x1)
  set t2 : ℝ := y2 / (1 + x2)
  set t : ℝ := vy / (1 + vx)
  obtain ⟨_, hx1_eq, hy1_eq⟩ := weierstrass_coords h1 hx1
  obtain ⟨_, hx2_eq, hy2_eq⟩ := weierstrass_coords h2 hx2
  obtain ⟨_, hvx_eq, hvy_eq⟩ := weierstrass_coords hv hvx
  change x1 = (1 - t1 ^ 2) / (1 + t1 ^ 2) at hx1_eq
  change y1 = 2 * t1 / (1 + t1 ^ 2) at hy1_eq
  change x2 = (1 - t2 ^ 2) / (1 + t2 ^ 2) at hx2_eq
  change y2 = 2 * t2 / (1 + t2 ^ 2) at hy2_eq
  change vx = (1 - t ^ 2) / (1 + t ^ 2) at hvx_eq
  change vy = 2 * t / (1 + t ^ 2) at hvy_eq
  have hd1 : 0 < 1 + t1 ^ 2 := by positivity
  have hd2 : 0 < 1 + t2 ^ 2 := by positivity
  have hd : 0 < 1 + t ^ 2 := by positivity
  have hden_pos : 0 < (1 + t1 ^ 2) * (1 + t2 ^ 2) * (1 + t ^ 2) := by positivity
  have hid :
      ((1 + t1 ^ 2) * (1 + t2 ^ 2) * (1 + t ^ 2)) *
        (x1 * y2 - x2 * y1 - ((y2 - y1) * vx + (x1 - x2) * vy)) =
      4 * (t1 - t2) * (t1 - t) * (t - t2) := by
    rw [hx1_eq, hy1_eq, hx2_eq, hy2_eq, hvx_eq, hvy_eq]
    field_simp [ne_of_gt hd1, ne_of_gt hd2, ne_of_gt hd]
    ring
  have hrhs_nn : 0 ≤ 4 * (t1 - t2) * (t1 - t) * (t - t2) := by
    have h12 : 0 ≤ t1 - t2 := by linarith
    have h1t : 0 ≤ t1 - t := by linarith
    have ht2 : 0 ≤ t - t2 := by linarith
    positivity
  have hprod_nn :
      0 ≤ ((1 + t1 ^ 2) * (1 + t2 ^ 2) * (1 + t ^ 2)) *
        (x1 * y2 - x2 * y1 - ((y2 - y1) * vx + (x1 - x2) * vy)) := by
    rw [hid]; exact hrhs_nn
  have hsub_nn : 0 ≤ x1 * y2 - x2 * y1 - ((y2 - y1) * vx + (x1 - x2) * vy) :=
    nonneg_of_mul_nonneg_right hprod_nn hden_pos
  linarith

private lemma acute_witness_upper_bound
    {cStar x1 y1 x2 y2 : ℝ}
    (hc_lo : 1 / 2 ≤ cStar) (hc_hi : cStar < 1)
    (h1 : x1 ^ 2 + y1 ^ 2 = 1) (hy1 : 0 < y1) (hx1_lo : -cStar ≤ x1)
    (h2 : x2 ^ 2 + y2 ^ 2 = 1) (hy2 : y2 < 0) (hx2_lo : -cStar ≤ x2)
    (hdot : -cStar ≤ x1 * x2 + y1 * y2)
    (hdet : 0 ≤ x1 * y2 - x2 * y1) :
    x1 ≤ 2 * cStar ^ 2 - 1 ∧ Real.sqrt (1 - cStar ^ 2) ≤ y1 := by
  have hx1_p : 0 < 1 + x1 := by linarith
  have hx2_p : 0 < 1 + x2 := by linarith
  set t1 : ℝ := y1 / (1 + x1)
  set s2 : ℝ := (-y2) / (1 + x2)
  have ht1_pos : 0 < t1 := div_pos hy1 hx1_p
  have hs2_pos : 0 < s2 := div_pos (by linarith) hx2_p
  obtain ⟨h1t1, hx1_eq, hy1_eq⟩ := weierstrass_coords h1 hx1_p
  obtain ⟨h1t2, hx2_eq_raw, hy2_eq_raw⟩ := weierstrass_coords h2 hx2_p
  change 1 + t1 ^ 2 = 2 / (1 + x1) at h1t1
  change x1 = (1 - t1 ^ 2) / (1 + t1 ^ 2) at hx1_eq
  change y1 = 2 * t1 / (1 + t1 ^ 2) at hy1_eq
  have ht2_neg_s2 : y2 / (1 + x2) = -s2 := by dsimp [s2]; ring
  have hx2_eq : x2 = (1 - s2 ^ 2) / (1 + s2 ^ 2) := by
    rw [ht2_neg_s2] at hx2_eq_raw; simpa using hx2_eq_raw
  have hy2_eq : y2 = -(2 * s2) / (1 + s2 ^ 2) := by
    rw [ht2_neg_s2] at hy2_eq_raw; rw [hy2_eq_raw]; ring
  have hd1 : 0 < 1 + t1 ^ 2 := by positivity
  have hd2 : 0 < 1 + s2 ^ 2 := by positivity
  have hc_sub : 0 < 1 - cStar := by linarith only [hc_hi]
  set T : ℝ := Real.sqrt ((1 + cStar) / (1 - cStar))
  have hT_pos : 0 < T := Real.sqrt_pos.mpr (div_pos (by linarith only [hc_lo]) hc_sub)
  have hT_sq : T ^ 2 = (1 + cStar) / (1 - cStar) :=
    Real.sq_sqrt (div_nonneg (by linarith only [hc_lo]) (le_of_lt hc_sub))
  have hT_sq_ge3 : 3 ≤ T ^ 2 := by
    rw [hT_sq, le_div_iff₀ hc_sub]; linarith only [hc_lo]
  have ht1_le_T : t1 ≤ T := by
    have hsq : t1 ^ 2 ≤ T ^ 2 := by
      rw [hT_sq, le_div_iff₀ hc_sub]
      have hge : -cStar * (1 + t1 ^ 2) ≤ 1 - t1 ^ 2 := by
        have := (le_div_iff₀ hd1).mp (hx1_eq ▸ hx1_lo)
        linarith
      linarith
    nlinarith only [hsq, ht1_pos, hT_pos]
  have hs2_le_T : s2 ≤ T := by
    have hsq : s2 ^ 2 ≤ T ^ 2 := by
      rw [hT_sq, le_div_iff₀ hc_sub]
      have hge : -cStar * (1 + s2 ^ 2) ≤ 1 - s2 ^ 2 := by
        have := (le_div_iff₀ hd2).mp (hx2_eq ▸ hx2_lo)
        linarith
      linarith
    nlinarith only [hsq, hs2_pos, hT_pos]
  have hdet_id :
      (1 + t1 ^ 2) * (1 + s2 ^ 2) * (x1 * y2 - x2 * y1) =
        2 * (t1 + s2) * (t1 * s2 - 1) := by
    rw [hx1_eq, hy1_eq, hx2_eq, hy2_eq]
    field_simp [ne_of_gt hd1, ne_of_gt hd2]
    ring
  have hdot_id :
      (1 + t1 ^ 2) * (1 + s2 ^ 2) * (x1 * x2 + y1 * y2 + cStar) =
        (1 + cStar) * (t1 * s2 - 1) ^ 2 - (1 - cStar) * (t1 + s2) ^ 2 := by
    rw [hx1_eq, hy1_eq, hx2_eq, hy2_eq]
    field_simp [ne_of_gt hd1, ne_of_gt hd2]
    ring
  have hsum_le : t1 + s2 ≤ T * (t1 * s2 - 1) := by
    have hnn_det : 0 ≤ 2 * (t1 + s2) * (t1 * s2 - 1) := by
      rw [← hdet_id]; exact mul_nonneg (by positivity) hdet
    have hprod_ge1 : 1 ≤ t1 * s2 := by
      have := nonneg_of_mul_nonneg_right hnn_det (by linarith only [ht1_pos, hs2_pos] : 0 < 2 * (t1 + s2))
      linarith
    have hnn : 0 ≤ (1 + cStar) * (t1 * s2 - 1) ^ 2 - (1 - cStar) * (t1 + s2) ^ 2 := by
      rw [← hdot_id]; exact mul_nonneg (by positivity) (by linarith only [hdot])
    have hsq : (t1 + s2) ^ 2 ≤ (T * (t1 * s2 - 1)) ^ 2 := by
      rw [mul_pow, hT_sq, div_mul_eq_mul_div, le_div_iff₀' hc_sub]
      linarith only [hnn]
    have hrhs_nn : 0 ≤ T * (t1 * s2 - 1) := mul_nonneg (le_of_lt hT_pos) (by linarith only [hprod_ge1])
    nlinarith only [hsq, hrhs_nn, ht1_pos, hs2_pos]
  have hTs2_gt1 : 1 < T * s2 := by
    have hgt0 : 0 < T * (t1 * s2 - 1) := lt_of_lt_of_le (by linarith only [ht1_pos, hs2_pos]) hsum_le
    have hts_gt1 : 1 < t1 * s2 := by
      have := pos_of_mul_pos_right hgt0 (le_of_lt hT_pos)
      linarith
    calc (1 : ℝ) < t1 * s2 := hts_gt1
      _ ≤ T * s2 := mul_le_mul_of_nonneg_right ht1_le_T (le_of_lt hs2_pos)
  have hkey_id :
      (T * s2 - 1) * ((T ^ 2 - 1) * t1 - 2 * T) =
        (T ^ 2 - 1) * (T * (t1 * s2 - 1) - (t1 + s2)) + (T ^ 2 + 1) * (T - s2) := by
    ring
  have ht1_lower : 2 * T ≤ (T ^ 2 - 1) * t1 := by
    have hrhs_nn :
        0 ≤ (T ^ 2 - 1) * (T * (t1 * s2 - 1) - (t1 + s2)) + (T ^ 2 + 1) * (T - s2) := by
      have h1 : 0 ≤ T ^ 2 - 1 := by linarith only [hT_sq_ge3]
      have h2 : 0 ≤ T * (t1 * s2 - 1) - (t1 + s2) := by linarith only [hsum_le]
      have h3 : 0 ≤ T ^ 2 + 1 := by positivity
      have h4 : 0 ≤ T - s2 := by linarith only [hs2_le_T]
      exact add_nonneg (mul_nonneg h1 h2) (mul_nonneg h3 h4)
    rw [← hkey_id] at hrhs_nn
    have := nonneg_of_mul_nonneg_right hrhs_nn (by linarith only [hTs2_gt1] : 0 < T * s2 - 1)
    linarith
  have hc_t1 : 1 ≤ cStar ^ 2 * (1 + t1 ^ 2) := by
    have hsq : (2 * T) ^ 2 ≤ ((T ^ 2 - 1) * t1) ^ 2 := by
      nlinarith only [ht1_lower, hT_pos]
    have hTm1 : T ^ 2 - 1 = 2 * cStar / (1 - cStar) := by
      rw [hT_sq]; field_simp [ne_of_gt hc_sub]; ring
    rw [mul_pow, mul_pow, hTm1, hT_sq] at hsq
    have hmul : 2 ^ 2 * ((1 + cStar) / (1 - cStar)) * (1 - cStar) ^ 2 ≤
        (2 * cStar / (1 - cStar)) ^ 2 * t1 ^ 2 * (1 - cStar) ^ 2 :=
      mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    have hL : 2 ^ 2 * ((1 + cStar) / (1 - cStar)) * (1 - cStar) ^ 2 = 4 * (1 - cStar ^ 2) := by
      field_simp [ne_of_gt hc_sub]; ring
    have hR : (2 * cStar / (1 - cStar)) ^ 2 * t1 ^ 2 * (1 - cStar) ^ 2 = 4 * cStar ^ 2 * t1 ^ 2 := by
      field_simp [ne_of_gt hc_sub]; ring
    rw [hL, hR] at hmul
    linarith only [hmul]
  have hx1_hi : x1 ≤ 2 * cStar ^ 2 - 1 := by
    rw [h1t1] at hc_t1
    have := (le_div_iff₀ hx1_p).mp (show 1 ≤ 2 * cStar ^ 2 / (1 + x1) by
      simpa [mul_div_assoc, mul_comm] using hc_t1)
    linarith
  have hx1_sq_le : x1 ^ 2 ≤ cStar ^ 2 := by
    have hupper : x1 ≤ cStar := by
      have hid : 2 * cStar ^ 2 - 1 - cStar = (2 * cStar + 1) * (cStar - 1) := by ring
      nlinarith only [hx1_hi, hc_lo, hc_hi, hid]
    nlinarith only [hx1_lo, hupper, hc_lo]
  have hy1_ge : Real.sqrt (1 - cStar ^ 2) ≤ y1 := by
    have hy1_sq : 1 - cStar ^ 2 ≤ y1 ^ 2 := by linarith only [h1, hx1_sq_le]
    rw [← Real.sqrt_sq (le_of_lt hy1)]
    exact Real.sqrt_le_sqrt hy1_sq
  exact ⟨hx1_hi, hy1_ge⟩

private lemma acute_alignment_bounds
    {c2 c3 rho u2 u3 x1 y1 x2 y2 : ℝ}
    (hrho : 1 / 2 < rho)
    (hu_unit : u2 ^ 2 + u3 ^ 2 = 1)
    (hcx_nn : 0 ≤ c2 * u2 + c3 * u3)
    (hv1_u : x1 ^ 2 + y1 ^ 2 = 1) (hy1_pos : 0 < y1)
    (hx1_lo : -(1 / (2 * rho ^ 2) - 1) ≤ x1) (hx1_hi : x1 ≤ 2 * (1 / (2 * rho ^ 2) - 1) ^ 2 - 1)
    (hv2_u : x2 ^ 2 + y2 ^ 2 = 1) (hy2_neg : y2 < 0)
    (hx2_lo : -(1 / (2 * rho ^ 2) - 1) ≤ x2) (hx2_hi : x2 ≤ 2 * (1 / (2 * rho ^ 2) - 1) ^ 2 - 1)
    (hmax1 : y1 * (-c2 * u3 + c3 * u2) ≤ (1 - x1) * (c2 * u2 + c3 * u3))
    (hmax2 : y2 * (-c2 * u3 + c3 * u2) ≤ (1 - x2) * (c2 * u2 + c3 * u3)) :
    Real.sqrt (c2 ^ 2 + c3 ^ 2) * Real.sqrt (rho ^ 2 - 1 / 4) ≤ rho * (c2 * u2 + c3 * u3) ∧
      2 * rho * |-c2 * u3 + c3 * u2| ≤ Real.sqrt (c2 ^ 2 + c3 ^ 2) := by
  have hrho_pos : 0 < rho := by linarith only [hrho]
  have hrho_ne : rho ≠ 0 := ne_of_gt hrho_pos
  set cStar : ℝ := 1 / (2 * rho ^ 2) - 1
  have hc_hi : cStar < 1 := by
    dsimp [cStar]
    rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity : 0 < 2 * rho ^ 2)]
    nlinarith only [hrho]
  have hc_gt_neg1 : -1 < cStar := by
    dsimp [cStar]
    have : 0 < 1 / (2 * rho ^ 2) := by positivity
    linarith only [this]
  set cx : ℝ := c2 * u2 + c3 * u3
  set cy : ℝ := -c2 * u3 + c3 * u2
  have hc_norm_eq : cx ^ 2 + cy ^ 2 = c2 ^ 2 + c3 ^ 2 := by
    calc cx ^ 2 + cy ^ 2 = (c2 ^ 2 + c3 ^ 2) * (u2 ^ 2 + u3 ^ 2) := by dsimp [cx, cy]; ring
      _ = c2 ^ 2 + c3 ^ 2 := by rw [hu_unit, mul_one]
  have hc2_lt1 : 2 * cStar ^ 2 - 1 < 1 := by nlinarith only [hc_hi, hc_gt_neg1]
  have hex_w : ∃ xs ys : ℝ, xs ^ 2 + ys ^ 2 = 1 ∧ -cStar ≤ xs ∧ xs < 1 ∧
      0 < ys ∧ ys * |cy| ≤ (1 - xs) * cx := by
    by_cases hcy : 0 ≤ cy
    · refine ⟨x1, y1, hv1_u, hx1_lo, lt_of_le_of_lt hx1_hi hc2_lt1, hy1_pos, ?_⟩
      rw [abs_of_nonneg hcy]; exact hmax1
    · push Not at hcy
      refine ⟨x2, -y2, by ring_nf; exact hv2_u, hx2_lo, lt_of_le_of_lt hx2_hi hc2_lt1,
        by linarith only [hy2_neg], ?_⟩
      rw [abs_of_neg hcy]; linarith only [hmax2]
  obtain ⟨xs, ys, hsu, hxs_lo, hxs_lt1, hys_pos, hcone⟩ := hex_w
  have hlhs_nn : 0 ≤ ys * |cy| := mul_nonneg (le_of_lt hys_pos) (abs_nonneg _)
  have hsq_cone : ys ^ 2 * cy ^ 2 ≤ (1 - xs) ^ 2 * cx ^ 2 := by
    have h1 : (ys * |cy|) ^ 2 ≤ ((1 - xs) * cx) ^ 2 := by nlinarith only [hcone, hlhs_nn]
    simpa [mul_pow, sq_abs] using h1
  have hys2 : ys ^ 2 = (1 - xs) * (1 + xs) := by nlinarith only [hsu]
  rw [hys2] at hsq_cone
  have h1mxs : 0 < 1 - xs := by linarith only [hxs_lt1]
  have hreduced : (1 + xs) * cy ^ 2 ≤ (1 - xs) * cx ^ 2 := by
    have : 0 ≤ (1 - xs) * ((1 - xs) * cx ^ 2 - (1 + xs) * cy ^ 2) := by nlinarith only [hsq_cone]
    have := nonneg_of_mul_nonneg_right this h1mxs
    linarith only [this]
  have hsum_le : (1 + xs) * (c2 ^ 2 + c3 ^ 2) ≤ 2 * cx ^ 2 := by
    rw [← hc_norm_eq]; nlinarith only [hreduced]
  have h1mc_eq : 1 - cStar = 2 * (rho ^ 2 - 1 / 4) / rho ^ 2 := by
    dsimp [cStar]; field_simp [hrho_ne]; ring
  have h1pxs_ge : 2 * (rho ^ 2 - 1 / 4) / rho ^ 2 ≤ 1 + xs := by
    rw [← h1mc_eq]; linarith only [hxs_lo]
  have hcx_sq : (rho ^ 2 - 1 / 4) * (c2 ^ 2 + c3 ^ 2) ≤ (rho * cx) ^ 2 := by
    have hmul : (2 * (rho ^ 2 - 1 / 4) / rho ^ 2) * (c2 ^ 2 + c3 ^ 2) ≤ 2 * cx ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_right h1pxs_ge (by positivity)) hsum_le
    have hmul2 := mul_le_mul_of_nonneg_left hmul (sq_nonneg rho)
    have hL : rho ^ 2 * ((2 * (rho ^ 2 - 1 / 4) / rho ^ 2) * (c2 ^ 2 + c3 ^ 2)) =
        2 * (rho ^ 2 - 1 / 4) * (c2 ^ 2 + c3 ^ 2) := by
      field_simp [hrho_ne]
    rw [hL] at hmul2
    nlinarith only [hmul2]
  have hcy_sq : (2 * rho * |cy|) ^ 2 ≤ c2 ^ 2 + c3 ^ 2 := by
    have hcy2 : cy ^ 2 = (c2 ^ 2 + c3 ^ 2) - cx ^ 2 := by linarith only [hc_norm_eq]
    have : (2 * rho * |cy|) ^ 2 = 4 * rho ^ 2 * cy ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs]; ring
    rw [this, hcy2]
    have hnn_c : 0 ≤ c2 ^ 2 + c3 ^ 2 := by positivity
    nlinarith only [hcx_sq, hnn_c]
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq (mul_nonneg (le_of_lt hrho_pos) hcx_nn)]
    exact Real.sqrt_le_sqrt (by linarith only [hcx_sq])
  · rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * rho * |cy|)]
    exact Real.sqrt_le_sqrt hcy_sq
/-- **Acute Three-Witness Carathéodory Theorem on `H₃(1/3)`**:
For every admissible body `K` (`Admissible K`) and every minimal-radius Plane-2 enclosing disk
`(c₂, c₃, ρ)` of `K` with `1 / 2 < ρ`, `K` possesses an `AcuteThreeWitnesses K c₂ c₃ ρ`
configuration. -/
theorem chebyshev_disk_nonempty_acute_three_witnesses {K : Set E} (hK : Admissible K)
    {c2 c3 rho : ℝ} (hcheb : IsPlane2ChebyshevDisk K c2 c3 rho) (hrho : 1 / 2 < rho) :
    Nonempty (AcuteThreeWitnesses K c2 c3 rho) := by
  have hrho_pos : 0 < rho := by linarith
  have hrho_ne : rho ≠ 0 := ne_of_gt hrho_pos
  have hrho2_gt : 1 / 4 < rho ^ 2 := by nlinarith
  have hrho2_le : rho ^ 2 ≤ 1 / 3 := chebyshev_disk_radius_sq_le_1_over_3 hK hcheb
  set cStar : ℝ := 1 / (2 * rho ^ 2) - 1
  have hc_lo : 1 / 2 ≤ cStar := by
    dsimp [cStar]
    rw [le_sub_iff_add_le, le_div_iff₀ (by positivity : 0 < 2 * rho ^ 2)]
    linarith
  have hc_hi : cStar < 1 := by
    dsimp [cStar]
    rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity : 0 < 2 * rho ^ 2)]
    linarith
  let f : E → ℝ := fun x => (x 2 - c2) ^ 2 + (x 3 - c3) ^ 2
  have hf_cont : Continuous f := by
    have hc : ∀ l : Fin 4, Continuous (fun x : E => x l) := fun l =>
      PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) l
    dsimp [f]; fun_prop
  let W : Set E := K ∩ {x : E | f x = rho ^ 2}
  have hW_comp : IsCompact W := hK.1.inter_right (isClosed_eq hf_cont continuous_const)
  obtain ⟨w_init, hw_initK, hw_init_f, hw_init_dot⟩ :=
    chebyshev_disk_exists_boundary_witness_dot_nonneg hK hcheb c2 c3
  have hW_ne : W.Nonempty := ⟨w_init, hw_initK, hw_init_f⟩
  let g0 : E → ℝ := fun x => (x 2 - c2) * c2 + (x 3 - c3) * c3
  have hg0_cont : Continuous g0 := by
    have hc : ∀ l : Fin 4, Continuous (fun x : E => x l) := fun l =>
      PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) l
    dsimp [g0]; fun_prop
  obtain ⟨w0, hw0W, hw0_max⟩ := hW_comp.exists_isMaxOn hW_ne hg0_cont.continuousOn
  have hg0_w0_nn : 0 ≤ g0 w0 :=
    le_trans hw_init_dot (isMaxOn_iff.mp hw0_max w_init ⟨hw_initK, hw_init_f⟩)
  obtain ⟨u2, hu2_def⟩ : ∃ u : ℝ, u = (w0 2 - c2) / rho := ⟨_, rfl⟩
  obtain ⟨u3, hu3_def⟩ : ∃ u : ℝ, u = (w0 3 - c3) / rho := ⟨_, rfl⟩
  have hw0_2 : w0 2 - c2 = rho * u2 := by rw [hu2_def]; field_simp [hrho_ne]
  have hw0_3 : w0 3 - c3 = rho * u3 := by rw [hu3_def]; field_simp [hrho_ne]
  have hu_unit : u2 ^ 2 + u3 ^ 2 = 1 := by
    have hf0 : (w0 2 - c2) ^ 2 + (w0 3 - c3) ^ 2 = rho ^ 2 := hw0W.2
    rw [hw0_2, hw0_3] at hf0
    have : rho ^ 2 * (u2 ^ 2 + u3 ^ 2 - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h1
    · exfalso; nlinarith
    · linarith
  let cx : ℝ := c2 * u2 + c3 * u3
  let cy : ℝ := -c2 * u3 + c3 * u2
  have hcx_nn : 0 ≤ cx := by
    have : g0 w0 = rho * cx := by
      dsimp [g0, cx]; rw [hw0_2, hw0_3]; ring
    rw [this] at hg0_w0_nn
    exact nonneg_of_mul_nonneg_right hg0_w0_nn hrho_pos
  have hc_norm_eq : cx ^ 2 + cy ^ 2 = c2 ^ 2 + c3 ^ 2 := by
    have : cx ^ 2 + cy ^ 2 = (c2 ^ 2 + c3 ^ 2) * (u2 ^ 2 + u3 ^ 2) := by
      dsimp [cx, cy]; ring
    rw [this, hu_unit, mul_one]
  obtain ⟨vx, hvx_def⟩ : ∃ f : E → ℝ, f = fun w => ((w 2 - c2) * u2 + (w 3 - c3) * u3) / rho :=
    ⟨_, rfl⟩
  obtain ⟨vy, hvy_def⟩ : ∃ f : E → ℝ, f = fun w => (-(w 2 - c2) * u3 + (w 3 - c3) * u2) / rho :=
    ⟨_, rfl⟩
  have hvx_cont : Continuous vx := by
    have hc : ∀ l : Fin 4, Continuous (fun x : E => x l) := fun l =>
      PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) l
    rw [hvx_def]; fun_prop
  have hvy_cont : Continuous vy := by
    have hc : ∀ l : Fin 4, Continuous (fun x : E => x l) := fun l =>
      PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) l
    rw [hvy_def]; fun_prop
  have hcoord_2 : ∀ w : E, w 2 - c2 = rho * (vx w * u2 - vy w * u3) := by
    intro w; rw [hvx_def, hvy_def]; dsimp only; field_simp [hrho_ne]
    calc w 2 - c2 = (w 2 - c2) * 1 := (mul_one _).symm
      _ = (w 2 - c2) * (u2 ^ 2 + u3 ^ 2) := by rw [hu_unit]
      _ = u2 * ((w 2 - c2) * u2 + (w 3 - c3) * u3) - u3 * (-((w 2 - c2) * u3) + (w 3 - c3) * u2) := by ring
      _ = _ := by ring
  have hcoord_3 : ∀ w : E, w 3 - c3 = rho * (vx w * u3 + vy w * u2) := by
    intro w; rw [hvx_def, hvy_def]; dsimp only; field_simp [hrho_ne]
    calc w 3 - c3 = (w 3 - c3) * 1 := (mul_one _).symm
      _ = (w 3 - c3) * (u2 ^ 2 + u3 ^ 2) := by rw [hu_unit]
      _ = u3 * ((w 2 - c2) * u2 + (w 3 - c3) * u3) + u2 * (-((w 2 - c2) * u3) + (w 3 - c3) * u2) := by ring
      _ = _ := by ring
  have hv_unit : ∀ w ∈ W, vx w ^ 2 + vy w ^ 2 = 1 := by
    intro w hw
    have hfw : (w 2 - c2) ^ 2 + (w 3 - c3) ^ 2 = rho ^ 2 := hw.2
    have hid : (w 2 - c2) ^ 2 + (w 3 - c3) ^ 2 = rho ^ 2 * (vx w ^ 2 + vy w ^ 2) := by
      rw [hcoord_2 w, hcoord_3 w]
      have : (rho * (vx w * u2 - vy w * u3)) ^ 2 + (rho * (vx w * u3 + vy w * u2)) ^ 2 =
          rho ^ 2 * (vx w ^ 2 + vy w ^ 2) * (u2 ^ 2 + u3 ^ 2) := by ring
      rw [this, hu_unit, mul_one]
    rw [hid] at hfw
    have : rho ^ 2 * (vx w ^ 2 + vy w ^ 2 - 1) = 0 := by linarith only [hfw]
    rcases mul_eq_zero.mp this with h0 | h1
    · exfalso; nlinarith only [hrho_pos, h0]
    · linarith only [h1]
  have hg0_eq : ∀ w : E, g0 w = rho * (vx w * cx + vy w * cy) := by
    intro w
    dsimp [g0, cx, cy]
    rw [hcoord_2 w, hcoord_3 w]
    ring
  have hw0_max_v : ∀ w ∈ W, vy w * cy ≤ (1 - vx w) * cx := by
    intro w hw
    have hle : g0 w ≤ g0 w0 := isMaxOn_iff.mp hw0_max w hw
    have hg0_0 : g0 w0 = rho * cx := by
      dsimp [g0, cx]; rw [hw0_2, hw0_3]; ring
    rw [hg0_eq w, hg0_0] at hle
    have : vx w * cx + vy w * cy ≤ cx := le_of_mul_le_mul_left hle hrho_pos
    linarith only [this]
  have hv_dot_ge : ∀ w ∈ W, ∀ w' ∈ W, -cStar ≤ vx w * vx w' + vy w * vy w' := by
    intro w hw w' hw'
    have hd : dist w w' ≤ 1 := hK.2.2.2.2 w hw.1 w' hw'.1
    have hdnn : 0 ≤ dist w w' := dist_nonneg
    have hd2 : dist w w' ^ 2 ≤ 1 := by nlinarith only [hd, hdnn]
    rw [dist_eq_norm_sub, norm_sq_eq_four] at hd2
    simp only [PiLp.sub_apply] at hd2
    have h0nn : 0 ≤ (w 0 - w' 0) ^ 2 := sq_nonneg _
    have h1nn : 0 ≤ (w 1 - w' 1) ^ 2 := sq_nonneg _
    have h23 : (w 2 - w' 2) ^ 2 + (w 3 - w' 3) ^ 2 ≤ 1 := by
      linarith only [hd2, h0nn, h1nn]
    have hexp : (w 2 - w' 2) ^ 2 + (w 3 - w' 3) ^ 2 =
        2 * rho ^ 2 * (1 - (vx w * vx w' + vy w * vy w')) := by
      have hs2 : w 2 - w' 2 = (w 2 - c2) - (w' 2 - c2) := by ring
      have hs3 : w 3 - w' 3 = (w 3 - c3) - (w' 3 - c3) := by ring
      rw [hs2, hs3, hcoord_2 w, hcoord_2 w', hcoord_3 w, hcoord_3 w']
      have : (rho * (vx w * u2 - vy w * u3) - rho * (vx w' * u2 - vy w' * u3)) ^ 2 +
          (rho * (vx w * u3 + vy w * u2) - rho * (vx w' * u3 + vy w' * u2)) ^ 2 =
          rho ^ 2 * ((vx w - vx w') ^ 2 + (vy w - vy w') ^ 2) * (u2 ^ 2 + u3 ^ 2) := by ring
      rw [this, hu_unit, mul_one]
      have hu1 := hv_unit w hw
      have hu2 := hv_unit w' hw'
      have hdiff : (vx w - vx w') ^ 2 + (vy w - vy w') ^ 2 =
          (vx w ^ 2 + vy w ^ 2) + (vx w' ^ 2 + vy w' ^ 2) -
            2 * (vx w * vx w' + vy w * vy w') := by ring
      rw [hdiff, hu1, hu2]
      ring
    rw [hexp] at h23
    dsimp [cStar]
    have hpos2 : 0 < 2 * rho ^ 2 := by positivity
    have : 1 - (vx w * vx w' + vy w * vy w') ≤ 1 / (2 * rho ^ 2) :=
      (le_div_iff₀' hpos2).mpr h23
    linarith only [this]
  have hvx_w0 : vx w0 = 1 ∧ vy w0 = 0 := by
    rw [hvx_def, hvy_def]; dsimp only; rw [hw0_2, hw0_3]
    constructor
    · field_simp [hrho_ne]; exact hu_unit
    · field_simp [hrho_ne]; ring
  have hvx_lo : ∀ w ∈ W, -cStar ≤ vx w := by
    intro w hw
    have h := hv_dot_ge w hw w0 hw0W
    rw [hvx_w0.1, hvx_w0.2] at h; linarith only [h]
  let δ : ℝ := Real.sqrt (1 - cStar ^ 2) / 2
  have h1mc2 : 0 < 1 - cStar ^ 2 := by nlinarith only [hc_lo, hc_hi]
  have hδ_pos : 0 < δ := div_pos (Real.sqrt_pos.mpr h1mc2) (by norm_num)
  have h2δ_sq : (2 * δ) ^ 2 = 1 - cStar ^ 2 := by
    have : 2 * δ = Real.sqrt (1 - cStar ^ 2) := by dsimp [δ]; ring
    rw [this, Real.sq_sqrt (le_of_lt h1mc2)]
  -- Upper semi-circle witness `w1 ∈ W ∩ {0 ≤ vy}` minimizing `vx`
  obtain ⟨wp, hwpK, hwp_f, hwp_dot⟩ :=
    chebyshev_disk_exists_boundary_witness_dot_nonneg hK hcheb
      (-δ * u2 - u3) (-δ * u3 + u2)
  have hwpW : wp ∈ W := ⟨hwpK, hwp_f⟩
  have hwp_vy_pos : 0 < vy wp := by
    have hdot_eq : (wp 2 - c2) * (-δ * u2 - u3) + (wp 3 - c3) * (-δ * u3 + u2) =
        rho * (-δ * vx wp + vy wp) := by
      rw [hcoord_2 wp, hcoord_3 wp]
      have : rho * (vx wp * u2 - vy wp * u3) * (-δ * u2 - u3) +
          rho * (vx wp * u3 + vy wp * u2) * (-δ * u3 + u2) =
          rho * (-δ * vx wp + vy wp) * (u2 ^ 2 + u3 ^ 2) := by ring
      rw [this, hu_unit, mul_one]
    rw [hdot_eq] at hwp_dot
    have hlin : 0 ≤ -δ * vx wp + vy wp := nonneg_of_mul_nonneg_right hwp_dot hrho_pos
    by_contra hle0
    push Not at hle0
    have hvx_nonpos : vx wp ≤ 0 := by nlinarith only [hlin, hle0, hδ_pos]
    have hvx_ge : -cStar ≤ vx wp := hvx_lo wp hwpW
    have hvx_sq : vx wp ^ 2 ≤ cStar ^ 2 := by nlinarith only [hvx_ge, hvx_nonpos, hc_lo]
    have hvy_sq : (2 * δ) ^ 2 ≤ vy wp ^ 2 := by
      have hu := hv_unit wp hwpW
      rw [h2δ_sq]; linarith only [hu, hvx_sq]
    have hvy_le : vy wp ≤ -2 * δ := by nlinarith only [hvy_sq, hle0, hδ_pos]
    nlinarith only [hlin, hvx_ge, hvy_le, hδ_pos, hc_hi]
  let Wp : Set E := W ∩ {w : E | 0 ≤ vy w}
  have hWp_comp : IsCompact Wp := hW_comp.inter_right (isClosed_le continuous_const hvy_cont)
  have hWp_ne : Wp.Nonempty := ⟨wp, hwpW, le_of_lt hwp_vy_pos⟩
  obtain ⟨w1, hw1Wp, hw1_min⟩ := hWp_comp.exists_isMinOn hWp_ne hvx_cont.continuousOn
  have hy1_pos : 0 < vy w1 := by
    have hy1_nn : 0 ≤ vy w1 := hw1Wp.2
    rcases eq_or_lt_of_le hy1_nn with heq | hlt
    · exfalso
      have h1u := hv_unit w1 hw1Wp.1
      rw [← heq] at h1u
      have hx1_ge : -cStar ≤ vx w1 := hvx_lo w1 hw1Wp.1
      have hx1_eq1 : vx w1 = 1 := by nlinarith only [h1u, hx1_ge, hc_hi]
      have hx_le : vx w1 ≤ vx wp := isMinOn_iff.mp hw1_min wp ⟨hwpW, le_of_lt hwp_vy_pos⟩
      have hwp_u := hv_unit wp hwpW
      nlinarith only [hx1_eq1, hx_le, hwp_u, hwp_vy_pos]
    · exact hlt
  -- Lower semi-circle witness `w2 ∈ W ∩ {vy ≤ 0}` minimizing `vx`
  obtain ⟨wm, hwmK, hwm_f, hwm_dot⟩ :=
    chebyshev_disk_exists_boundary_witness_dot_nonneg hK hcheb
      (-δ * u2 + u3) (-δ * u3 - u2)
  have hwmW : wm ∈ W := ⟨hwmK, hwm_f⟩
  have hwm_vy_neg : vy wm < 0 := by
    have hdot_eq : (wm 2 - c2) * (-δ * u2 + u3) + (wm 3 - c3) * (-δ * u3 - u2) =
        rho * (-δ * vx wm - vy wm) := by
      rw [hcoord_2 wm, hcoord_3 wm]
      have : rho * (vx wm * u2 - vy wm * u3) * (-δ * u2 + u3) +
          rho * (vx wm * u3 + vy wm * u2) * (-δ * u3 - u2) =
          rho * (-δ * vx wm - vy wm) * (u2 ^ 2 + u3 ^ 2) := by ring
      rw [this, hu_unit, mul_one]
    rw [hdot_eq] at hwm_dot
    have hlin : 0 ≤ -δ * vx wm - vy wm := nonneg_of_mul_nonneg_right hwm_dot hrho_pos
    by_contra hge0
    push Not at hge0
    have hvx_nonpos : vx wm ≤ 0 := by nlinarith only [hlin, hge0, hδ_pos]
    have hvx_ge : -cStar ≤ vx wm := hvx_lo wm hwmW
    have hvx_sq : vx wm ^ 2 ≤ cStar ^ 2 := by nlinarith only [hvx_ge, hvx_nonpos, hc_lo]
    have hvy_sq : (2 * δ) ^ 2 ≤ vy wm ^ 2 := by
      have hu := hv_unit wm hwmW
      rw [h2δ_sq]; linarith only [hu, hvx_sq]
    have hvy_ge : 2 * δ ≤ vy wm := by nlinarith only [hvy_sq, hge0, hδ_pos]
    nlinarith only [hlin, hvx_ge, hvy_ge, hδ_pos, hc_hi]
  let Wm : Set E := W ∩ {w : E | vy w ≤ 0}
  have hWm_comp : IsCompact Wm := hW_comp.inter_right (isClosed_le hvy_cont continuous_const)
  have hWm_ne : Wm.Nonempty := ⟨wm, hwmW, le_of_lt hwm_vy_neg⟩
  obtain ⟨w2, hw2Wm, hw2_min⟩ := hWm_comp.exists_isMinOn hWm_ne hvx_cont.continuousOn
  have hy2_neg : vy w2 < 0 := by
    have hy2_np : vy w2 ≤ 0 := hw2Wm.2
    rcases eq_or_lt_of_le hy2_np with heq | hlt
    · exfalso
      have h2u := hv_unit w2 hw2Wm.1
      rw [heq] at h2u
      have hx2_ge : -cStar ≤ vx w2 := hvx_lo w2 hw2Wm.1
      have hx2_eq1 : vx w2 = 1 := by nlinarith only [h2u, hx2_ge, hc_hi]
      have hx_le : vx w2 ≤ vx wm := isMinOn_iff.mp hw2_min wm ⟨hwmW, le_of_lt hwm_vy_neg⟩
      have hwm_u := hv_unit wm hwmW
      nlinarith only [hx2_eq1, hx_le, hwm_u, hwm_vy_neg]
    · exact hlt
  set x1 : ℝ := vx w1
  set y1 : ℝ := vy w1
  set x2 : ℝ := vx w2
  set y2 : ℝ := vy w2
  have hv1_u : x1 ^ 2 + y1 ^ 2 = 1 := hv_unit w1 hw1Wp.1
  have hv2_u : x2 ^ 2 + y2 ^ 2 = 1 := hv_unit w2 hw2Wm.1
  have hx1_lo : -cStar ≤ x1 := hvx_lo w1 hw1Wp.1
  have hx2_lo : -cStar ≤ x2 := hvx_lo w2 hw2Wm.1
  have h1px1 : 0 < 1 + x1 := by linarith only [hx1_lo, hc_hi]
  have h1px2 : 0 < 1 + x2 := by linarith only [hx2_lo, hc_hi]
  -- Half-angle ordering `t₂ ≤ t(w) ≤ t₁` across all `w ∈ W`
  have ht_bounds : ∀ w ∈ W,
      y2 / (1 + x2) ≤ vy w / (1 + vx w) ∧ vy w / (1 + vx w) ≤ y1 / (1 + x1) := by
    intro w hw
    have hw_lo := hvx_lo w hw
    have h1pw : 0 < 1 + vx w := by linarith only [hw_lo, hc_hi]
    have hwu := hv_unit w hw
    by_cases hvy : 0 ≤ vy w
    · have ht_nn : 0 ≤ vy w / (1 + vx w) := div_nonneg hvy (le_of_lt h1pw)
      have ht2_neg : y2 / (1 + x2) < 0 := div_neg_of_neg_of_pos hy2_neg h1px2
      refine ⟨le_trans (le_of_lt ht2_neg) ht_nn, ?_⟩
      have hx_le : x1 ≤ vx w := isMinOn_iff.mp hw1_min w ⟨hw, hvy⟩
      obtain ⟨h1t1, _, _⟩ := weierstrass_coords hv1_u h1px1
      obtain ⟨h1tw, _, _⟩ := weierstrass_coords hwu h1pw
      change 1 + (y1 / (1 + x1)) ^ 2 = 2 / (1 + x1) at h1t1
      change 1 + (vy w / (1 + vx w)) ^ 2 = 2 / (1 + vx w) at h1tw
      have hsq : (vy w / (1 + vx w)) ^ 2 ≤ (y1 / (1 + x1)) ^ 2 := by
        have hle_inv : 2 / (1 + vx w) ≤ 2 / (1 + x1) :=
          div_le_div_of_nonneg_left (by norm_num) h1px1 (by linarith only [hx_le])
        linarith only [h1t1, h1tw, hle_inv]
      have ht1_pos : 0 < y1 / (1 + x1) := div_pos hy1_pos h1px1
      nlinarith only [hsq, ht_nn, ht1_pos]
    · push Not at hvy
      have ht_neg : vy w / (1 + vx w) < 0 := div_neg_of_neg_of_pos hvy h1pw
      have ht1_pos : 0 < y1 / (1 + x1) := div_pos hy1_pos h1px1
      refine ⟨?_, le_of_lt (lt_trans ht_neg ht1_pos)⟩
      have hx_le : x2 ≤ vx w := isMinOn_iff.mp hw2_min w ⟨hw, le_of_lt hvy⟩
      obtain ⟨h1t2, _, _⟩ := weierstrass_coords hv2_u h1px2
      obtain ⟨h1tw, _, _⟩ := weierstrass_coords hwu h1pw
      change 1 + (y2 / (1 + x2)) ^ 2 = 2 / (1 + x2) at h1t2
      change 1 + (vy w / (1 + vx w)) ^ 2 = 2 / (1 + vx w) at h1tw
      have hsq : (vy w / (1 + vx w)) ^ 2 ≤ (y2 / (1 + x2)) ^ 2 := by
        have hle_inv : 2 / (1 + vx w) ≤ 2 / (1 + x2) :=
          div_le_div_of_nonneg_left (by norm_num) h1px2 (by linarith only [hx_le])
        linarith only [h1t2, h1tw, hle_inv]
      have ht2_neg : y2 / (1 + x2) < 0 := div_neg_of_neg_of_pos hy2_neg h1px2
      nlinarith only [hsq, ht_neg, ht2_neg]
  -- Cyclic determinant `0 ≤ x₁ y₂ - x₂ y₁` via No-Open-Halfplane
  have hdet12 : 0 ≤ x1 * y2 - x2 * y1 := by
    obtain ⟨wd, hwdK, hwd_f, hwd_dot⟩ :=
      chebyshev_disk_exists_boundary_witness_dot_nonneg hK hcheb
        ((y2 - y1) * u2 - (x1 - x2) * u3) ((y2 - y1) * u3 + (x1 - x2) * u2)
    have hwdW : wd ∈ W := ⟨hwdK, hwd_f⟩
    have hdot_eq :
        (wd 2 - c2) * ((y2 - y1) * u2 - (x1 - x2) * u3) +
          (wd 3 - c3) * ((y2 - y1) * u3 + (x1 - x2) * u2) =
        rho * ((y2 - y1) * vx wd + (x1 - x2) * vy wd) := by
      rw [hcoord_2 wd, hcoord_3 wd]
      have : rho * (vx wd * u2 - vy wd * u3) * ((y2 - y1) * u2 - (x1 - x2) * u3) +
          rho * (vx wd * u3 + vy wd * u2) * ((y2 - y1) * u3 + (x1 - x2) * u2) =
          rho * ((y2 - y1) * vx wd + (x1 - x2) * vy wd) * (u2 ^ 2 + u3 ^ 2) := by ring
      rw [this, hu_unit, mul_one]
    rw [hdot_eq] at hwd_dot
    have hlin : 0 ≤ (y2 - y1) * vx wd + (x1 - x2) * vy wd :=
      nonneg_of_mul_nonneg_right hwd_dot hrho_pos
    have htb := ht_bounds wd hwdW
    have hwd_lo := hvx_lo wd hwdW
    have hcyc := weierstrass_cyclic_det_nonneg hv1_u h1px1 hv2_u h1px2
      (hv_unit wd hwdW) (by linarith only [hwd_lo, hc_hi]) htb.1 htb.2
    linarith only [hlin, hcyc]
  have hdot12 : -cStar ≤ x1 * x2 + y1 * y2 := hv_dot_ge w1 hw1Wp.1 w2 hw2Wm.1
  obtain ⟨hx1_hi, hy1_ge⟩ :=
    acute_witness_upper_bound hc_lo hc_hi hv1_u hy1_pos hx1_lo hv2_u hy2_neg hx2_lo hdot12 hdet12
  obtain ⟨hx2_hi, hy2_ge_neg⟩ :=
    acute_witness_upper_bound hc_lo hc_hi
      (show x2 ^ 2 + (-y2) ^ 2 = 1 by rw [neg_sq]; exact hv2_u)
      (neg_pos.mpr hy2_neg) hx2_lo
      (show x1 ^ 2 + (-y1) ^ 2 = 1 by rw [neg_sq]; exact hv1_u)
      (neg_neg_of_pos hy1_pos) hx1_lo
      (show -cStar ≤ x2 * x1 + (-y2) * (-y1) by
        linarith only [hdot12])
      (show 0 ≤ x2 * (-y1) - x1 * (-y2) by
        rw [mul_neg, mul_neg, sub_neg_eq_add, neg_add_eq_sub]; exact hdet12)
  -- Explicit convex combination `(c₂, c₃) ∈ conv{π₂(w₀), π₂(w₁), π₂(w₂)}`
  obtain ⟨D, hD_def⟩ : ∃ v : ℝ, v = y1 - y2 + (x1 * y2 - x2 * y1) := ⟨_, rfl⟩
  have hD_pos : 0 < D := by
    rw [hD_def]; exact add_pos_of_pos_of_nonneg (sub_pos.mpr (lt_trans hy2_neg hy1_pos)) hdet12
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  obtain ⟨lam0, hlam0_def⟩ : ∃ v : ℝ, v = (x1 * y2 - x2 * y1) / D := ⟨_, rfl⟩
  obtain ⟨lam1, hlam1_def⟩ : ∃ v : ℝ, v = (-y2) / D := ⟨_, rfl⟩
  obtain ⟨lam2, hlam2_def⟩ : ∃ v : ℝ, v = y1 / D := ⟨_, rfl⟩
  have hlam_nn : 0 ≤ lam0 ∧ 0 ≤ lam1 ∧ 0 ≤ lam2 := by
    rw [hlam0_def, hlam1_def, hlam2_def]
    exact ⟨div_nonneg hdet12 (le_of_lt hD_pos),
     div_nonneg (neg_nonneg.mpr (le_of_lt hy2_neg)) (le_of_lt hD_pos),
     div_nonneg (le_of_lt hy1_pos) (le_of_lt hD_pos)⟩
  have hlam_sum : lam0 + lam1 + lam2 = 1 := by
    rw [hlam0_def, hlam1_def, hlam2_def]
    have : (x1 * y2 - x2 * y1) / D + (-y2) / D + y1 / D =
        (y1 - y2 + (x1 * y2 - x2 * y1)) / D := by ring
    rw [this, ← hD_def, div_self hD_ne]
  have hlam_vx : lam0 * 1 + lam1 * x1 + lam2 * x2 = 0 := by
    rw [hlam0_def, hlam1_def, hlam2_def]
    have : (x1 * y2 - x2 * y1) / D * 1 + (-y2) / D * x1 + y1 / D * x2 =
        ((x1 * y2 - x2 * y1) + (-y2) * x1 + y1 * x2) / D := by ring
    rw [this]
    have hz : (x1 * y2 - x2 * y1) + (-y2) * x1 + y1 * x2 = 0 := by ring
    rw [hz, zero_div]
  have hlam_vy : lam0 * 0 + lam1 * y1 + lam2 * y2 = 0 := by
    rw [hlam0_def, hlam1_def, hlam2_def]
    have : (x1 * y2 - x2 * y1) / D * 0 + (-y2) / D * y1 + y1 / D * y2 =
        ((-y2) * y1 + y1 * y2) / D := by ring
    rw [this]
    have hz : (-y2) * y1 + y1 * y2 = 0 := by ring
    rw [hz, zero_div]
  have hw1_c2 : w1 2 - c2 = rho * (x1 * u2 - y1 * u3) := hcoord_2 w1
  have hw1_c3 : w1 3 - c3 = rho * (x1 * u3 + y1 * u2) := hcoord_3 w1
  have hw2_c2 : w2 2 - c2 = rho * (x2 * u2 - y2 * u3) := hcoord_2 w2
  have hw2_c3 : w2 3 - c3 = rho * (x2 * u3 + y2 * u2) := hcoord_3 w2
  have hconv_c2 : lam0 * w0 2 + lam1 * w1 2 + lam2 * w2 2 = c2 := by
    have h0 : w0 2 = rho * u2 + c2 := sub_eq_iff_eq_add.mp hw0_2
    have h1 : w1 2 = rho * (x1 * u2 - y1 * u3) + c2 := sub_eq_iff_eq_add.mp hw1_c2
    have h2 : w2 2 = rho * (x2 * u2 - y2 * u3) + c2 := sub_eq_iff_eq_add.mp hw2_c2
    rw [h0, h1, h2]
    have : lam0 * (rho * u2 + c2) + lam1 * (rho * (x1 * u2 - y1 * u3) + c2) +
        lam2 * (rho * (x2 * u2 - y2 * u3) + c2) =
        (lam0 + lam1 + lam2) * c2 + rho * u2 * (lam0 * 1 + lam1 * x1 + lam2 * x2) -
          rho * u3 * (lam0 * 0 + lam1 * y1 + lam2 * y2) := by ring
    rw [this, hlam_sum, hlam_vx, hlam_vy]; ring
  have hconv_c3 : lam0 * w0 3 + lam1 * w1 3 + lam2 * w2 3 = c3 := by
    have h0 : w0 3 = rho * u3 + c3 := sub_eq_iff_eq_add.mp hw0_3
    have h1 : w1 3 = rho * (x1 * u3 + y1 * u2) + c3 := sub_eq_iff_eq_add.mp hw1_c3
    have h2 : w2 3 = rho * (x2 * u3 + y2 * u2) + c3 := sub_eq_iff_eq_add.mp hw2_c3
    rw [h0, h1, h2]
    have : lam0 * (rho * u3 + c3) + lam1 * (rho * (x1 * u3 + y1 * u2) + c3) +
        lam2 * (rho * (x2 * u3 + y2 * u2) + c3) =
        (lam0 + lam1 + lam2) * c3 + rho * u3 * (lam0 * 1 + lam1 * x1 + lam2 * x2) +
          rho * u2 * (lam0 * 0 + lam1 * y1 + lam2 * y2) := by ring
    rw [this, hlam_sum, hlam_vx, hlam_vy]; ring
  -- Sharp alignment bounds on `cx` and `cy` from `hw0_max_v`
  have hw1_max_xy : y1 * cy ≤ (1 - x1) * cx := hw0_max_v w1 hw1Wp.1
  have hw2_max_xy : y2 * cy ≤ (1 - x2) * cx := hw0_max_v w2 hw2Wm.1
  obtain ⟨hcx_lower, hcy_upper⟩ :=
    acute_alignment_bounds hrho hu_unit hcx_nn
      hv1_u hy1_pos hx1_lo hx1_hi hv2_u hy2_neg hx2_lo hx2_hi
      hw1_max_xy hw2_max_xy
  exact ⟨{
    u2 := u2, u3 := u3, w0 := w0, w1 := w1, w2 := w2,
    x1 := x1, y1 := y1, x2 := x2, y2 := y2,
    lam0 := lam0, lam1 := lam1, lam2 := lam2,
    hu_unit := hu_unit,
    hw0_mem := hw0W.1, hw1_mem := hw1Wp.1.1, hw2_mem := hw2Wm.1.1,
    hw0_coords := ⟨hw0_2, hw0_3⟩,
    hw1_coords := ⟨hw1_c2, hw1_c3⟩,
    hw2_coords := ⟨hw2_c2, hw2_c3⟩,
    hv1_unit := hv1_u, hv2_unit := hv2_u,
    hy1_pos := hy1_pos, hy2_neg := hy2_neg,
    hx1_lo := hx1_lo, hx1_hi := hx1_hi,
    hx2_lo := hx2_lo, hx2_hi := hx2_hi,
    hy1_ge := hy1_ge, hy2_le := by linarith only [hy2_ge_neg],
    hdot12 := hdot12, hdet12 := hdet12,
    hlam_nonneg := hlam_nn, hlam_sum := hlam_sum,
    hconv_c2 := hconv_c2, hconv_c3 := hconv_c3,
    hcx_nonneg := hcx_nn, hcx_lower := hcx_lower, hcy_upper := hcy_upper
  }⟩

/-! ## Part III: Sharp Acute Plane-2 Chebyshev–Jung Inequality -/

/-- **Acute Plane-2 Chebyshev–Jung Inequality on `H₃(1/3)`**:
Every minimal-radius Plane-2 enclosing disk `(c₂, c₃, ρ)` of an admissible body `K ⊆ H₃(1/3)`
with `1 / 2 ≤ ρ` satisfies
$$\sqrt{c_2^2 + c_3^2} + \sqrt{\rho^2 - \frac{1}{4}} \le \frac{1}{2\sqrt{3}}.$$ -/
theorem acute_chebyshev_jung_le {K : Set E} (hK : Admissible K)
    {c2 c3 rho : ℝ} (hcheb : IsPlane2ChebyshevDisk K c2 c3 rho) (hrho : 1 / 2 ≤ rho) :
    Real.sqrt (c2 ^ 2 + c3 ^ 2) + Real.sqrt (rho ^ 2 - 1 / 4) ≤ 1 / (2 * Real.sqrt 3) := by
  have hpyth := chebyshev_disk_pythagorean_le hK hcheb
  have hinv_sq : (1 / (2 * Real.sqrt 3) : ℝ) ^ 2 = 1 / 12 := by
    rw [div_pow, mul_pow, root_three_sq]; norm_num
  have hinv_nn : (0 : ℝ) ≤ 1 / (2 * Real.sqrt 3) := by positivity
  rcases eq_or_lt_of_le hrho with rfl | hgt
  · have hz : ((1 / 2 : ℝ) ^ 2 - 1 / 4 : ℝ) = 0 := by norm_num
    rw [hz, Real.sqrt_zero, add_zero]
    have hc_le : c2 ^ 2 + c3 ^ 2 ≤ (1 / (2 * Real.sqrt 3) : ℝ) ^ 2 := by
      rw [hinv_sq]; linarith
    rw [← Real.sqrt_sq hinv_nn]
    exact Real.sqrt_le_sqrt hc_le
  · obtain ⟨W⟩ := chebyshev_disk_nonempty_acute_three_witnesses hK hcheb hgt
    have hnw0 : ‖W.w0‖ ^ 2 ≤ 1 / 3 := hK.2.2.1 W.w0 W.hw0_mem
    rw [norm_sq_eq_four] at hnw0
    have hw0_23 : W.w0 2 ^ 2 + W.w0 3 ^ 2 ≤ 1 / 3 := by
      nlinarith [sq_nonneg (W.w0 0), sq_nonneg (W.w0 1)]
    have hw2 : W.w0 2 = c2 + rho * W.u2 := by linarith [W.hw0_coords.1]
    have hw3 : W.w0 3 = c3 + rho * W.u3 := by linarith [W.hw0_coords.2]
    have hexp : W.w0 2 ^ 2 + W.w0 3 ^ 2 =
        (c2 ^ 2 + c3 ^ 2) + rho ^ 2 + 2 * (rho * (c2 * W.u2 + c3 * W.u3)) := by
      rw [hw2, hw3]
      have : (c2 + rho * W.u2) ^ 2 + (c3 + rho * W.u3) ^ 2 =
          (c2 ^ 2 + c3 ^ 2) + rho ^ 2 * (W.u2 ^ 2 + W.u3 ^ 2) +
            2 * (rho * (c2 * W.u2 + c3 * W.u3)) := by ring
      rw [this, W.hu_unit, mul_one]
    set rc : ℝ := Real.sqrt (c2 ^ 2 + c3 ^ 2)
    set dr : ℝ := Real.sqrt (rho ^ 2 - 1 / 4)
    have hrc_sq : rc ^ 2 = c2 ^ 2 + c3 ^ 2 := Real.sq_sqrt (by positivity)
    have hdr_sq : dr ^ 2 = rho ^ 2 - 1 / 4 := Real.sq_sqrt (by nlinarith)
    have hsum_sq : (rc + dr) ^ 2 ≤ (1 / (2 * Real.sqrt 3) : ℝ) ^ 2 := by
      rw [hinv_sq]
      have hlow : rc * dr ≤ rho * (c2 * W.u2 + c3 * W.u3) := W.hcx_lower
      nlinarith [hw0_23, hexp, hrc_sq, hdr_sq, hlow]
    have hsum_nn : 0 ≤ rc + dr := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith

/-- Squared-radius form of `acute_chebyshev_jung_le`: whenever `1 / 2 ≤ ρ`,
`ρ² ≤ 1 / 4 + (1 / (2 √3) - √(c₂² + c₃²))²`. -/
theorem acute_chebyshev_rho_sq_le {K : Set E} (hK : Admissible K)
    {c2 c3 rho : ℝ} (hcheb : IsPlane2ChebyshevDisk K c2 c3 rho) (hrho : 1 / 2 ≤ rho) :
    rho ^ 2 ≤ 1 / 4 + (1 / (2 * Real.sqrt 3) - Real.sqrt (c2 ^ 2 + c3 ^ 2)) ^ 2 := by
  have hj := acute_chebyshev_jung_le hK hcheb hrho
  have hdr_nn : 0 ≤ Real.sqrt (rho ^ 2 - 1 / 4) := Real.sqrt_nonneg _
  have hdr_le : Real.sqrt (rho ^ 2 - 1 / 4) ≤
      1 / (2 * Real.sqrt 3) - Real.sqrt (c2 ^ 2 + c3 ^ 2) := by linarith
  have hdr_sq : Real.sqrt (rho ^ 2 - 1 / 4) ^ 2 = rho ^ 2 - 1 / 4 :=
    Real.sq_sqrt (by nlinarith)
  nlinarith

end

end TruthMines.BorsukLowDimension.AcuteChebyshevCore
