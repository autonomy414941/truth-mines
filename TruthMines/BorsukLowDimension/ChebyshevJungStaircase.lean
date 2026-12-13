import TruthMines.BorsukLowDimension.ChebyshevJungStaircaseCertificate
import TruthMines.BorsukLowDimension.SimplePolytopeCert
import TruthMines.BorsukLowDimension.EquilateralCylinderFiveCover
import TruthMines.BorsukLowDimension.ThreeContactCellBounds

/-!
# Plane-2 Chebyshev Disk Pythagorean Law and Four-Step Near-Centered Staircase on `H₃(1/3)`

For every admissible diameter-one body `K ⊆ H₃(1/3)` (`Admissible K`), this module proves:

1. **Plane-2 Chebyshev Minimal-Enclosing-Disk Existence & Pythagorean Law**:
   - `admissible_exists_plane2_chebyshev_disk`: `K` admits a minimal-radius Plane-2 enclosing
     disk `(c₂, c₃, ρ)` (`IsPlane2ChebyshevDisk K c₂ c₃ ρ`).
   - `chebyshev_disk_center_le_radius` and `chebyshev_disk_pythagorean_le`: every Plane-2
     Chebyshev disk of `K` satisfies `c₂² + c₃² ≤ ρ²` and **`c₂² + c₃² + ρ² ≤ 1 / 3`**
     (hence `c₂² + c₃² ≤ 1 / 6`, bounding `‖c_V‖ ≤ 1 / √6` across all admissible bodies).
2. **Four-Step Near-Centered Chebyshev-Jung Five-Cover Staircase (`d ≤ 999 / 1000 < 1`)**:
   - `equilateral_cylinder_89_200_five_cover`: upgrades the centered Plane-2 cylinder cover
     from `r₀ = 43 / 100` (`0.430`) to `r₀ = 89 / 200` (`0.445`).
   - `pythagorean_chebyshev_7_40_five_cover`: covers `‖c_V‖ ≥ 7 / 40` (`0.175`) under the
     Pythagorean law `c₂² + c₃² + ρ² ≤ 1 / 3` (tightening `6 / 25 = 0.240` down to `7 / 40 = 0.175`
     with no extra hypothesis on `ρ`).
   - `diametral_chebyshev_11_100_five_cover`: covers the diametral half-disk regime `ρ ≤ 1 / 2`
     down to `‖c_V‖ ≥ 11 / 100` (`0.110`).
   - `intermediate_chebyshev_3_50_five_cover`: covers `ρ ≤ 47 / 100` down to `‖c_V‖ ≥ 3 / 50` (`0.060`).
   - `admissible_chebyshev_phase_five_cover`: unified phase-diagram theorem on `Admissible K`.
-/

set_option autoImplicit false

namespace TruthMines.BorsukLowDimension.ChebyshevJungStaircase

open Set
open DoubleTriangleSectors (contact)
open ThreeContactAdaptiveFrames (Admissible)
open TruthMines.QuaternionRotation (mk4 mk4_0 mk4_1 mk4_2 mk4_3 norm_sq_eq_four)
open TruthMines.BorsukLowDimension.SimplePolytopeCert

private abbrev E := EuclideanSpace ℝ (Fin 4)

noncomputable section

private lemma root_three_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

/-! ## Part I: Plane-2 Chebyshev Disk Existence and Pythagorean Law -/

/-- `(c₂, c₃, ρ)` is a Plane-2 enclosing disk of `K ⊆ ℝ⁴`. -/
def IsPlane2EnclosingDisk (K : Set E) (c2 c3 rho : ℝ) : Prop :=
  0 ≤ rho ∧ ∀ x ∈ K, (x 2 - c2) ^ 2 + (x 3 - c3) ^ 2 ≤ rho ^ 2

/-- `(c₂, c₃, ρ)` is a minimal-radius (Chebyshev) Plane-2 enclosing disk of `K ⊆ ℝ⁴`. -/
def IsPlane2ChebyshevDisk (K : Set E) (c2 c3 rho : ℝ) : Prop :=
  IsPlane2EnclosingDisk K c2 c3 rho ∧
    ∀ c2' c3' rho' : ℝ, IsPlane2EnclosingDisk K c2' c3' rho' → rho ≤ rho'

/-- Because `contact false 0 ∈ K` has Plane-2 coordinates `(0, 0)`, every Plane-2 enclosing disk
of an admissible body `K` satisfies `c₂² + c₃² ≤ ρ²`. -/
theorem chebyshev_disk_center_le_radius {K : Set E} (hK : Admissible K)
    {c2 c3 rho : ℝ} (hdisk : IsPlane2EnclosingDisk K c2 c3 rho) :
    c2 ^ 2 + c3 ^ 2 ≤ rho ^ 2 := by
  have h0 : contact false 0 ∈ K := hK.2.2.2.1 0
  have hle := hdisk.2 (contact false 0) h0
  have hc2 : (contact false 0) 2 = 0 := by simp [contact]
  have hc3 : (contact false 0) 3 = 0 := by simp [contact]
  rw [hc2, hc3] at hle
  linarith

/-- Origin disk `(0, 0, 1 / √3)` encloses the Plane-2 projection of every admissible body `K`. -/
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
/-- **Pythagorean Chebyshev Law on `H₃(1/3)`**:
Every minimal-radius Plane-2 enclosing disk `(c₂, c₃, ρ)` of an admissible body `K` satisfies
`c₂² + c₃² + ρ² ≤ 1 / 3`. -/
theorem chebyshev_disk_pythagorean_le {K : Set E} (hK : Admissible K)
    {c2 c3 rho : ℝ} (hcheb : IsPlane2ChebyshevDisk K c2 c3 rho) :
    c2 ^ 2 + c3 ^ 2 + rho ^ 2 ≤ 1 / 3 := by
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
  by_cases hc0 : c2 ^ 2 + c3 ^ 2 ≤ 0
  · have hc2_zero : c2 = 0 := by nlinarith [sq_nonneg c2, sq_nonneg c3]
    have hc3_zero : c3 = 0 := by nlinarith [sq_nonneg c2, sq_nonneg c3]
    have hn0 : ‖x0‖ ^ 2 ≤ 1 / 3 := hK.2.2.1 x0 hx0K
    rw [norm_sq_eq_four] at hn0
    have hfx0 : f x0 = x0 2 ^ 2 + x0 3 ^ 2 := by dsimp [f]; rw [hc2_zero, hc3_zero]; ring
    nlinarith [sq_nonneg (x0 0), sq_nonneg (x0 1)]
  · push Not at hc0
    have hrho_pos : 0 < rho ^ 2 := lt_of_lt_of_le hc0 (chebyshev_disk_center_le_radius hK hcheb.1)
    have hrho_top : rho ≤ 1 / Real.sqrt 3 := hcheb.2 0 0 _ (admissible_zero_enclosing_disk hK)
    have hrho_le_third : rho ^ 2 ≤ 1 / 3 := by
      have := mul_le_mul hrho_top hrho_top hcheb.1.1 (by positivity)
      have hs : (1 / Real.sqrt 3 : ℝ) ^ 2 = 1 / 3 := by rw [div_pow, one_pow, root_three_sq]
      nlinarith
    have hc_le_one : c2 ^ 2 + c3 ^ 2 ≤ 1 := by
      linarith [chebyshev_disk_center_le_radius hK hcheb.1]
    let g : E → ℝ := fun x => (x 2 - c2) * c2 + (x 3 - c3) * c3
    have hg_cont : Continuous g := by
      have hc : ∀ l : Fin 4, Continuous (fun x : E => x l) := fun l =>
        PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) l
      dsimp [g]; fun_prop
    have hg_ub : ∀ x ∈ K, g x ≤ 2 := by
      intro x hx
      have hn : ‖x‖ ^ 2 ≤ 1 / 3 := hK.2.2.1 x hx
      rw [norm_sq_eq_four] at hn
      have hx23 : x 2 ^ 2 + x 3 ^ 2 ≤ 1 := by
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      dsimp [g]
      nlinarith [sq_nonneg (x 2 - c2), sq_nonneg (x 3 - c3), sq_nonneg c2, sq_nonneg c3]
    let M : Set E := K ∩ {x : E | f x = rho ^ 2}
    have hM_comp : IsCompact M :=
      hK.1.inter_right (isClosed_eq hf_cont continuous_const)
    have hM_ne : M.Nonempty := ⟨x0, hx0K, hR2_eq⟩
    have hex_nonneg : ∃ x ∈ M, 0 ≤ g x := by
      by_contra hno
      push Not at hno
      obtain ⟨xm, hxmM, hxm_max⟩ := hM_comp.exists_isMaxOn hM_ne hg_cont.continuousOn
      have hgxm_neg : g xm < 0 := hno xm hxmM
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
        · refine ⟨rho ^ 2 - 1, by linarith, fun x hx => (hK'ne ⟨x, hx⟩).elim⟩
      obtain ⟨R1, hR1_lt, hR1_ub⟩ := hex_R1
      let t : ℝ := min (1 / 2) (min (δ / (c2 ^ 2 + c3 ^ 2)) ((rho ^ 2 - R1) / 10))
      have ht_pos : 0 < t := by
        dsimp [t]
        refine lt_min (by norm_num) (lt_min (div_pos hδ_pos hc0) (by linarith))
      have ht_half : t ≤ 1 / 2 := min_le_left _ _
      have ht_δ : t * (c2 ^ 2 + c3 ^ 2) ≤ δ := by
        have hle : t ≤ δ / (c2 ^ 2 + c3 ^ 2) := le_trans (min_le_right _ _) (min_le_left _ _)
        exact (le_div_iff₀ hc0).mp hle
      have ht_R1 : 10 * t ≤ rho ^ 2 - R1 := by
        have hle : t ≤ (rho ^ 2 - R1) / 10 := le_trans (min_le_right _ _) (min_le_right _ _)
        linarith
      let B2 : ℝ := max 0 (max (rho ^ 2 - t * δ) (R1 + 5 * t))
      have hB2_nn : 0 ≤ B2 := le_max_left _ _
      have hB2_lt : B2 < rho ^ 2 := by
        dsimp [B2]
        refine max_lt hrho_pos (max_lt ?_ ?_)
        · nlinarith
        · linarith
      have hpt_le : ∀ x ∈ K,
          (x 2 - (1 - t) * c2) ^ 2 + (x 3 - (1 - t) * c3) ^ 2 ≤ B2 := by
        intro x hxK
        have hid : (x 2 - (1 - t) * c2) ^ 2 + (x 3 - (1 - t) * c3) ^ 2 =
            f x + 2 * t * g x + t ^ 2 * (c2 ^ 2 + c3 ^ 2) := by
          dsimp [f, g]; ring
        rw [hid]
        by_cases hgx : -δ ≤ g x
        · have hfx_R1 : f x ≤ R1 := hR1_ub x ⟨hxK, hgx⟩
          have hgx_2 : g x ≤ 2 := hg_ub x hxK
          have hstep : f x + 2 * t * g x + t ^ 2 * (c2 ^ 2 + c3 ^ 2) ≤ R1 + 5 * t := by
            nlinarith
          exact le_trans hstep (le_trans (le_max_right _ _) (le_max_right _ _))
        · push Not at hgx
          have hfx_rho : f x ≤ rho ^ 2 := hcheb.1.2 x hxK
          have hstep : f x + 2 * t * g x + t ^ 2 * (c2 ^ 2 + c3 ^ 2) ≤ rho ^ 2 - t * δ := by
            nlinarith
          exact le_trans hstep (le_trans (le_max_left _ _) (le_max_right _ _))
      have hdisk_t : IsPlane2EnclosingDisk K ((1 - t) * c2) ((1 - t) * c3) (Real.sqrt B2) := by
        refine ⟨Real.sqrt_nonneg _, fun x hx => ?_⟩
        rw [Real.sq_sqrt hB2_nn]
        exact hpt_le x hx
      have hmin_t : rho ≤ Real.sqrt B2 := hcheb.2 _ _ _ hdisk_t
      have hsq_ge : rho ^ 2 ≤ B2 := by
        have := mul_le_mul hmin_t hmin_t hcheb.1.1 (Real.sqrt_nonneg _)
        nlinarith [Real.sq_sqrt hB2_nn]
      linarith
    obtain ⟨xw, ⟨hxwK, hfxw⟩, hgxw⟩ := hex_nonneg
    have hfxw_eq : f xw = rho ^ 2 := hfxw
    have hnw : ‖xw‖ ^ 2 ≤ 1 / 3 := hK.2.2.1 xw hxwK
    rw [norm_sq_eq_four] at hnw
    have hpyth : xw 2 ^ 2 + xw 3 ^ 2 = c2 ^ 2 + c3 ^ 2 + f xw + 2 * g xw := by
      dsimp [f, g]; ring
    nlinarith [sq_nonneg (xw 0), sq_nonneg (xw 1), hfxw_eq]

/-- Every Plane-2 Chebyshev center `(c₂, c₃)` of an admissible body `K` satisfies
`c₂² + c₃² ≤ 1 / 6` (`‖c_V‖ ≤ 1 / √6`). -/
theorem chebyshev_disk_center_norm_sq_le_1_over_6 {K : Set E} (hK : Admissible K)
    {c2 c3 rho : ℝ} (hcheb : IsPlane2ChebyshevDisk K c2 c3 rho) :
    c2 ^ 2 + c3 ^ 2 ≤ 1 / 6 := by
  have h1 := chebyshev_disk_center_le_radius hK hcheb.1
  have h2 := chebyshev_disk_pythagorean_le hK hcheb
  linarith

/-- Every admissible body `K` admits a minimal-radius Plane-2 enclosing disk
(`IsPlane2ChebyshevDisk K c₂ c₃ ρ`). -/
theorem admissible_exists_plane2_chebyshev_disk {K : Set E} (hK : Admissible K) :
    ∃ c2 c3 rho : ℝ, IsPlane2ChebyshevDisk K c2 c3 rho := by
  have hKne : K.Nonempty := ⟨contact false 0, hK.2.2.2.1 0⟩
  have hex_max : ∀ c : ℝ × ℝ,
      ∃ x ∈ K, IsMaxOn (fun y : E => (y 2 - c.1) ^ 2 + (y 3 - c.2) ^ 2) K x := by
    intro c
    have hc : ∀ l : Fin 4, Continuous (fun x : E => x l) := fun l =>
      PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) l
    have hfc : Continuous (fun y : E => (y 2 - c.1) ^ 2 + (y 3 - c.2) ^ 2) := by fun_prop
    exact hK.1.exists_isMaxOn hKne hfc.continuousOn
  let radSq : ℝ × ℝ → ℝ := fun c =>
    let x := (hex_max c).choose
    (x 2 - c.1) ^ 2 + (x 3 - c.2) ^ 2
  have hradSq_ge : ∀ (c : ℝ × ℝ) {x : E}, x ∈ K →
      (x 2 - c.1) ^ 2 + (x 3 - c.2) ^ 2 ≤ radSq c := by
    intro c x hx
    exact isMaxOn_iff.mp (hex_max c).choose_spec.2 x hx
  have hradSq_att : ∀ c : ℝ × ℝ,
      ∃ x ∈ K, (x 2 - c.1) ^ 2 + (x 3 - c.2) ^ 2 = radSq c :=
    fun c => ⟨(hex_max c).choose, (hex_max c).choose_spec.1, rfl⟩
  have hradSq_nn : ∀ c : ℝ × ℝ, 0 ≤ radSq c := by
    intro c
    obtain ⟨x, _, hx⟩ := hradSq_att c
    rw [← hx]; positivity
  let B : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
  have hB_comp : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have hB_ne : B.Nonempty := ⟨(0, 0), ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hK_abs : ∀ x ∈ K, |x 2| ≤ 1 ∧ |x 3| ≤ 1 := by
    intro x hx
    have hn : ‖x‖ ^ 2 ≤ 1 / 3 := hK.2.2.1 x hx
    rw [norm_sq_eq_four] at hn
    have h2 : x 2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 3)]
    have h3 : x 3 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    exact ⟨abs_le.mpr ⟨by nlinarith, by nlinarith⟩, abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩
  have hlip : ∀ c ∈ B, ∀ c' ∈ B, radSq c - radSq c' ≤ 8 * dist c c' := by
    intro c hcB c' hc'B
    obtain ⟨x, hxK, hxeq⟩ := hradSq_att c
    have hle' := hradSq_ge c' hxK
    obtain ⟨hx2, hx3⟩ := hK_abs x hxK
    have hc1 : |c.1| ≤ 1 := abs_le.mpr hcB.1
    have hc2 : |c.2| ≤ 1 := abs_le.mpr hcB.2
    have hc1' : |c'.1| ≤ 1 := abs_le.mpr hc'B.1
    have hc2' : |c'.2| ≤ 1 := abs_le.mpr hc'B.2
    have hd1 : |c.1 - c'.1| ≤ dist c c' := by
      rw [Prod.dist_eq]; exact le_max_left (dist c.1 c'.1) (dist c.2 c'.2)
    have hd2 : |c.2 - c'.2| ≤ dist c c' := by
      rw [Prod.dist_eq]; exact le_max_right (dist c.1 c'.1) (dist c.2 c'.2)
    have hdiff : ((x 2 - c.1) ^ 2 + (x 3 - c.2) ^ 2) - ((x 2 - c'.1) ^ 2 + (x 3 - c'.2) ^ 2) =
        (c'.1 - c.1) * (2 * x 2 - c.1 - c'.1) + (c'.2 - c.2) * (2 * x 3 - c.2 - c'.2) := by
      ring
    have hb1 : |2 * x 2 - c.1 - c'.1| ≤ 4 := by
      rw [abs_le] at hx2 hc1 hc1' ⊢; constructor <;> linarith
    have hb2 : |2 * x 3 - c.2 - c'.2| ≤ 4 := by
      rw [abs_le] at hx3 hc2 hc2' ⊢; constructor <;> linarith
    have hm1 : (c'.1 - c.1) * (2 * x 2 - c.1 - c'.1) ≤ 4 * |c.1 - c'.1| := by
      have h := le_abs_self ((c'.1 - c.1) * (2 * x 2 - c.1 - c'.1))
      rw [abs_mul, abs_sub_comm] at h
      nlinarith [abs_nonneg (c.1 - c'.1)]
    have hm2 : (c'.2 - c.2) * (2 * x 3 - c.2 - c'.2) ≤ 4 * |c.2 - c'.2| := by
      have h := le_abs_self ((c'.2 - c.2) * (2 * x 3 - c.2 - c'.2))
      rw [abs_mul, abs_sub_comm] at h
      nlinarith [abs_nonneg (c.2 - c'.2)]
    linarith
  have hcontB : ContinuousOn radSq B := by
    rw [Metric.continuousOn_iff]
    intro c hcB ε hε
    refine ⟨ε / 9, by positivity, fun c' hc'B hd => ?_⟩
    rw [Real.dist_eq, abs_lt]
    have h1 := hlip c hcB c' hc'B
    have h2 := hlip c' hc'B c hcB
    rw [dist_comm c c'] at h1
    constructor <;> linarith
  obtain ⟨c0, hc0B, hc0_min⟩ := hB_comp.exists_isMinOn hB_ne hcontB
  have h0_in_B : ((0 : ℝ), (0 : ℝ)) ∈ B :=
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hrad0_le : radSq (0, 0) ≤ 1 / 3 := by
    obtain ⟨x, hxK, hxeq⟩ := hradSq_att (0, 0)
    have hn : ‖x‖ ^ 2 ≤ 1 / 3 := hK.2.2.1 x hxK
    rw [norm_sq_eq_four] at hn
    rw [← hxeq]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hc0_le_third : radSq c0 ≤ 1 / 3 :=
    le_trans (isMinOn_iff.mp hc0_min (0, 0) h0_in_B) hrad0_le
  refine ⟨c0.1, c0.2, Real.sqrt (radSq c0), ⟨Real.sqrt_nonneg _, fun x hx => ?_⟩, ?_⟩
  · rw [Real.sq_sqrt (hradSq_nn c0)]
    exact hradSq_ge c0 hx
  · intro c2' c3' rho' hdisk'
    have hrad_le_rho' : radSq (c2', c3') ≤ rho' ^ 2 := by
      obtain ⟨x, hxK, hxeq⟩ := hradSq_att (c2', c3')
      rw [← hxeq]; exact hdisk'.2 x hxK
    have hc0_le_c' : radSq c0 ≤ radSq (c2', c3') := by
      by_cases hmem : (c2', c3') ∈ B
      · exact isMinOn_iff.mp hc0_min (c2', c3') hmem
      · have h0_le : c2' ^ 2 + c3' ^ 2 ≤ radSq (c2', c3') := by
          have h := hradSq_ge (c2', c3') (hK.2.2.2.1 0)
          have hz2 : (contact false 0) 2 = 0 := by simp [contact]
          have hz3 : (contact false 0) 3 = 0 := by simp [contact]
          rw [hz2, hz3] at h; linarith
        have hgt1 : 1 < c2' ^ 2 + c3' ^ 2 := by
          by_contra hle1
          push Not at hle1
          have h1 : |c2'| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg c3'], by nlinarith [sq_nonneg c3']⟩
          have h2 : |c3'| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg c2'], by nlinarith [sq_nonneg c2']⟩
          exact hmem ⟨abs_le.mp h1, abs_le.mp h2⟩
        linarith
    have hsq_le : radSq c0 ≤ rho' ^ 2 := le_trans hc0_le_c' hrad_le_rho'
    rw [← Real.sqrt_sq hdisk'.1]
    exact Real.sqrt_le_sqrt hsq_le

/-- Exact polynomial monotonicity identity along the Pythagorean Chebyshev boundary
`ρ² ≤ 1 / 3 - r_c²`: shifting from `r_c ≥ c₀ > 0` down to `c₀` preserves
`(v₂ - c₀)² + v₃² ≤ 1 / 3 - c₀²`. -/
theorem pythagorean_shift_mono {c0 rc v2 v3 : ℝ}
    (hc0 : 0 < c0) (hrc : c0 ≤ rc)
    (hball : v2 ^ 2 + v3 ^ 2 ≤ 1 / 3)
    (hpyth : (v2 - rc) ^ 2 + v3 ^ 2 ≤ 1 / 3 - rc ^ 2) :
    (v2 - c0) ^ 2 + v3 ^ 2 ≤ 1 / 3 - c0 ^ 2 := by
  have hrc_pos : 0 < rc := lt_of_lt_of_le hc0 hrc
  have hid : rc * ((v2 - c0) ^ 2 + v3 ^ 2 - (1 / 3 - c0 ^ 2)) =
      c0 * ((v2 - rc) ^ 2 + v3 ^ 2 - (1 / 3 - rc ^ 2)) +
      (rc - c0) * (v2 ^ 2 + v3 ^ 2 - 1 / 3) -
      2 * c0 * rc * (rc - c0) := by
    ring
  have hcub : 0 ≤ 2 * c0 * rc * (rc - c0) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hrc)
  have hprod_nonpos : rc * ((v2 - c0) ^ 2 + v3 ^ 2 - (1 / 3 - c0 ^ 2)) ≤ 0 := by
    rw [hid]
    nlinarith [hcub]
  nlinarith
/-! ## Part II: Unified `StaircaseBox` Soundness and Orthogonal Alignment -/

private def toZ (x : E) : R4 :=
  ![Real.sqrt 3 * x 0, x 1, x 2, x 3]

private lemma dist_sq_eq_staircaseMetric (x y : E) :
    dist x y ^ 2 = distSqG staircaseMetric.gR4 (toZ x) (toZ y) := by
  rw [dist_eq_norm_sub, norm_sq_eq_four]
  simp only [PiLp.sub_apply, distSqG, staircaseMetric, MetricBoundZ.gR4, toZ,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Nat.cast_one, Nat.cast_ofNat]
  nlinarith only [root_three_sq]

private def InEquilateralZ (z : R4) : Prop :=
  z 0 ^ 2 + 3 * z 1 ^ 2 + 3 * z 2 ^ 2 + 3 * z 3 ^ 2 ≤ 1 ∧
  (z 0 - 1) ^ 2 + 3 * z 1 ^ 2 + 3 * z 2 ^ 2 + 3 * z 3 ^ 2 ≤ 3 ∧
  (z 0 + 1 / 2) ^ 2 + 3 * (z 1 - 1 / 2) ^ 2 + 3 * z 2 ^ 2 + 3 * z 3 ^ 2 ≤ 3 ∧
  (z 0 + 1 / 2) ^ 2 + 3 * (z 1 + 1 / 2) ^ 2 + 3 * z 2 ^ 2 + 3 * z 3 ^ 2 ≤ 3

private def InStadiumZ (reg : StaircaseRegime) (z : R4) : Prop :=
  ∃ rc : ℝ, (reg.cLoNum : ℝ) / 200 ≤ rc ∧ rc ≤ (reg.cHiNum : ℝ) / 200 ∧
    (z 2 - rc) ^ 2 + z 3 ^ 2 ≤ (reg.rhoSqNum : ℝ) / (reg.rhoSqDen : ℝ)

private lemma mem_InEquilateralZ_of_bounds {x : E}
    (hnorm : ‖x‖ ^ 2 ≤ 1 / 3)
    (hdist : ∀ i : Fin 3, dist x (equilateralContact i) ^ 2 ≤ 1) :
    InEquilateralZ (toZ x) := by
  have hsq_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs_ne : Real.sqrt 3 ≠ 0 := ne_of_gt hsq_pos
  rw [norm_sq_eq_four] at hnorm
  have hd0 := hdist 0
  have hd1 := hdist 1
  have hd2 := hdist 2
  rw [dist_eq_norm_sub, norm_sq_eq_four] at hd0 hd1 hd2
  simp only [PiLp.sub_apply, equilateralContact, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mk4_0, mk4_1, mk4_2, mk4_3] at hd0 hd1 hd2
  have hx0_sq : (Real.sqrt 3 * x 0) ^ 2 = 3 * x 0 ^ 2 := by nlinarith only [root_three_sq]
  have hterm0 : (Real.sqrt 3 * x 0 - 1) ^ 2 = 3 * (x 0 - 1 / Real.sqrt 3) ^ 2 := by
    field_simp [hs_ne]; nlinarith only [root_three_sq]
  have hterm1 : (Real.sqrt 3 * x 0 + 1 / 2) ^ 2 = 3 * (x 0 - -1 / (2 * Real.sqrt 3)) ^ 2 := by
    field_simp [hs_ne]; nlinarith only [root_three_sq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [toZ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith)

private def staircaseScore (reg : StaircaseRegime) : Fin 5 → R4 → ℝ
  | ⟨0, _⟩, z => 100 * z 0 + (reg.cSide : ℝ) * z 2 + (reg.bSide : ℝ)
  | ⟨1, _⟩, z => -50 * z 0 + 150 * z 1 + (reg.cSide : ℝ) * z 2 + (reg.bSide : ℝ)
  | ⟨2, _⟩, z => -50 * z 0 - 150 * z 1 + (reg.cSide : ℝ) * z 2 + (reg.bSide : ℝ)
  | ⟨3, _⟩, z => (reg.cPol : ℝ) * z 2 + (reg.aPol : ℝ) * z 3
  | ⟨4, _⟩, z => (reg.cPol : ℝ) * z 2 - (reg.aPol : ℝ) * z 3

private def rhoZ (z : R4) : R4 :=
  ![-(1 / 2 : ℝ) * z 0 - (3 / 2 : ℝ) * z 1,
     (1 / 2 : ℝ) * z 0 - (1 / 2 : ℝ) * z 1,
     z 2, z 3]

private def tauZ (z : R4) : R4 :=
  ![z 0, z 1, z 2, -z 3]

private lemma rhoZ_distSqG (z w : R4) :
    distSqG staircaseMetric.gR4 (rhoZ z) (rhoZ w) = distSqG staircaseMetric.gR4 z w := by
  simp only [distSqG, staircaseMetric, MetricBoundZ.gR4, rhoZ,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Nat.cast_one, Nat.cast_ofNat]
  ring

private lemma tauZ_distSqG (z w : R4) :
    distSqG staircaseMetric.gR4 (tauZ z) (tauZ w) = distSqG staircaseMetric.gR4 z w := by
  simp only [distSqG, staircaseMetric, MetricBoundZ.gR4, tauZ,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Nat.cast_one, Nat.cast_ofNat]
  ring

private lemma rhoZ_InEquilateralZ {z : R4} (hz : InEquilateralZ z) :
    InEquilateralZ (rhoZ z) := by
  obtain ⟨h0, h1, h2, h3⟩ := hz
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [rhoZ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith)

private lemma tauZ_InEquilateralZ {z : R4} (hz : InEquilateralZ z) :
    InEquilateralZ (tauZ z) := by
  obtain ⟨h0, h1, h2, h3⟩ := hz
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [tauZ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith)

private lemma rhoZ_InStadiumZ {reg : StaircaseRegime} {z : R4} (hz : InStadiumZ reg z) :
    InStadiumZ reg (rhoZ z) := by
  obtain ⟨rc, hlo, hhi, hdisk⟩ := hz
  exact ⟨rc, hlo, hhi, by simpa [rhoZ] using hdisk⟩

private lemma tauZ_InStadiumZ {reg : StaircaseRegime} {z : R4} (hz : InStadiumZ reg z) :
    InStadiumZ reg (tauZ z) := by
  obtain ⟨rc, hlo, hhi, hdisk⟩ := hz
  refine ⟨rc, hlo, hhi, ?_⟩
  simp only [tauZ, Matrix.cons_val]
  linarith

private lemma staircaseScore_rhoZ (reg : StaircaseRegime) (z : R4) :
    staircaseScore reg 0 (rhoZ z) = staircaseScore reg 2 z ∧
    staircaseScore reg 1 (rhoZ z) = staircaseScore reg 0 z ∧
    staircaseScore reg 2 (rhoZ z) = staircaseScore reg 1 z ∧
    staircaseScore reg 3 (rhoZ z) = staircaseScore reg 3 z ∧
    staircaseScore reg 4 (rhoZ z) = staircaseScore reg 4 z := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [staircaseScore, rhoZ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    ring

private lemma staircaseScore_tauZ (reg : StaircaseRegime) (z : R4) :
    staircaseScore reg 0 (tauZ z) = staircaseScore reg 0 z ∧
    staircaseScore reg 1 (tauZ z) = staircaseScore reg 1 z ∧
    staircaseScore reg 2 (tauZ z) = staircaseScore reg 2 z ∧
    staircaseScore reg 3 (tauZ z) = staircaseScore reg 4 z ∧
    staircaseScore reg 4 (tauZ z) = staircaseScore reg 3 z := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [staircaseScore, tauZ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    ring

private lemma relaxStaircaseHS_holds {h : HalfspaceZ} {z : R4}
    (hh : h.holds z) (m1 bump : Nat) :
    (relaxStaircaseHS h m1 bump).holds z := by
  unfold relaxStaircaseHS
  unfold HalfspaceZ.holds HalfspaceZ.normalR dotR at hh ⊢
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one, Nat.cast_add, Nat.cast_one] at hh ⊢
  have hm : (0 : ℝ) ≤ (m1 : ℝ) + 1 := by positivity
  have hb : (0 : ℝ) ≤ (bump : ℝ) := Nat.cast_nonneg bump
  nlinarith

private lemma rawStaircaseWall_holds (reg : StaircaseRegime) (cellIdx other : Fin 5)
    {z : R4} (hcell : ∀ j : Fin 5, staircaseScore reg j z ≤ staircaseScore reg cellIdx z) :
    (rawStaircaseWall reg cellIdx other).holds z := by
  have hj := hcell other
  fin_cases cellIdx <;> fin_cases other <;>
    (unfold rawStaircaseWall staircaseScoreRow HalfspaceZ.holds HalfspaceZ.normalR dotR;
     simp only [staircaseScore] at hj;
     simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
       Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_ofNat, Int.cast_zero];
     linarith)

private lemma rawStaircaseBall_holds (m : Fin 4) (u v w t : Int)
    {z : R4} (hz : InEquilateralZ z) :
    (rawStaircaseBall m u v w t).holds z := by
  obtain ⟨h0, h1, h2, h3⟩ := hz
  fin_cases m
  · unfold rawStaircaseBall staircaseBallSite HalfspaceZ.holds HalfspaceZ.normalR dotR
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_ofNat, mul_zero, add_zero]
    nlinarith [sq_nonneg (32 * z 0 - (u : ℝ)), sq_nonneg (32 * z 1 - (v : ℝ)),
      sq_nonneg (32 * z 2 - (w : ℝ)), sq_nonneg (32 * z 3 - (t : ℝ))]
  · unfold rawStaircaseBall staircaseBallSite HalfspaceZ.holds HalfspaceZ.normalR dotR
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Int.cast_add, Int.cast_mul, Int.cast_ofNat, mul_zero, add_zero]
    nlinarith [sq_nonneg (32 * (z 0 - 1) - (u : ℝ)), sq_nonneg (32 * z 1 - (v : ℝ)),
      sq_nonneg (32 * z 2 - (w : ℝ)), sq_nonneg (32 * z 3 - (t : ℝ))]
  · unfold rawStaircaseBall staircaseBallSite HalfspaceZ.holds HalfspaceZ.normalR dotR
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_one, Int.cast_ofNat]
    nlinarith [sq_nonneg (32 * (z 0 + 1 / 2) - (u : ℝ)),
      sq_nonneg (32 * (z 1 - 1 / 2) - (v : ℝ)),
      sq_nonneg (32 * z 2 - (w : ℝ)), sq_nonneg (32 * z 3 - (t : ℝ))]
  · unfold rawStaircaseBall staircaseBallSite HalfspaceZ.holds HalfspaceZ.normalR dotR
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_one, Int.cast_ofNat]
    nlinarith [sq_nonneg (32 * (z 0 + 1 / 2) - (u : ℝ)),
      sq_nonneg (32 * (z 1 + 1 / 2) - (v : ℝ)),
      sq_nonneg (32 * z 2 - (w : ℝ)), sq_nonneg (32 * z 3 - (t : ℝ))]

private lemma rawStaircaseStadium_holds (reg : StaircaseRegime) (hden : 0 < reg.rhoSqDen)
    (w t : Int) {z : R4} (hs : InStadiumZ reg z) :
    (rawStaircaseStadium reg w t).holds z := by
  obtain ⟨rc, hlo, hhi, hdisk⟩ := hs
  have hdenR : (0 : ℝ) < (reg.rhoSqDen : ℝ) := Nat.cast_pos.mpr hden
  have hdisk_mul : (reg.rhoSqDen : ℝ) * ((z 2 - rc) ^ 2 + z 3 ^ 2) ≤ (reg.rhoSqNum : ℝ) := by
    have := (le_div_iff₀' hdenR).mp hdisk
    linarith
  have hsq : 128 * (reg.rhoSqDen : ℝ) * ((w : ℝ) * (z 2 - rc) + (t : ℝ) * z 3) ≤
      4096 * (reg.rhoSqNum : ℝ) + (reg.rhoSqDen : ℝ) * ((w : ℝ) ^ 2 + (t : ℝ) ^ 2) := by
    have hnn : 0 ≤ (reg.rhoSqDen : ℝ) *
        ((64 * (z 2 - rc) - (w : ℝ)) ^ 2 + (64 * z 3 - (t : ℝ)) ^ 2) := by positivity
    nlinarith
  unfold rawStaircaseStadium HalfspaceZ.holds HalfspaceZ.normalR dotR
  by_cases hw : (0 : Int) ≤ w
  · have hwR : (0 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
    have hwc : 200 * (w : ℝ) * rc ≤ (w : ℝ) * (reg.cHiNum : ℝ) := by nlinarith
    simp only [hw, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Int.cast_zero, zero_mul]
    nlinarith
  · have hwR : (w : ℝ) < 0 := by
      push Not at hw
      exact_mod_cast hw
    have hwc : 200 * (w : ℝ) * rc ≤ (w : ℝ) * (reg.cLoNum : ℝ) := by nlinarith
    simp only [hw, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Int.cast_zero, zero_mul]
    nlinarith

private lemma evalStaircaseCut_holds (reg : StaircaseRegime) (hden : 0 < reg.rhoSqDen)
    (cellIdx : Fin 5) {z : R4}
    (heq : InEquilateralZ z) (hst : InStadiumZ reg z)
    (hcell : ∀ j : Fin 5, staircaseScore reg j z ≤ staircaseScore reg cellIdx z)
    (c : StaircaseCut) :
    (evalStaircaseCut reg cellIdx c).holds z := by
  cases c with
  | wall other m1 bump =>
      exact relaxStaircaseHS_holds (rawStaircaseWall_holds reg cellIdx other hcell) m1 bump
  | ball m u v w t m1 bump =>
      exact relaxStaircaseHS_holds (rawStaircaseBall_holds m u v w t heq) m1 bump
  | stadium w t m1 bump =>
      exact relaxStaircaseHS_holds (rawStaircaseStadium_holds reg hden w t hst) m1 bump
private lemma staircaseBox_part_diam_sq {box : StaircaseBox} {reg : StaircaseRegime}
    (hval : box.valid reg = true) (hden : 0 < reg.rhoSqDen)
    (k : Fin 5) {z w : R4}
    (hz_eq : InEquilateralZ z) (hz_st : InStadiumZ reg z)
    (hz_sc : ∀ j : Fin 5, staircaseScore reg j z ≤ staircaseScore reg k z)
    (hw_eq : InEquilateralZ w) (hw_st : InStadiumZ reg w)
    (hw_sc : ∀ j : Fin 5, staircaseScore reg j w ≤ staircaseScore reg k w) :
    distSqG staircaseMetric.gR4 z w ≤ 998 / 1000 := by
  have hboth : (box.sidePoly reg).check = true ∧ (box.polarPoly reg).check = true := by
    simpa [StaircaseBox.valid, Bool.and_eq_true] using hval
  have hcell0 : ∀ {u v : R4}, InEquilateralZ u → InStadiumZ reg u →
      (∀ j : Fin 5, staircaseScore reg j u ≤ staircaseScore reg 0 u) →
      InEquilateralZ v → InStadiumZ reg v →
      (∀ j : Fin 5, staircaseScore reg j v ≤ staircaseScore reg 0 v) →
      distSqG staircaseMetric.gR4 u v ≤ 998 / 1000 := by
    intro u v hu1 hu2 hu3 hv1 hv2 hv3
    have hfu : ∀ h ∈ (box.sidePoly reg).facets.toList, h.holds u := by
      intro h hh
      change h ∈ (box.sideCuts.map (evalStaircaseCut reg 0)).toList at hh
      rw [BTree.toList_map, List.mem_map] at hh
      obtain ⟨c, _, rfl⟩ := hh
      exact evalStaircaseCut_holds reg hden 0 hu1 hu2 hu3 c
    have hfv : ∀ h ∈ (box.sidePoly reg).facets.toList, h.holds v := by
      intro h hh
      change h ∈ (box.sideCuts.map (evalStaircaseCut reg 0)).toList at hh
      rw [BTree.toList_map, List.mem_map] at hh
      obtain ⟨c, _, rfl⟩ := hh
      exact evalStaircaseCut_holds reg hden 0 hv1 hv2 hv3 c
    have hd := (box.sidePoly reg).diam_le hboth.1 hfu hfv
    simpa [StaircaseBox.sidePoly, staircaseMetric, MetricBoundZ.D2] using hd
  have hcell3 : ∀ {u v : R4}, InEquilateralZ u → InStadiumZ reg u →
      (∀ j : Fin 5, staircaseScore reg j u ≤ staircaseScore reg 3 u) →
      InEquilateralZ v → InStadiumZ reg v →
      (∀ j : Fin 5, staircaseScore reg j v ≤ staircaseScore reg 3 v) →
      distSqG staircaseMetric.gR4 u v ≤ 998 / 1000 := by
    intro u v hu1 hu2 hu3 hv1 hv2 hv3
    have hfu : ∀ h ∈ (box.polarPoly reg).facets.toList, h.holds u := by
      intro h hh
      change h ∈ (box.polarCuts.map (evalStaircaseCut reg 3)).toList at hh
      rw [BTree.toList_map, List.mem_map] at hh
      obtain ⟨c, _, rfl⟩ := hh
      exact evalStaircaseCut_holds reg hden 3 hu1 hu2 hu3 c
    have hfv : ∀ h ∈ (box.polarPoly reg).facets.toList, h.holds v := by
      intro h hh
      change h ∈ (box.polarCuts.map (evalStaircaseCut reg 3)).toList at hh
      rw [BTree.toList_map, List.mem_map] at hh
      obtain ⟨c, _, rfl⟩ := hh
      exact evalStaircaseCut_holds reg hden 3 hv1 hv2 hv3 c
    have hd := (box.polarPoly reg).diam_le hboth.2 hfu hfv
    simpa [StaircaseBox.polarPoly, staircaseMetric, MetricBoundZ.D2] using hd
  have hstep2to0 : ∀ {u : R4},
      (∀ j : Fin 5, staircaseScore reg j u ≤ staircaseScore reg 2 u) →
      ∀ j : Fin 5, staircaseScore reg j (rhoZ u) ≤ staircaseScore reg 0 (rhoZ u) := by
    intro u hu j
    obtain ⟨h0, h1, h2, h3, h4⟩ := staircaseScore_rhoZ reg u
    rw [h0]
    fin_cases j <;> dsimp
    · rw [h0]
    · rw [h1]; exact hu 0
    · rw [h2]; exact hu 1
    · rw [h3]; exact hu 3
    · rw [h4]; exact hu 4
  have hstep1to2 : ∀ {u : R4},
      (∀ j : Fin 5, staircaseScore reg j u ≤ staircaseScore reg 1 u) →
      ∀ j : Fin 5, staircaseScore reg j (rhoZ u) ≤ staircaseScore reg 2 (rhoZ u) := by
    intro u hu j
    obtain ⟨h0, h1, h2, h3, h4⟩ := staircaseScore_rhoZ reg u
    rw [h2]
    fin_cases j <;> dsimp
    · rw [h0]; exact hu 2
    · rw [h1]; exact hu 0
    · rw [h2]
    · rw [h3]; exact hu 3
    · rw [h4]; exact hu 4
  have hstep4to3 : ∀ {u : R4},
      (∀ j : Fin 5, staircaseScore reg j u ≤ staircaseScore reg 4 u) →
      ∀ j : Fin 5, staircaseScore reg j (tauZ u) ≤ staircaseScore reg 3 (tauZ u) := by
    intro u hu j
    obtain ⟨h0, h1, h2, h3, h4⟩ := staircaseScore_tauZ reg u
    rw [h3]
    fin_cases j <;> dsimp
    · rw [h0]; exact hu 0
    · rw [h1]; exact hu 1
    · rw [h2]; exact hu 2
    · rw [h3]
    · rw [h4]; exact hu 3
  fin_cases k
  · exact hcell0 hz_eq hz_st hz_sc hw_eq hw_st hw_sc
  · rw [← rhoZ_distSqG z w, ← rhoZ_distSqG (rhoZ z) (rhoZ w)]
    exact hcell0 (rhoZ_InEquilateralZ (rhoZ_InEquilateralZ hz_eq))
      (rhoZ_InStadiumZ (rhoZ_InStadiumZ hz_st)) (hstep2to0 (hstep1to2 hz_sc))
      (rhoZ_InEquilateralZ (rhoZ_InEquilateralZ hw_eq))
      (rhoZ_InStadiumZ (rhoZ_InStadiumZ hw_st)) (hstep2to0 (hstep1to2 hw_sc))
  · rw [← rhoZ_distSqG z w]
    exact hcell0 (rhoZ_InEquilateralZ hz_eq) (rhoZ_InStadiumZ hz_st) (hstep2to0 hz_sc)
      (rhoZ_InEquilateralZ hw_eq) (rhoZ_InStadiumZ hw_st) (hstep2to0 hw_sc)
  · exact hcell3 hz_eq hz_st hz_sc hw_eq hw_st hw_sc
  · rw [← tauZ_distSqG z w]
    exact hcell3 (tauZ_InEquilateralZ hz_eq) (tauZ_InStadiumZ hz_st) (hstep4to3 hz_sc)
      (tauZ_InEquilateralZ hw_eq) (tauZ_InStadiumZ hw_st) (hstep4to3 hw_sc)

private lemma staircaseBox_canonical_five_cover {box : StaircaseBox} {reg : StaircaseRegime}
    (hval : box.valid reg = true) (hden : 0 < reg.rhoSqDen)
    (K : Set E)
    (hK : ∀ x ∈ K, ‖x‖ ^ 2 ≤ 1 / 3 ∧ (∀ i : Fin 3, dist x (equilateralContact i) ^ 2 ≤ 1) ∧
      InStadiumZ reg (toZ x)) :
    ∃ parts : Fin 5 → Set E,
      (K ⊆ ⋃ i, parts i) ∧
      ∀ i, ∀ x ∈ parts i, ∀ y ∈ parts i, dist x y ≤ 999 / 1000 := by
  let S : Set E := {x : E | InEquilateralZ (toZ x) ∧ InStadiumZ reg (toZ x)}
  refine ⟨fun k => {x ∈ S | ∀ j : Fin 5, staircaseScore reg j (toZ x) ≤ staircaseScore reg k (toZ x)},
    ?_, ?_⟩
  · intro x hx
    obtain ⟨hn, hd, hst⟩ := hK x hx
    obtain ⟨k, hk⟩ := affine_argmax_cover (by decide : 0 < 5) (staircaseScore reg) (toZ x)
    exact mem_iUnion.mpr ⟨k, ⟨mem_InEquilateralZ_of_bounds hn hd, hst⟩, hk⟩
  · intro k x ⟨⟨hxeq, hxst⟩, hxsc⟩ y ⟨⟨hyeq, hyst⟩, hysc⟩
    have hd2 : dist x y ^ 2 ≤ 998 / 1000 := by
      rw [dist_sq_eq_staircaseMetric]
      exact staircaseBox_part_diam_sq hval hden k hxeq hxst hxsc hyeq hyst hysc
    nlinarith [dist_nonneg (x := x) (y := y)]

theorem staircaseBox_rotated_five_cover {box : StaircaseBox} {reg : StaircaseRegime}
    (hval : box.valid reg = true) (hden : 0 < reg.rhoSqDen)
    {c2 c3 rho : ℝ}
    (hlo : ((reg.cLoNum : ℝ) / 200) ^ 2 ≤ c2 ^ 2 + c3 ^ 2)
    (hhi : c2 ^ 2 + c3 ^ 2 ≤ ((reg.cHiNum : ℝ) / 200) ^ 2)
    (hrho : rho ^ 2 ≤ (reg.rhoSqNum : ℝ) / (reg.rhoSqDen : ℝ))
    (K : Set E)
    (hK : ∀ x ∈ K, ‖x‖ ^ 2 ≤ 1 / 3 ∧ (∀ i : Fin 3, dist x (equilateralContact i) ^ 2 ≤ 1) ∧
      (x 2 - c2) ^ 2 + (x 3 - c3) ^ 2 ≤ rho ^ 2) :
    ∃ parts : Fin 5 → Set E,
      (K ⊆ ⋃ i, parts i) ∧
      ∀ i, ∀ x ∈ parts i, ∀ y ∈ parts i, dist x y ≤ 999 / 1000 := by
  by_cases hc0 : c2 ^ 2 + c3 ^ 2 ≤ 0
  · have hc2_z : c2 = 0 := by nlinarith [sq_nonneg c2, sq_nonneg c3]
    have hc3_z : c3 = 0 := by nlinarith [sq_nonneg c2, sq_nonneg c3]
    have hlo0 : (reg.cLoNum : ℝ) / 200 ≤ 0 := by
      have hnn : (0 : ℝ) ≤ (reg.cLoNum : ℝ) / 200 := by positivity
      nlinarith
    have hhi0 : (0 : ℝ) ≤ (reg.cHiNum : ℝ) / 200 := by positivity
    refine staircaseBox_canonical_five_cover hval hden K fun x hx => ?_
    obtain ⟨hn, hd, hdisk⟩ := hK x hx
    refine ⟨hn, hd, ⟨0, hlo0, hhi0, ?_⟩⟩
    simp only [toZ, Matrix.cons_val]
    rw [hc2_z, hc3_z] at hdisk
    linarith
  · push Not at hc0
    set rc : ℝ := Real.sqrt (c2 ^ 2 + c3 ^ 2)
    have hrc_pos : 0 < rc := Real.sqrt_pos.mpr hc0
    have hrc_ne : rc ≠ 0 := ne_of_gt hrc_pos
    have hrc_sq : rc ^ 2 = c2 ^ 2 + c3 ^ 2 := Real.sq_sqrt (le_of_lt hc0)
    have hrc_lo : (reg.cLoNum : ℝ) / 200 ≤ rc := by
      have hnn : (0 : ℝ) ≤ (reg.cLoNum : ℝ) / 200 := by positivity
      nlinarith
    have hrc_hi : rc ≤ (reg.cHiNum : ℝ) / 200 := by
      have hnn : (0 : ℝ) ≤ (reg.cHiNum : ℝ) / 200 := by positivity
      nlinarith
    let rotV : E → E := fun x =>
      mk4 (x 0) (x 1) ((c2 * x 2 + c3 * x 3) / rc) ((-c3 * x 2 + c2 * x 3) / rc)
    have hrot_dist : ∀ x y : E, dist (rotV x) (rotV y) = dist x y := by
      intro x y
      have hsq : dist (rotV x) (rotV y) ^ 2 = dist x y ^ 2 := by
        rw [dist_eq_norm_sub, dist_eq_norm_sub, norm_sq_eq_four, norm_sq_eq_four]
        simp only [PiLp.sub_apply, rotV, mk4_0, mk4_1, mk4_2, mk4_3]
        have h23 : ((c2 * x 2 + c3 * x 3) / rc - (c2 * y 2 + c3 * y 3) / rc) ^ 2 +
            ((-c3 * x 2 + c2 * x 3) / rc - (-c3 * y 2 + c2 * y 3) / rc) ^ 2 =
            (x 2 - y 2) ^ 2 + (x 3 - y 3) ^ 2 := by
          field_simp [hrc_ne]; rw [hrc_sq]; ring
        linarith
      nlinarith [dist_nonneg (x := rotV x) (y := rotV y), dist_nonneg (x := x) (y := y)]
    have hrot_mem : ∀ x ∈ K,
        ‖rotV x‖ ^ 2 ≤ 1 / 3 ∧
        (∀ i : Fin 3, dist (rotV x) (equilateralContact i) ^ 2 ≤ 1) ∧
        InStadiumZ reg (toZ (rotV x)) := by
      intro x hx
      obtain ⟨hn, hd, hdisk⟩ := hK x hx
      have hv_eq : ((c2 * x 2 + c3 * x 3) / rc) ^ 2 + ((-c3 * x 2 + c2 * x 3) / rc) ^ 2 =
          x 2 ^ 2 + x 3 ^ 2 := by
        field_simp [hrc_ne]; rw [hrc_sq]; ring
      have hn_rot : ‖rotV x‖ ^ 2 ≤ 1 / 3 := by
        rw [norm_sq_eq_four] at hn ⊢
        simp only [rotV, mk4_0, mk4_1, mk4_2, mk4_3]; linarith
      have hd_rot : ∀ i : Fin 3, dist (rotV x) (equilateralContact i) ^ 2 ≤ 1 := by
        intro i
        have hi := hd i
        have hfix : (equilateralContact i) 2 = 0 ∧ (equilateralContact i) 3 = 0 := by
          fin_cases i <;> simp [equilateralContact, mk4_2, mk4_3]
        rw [dist_eq_norm_sub, norm_sq_eq_four] at hi ⊢
        simp only [PiLp.sub_apply, rotV, mk4_0, mk4_1, mk4_2, mk4_3, hfix.1, hfix.2, sub_zero] at hi ⊢
        linarith
      have hsh_eq : ((c2 * x 2 + c3 * x 3) / rc - rc) ^ 2 +
          ((-c3 * x 2 + c2 * x 3) / rc) ^ 2 = (x 2 - c2) ^ 2 + (x 3 - c3) ^ 2 := by
        field_simp [hrc_ne]; rw [hrc_sq]; ring
      refine ⟨hn_rot, hd_rot, ⟨rc, hrc_lo, hrc_hi, ?_⟩⟩
      simp only [toZ, rotV, mk4_2, mk4_3, Matrix.cons_val]
      linarith
    obtain ⟨parts, hcov, hdiam⟩ := staircaseBox_canonical_five_cover hval hden (rotV '' K) (by
      rintro y ⟨x, hx, rfl⟩; exact hrot_mem x hx)
    refine ⟨fun i => rotV ⁻¹' parts i, ?_, ?_⟩
    · intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov ⟨x, hx, rfl⟩)
      exact mem_iUnion.mpr ⟨i, hi⟩
    · intro i x hx y hy
      rw [← hrot_dist x y]
      exact hdiam i (rotV x) hx (rotV y) hy
/-! ## Part III: Concrete Five-Cover and Phase-Diagram Theorems -/

/-- **Upgraded Centered Equilateral Cylinder Five-Cover (`r₀ = 89 / 200 = 0.445`)**:
Tightens `EquilateralCylinderFiveCover` (`43 / 100 = 0.430`) up to `89 / 200 = 0.445`. -/
theorem equilateral_cylinder_89_200_five_cover (K : Set E)
    (hK : ∀ x ∈ K, ‖x‖ ^ 2 ≤ 1 / 3 ∧ (∀ i : Fin 3, dist x (equilateralContact i) ^ 2 ≤ 1) ∧
      x 2 ^ 2 + x 3 ^ 2 ≤ (89 / 200 : ℝ) ^ 2) :
    ∃ parts : Fin 5 → Set E,
      (K ⊆ ⋃ i, parts i) ∧
      ∀ i, ∀ x ∈ parts i, ∀ y ∈ parts i, dist x y ≤ 999 / 1000 := by
  refine staircaseBox_rotated_five_cover centeredCylinder89_200Box_valid (by decide)
    (c2 := 0) (c3 := 0) (rho := 89 / 200)
    (by simp [centeredCylinder89_200Regime])
    (by simp [centeredCylinder89_200Regime])
    (by norm_num [centeredCylinder89_200Regime])
    K fun x hx => ?_
  obtain ⟨hn, hd, hcyl⟩ := hK x hx
  exact ⟨hn, hd, by simpa using hcyl⟩

/-- **Unconditional Pythagorean Chebyshev Shift Five-Cover (`‖c_V‖ ≥ 7 / 40 = 0.175`)**:
Every `K ⊆ H₃(1/3)` enclosed in a Plane-2 disk `(c₂, c₃, ρ)` satisfying the Pythagorean
Chebyshev bound `c₂² + c₃² + ρ² ≤ 1 / 3` and `c₂² + c₃² ≥ (7 / 40)²` admits a 5-part partition
of Euclidean diameter at most `999 / 1000 < 1`. -/
theorem pythagorean_chebyshev_7_40_five_cover (c2 c3 rho : ℝ)
    (hc : (7 / 40 : ℝ) ^ 2 ≤ c2 ^ 2 + c3 ^ 2)
    (hpyth : c2 ^ 2 + c3 ^ 2 + rho ^ 2 ≤ 1 / 3)
    (K : Set E)
    (hK : ∀ x ∈ K, ‖x‖ ^ 2 ≤ 1 / 3 ∧ (∀ i : Fin 3, dist x (equilateralContact i) ^ 2 ≤ 1) ∧
      (x 2 - c2) ^ 2 + (x 3 - c3) ^ 2 ≤ rho ^ 2) :
    ∃ parts : Fin 5 → Set E,
      (K ⊆ ⋃ i, parts i) ∧
      ∀ i, ∀ x ∈ parts i, ∀ y ∈ parts i, dist x y ≤ 999 / 1000 := by
  set rc : ℝ := Real.sqrt (c2 ^ 2 + c3 ^ 2)
  have hrc_sq : rc ^ 2 = c2 ^ 2 + c3 ^ 2 := Real.sq_sqrt (by positivity)
  have hrc_ge : (7 / 40 : ℝ) ≤ rc := by
    have hnn : 0 ≤ rc := Real.sqrt_nonneg _
    nlinarith
  have hrc_pos : (0 : ℝ) < rc := by linarith
  have hrc_ne : rc ≠ 0 := ne_of_gt hrc_pos
  let rotV : E → E := fun x =>
    mk4 (x 0) (x 1) ((c2 * x 2 + c3 * x 3) / rc) ((-c3 * x 2 + c2 * x 3) / rc)
  have hrot_dist : ∀ x y : E, dist (rotV x) (rotV y) = dist x y := by
    intro x y
    have hsq : dist (rotV x) (rotV y) ^ 2 = dist x y ^ 2 := by
      rw [dist_eq_norm_sub, dist_eq_norm_sub, norm_sq_eq_four, norm_sq_eq_four]
      simp only [PiLp.sub_apply, rotV, mk4_0, mk4_1, mk4_2, mk4_3]
      have h23 : ((c2 * x 2 + c3 * x 3) / rc - (c2 * y 2 + c3 * y 3) / rc) ^ 2 +
          ((-c3 * x 2 + c2 * x 3) / rc - (-c3 * y 2 + c2 * y 3) / rc) ^ 2 =
          (x 2 - y 2) ^ 2 + (x 3 - y 3) ^ 2 := by
        field_simp [hrc_ne]; rw [hrc_sq]; ring
      linarith
    nlinarith [dist_nonneg (x := rotV x) (y := rotV y), dist_nonneg (x := x) (y := y)]
  have hrot_mem : ∀ x ∈ K,
      ‖rotV x‖ ^ 2 ≤ 1 / 3 ∧
      (∀ i : Fin 3, dist (rotV x) (equilateralContact i) ^ 2 ≤ 1) ∧
      InStadiumZ chebyshevPythagorean7_40Regime (toZ (rotV x)) := by
    intro x hx
    obtain ⟨hn, hd, hdisk⟩ := hK x hx
    have hv_eq : ((c2 * x 2 + c3 * x 3) / rc) ^ 2 + ((-c3 * x 2 + c2 * x 3) / rc) ^ 2 =
        x 2 ^ 2 + x 3 ^ 2 := by
      field_simp [hrc_ne]; rw [hrc_sq]; ring
    have hn_rot : ‖rotV x‖ ^ 2 ≤ 1 / 3 := by
      rw [norm_sq_eq_four] at hn ⊢
      simp only [rotV, mk4_0, mk4_1, mk4_2, mk4_3]; linarith
    have hd_rot : ∀ i : Fin 3, dist (rotV x) (equilateralContact i) ^ 2 ≤ 1 := by
      intro i
      have hi := hd i
      have hfix : (equilateralContact i) 2 = 0 ∧ (equilateralContact i) 3 = 0 := by
        fin_cases i <;> simp [equilateralContact, mk4_2, mk4_3]
      rw [dist_eq_norm_sub, norm_sq_eq_four] at hi ⊢
      simp only [PiLp.sub_apply, rotV, mk4_0, mk4_1, mk4_2, mk4_3, hfix.1, hfix.2, sub_zero] at hi ⊢
      linarith
    have hv_le : ((c2 * x 2 + c3 * x 3) / rc) ^ 2 + ((-c3 * x 2 + c2 * x 3) / rc) ^ 2 ≤ 1 / 3 := by
      rw [norm_sq_eq_four] at hn
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hsh_rc : ((c2 * x 2 + c3 * x 3) / rc - rc) ^ 2 +
        ((-c3 * x 2 + c2 * x 3) / rc) ^ 2 ≤ 1 / 3 - rc ^ 2 := by
      have heq : ((c2 * x 2 + c3 * x 3) / rc - rc) ^ 2 +
          ((-c3 * x 2 + c2 * x 3) / rc) ^ 2 = (x 2 - c2) ^ 2 + (x 3 - c3) ^ 2 := by
        field_simp [hrc_ne]; rw [hrc_sq]; ring
      linarith
    have hsh_c0 := pythagorean_shift_mono (c0 := 7 / 40) (by norm_num) hrc_ge hv_le hsh_rc
    refine ⟨hn_rot, hd_rot, ⟨7 / 40, ?_, ?_, ?_⟩⟩
    · norm_num [chebyshevPythagorean7_40Regime]
    · norm_num [chebyshevPythagorean7_40Regime]
    · simp only [toZ, rotV, mk4_2, mk4_3, Matrix.cons_val, chebyshevPythagorean7_40Regime]
      linarith
  obtain ⟨parts, hcov, hdiam⟩ := staircaseBox_canonical_five_cover
    chebyshevPythagorean7_40Box_valid (by decide) (rotV '' K) (by
      rintro y ⟨x, hx, rfl⟩; exact hrot_mem x hx)
  refine ⟨fun i => rotV ⁻¹' parts i, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov ⟨x, hx, rfl⟩)
    exact mem_iUnion.mpr ⟨i, hi⟩
  · intro i x hx y hy
    rw [← hrot_dist x y]
    exact hdiam i (rotV x) hx (rotV y) hy

/-- **Diametral Half-Disk Staircase Five-Cover (`ρ ≤ 1 / 2`, `‖c_V‖ ≥ 11 / 100 = 0.110`)**:
Chaining `diametralStadium11_100Box` (`[11 / 100, 7 / 40]`) with `pythagorean_chebyshev_7_40_five_cover`
covers all `‖c_V‖ ≥ 11 / 100` whenever `ρ² ≤ 1 / 4` and `c₂² + c₃² + ρ² ≤ 1 / 3`. -/
theorem diametral_chebyshev_11_100_five_cover (c2 c3 rho : ℝ)
    (hc : (11 / 100 : ℝ) ^ 2 ≤ c2 ^ 2 + c3 ^ 2)
    (hrho : rho ^ 2 ≤ (1 / 2 : ℝ) ^ 2)
    (hpyth : c2 ^ 2 + c3 ^ 2 + rho ^ 2 ≤ 1 / 3)
    (K : Set E)
    (hK : ∀ x ∈ K, ‖x‖ ^ 2 ≤ 1 / 3 ∧ (∀ i : Fin 3, dist x (equilateralContact i) ^ 2 ≤ 1) ∧
      (x 2 - c2) ^ 2 + (x 3 - c3) ^ 2 ≤ rho ^ 2) :
    ∃ parts : Fin 5 → Set E,
      (K ⊆ ⋃ i, parts i) ∧
      ∀ i, ∀ x ∈ parts i, ∀ y ∈ parts i, dist x y ≤ 999 / 1000 := by
  by_cases htop : (7 / 40 : ℝ) ^ 2 ≤ c2 ^ 2 + c3 ^ 2
  · exact pythagorean_chebyshev_7_40_five_cover c2 c3 rho htop hpyth K hK
  · push Not at htop
    exact staircaseBox_rotated_five_cover diametralStadium11_100Box_valid (by decide)
      (by norm_num [diametralStadium11_100Regime]; linarith)
      (by norm_num [diametralStadium11_100Regime]; linarith)
      (by norm_num [diametralStadium11_100Regime]; linarith)
      K hK

/-- **Intermediate Near-Centered Staircase Five-Cover (`ρ ≤ 47 / 100`, `‖c_V‖ ≥ 3 / 50 = 0.060`)**:
Chaining `intermediateStadium3_50Box` (`[3 / 50, 11 / 100]`) with
`diametral_chebyshev_11_100_five_cover` covers all `‖c_V‖ ≥ 3 / 50` whenever `ρ² ≤ (47 / 100)²`
and `c₂² + c₃² + ρ² ≤ 1 / 3`. -/
theorem intermediate_chebyshev_3_50_five_cover (c2 c3 rho : ℝ)
    (hc : (3 / 50 : ℝ) ^ 2 ≤ c2 ^ 2 + c3 ^ 2)
    (hrho : rho ^ 2 ≤ (47 / 100 : ℝ) ^ 2)
    (hpyth : c2 ^ 2 + c3 ^ 2 + rho ^ 2 ≤ 1 / 3)
    (K : Set E)
    (hK : ∀ x ∈ K, ‖x‖ ^ 2 ≤ 1 / 3 ∧ (∀ i : Fin 3, dist x (equilateralContact i) ^ 2 ≤ 1) ∧
      (x 2 - c2) ^ 2 + (x 3 - c3) ^ 2 ≤ rho ^ 2) :
    ∃ parts : Fin 5 → Set E,
      (K ⊆ ⋃ i, parts i) ∧
      ∀ i, ∀ x ∈ parts i, ∀ y ∈ parts i, dist x y ≤ 999 / 1000 := by
  by_cases hmid : (11 / 100 : ℝ) ^ 2 ≤ c2 ^ 2 + c3 ^ 2
  · exact diametral_chebyshev_11_100_five_cover c2 c3 rho hmid (by linarith) hpyth K hK
  · push Not at hmid
    exact staircaseBox_rotated_five_cover intermediateStadium3_50Box_valid (by decide)
      (by norm_num [intermediateStadium3_50Regime]; linarith)
      (by norm_num [intermediateStadium3_50Regime]; linarith)
      (by norm_num [intermediateStadium3_50Regime]; linarith)
      K hK

/-- **Unified Plane-2 Chebyshev Phase-Diagram Five-Cover on `Admissible K`**:
For any admissible body `K` (`Admissible K`) and any minimal-radius Plane-2 enclosing disk
`(c₂, c₃, ρ)` of `K` (`IsPlane2ChebyshevDisk K c₂ c₃ ρ`), `K` admits a 5-part partition of
Euclidean diameter `≤ 999 / 1000 < 1` whenever `(c₂, c₃, ρ)` falls in any of the four staircase
regimes (`√(c₂² + c₃²) + ρ ≤ 89 / 200`, or `‖c_V‖ ≥ 3 / 50 ∧ ρ ≤ 47 / 100`, or
`‖c_V‖ ≥ 11 / 100 ∧ ρ ≤ 1 / 2`, or `‖c_V‖ ≥ 7 / 40` with *no* restriction on `ρ`). -/
theorem admissible_chebyshev_phase_five_cover {K : Set E} (hK : Admissible K)
    {c2 c3 rho : ℝ} (hcheb : IsPlane2ChebyshevDisk K c2 c3 rho)
    (hphase :
      Real.sqrt (c2 ^ 2 + c3 ^ 2) + rho ≤ 89 / 200 ∨
      ((3 / 50 : ℝ) ^ 2 ≤ c2 ^ 2 + c3 ^ 2 ∧ rho ≤ 47 / 100) ∨
      ((11 / 100 : ℝ) ^ 2 ≤ c2 ^ 2 + c3 ^ 2 ∧ rho ≤ 1 / 2) ∨
      (7 / 40 : ℝ) ^ 2 ≤ c2 ^ 2 + c3 ^ 2) :
    ∃ parts : Fin 5 → Set E,
      (K ⊆ ⋃ i, parts i) ∧
      ∀ i, ∀ x ∈ parts i, ∀ y ∈ parts i, dist x y ≤ 999 / 1000 := by
  have hhull := ThreeContactCellBounds.admissible_subset_inEquilateralHull hK
  have hcontact_eq : ∀ i : Fin 3, equilateralContact i = contact false i := by
    have hs3 : (Real.sqrt 3 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    intro i
    fin_cases i <;> ext m <;> fin_cases m <;> simp [equilateralContact, contact]
    · field_simp [hs3]; exact root_three_sq.symm
    · field_simp [hs3]; linarith [root_three_sq]
    · field_simp [hs3]; linarith [root_three_sq]
  have hbase : ∀ x ∈ K, ‖x‖ ^ 2 ≤ 1 / 3 ∧ (∀ i : Fin 3, dist x (equilateralContact i) ^ 2 ≤ 1) ∧
      (x 2 - c2) ^ 2 + (x 3 - c3) ^ 2 ≤ rho ^ 2 := by
    intro x hx
    refine ⟨(hhull x hx).1, ?_, hcheb.1.2 x hx⟩
    intro i
    rw [hcontact_eq i]
    have hle := (hhull x hx).2 i
    nlinarith [dist_nonneg (x := x) (y := contact false i)]
  have hpyth := chebyshev_disk_pythagorean_le hK hcheb
  have hrho_nn : 0 ≤ rho := hcheb.1.1
  rcases hphase with hcyl | ⟨hc3, hr47⟩ | ⟨hc11, hr50⟩ | hc7
  · refine equilateral_cylinder_89_200_five_cover K fun x hx => ?_
    obtain ⟨hn, hd, hdisk⟩ := hbase x hx
    refine ⟨hn, hd, ?_⟩
    set rc : ℝ := Real.sqrt (c2 ^ 2 + c3 ^ 2)
    have hrc_nn : 0 ≤ rc := Real.sqrt_nonneg _
    have hrc_sq : rc ^ 2 = c2 ^ 2 + c3 ^ 2 := Real.sq_sqrt (by positivity)
    set dv : ℝ := Real.sqrt ((x 2 - c2) ^ 2 + (x 3 - c3) ^ 2)
    have hdv_nn : 0 ≤ dv := Real.sqrt_nonneg _
    have hdv_sq : dv ^ 2 = (x 2 - c2) ^ 2 + (x 3 - c3) ^ 2 := Real.sq_sqrt (by positivity)
    have hdv_le : dv ≤ rho := by nlinarith
    have hcs : ((x 2 - c2) * c2 + (x 3 - c3) * c3) ^ 2 ≤ (dv * rc) ^ 2 := by
      rw [mul_pow, hdv_sq, hrc_sq]
      nlinarith [sq_nonneg ((x 2 - c2) * c3 - (x 3 - c3) * c2)]
    have hdot_le : (x 2 - c2) * c2 + (x 3 - c3) * c3 ≤ dv * rc := by
      by_contra hgt
      push Not at hgt
      have : 0 ≤ dv * rc := mul_nonneg hdv_nn hrc_nn
      nlinarith
    have hexp : x 2 ^ 2 + x 3 ^ 2 =
        ((x 2 - c2) ^ 2 + (x 3 - c3) ^ 2) + (c2 ^ 2 + c3 ^ 2) +
        2 * ((x 2 - c2) * c2 + (x 3 - c3) * c3) := by ring
    have hsum_le : x 2 ^ 2 + x 3 ^ 2 ≤ (rc + dv) ^ 2 := by
      nlinarith
    have hrc_dv : rc + dv ≤ 89 / 200 := by linarith
    have hrc_dv_nn : 0 ≤ rc + dv := by positivity
    nlinarith
  · exact intermediate_chebyshev_3_50_five_cover c2 c3 rho hc3 (by nlinarith) hpyth K hbase
  · exact diametral_chebyshev_11_100_five_cover c2 c3 rho hc11 (by nlinarith) hpyth K hbase
  · exact pythagorean_chebyshev_7_40_five_cover c2 c3 rho hc7 hpyth K hbase

/-- Direct `Admissible K` wrapper for any kernel-verified `StaircaseBox` certificate. -/
theorem staircaseBox_admissible_five_cover {box : StaircaseBox} {reg : StaircaseRegime}
    (hval : box.valid reg = true) (hden : 0 < reg.rhoSqDen)
    {K : Set E} (hK : Admissible K)
    {c2 c3 rho : ℝ} (hdisk : IsPlane2EnclosingDisk K c2 c3 rho)
    (hlo : ((reg.cLoNum : ℝ) / 200) ^ 2 ≤ c2 ^ 2 + c3 ^ 2)
    (hhi : c2 ^ 2 + c3 ^ 2 ≤ ((reg.cHiNum : ℝ) / 200) ^ 2)
    (hrho : rho ^ 2 ≤ (reg.rhoSqNum : ℝ) / (reg.rhoSqDen : ℝ)) :
    ∃ parts : Fin 5 → Set E,
      (K ⊆ ⋃ i, parts i) ∧
      ∀ i, ∀ x ∈ parts i, ∀ y ∈ parts i, dist x y ≤ 999 / 1000 := by
  have hhull := ThreeContactCellBounds.admissible_subset_inEquilateralHull hK
  have hcontact_eq : ∀ i : Fin 3, equilateralContact i = contact false i := by
    have hs3 : (Real.sqrt 3 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    intro i
    fin_cases i <;> ext m <;> fin_cases m <;> simp [equilateralContact, contact]
    · field_simp [hs3]; exact root_three_sq.symm
    · field_simp [hs3]; linarith [root_three_sq]
    · field_simp [hs3]; linarith [root_three_sq]
  refine staircaseBox_rotated_five_cover hval hden hlo hhi hrho K fun x hx => ?_
  refine ⟨(hhull x hx).1, ?_, hdisk.2 x hx⟩
  intro i
  rw [hcontact_eq i]
  have hle := (hhull x hx).2 i
  nlinarith [dist_nonneg (x := x) (y := contact false i)]

end

end TruthMines.BorsukLowDimension.ChebyshevJungStaircase
