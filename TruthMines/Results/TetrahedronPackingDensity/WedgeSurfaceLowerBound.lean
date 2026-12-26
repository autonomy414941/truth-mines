module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import TruthMines.Results.TetrahedronPackingDensity.CapSliceBound


/-!
# Universal Spherical / Radial-Cone Lower Bound `wedgeSurfaceLower`

This module proves that any open tetrahedral wedge `openWedge n₁ n₂ a₁ a₂` (`IsTetrahedralPair n₁ n₂`)
or open half-space cap `openHalfSpace m a` (`‖m‖ = 1`) meeting the open ball `Metric.ball 0 r`
(`0 ≤ r`) satisfies

`wedgeSurfaceLower r ≤ coneFraction W`.

The proof shifts the wedge planes inward to an interior witness `p₀ ∈ W ∩ B_r` (giving perpendicular
edge distance `e ≤ r`), projects both open hemispheres onto the disk `D₁` perpendicular to the edge
using iterated 2D polar coordinates and 1D Jacobian substitution, evaluates the radial integral
from the shifted apex in closed form as `wedgeRayKernel e z`, proves global convexity and
decreasingness of `z ↦ wedgeRayKernel e z` via its pure-`arctan` representation to obtain the
pointwise symmetric angular lower bound `G(e, z_+) + G(e, z_-) ≥ 2 G(e, cos φ)` on `[0, θ / 2]`,
and integrates `G(e, cos φ)` via its closed-form `arctan` antiderivative matching
`wedgeSurfaceLower_eq_arctan`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.TetrahedronPackingDensity

open MeasureTheory Measure Set Real intervalIntegral

private lemma measurable_polarCoord_symm : Measurable (polarCoord.symm : ℝ × ℝ → ℝ × ℝ) := by
  have heq : (polarCoord.symm : ℝ × ℝ → ℝ × ℝ) =
      fun p => (p.1 * Real.cos p.2, p.1 * Real.sin p.2) :=
    funext polarCoord_symm_apply
  rw [heq]
  exact ((continuous_fst.mul (Real.continuous_cos.comp continuous_snd)).prodMk
    (continuous_fst.mul (Real.continuous_sin.comp continuous_snd))).measurable

/-! ## Ray Kernel `wedgeRayKernel e z`: Formula, Radial Antiderivative, Monotonicity & Convexity -/

/-- Projected spherical surface density along a ray from an apex at distance `e ∈ (0, 1)` at
directional cosine `z`, written in pure-`arctan` form via `arccos_div_sqrt_one_add_sq`. -/
noncomputable def wedgeRayKernel (e z : ℝ) : ℝ :=
  let k := √(1 - e ^ 2)
  k - e * z * (Real.pi / 2 - Real.arctan (e * z / k))

lemma wedgeRayKernel_nonneg {e : ℝ} (_he0 : 0 < e) (he1 : e < 1) (z : ℝ) :
    0 ≤ wedgeRayKernel e z := by
  unfold wedgeRayKernel
  dsimp only []
  set k := √(1 - e ^ 2)
  have hk_pos : 0 < k := Real.sqrt_pos.mpr (by nlinarith)
  set u := e * z / k
  have hez : e * z = k * u := by dsimp [u]; field_simp [hk_pos.ne']
  rw [hez]
  have hfactor : k - k * u * (Real.pi / 2 - Real.arctan u) =
      k * (1 - u * (Real.pi / 2 - Real.arctan u)) := by ring
  rw [hfactor]
  refine mul_nonneg hk_pos.le ?_
  by_cases hu : u ≤ 0
  · have hpi : 0 ≤ Real.pi / 2 - Real.arctan u := by linarith [Real.arctan_lt_pi_div_two u]
    have : u * (Real.pi / 2 - Real.arctan u) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hu hpi
    linarith
  · have hu_pos : 0 < u := lt_of_not_ge hu
    let ψ := Real.arctan u
    have hψ_pos : 0 < ψ := Real.arctan_pos.mpr hu_pos
    have hψ_lt : ψ < Real.pi / 2 := Real.arctan_lt_pi_div_two u
    let α := Real.pi / 2 - ψ
    have hα_pos : 0 < α := by dsimp [α]; linarith
    have hα_lt : α < Real.pi / 2 := by dsimp [α]; linarith
    let f : ℝ → ℝ := fun t => Real.sin t - t * Real.cos t
    have hf_mono : MonotoneOn f (Icc 0 α) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 α) ?_ ?_ ?_
      · exact (Real.continuous_sin.sub (continuous_id.mul Real.continuous_cos)).continuousOn
      · intro t _
        exact (Real.differentiableAt_sin.sub
          (differentiableAt_id.mul Real.differentiableAt_cos)).differentiableWithinAt
      · intro t ht
        have htx : t ∈ Icc 0 α := interior_subset ht
        have hd : HasDerivAt f (t * Real.sin t) t := by
          have h1 : HasDerivAt f
              (Real.cos t - (1 * Real.cos t + t * (-Real.sin t))) t :=
            (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t))
          convert h1 using 1; ring
        rw [hd.deriv]
        exact mul_nonneg htx.1
          (Real.sin_nonneg_of_nonneg_of_le_pi htx.1 (by linarith [Real.pi_pos, htx.2]))
    have hf0 : f 0 = 0 := by simp [f]
    have hfα : 0 ≤ f α := by
      have := hf_mono (left_mem_Icc.mpr hα_pos.le) (right_mem_Icc.mpr hα_pos.le) hα_pos.le
      linarith
    have hsin_α_pos : 0 < Real.sin α :=
      Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith [Real.pi_pos])
    have hu_tan : u = Real.cos α / Real.sin α := by
      have htan : Real.tan ψ = u := Real.tan_arctan u
      have hsin_eq : Real.sin ψ = Real.cos α := by
        have h : ψ = Real.pi / 2 - α := by dsimp [α]; ring
        rw [h]; exact Real.sin_pi_div_two_sub α
      have hcos_eq : Real.cos ψ = Real.sin α := by
        have h : ψ = Real.pi / 2 - α := by dsimp [α]; ring
        rw [h]; exact Real.cos_pi_div_two_sub α
      rw [← htan, Real.tan_eq_sin_div_cos, hsin_eq, hcos_eq]
    have hprod_le : u * α ≤ 1 := by
      rw [hu_tan, div_mul_eq_mul_div, div_le_one hsin_α_pos]
      dsimp [f] at hfα; linarith
    change 0 ≤ 1 - u * α
    linarith

/-- Derivative of `z ↦ wedgeRayKernel e z` for `0 < e < 1`. -/
lemma hasDerivAt_wedgeRayKernel {e : ℝ} (_he0 : 0 < e) (he1 : e < 1) (z : ℝ) :
    let k := √(1 - e ^ 2)
    let u := e * z / k
    HasDerivAt (wedgeRayKernel e) (e * (Real.arctan u - Real.pi / 2 + u / (1 + u ^ 2))) z := by
  intro k u
  have hk_pos : 0 < k := Real.sqrt_pos.mpr (by nlinarith)
  have hu_d : HasDerivAt (fun t : ℝ => e * t / k) (e * 1 / k) z :=
    ((hasDerivAt_id z).const_mul e).div_const k
  rw [mul_one] at hu_d
  have hatan_d := (Real.hasDerivAt_arctan u).comp z hu_d
  have hsub_d : HasDerivAt (fun t : ℝ => Real.pi / 2 - Real.arctan (e * t / k))
      (0 - (1 / (1 + u ^ 2)) * (e / k)) z :=
    (hasDerivAt_const z (Real.pi / 2)).sub hatan_d
  have hmul_d : HasDerivAt (fun t : ℝ => (e * t) * (Real.pi / 2 - Real.arctan (e * t / k)))
      ((e * 1) * (Real.pi / 2 - Real.arctan u) +
        (e * z) * (0 - (1 / (1 + u ^ 2)) * (e / k))) z :=
    ((hasDerivAt_id z).const_mul e).mul hsub_d
  have htot : HasDerivAt (wedgeRayKernel e)
      (0 - ((e * 1) * (Real.pi / 2 - Real.arctan u) +
        (e * z) * (0 - (1 / (1 + u ^ 2)) * (e / k)))) z :=
    (hasDerivAt_const z k).sub hmul_d
  convert htot using 1
  have hez : e * z = k * u := by dsimp [u]; field_simp [hk_pos.ne']
  rw [hez]
  have h1u : 1 + u ^ 2 ≠ 0 := by positivity
  field_simp [hk_pos.ne', h1u]
  ring

private lemma arctan_sub_pi_div_two_add_rat_nonpos (u : ℝ) :
    Real.arctan u - Real.pi / 2 + u / (1 + u ^ 2) ≤ 0 := by
  by_cases hu : u ≤ 0
  · have h1 : Real.arctan u ≤ 0 := by
      rw [← Real.arctan_zero]; exact Real.arctan_mono hu
    have h2 : u / (1 + u ^ 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hu (by positivity)
    linarith [Real.pi_pos]
  · have hu_pos : 0 < u := lt_of_not_ge hu
    let ψ := Real.arctan u
    have hψ_lt : ψ < Real.pi / 2 := Real.arctan_lt_pi_div_two u
    let α := Real.pi / 2 - ψ
    have hα_pos : 0 < α := by dsimp [α]; linarith
    have h2α_nn : 0 ≤ 2 * α := by linarith
    have hsin_le : Real.sin (2 * α) ≤ 2 * α := Real.sin_le h2α_nn
    have hrat_eq : u / (1 + u ^ 2) = (1 / 2 : ℝ) * Real.sin (2 * α) := by
      have htan : Real.tan ψ = u := Real.tan_arctan u
      have hcos_pos : 0 < Real.cos ψ :=
        Real.cos_pos_of_mem_Ioo ⟨Real.neg_pi_div_two_lt_arctan u, hψ_lt⟩
      have h1 : u / (1 + u ^ 2) = Real.sin ψ * Real.cos ψ := by
        rw [← htan, Real.tan_eq_sin_div_cos]
        have hcs := Real.cos_sq_add_sin_sq ψ
        field_simp [hcos_pos.ne']
        rw [hcs, mul_one]
      rw [h1]
      have hsin2 : Real.sin (2 * α) = 2 * Real.sin ψ * Real.cos ψ := by
        rw [Real.sin_two_mul, show Real.sin α = Real.cos ψ by
          dsimp [α]; exact Real.sin_pi_div_two_sub ψ,
          show Real.cos α = Real.sin ψ by
          dsimp [α]; exact Real.cos_pi_div_two_sub ψ]
        ring
      linarith
    rw [hrat_eq]
    change ψ - Real.pi / 2 + 1 / 2 * Real.sin (2 * α) ≤ 0
    dsimp [α] at hsin_le
    linarith

/-- `z ↦ wedgeRayKernel e z` is globally antitone (nonincreasing) on `ℝ` for `0 < e < 1`. -/
lemma antitone_wedgeRayKernel {e : ℝ} (he0 : 0 < e) (he1 : e < 1) :
    Antitone (wedgeRayKernel e) := by
  intro z₁ z₂ hz
  have hanti : AntitoneOn (wedgeRayKernel e) (Icc z₁ z₂) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc z₁ z₂) ?_ ?_ ?_
    · exact fun t _ => (hasDerivAt_wedgeRayKernel he0 he1 t).continuousAt.continuousWithinAt
    · exact fun t _ => (hasDerivAt_wedgeRayKernel he0 he1 t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(hasDerivAt_wedgeRayKernel he0 he1 t).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos he0.le (arctan_sub_pi_div_two_add_rat_nonpos _)
  exact hanti (left_mem_Icc.mpr hz) (right_mem_Icc.mpr hz) hz

private lemma monotone_wedgeRayKernel_deriv {e : ℝ} (he0 : 0 < e) (he1 : e < 1) :
    let k := √(1 - e ^ 2)
    Monotone (fun z : ℝ => e * (Real.arctan (e * z / k) - Real.pi / 2 +
      (e * z / k) / (1 + (e * z / k) ^ 2))) := by
  intro k
  have hk_pos : 0 < k := Real.sqrt_pos.mpr (by nlinarith)
  have hq_mono : Monotone (fun u : ℝ => Real.arctan u - Real.pi / 2 + u / (1 + u ^ 2)) := by
    intro u₁ u₂ hu
    let q : ℝ → ℝ := fun u => Real.arctan u - Real.pi / 2 + u / (1 + u ^ 2)
    have hq_d : ∀ u : ℝ, HasDerivAt q (2 / (1 + u ^ 2) ^ 2) u := by
      intro u
      have h1u : 1 + u ^ 2 ≠ 0 := by positivity
      have hd_div : HasDerivAt (fun t : ℝ => t / (1 + t ^ 2))
          ((1 * (1 + u ^ 2) - u * (0 + (2 : ℝ) * u ^ (2 - 1))) / (1 + u ^ 2) ^ 2) u :=
        (hasDerivAt_id u).div ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_pow 2 u)) h1u
      have hd_tot : HasDerivAt q
          (1 / (1 + u ^ 2) - 0 +
            (1 * (1 + u ^ 2) - u * (0 + (2 : ℝ) * u ^ (2 - 1))) / (1 + u ^ 2) ^ 2) u :=
        ((Real.hasDerivAt_arctan u).sub (hasDerivAt_const u (Real.pi / 2))).add hd_div
      convert hd_tot using 1
      field_simp [h1u]; ring
    have hm : MonotoneOn q (Icc u₁ u₂) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc u₁ u₂) ?_ ?_ ?_
      · exact fun t _ => (hq_d t).continuousAt.continuousWithinAt
      · exact fun t _ => (hq_d t).differentiableAt.differentiableWithinAt
      · intro t _; rw [(hq_d t).deriv]; positivity
    exact hm (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu
  intro z₁ z₂ hz
  have hu_le : e * z₁ / k ≤ e * z₂ / k :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz he0.le) hk_pos.le
  exact mul_le_mul_of_nonneg_left (hq_mono hu_le) he0.le

/-- Pointwise symmetric pair inequality for `wedgeRayKernel`: for any `0 < e < 1`, any unit 2D
vector `w = (w₁, w₂)` (`w₁² + w₂² = 1`), and any `φ` with `0 ≤ cos φ`,
`wedgeRayKernel e (w₁ cos φ + w₂ sin φ) + wedgeRayKernel e (w₁ cos φ - w₂ sin φ) ≥
  2 * wedgeRayKernel e (cos φ)`. -/
lemma wedgeRayKernel_symm_pair_ge {e : ℝ} (he0 : 0 < e) (he1 : e < 1)
    (w : ℝ × ℝ) (hw : w.1 ^ 2 + w.2 ^ 2 = 1) {φ : ℝ} (hcos : 0 ≤ Real.cos φ) :
    2 * wedgeRayKernel e (Real.cos φ) ≤
      wedgeRayKernel e (w.1 * Real.cos φ + w.2 * Real.sin φ) +
        wedgeRayKernel e (w.1 * Real.cos φ - w.2 * Real.sin φ) := by
  let m := w.1 * Real.cos φ
  let δ := |w.2 * Real.sin φ|
  have hδ_nn : 0 ≤ δ := abs_nonneg _
  have hsum_abs : wedgeRayKernel e (m + w.2 * Real.sin φ) +
      wedgeRayKernel e (m - w.2 * Real.sin φ) =
      wedgeRayKernel e (m + δ) + wedgeRayKernel e (m - δ) := by
    dsimp [δ]
    rcases le_or_gt 0 (w.2 * Real.sin φ) with hnn | hneg
    · rw [abs_of_nonneg hnn]
    · rw [abs_of_neg hneg]
      have h1 : m + -(w.2 * Real.sin φ) = m - w.2 * Real.sin φ := by ring
      have h2 : m - -(w.2 * Real.sin φ) = m + w.2 * Real.sin φ := by ring
      rw [h1, h2, add_comm]
  rw [hsum_abs]
  let hfn : ℝ → ℝ := fun t =>
    wedgeRayKernel e (m + t) + wedgeRayKernel e (m - t) - 2 * wedgeRayKernel e m
  let g' : ℝ → ℝ := fun z =>
    e * (Real.arctan (e * z / √(1 - e ^ 2)) - Real.pi / 2 +
      (e * z / √(1 - e ^ 2)) / (1 + (e * z / √(1 - e ^ 2)) ^ 2))
  have hg'_mono := monotone_wedgeRayKernel_deriv he0 he1
  have hh_deriv : ∀ t : ℝ, HasDerivAt hfn (g' (m + t) - g' (m - t)) t := by
    intro t
    have hd1 := (hasDerivAt_wedgeRayKernel he0 he1 (m + t)).comp t
      ((hasDerivAt_const t m).add (hasDerivAt_id t))
    have hd2 := (hasDerivAt_wedgeRayKernel he0 he1 (m - t)).comp t
      ((hasDerivAt_const t m).sub (hasDerivAt_id t))
    have hd3 : HasDerivAt hfn (g' (m + t) * (0 + 1) + g' (m - t) * (0 - 1) - 0) t :=
      (hd1.add hd2).sub (hasDerivAt_const t (2 * wedgeRayKernel e m))
    convert hd3 using 1; ring
  have hh_mono : MonotoneOn hfn (Icc 0 δ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 δ) ?_ ?_ ?_
    · exact fun t _ => (hh_deriv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hh_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      have htx : t ∈ Icc 0 δ := interior_subset ht
      rw [(hh_deriv t).deriv]
      have : g' (m - t) ≤ g' (m + t) := hg'_mono (by linarith [htx.1])
      linarith
  have hh0 : hfn 0 = 0 := by simp [hfn]; ring
  have hmid : 2 * wedgeRayKernel e m ≤ wedgeRayKernel e (m + δ) + wedgeRayKernel e (m - δ) := by
    have := hh_mono (left_mem_Icc.mpr hδ_nn) (right_mem_Icc.mpr hδ_nn) hδ_nn
    dsimp [hfn] at this; linarith
  have hw1_le : w.1 ≤ 1 := by nlinarith [sq_nonneg w.2, sq_nonneg (w.1 - 1)]
  have hm_le : m ≤ Real.cos φ := by
    dsimp [m]
    calc w.1 * Real.cos φ ≤ 1 * Real.cos φ := mul_le_mul_of_nonneg_right hw1_le hcos
      _ = Real.cos φ := one_mul _
  have hG_le : wedgeRayKernel e (Real.cos φ) ≤ wedgeRayKernel e m :=
    antitone_wedgeRayKernel he0 he1 hm_le
  linarith

/-! ## Closed-Form Radial Integral and Angular Integral for `wedgeRayKernel` -/

lemma lintegral_ray_radial_eq {e : ℝ} (_he0 : 0 < e) (he1 : e < 1) (z : ℝ) :
    let Rz := √(1 - e ^ 2 + e ^ 2 * z ^ 2)
    (∫⁻ t in Ioo 0 (Rz - e * z), ENNReal.ofReal (t / √(1 - e ^ 2 - 2 * e * t * z - t ^ 2))) =
      ENNReal.ofReal (wedgeRayKernel e z) := by
  intro Rz
  have h1me2 : 0 < 1 - e ^ 2 := by nlinarith
  have hRz2_pos : 0 < 1 - e ^ 2 + e ^ 2 * z ^ 2 := by nlinarith [sq_nonneg (e * z)]
  have hRz_pos : 0 < Rz := Real.sqrt_pos.mpr hRz2_pos
  have hRz_sq : Rz ^ 2 = 1 - e ^ 2 + e ^ 2 * z ^ 2 := Real.sq_sqrt hRz2_pos.le
  have habs_ez : |e * z| < Rz := by
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
    nlinarith
  set T := Rz - e * z
  let ψ₀ := Real.arcsin (e * z / Rz)
  have hrat_abs : |e * z / Rz| < 1 := by
    rw [abs_div, abs_of_pos hRz_pos, div_lt_one hRz_pos]; exact habs_ez
  have hψ0_gt : -(Real.pi / 2) < ψ₀ := by
    have hlt1 : -(e * z / Rz) < 1 := by linarith [(abs_lt.mp hrat_abs).1]
    have hneg_lt : Real.arcsin (-(e * z / Rz)) < Real.pi / 2 :=
      Real.arcsin_lt_pi_div_two.mpr hlt1
    rw [Real.arcsin_neg] at hneg_lt
    dsimp [ψ₀]; linarith
  have hψ0_lt : ψ₀ < Real.pi / 2 :=
    Real.arcsin_lt_pi_div_two.mpr (abs_lt.mp hrat_abs).2
  let τ : ℝ → ℝ := fun ψ => Rz * Real.sin ψ - e * z
  have hτ_deriv : ∀ ψ : ℝ, HasDerivAt τ (Rz * Real.cos ψ) ψ := by
    intro ψ
    have hd : HasDerivAt τ (Rz * Real.cos ψ - 0) ψ :=
      ((Real.hasDerivAt_sin ψ).const_mul Rz).sub (hasDerivAt_const ψ (e * z))
    rwa [sub_zero] at hd
  have hτ_inj : Set.InjOn τ (Ioo ψ₀ (Real.pi / 2)) := by
    intro a ha b hb hab
    dsimp [τ] at hab
    have hsin_eq : Real.sin a = Real.sin b :=
      mul_left_cancel₀ hRz_pos.ne' (by linarith)
    exact Real.injOn_sin
      ⟨by linarith [ha.1], ha.2.le⟩ ⟨by linarith [hb.1], hb.2.le⟩ hsin_eq
  have hsin_ψ0 : Real.sin ψ₀ = e * z / Rz :=
    Real.sin_arcsin (le_of_lt (abs_lt.mp hrat_abs).1) (le_of_lt (abs_lt.mp hrat_abs).2)
  have hτ_img : τ '' Ioo ψ₀ (Real.pi / 2) = Ioo 0 T := by
    ext t
    constructor
    · rintro ⟨ψ, ⟨h1, h2⟩, rfl⟩
      dsimp [τ, T]
      have hsin_gt : e * z / Rz < Real.sin ψ := by
        rw [← hsin_ψ0]
        exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) h2.le h1
      have hsin_lt : Real.sin ψ < 1 := by
        rw [← Real.sin_pi_div_two]
        exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl h2
      have hgt0 : e * z < Rz * Real.sin ψ := by
        have := (div_lt_iff₀' hRz_pos).mp hsin_gt; linarith
      exact ⟨by linarith, by nlinarith⟩
    · rintro ⟨ht0, htT⟩
      let y := (t + e * z) / Rz
      have hy_gt : e * z / Rz < y := by
        dsimp [y]; exact div_lt_div_of_pos_right (by linarith) hRz_pos
      have hy_lt1 : y < 1 := by
        dsimp [y]; rw [div_lt_one hRz_pos]; dsimp [T] at htT; linarith
      have hy_gt_m1 : -1 < y := lt_trans (abs_lt.mp hrat_abs).1 hy_gt
      refine ⟨Real.arcsin y, ⟨?_, Real.arcsin_lt_pi_div_two.mpr hy_lt1⟩, ?_⟩
      · dsimp [ψ₀]
        exact Real.arcsin_lt_arcsin (le_of_lt (abs_lt.mp hrat_abs).1) hy_gt hy_lt1.le
      · dsimp [τ]
        rw [Real.sin_arcsin hy_gt_m1.le hy_lt1.le]
        dsimp [y]; field_simp [hRz_pos.ne']; ring
  rw [← hτ_img,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      (fun ψ _ => (hτ_deriv ψ).hasDerivWithinAt) hτ_inj]
  have hcongr : ∀ ψ ∈ Ioo ψ₀ (Real.pi / 2),
      ENNReal.ofReal |Rz * Real.cos ψ| *
        ENNReal.ofReal (τ ψ / √(1 - e ^ 2 - 2 * e * τ ψ * z - τ ψ ^ 2)) =
        ENNReal.ofReal (Rz * Real.sin ψ - e * z) := by
    intro ψ hψ
    have hcos_pos : 0 < Real.cos ψ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hψ.1], hψ.2⟩
    have hrhs_pos : 0 < Rz * Real.cos ψ := mul_pos hRz_pos hcos_pos
    have hrad : √(1 - e ^ 2 - 2 * e * τ ψ * z - τ ψ ^ 2) = Rz * Real.cos ψ := by
      have hpoly : 1 - e ^ 2 - 2 * e * τ ψ * z - τ ψ ^ 2 = (Rz * Real.cos ψ) ^ 2 := by
        dsimp [τ]
        have hcs := Real.cos_sq_add_sin_sq ψ
        calc 1 - e ^ 2 - 2 * e * (Rz * Real.sin ψ - e * z) * z - (Rz * Real.sin ψ - e * z) ^ 2
            = (1 - e ^ 2 + e ^ 2 * z ^ 2) - Rz ^ 2 * Real.sin ψ ^ 2 := by ring
          _ = Rz ^ 2 * (1 - Real.sin ψ ^ 2) := by rw [← hRz_sq]; ring
          _ = (Rz * Real.cos ψ) ^ 2 := by nlinarith [hcs]
      rw [hpoly, Real.sqrt_sq hrhs_pos.le]
    rw [abs_of_pos hrhs_pos, hrad,
      ← ENNReal.ofReal_mul hrhs_pos.le, mul_div_cancel₀ _ hrhs_pos.ne']
  rw [setLIntegral_congr_fun measurableSet_Ioo hcongr,
    lintegral_Ioo_ofReal_eq_intervalIntegral
      (f := fun ψ => Rz * Real.sin ψ - e * z) hψ0_lt.le
      ((continuous_const.mul Real.continuous_sin).sub continuous_const).continuousOn
      (fun ψ hψ => by
        have hmem : τ ψ ∈ τ '' Ioo ψ₀ (Real.pi / 2) := ⟨ψ, hψ, rfl⟩
        rw [hτ_img] at hmem; exact hmem.1.le)]
  let A : ℝ → ℝ := fun ψ => (-Rz) * Real.cos ψ - (e * z) * ψ
  have hA_cont : ContinuousOn A (Icc ψ₀ (Real.pi / 2)) :=
    ((continuous_const.mul Real.continuous_cos).sub
      (continuous_const.mul continuous_id)).continuousOn
  have hA_deriv : ∀ ψ ∈ Ioo ψ₀ (Real.pi / 2),
      HasDerivAt A (Rz * Real.sin ψ - e * z) ψ := by
    intro ψ _
    have hd : HasDerivAt A ((-Rz) * (-Real.sin ψ) - (e * z) * 1) ψ :=
      ((Real.hasDerivAt_cos ψ).const_mul (-Rz)).sub ((hasDerivAt_id ψ).const_mul (e * z))
    convert hd using 1; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hψ0_lt.le hA_cont hA_deriv
    (((continuous_const.mul Real.continuous_sin).sub continuous_const).intervalIntegrable
      ψ₀ (Real.pi / 2))
  rw [hftc]
  congr 1
  dsimp [A]
  rw [Real.cos_pi_div_two, mul_zero]
  have hcos_ψ0 : Rz * Real.cos ψ₀ = √(1 - e ^ 2) := by
    dsimp [ψ₀]
    rw [Real.cos_arcsin]
    have h1 : Rz * √(1 - (e * z / Rz) ^ 2) = √(Rz ^ 2 * (1 - (e * z / Rz) ^ 2)) := by
      rw [Real.sqrt_mul (sq_nonneg Rz), Real.sqrt_sq hRz_pos.le]
    rw [h1]
    congr 1
    field_simp [hRz_pos.ne']
    linarith [hRz_sq]
  have hψ0_atan : ψ₀ = Real.arctan (e * z / √(1 - e ^ 2)) := by
    have harc1 : Real.arccos (e * z / Rz) = Real.pi / 2 - ψ₀ :=
      Real.arccos_eq_pi_div_two_sub_arcsin (e * z / Rz)
    set k := √(1 - e ^ 2)
    have hk_pos : 0 < k := Real.sqrt_pos.mpr h1me2
    have hk_sq : k ^ 2 = 1 - e ^ 2 := Real.sq_sqrt h1me2.le
    have hrat_eq : e * z / Rz = (e * z / k) / √(1 + (e * z / k) ^ 2) := by
      have hden : √(1 + (e * z / k) ^ 2) = Rz / k := by
        have hsum : 1 + (e * z / k) ^ 2 = (Rz / k) ^ 2 := by
          field_simp [hk_pos.ne']
          nlinarith [hk_sq, hRz_sq]
        rw [hsum, Real.sqrt_sq (div_nonneg hRz_pos.le hk_pos.le)]
      rw [hden]
      field_simp [hk_pos.ne', hRz_pos.ne']
    rw [hrat_eq, arccos_div_sqrt_one_add_sq] at harc1
    linarith
  have hmul_cos : -Rz * Real.cos ψ₀ = -(Rz * Real.cos ψ₀) := by ring
  rw [hmul_cos, hcos_ψ0, hψ0_atan]
  unfold wedgeRayKernel
  dsimp only []
  ring

private noncomputable def wedgeAngleAntideriv (e φ : ℝ) : ℝ :=
  let k := √(1 - e ^ 2)
  Real.arctan (k * Real.sin φ / Real.cos φ) -
    e * Real.sin φ * (Real.pi / 2 - Real.arctan (e * Real.cos φ / k))

private lemma hasDerivAt_wedgeAngleAntideriv {e : ℝ} (_he0 : 0 < e) (he1 : e < 1)
    {φ : ℝ} (hcos_pos : 0 < Real.cos φ) :
    HasDerivAt (wedgeAngleAntideriv e) (wedgeRayKernel e (Real.cos φ)) φ := by
  set k := √(1 - e ^ 2)
  have h1me2 : 0 < 1 - e ^ 2 := by nlinarith
  have hk_pos : 0 < k := Real.sqrt_pos.mpr h1me2
  have hk_sq : k ^ 2 = 1 - e ^ 2 := Real.sq_sqrt h1me2.le
  let u₁ := k * Real.sin φ / Real.cos φ
  have hd_u1 : HasDerivAt (fun t : ℝ => k * Real.sin t / Real.cos t)
      (((k * Real.cos φ) * Real.cos φ - (k * Real.sin φ) * (-Real.sin φ)) / Real.cos φ ^ 2) φ :=
    ((Real.hasDerivAt_sin φ).const_mul k).div (Real.hasDerivAt_cos φ) hcos_pos.ne'
  have hd_atan1 := (Real.hasDerivAt_arctan u₁).comp φ hd_u1
  let u₂ := e * Real.cos φ / k
  have hd_u2 : HasDerivAt (fun t : ℝ => e * Real.cos t / k)
      ((e * (-Real.sin φ)) / k) φ :=
    ((Real.hasDerivAt_cos φ).const_mul e).div_const k
  have hd_atan2 := (Real.hasDerivAt_arctan u₂).comp φ hd_u2
  have hd_sub2 : HasDerivAt (fun t : ℝ => Real.pi / 2 - Real.arctan (e * Real.cos t / k))
      (0 - (1 / (1 + u₂ ^ 2)) * ((e * (-Real.sin φ)) / k)) φ :=
    (hasDerivAt_const φ (Real.pi / 2)).sub hd_atan2
  have hd_term2 : HasDerivAt
      (fun t : ℝ => (e * Real.sin t) * (Real.pi / 2 - Real.arctan (e * Real.cos t / k)))
      ((e * Real.cos φ) * (Real.pi / 2 - Real.arctan u₂) +
        (e * Real.sin φ) * (0 - (1 / (1 + u₂ ^ 2)) * ((e * (-Real.sin φ)) / k))) φ :=
    ((Real.hasDerivAt_sin φ).const_mul e).mul hd_sub2
  have hd_tot : HasDerivAt (wedgeAngleAntideriv e)
      ((1 / (1 + u₁ ^ 2)) *
          (((k * Real.cos φ) * Real.cos φ - (k * Real.sin φ) * (-Real.sin φ)) / Real.cos φ ^ 2) -
        ((e * Real.cos φ) * (Real.pi / 2 - Real.arctan u₂) +
          (e * Real.sin φ) * (0 - (1 / (1 + u₂ ^ 2)) * ((e * (-Real.sin φ)) / k)))) φ :=
    hd_atan1.sub hd_term2
  convert hd_tot using 1
  unfold wedgeRayKernel
  dsimp only [u₁, u₂]
  change k - e * Real.cos φ * (Real.pi / 2 - Real.arctan (e * Real.cos φ / k)) = _
  have hcs := Real.cos_sq_add_sin_sq φ
  have hc2 : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := by linarith [hcs]
  have hden1 : 1 + (k * Real.sin φ / Real.cos φ) ^ 2 ≠ 0 := by positivity
  have hden2 : 1 + (e * Real.cos φ / k) ^ 2 ≠ 0 := by positivity
  have hpos_d : 0 < 1 - e ^ 2 * Real.sin φ ^ 2 := by
    have hs2_le : Real.sin φ ^ 2 ≤ 1 := by nlinarith [hcs, sq_nonneg (Real.cos φ)]
    nlinarith
  have hf1 : (1 / (1 + (k * Real.sin φ / Real.cos φ) ^ 2)) *
      (((k * Real.cos φ) * Real.cos φ - (k * Real.sin φ) * (-Real.sin φ)) / Real.cos φ ^ 2) =
      k / (1 - e ^ 2 * Real.sin φ ^ 2) := by
    have h1 : 1 + (k * Real.sin φ / Real.cos φ) ^ 2 =
        (1 - e ^ 2 * Real.sin φ ^ 2) / Real.cos φ ^ 2 := by
      rw [div_pow, one_add_div (pow_ne_zero 2 hcos_pos.ne')]
      congr 1
      rw [mul_pow, hk_sq, hc2]; ring
    have h2 : (k * Real.cos φ) * Real.cos φ - (k * Real.sin φ) * (-Real.sin φ) = k := by
      calc (k * Real.cos φ) * Real.cos φ - (k * Real.sin φ) * (-Real.sin φ)
          = k * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
        _ = k := by rw [hcs, mul_one]
    rw [h1, h2]
    field_simp [hcos_pos.ne', hpos_d.ne']
  have hf2 : (e * Real.sin φ) * (0 - (1 / (1 + (e * Real.cos φ / k) ^ 2)) *
      ((e * (-Real.sin φ)) / k)) =
      (k * e ^ 2 * Real.sin φ ^ 2) / (1 - e ^ 2 * Real.sin φ ^ 2) := by
    have h1 : 1 + (e * Real.cos φ / k) ^ 2 =
        (1 - e ^ 2 * Real.sin φ ^ 2) / k ^ 2 := by
      rw [div_pow, one_add_div (pow_ne_zero 2 hk_pos.ne')]
      congr 1
      rw [mul_pow, hk_sq, hc2]; ring
    rw [h1]
    field_simp [hk_pos.ne', hpos_d.ne']; ring
  rw [hf1, hf2]
  have hdiff_k : k / (1 - e ^ 2 * Real.sin φ ^ 2) -
      (k * e ^ 2 * Real.sin φ ^ 2) / (1 - e ^ 2 * Real.sin φ ^ 2) = k := by
    field_simp [hpos_d.ne']
  linarith [hdiff_k]

lemma integral_wedgeRayKernel_cos_eq {e : ℝ} (he0 : 0 < e) (he1 : e < 1) :
    (∫ φ in (0 : ℝ)..(dihedralTheta / 2), wedgeRayKernel e (Real.cos φ)) =
      Real.pi * wedgeSurfaceLower e := by
  have hθ_eq : dihedralTheta / 2 = Real.arctan (1 / √2) := by
    rw [dihedralTheta_eq_two_arctan]; ring
  have hθ_pos : 0 < dihedralTheta / 2 := by
    rw [hθ_eq]; exact Real.arctan_pos.mpr (by positivity)
  have hθ_lt : dihedralTheta / 2 < Real.pi / 2 := by
    rw [hθ_eq]; exact Real.arctan_lt_pi_div_two _
  have hcos_pos_on : ∀ φ ∈ Icc 0 (dihedralTheta / 2), 0 < Real.cos φ := fun φ hφ =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], lt_of_le_of_lt hφ.2 hθ_lt⟩
  have hH_cont : ContinuousOn (wedgeAngleAntideriv e) (Icc 0 (dihedralTheta / 2)) :=
    fun φ hφ => (hasDerivAt_wedgeAngleAntideriv he0 he1 (hcos_pos_on φ hφ)).continuousAt.continuousWithinAt
  have hH_deriv : ∀ φ ∈ Ioo 0 (dihedralTheta / 2),
      HasDerivAt (wedgeAngleAntideriv e) (wedgeRayKernel e (Real.cos φ)) φ :=
    fun φ hφ => hasDerivAt_wedgeAngleAntideriv he0 he1 (hcos_pos_on φ ⟨hφ.1.le, hφ.2.le⟩)
  have hG_cont : Continuous (fun φ : ℝ => wedgeRayKernel e (Real.cos φ)) :=
    (continuous_iff_continuousAt.mpr fun z =>
      (hasDerivAt_wedgeRayKernel he0 he1 z).continuousAt).comp Real.continuous_cos
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hθ_pos.le hH_cont hH_deriv
    (hG_cont.intervalIntegrable 0 (dihedralTheta / 2))
  rw [hftc]
  have hH0 : wedgeAngleAntideriv e 0 = 0 := by
    unfold wedgeAngleAntideriv; simp
  rw [hH0, sub_zero, wedgeSurfaceLower_eq_arctan he0.le he1,
    mul_div_cancel₀ _ Real.pi_pos.ne', hθ_eq]
  unfold wedgeAngleAntideriv
  dsimp only []
  have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hs3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have h1p : √(1 + (1 / √2) ^ 2) = √3 / √2 := by
    have hval : (1 : ℝ) + (1 / √2) ^ 2 = 3 / 2 := by
      rw [one_div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hval, Real.sqrt_div (by norm_num) 2]
  have hsin_val : Real.sin (Real.arctan (1 / √2)) = 1 / √3 := by
    rw [Real.sin_arctan, h1p]
    field_simp [hs2.ne', hs3.ne']
  have hcos_val : Real.cos (Real.arctan (1 / √2)) = √2 / √3 := by
    rw [Real.cos_arctan, h1p]
    field_simp [hs2.ne', hs3.ne']
  have h1me2 : 0 < 1 - e ^ 2 := by nlinarith
  have harg1 : √(1 - e ^ 2) * Real.sin (Real.arctan (1 / √2)) / Real.cos (Real.arctan (1 / √2)) =
      √((1 - e ^ 2) / 2) := by
    rw [hsin_val, hcos_val, Real.sqrt_div h1me2.le 2]
    field_simp [hs2.ne', hs3.ne']
  have harg2 : e * Real.cos (Real.arctan (1 / √2)) / √(1 - e ^ 2) =
      √(2 * e ^ 2 / (3 * (1 - e ^ 2))) := by
    rw [hcos_val]
    have hnn : 0 ≤ e * (√2 / √3) / √(1 - e ^ 2) := by positivity
    rw [← Real.sqrt_sq hnn]
    congr 1
    field_simp [hs3.ne', (Real.sqrt_pos.mpr h1me2).ne']
    rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num), Real.sq_sqrt h1me2.le]
    ring
  rw [harg1, harg2, hsin_val]
  ring

/-! ## Hemisphere-to-Disk Projection Lower Bound for Cylindrical Wedges -/

private lemma coneFraction_ge_disk_projection (u₀ u₁ : E3)
    (hu0 : ‖u₀‖ = 1) (hu1 : ‖u₁‖ = 1) (h01 : @inner ℝ E3 _ u₀ u₁ = 0)
    (W : Set E3) (U₂ : Set (ℝ × ℝ)) (hU₂o : IsOpen U₂)
    (hU₂_disk : U₂ ⊆ {u : ℝ × ℝ | u.1 ^ 2 + u.2 ^ 2 < 1})
    (hU₂_sub : ∀ x : E3, ‖x‖ = 1 →
      (@inner ℝ E3 _ u₀ x, @inner ℝ E3 _ u₁ x) ∈ U₂ → x ∈ W) :
    ((∫⁻ u : ℝ × ℝ, U₂.indicator
        (fun u => ENNReal.ofReal (1 / √(1 - u.1 ^ 2 - u.2 ^ 2))) u).toReal) / (2 * Real.pi) ≤
      coneFraction W := by
  let ec := orthoCoordEquiv u₀ u₁ hu0 hu1 h01
  have hmp := measurePreserving_orthoCoordEquiv u₀ u₁ hu0 hu1 h01
  let norm3 : ℝ × (ℝ × ℝ) → ℝ := fun q => √(q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2)
  let proj : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun q => (q.2.1 / norm3 q, q.2.2 / norm3 q)
  let Qpos : Set (ℝ × (ℝ × ℝ)) :=
    {q | 0 < q.1 ∧ 0 < q.2.1 ^ 2 + q.2.2 ^ 2 ∧ q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 < 1 ∧ proj q ∈ U₂}
  let Qneg : Set (ℝ × (ℝ × ℝ)) :=
    {q | q.1 < 0 ∧ 0 < q.2.1 ^ 2 + q.2.2 ^ 2 ∧ q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 < 1 ∧ proj q ∈ U₂}
  have hcn3 : Continuous norm3 :=
    Real.continuous_sqrt.comp
      (((continuous_fst.pow 2).add ((continuous_fst.comp continuous_snd).pow 2)).add
        ((continuous_snd.comp continuous_snd).pow 2))
  -- Prove openness of Qpos and Qneg directly via isOpen_iff_mem_nhds!
  have hproj_cat : ∀ q : ℝ × (ℝ × ℝ), 0 < q.2.1 ^ 2 + q.2.2 ^ 2 → ContinuousAt proj q := by
    intro q hq
    have hne : norm3 q ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg q.1])).ne'
    exact ContinuousAt.prodMk
      (((continuous_fst.comp continuous_snd).continuousAt).div hcn3.continuousAt hne)
      (((continuous_snd.comp continuous_snd).continuousAt).div hcn3.continuousAt hne)
  have hQpos_o : IsOpen Qpos := by
    rw [isOpen_iff_mem_nhds]
    rintro q ⟨hq1, hq2, hq3, hq4⟩
    have h1 := (isOpen_lt (continuous_const : Continuous fun _ : ℝ × (ℝ × ℝ) => (0 : ℝ))
      continuous_fst).mem_nhds hq1
    have h2 := (isOpen_lt (continuous_const : Continuous fun _ : ℝ × (ℝ × ℝ) => (0 : ℝ))
      (((continuous_fst.comp continuous_snd).pow 2).add
        ((continuous_snd.comp continuous_snd).pow 2))).mem_nhds hq2
    have h3 := (isOpen_lt
      (((continuous_fst.pow 2).add ((continuous_fst.comp continuous_snd).pow 2)).add
        ((continuous_snd.comp continuous_snd).pow 2))
      (continuous_const : Continuous fun _ : ℝ × (ℝ × ℝ) => (1 : ℝ))).mem_nhds hq3
    have h4 := (hproj_cat q hq2).preimage_mem_nhds (hU₂o.mem_nhds hq4)
    exact Filter.mem_of_superset (Filter.inter_mem h1 (Filter.inter_mem h2 (Filter.inter_mem h3 h4)))
      fun _ ⟨a1, a2, a3, a4⟩ => ⟨a1, a2, a3, a4⟩
  have hQneg_o : IsOpen Qneg := by
    rw [isOpen_iff_mem_nhds]
    rintro q ⟨hq1, hq2, hq3, hq4⟩
    have h1 := (isOpen_lt continuous_fst
      (continuous_const : Continuous fun _ : ℝ × (ℝ × ℝ) => (0 : ℝ))).mem_nhds hq1
    have h2 := (isOpen_lt (continuous_const : Continuous fun _ : ℝ × (ℝ × ℝ) => (0 : ℝ))
      (((continuous_fst.comp continuous_snd).pow 2).add
        ((continuous_snd.comp continuous_snd).pow 2))).mem_nhds hq2
    have h3 := (isOpen_lt
      (((continuous_fst.pow 2).add ((continuous_fst.comp continuous_snd).pow 2)).add
        ((continuous_snd.comp continuous_snd).pow 2))
      (continuous_const : Continuous fun _ : ℝ × (ℝ × ℝ) => (1 : ℝ))).mem_nhds hq3
    have h4 := (hproj_cat q hq2).preimage_mem_nhds (hU₂o.mem_nhds hq4)
    exact Filter.mem_of_superset (Filter.inter_mem h1 (Filter.inter_mem h2 (Filter.inter_mem h3 h4)))
      fun _ ⟨a1, a2, a3, a4⟩ => ⟨a1, a2, a3, a4⟩
  have hdisj_pn : Disjoint Qpos Qneg := by
    rw [Set.disjoint_left]; intro q h1 h2; linarith [h1.1, h2.1]
  have hsub_cone : ec ⁻¹' (Qpos ∪ Qneg) ⊆ radialCone W := by
    intro x hx
    have hnorm := norm_sq_eq_orthoCoordEquiv u₀ u₁ hu0 hu1 h01 x
    have hcommon : 0 < (ec x).2.1 ^ 2 + (ec x).2.2 ^ 2 ∧
        (ec x).1 ^ 2 + (ec x).2.1 ^ 2 + (ec x).2.2 ^ 2 < 1 ∧ proj (ec x) ∈ U₂ := by
      rcases hx with h | h
      · exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩
      · exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩
    have hx_sq_pos : 0 < ‖x‖ ^ 2 := by rw [hnorm]; nlinarith [sq_nonneg (ec x).1, hcommon.1]
    have hx_sq_lt1 : ‖x‖ ^ 2 < 1 := by rw [hnorm]; exact hcommon.2.1
    have hx_pos : 0 < ‖x‖ := by nlinarith [norm_nonneg x]
    have hx_lt1 : ‖x‖ < 1 := by nlinarith [norm_nonneg x]
    have hne : x ≠ 0 := norm_ne_zero_iff.mp hx_pos.ne'
    have hn3_eq : norm3 (ec x) = ‖x‖ := by
      dsimp [norm3]; rw [← hnorm, Real.sqrt_sq (norm_nonneg x)]
    refine ⟨by rwa [Metric.mem_ball, dist_zero_right], hne, ?_⟩
    apply hU₂_sub (‖x‖⁻¹ • x)
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx_pos.ne']
    · have h0 : @inner ℝ E3 _ u₀ (‖x‖⁻¹ • x) = (ec x).2.1 / norm3 (ec x) := by
        rw [inner_smul_right, hn3_eq, div_eq_inv_mul]; rfl
      have h1 : @inner ℝ E3 _ u₁ (‖x‖⁻¹ • x) = (ec x).2.2 / norm3 (ec x) := by
        rw [inner_smul_right, hn3_eq, div_eq_inv_mul]; rfl
      rw [h0, h1]
      exact hcommon.2.2
  have hvol_neg_eq : volume Qneg = volume Qpos := by
    rw [Measure.volume_eq_prod, ← lintegral_indicator_one hQneg_o.measurableSet,
      ← lintegral_indicator_one hQpos_o.measurableSet,
      lintegral_prod_symm _ (measurable_one.indicator hQneg_o.measurableSet).aemeasurable,
      lintegral_prod_symm _ (measurable_one.indicator hQpos_o.measurableSet).aemeasurable]
    refine lintegral_congr fun p => ?_
    have himg : (fun z : ℝ => -z) '' Ioi (0 : ℝ) = Iio 0 := by
      ext z
      constructor
      · rintro ⟨y, hy, hzy⟩
        rw [mem_Ioi] at hy; rw [mem_Iio]; dsimp only [] at hzy; linarith
      · intro hz
        rw [mem_Iio] at hz
        exact ⟨-z, mem_Ioi.mpr (by linarith), neg_neg z⟩
    have hinj : Set.InjOn (fun z : ℝ => -z) (Ioi 0) := fun _ _ _ _ h => neg_inj.mp h
    have hneg_supp : (∫⁻ z : ℝ, Qneg.indicator 1 (z, p)) =
        ∫⁻ z in Iio (0 : ℝ), Qneg.indicator 1 (z, p) := by
      rw [← lintegral_indicator measurableSet_Iio]
      congr 1; ext z
      by_cases hz : z ∈ Iio (0 : ℝ)
      · rw [indicator_of_mem hz]
      · rw [indicator_of_notMem hz, indicator_of_notMem fun h => hz h.1]
    have hpos_supp : (∫⁻ z : ℝ, Qpos.indicator 1 (z, p)) =
        ∫⁻ z in Ioi (0 : ℝ), Qpos.indicator 1 (z, p) := by
      rw [← lintegral_indicator measurableSet_Ioi]
      congr 1; ext z
      by_cases hz : z ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem hz]
      · rw [indicator_of_notMem hz, indicator_of_notMem fun h => hz h.1]
    have hderiv_neg : ∀ z ∈ Ioi (0 : ℝ),
        HasDerivWithinAt (fun t : ℝ => -t) (-1) (Ioi (0 : ℝ)) z :=
      fun z _ => (hasDerivAt_id z).neg.hasDerivWithinAt
    rw [hneg_supp, hpos_supp, ← himg,
      lintegral_image_eq_lintegral_abs_deriv_mul (f := fun t : ℝ => -t) (f' := fun _ => -1)
        measurableSet_Ioi hderiv_neg hinj]
    refine setLIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
    rw [abs_neg, abs_one, ENNReal.ofReal_one, one_mul]
    have hmem_iff : (-z, p) ∈ Qneg ↔ (z, p) ∈ Qpos := by
      change (-z < 0 ∧ _ ∧ (-z) ^ 2 + p.1 ^ 2 + p.2 ^ 2 < 1 ∧
          (p.1 / √((-z) ^ 2 + p.1 ^ 2 + p.2 ^ 2), p.2 / √((-z) ^ 2 + p.1 ^ 2 + p.2 ^ 2)) ∈ U₂) ↔
        (0 < z ∧ _ ∧ z ^ 2 + p.1 ^ 2 + p.2 ^ 2 < 1 ∧
          (p.1 / √(z ^ 2 + p.1 ^ 2 + p.2 ^ 2), p.2 / √(z ^ 2 + p.1 ^ 2 + p.2 ^ 2)) ∈ U₂)
      rw [neg_sq, neg_lt_zero]
    by_cases hm : (z, p) ∈ Qpos
    · rw [indicator_of_mem (hmem_iff.mpr hm), indicator_of_mem hm]; rfl
    · rw [indicator_of_notMem (fun h => hm (hmem_iff.mp h)), indicator_of_notMem hm]
  -- Evaluate volume Qpos via double 2D polar coordinates + 1D sin substitution!
  classical
  let fU : ℝ × ℝ → ENNReal :=
    U₂.indicator (fun u => ENNReal.ofReal (1 / √(1 - u.1 ^ 2 - u.2 ^ 2)))
  have hfU_m : Measurable fU :=
    (ENNReal.measurable_ofReal.comp
      (measurable_const.div
        (Real.continuous_sqrt.measurable.comp
          ((measurable_fst.pow_const 2).const_sub 1 |>.sub
            (measurable_snd.pow_const 2))))).indicator hU₂o.measurableSet
  have hrhs_polar : (∫⁻ u : ℝ × ℝ, fU u) =
      ∫⁻ θ : ℝ, (Ioo (-Real.pi) Real.pi).indicator
        (fun θ => ∫⁻ ur in Ioo (0 : ℝ) 1,
          ENNReal.ofReal ur * fU (ur * Real.cos θ, ur * Real.sin θ)) θ := by
    have hpol_fU_m : Measurable fun p : ℝ × ℝ =>
        (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi).indicator
          (fun p => ENNReal.ofReal p.1 • fU (polarCoord.symm p)) p :=
      ((ENNReal.measurable_ofReal.comp measurable_fst).smul
        (hfU_m.comp measurable_polarCoord_symm) :
          Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 • fU (polarCoord.symm p)).indicator
        (measurableSet_Ioi.prod measurableSet_Ioo)
    rw [← lintegral_comp_polarCoord_symm fU,
      ← lintegral_indicator polarCoord.open_target.measurableSet, polarCoord_target,
      Measure.volume_eq_prod, lintegral_prod_symm _ hpol_fU_m.aemeasurable]
    refine lintegral_congr fun θ => ?_
    by_cases hθ : θ ∈ Ioo (-Real.pi) Real.pi
    · rw [indicator_of_mem hθ, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun ur => ?_
      by_cases hur1 : ur ∈ Ioo (0 : ℝ) 1
      · have hm : (ur, θ) ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := ⟨hur1.1, hθ⟩
        rw [indicator_of_mem hm, indicator_of_mem hur1, polarCoord_symm_apply, smul_eq_mul]
      · by_cases hur0 : 0 < ur
        · have hm : (ur, θ) ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := ⟨hur0, hθ⟩
          have hge1 : 1 ≤ ur := le_of_not_gt fun hlt => hur1 ⟨hur0, hlt⟩
          have hnU : (ur * Real.cos θ, ur * Real.sin θ) ∉ U₂ := by
            intro hmem
            have hd := hU₂_disk hmem
            change (ur * Real.cos θ) ^ 2 + (ur * Real.sin θ) ^ 2 < 1 at hd
            have hsq : (ur * Real.cos θ) ^ 2 + (ur * Real.sin θ) ^ 2 = ur ^ 2 := by
              calc (ur * Real.cos θ) ^ 2 + (ur * Real.sin θ) ^ 2
                  = ur ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
                _ = ur ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
            nlinarith
          rw [indicator_of_mem hm, indicator_of_notMem hur1, polarCoord_symm_apply]
          dsimp [fU]; rw [indicator_of_notMem hnU, mul_zero]
        · have hm : (ur, θ) ∉ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := fun h => hur0 h.1
          rw [indicator_of_notMem hm, indicator_of_notMem hur1]
    · rw [indicator_of_notMem hθ]
      have : ∀ ur : ℝ,
          (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi).indicator
            (fun p => ENNReal.ofReal p.1 • fU (polarCoord.symm p)) (ur, θ) = 0 :=
        fun ur => indicator_of_notMem (fun (h : (ur, θ) ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) => hθ h.2) _
      simp_rw [this, lintegral_zero]
  have hvol_pos_eq : volume Qpos = ENNReal.ofReal (1 / 3) * ∫⁻ u : ℝ × ℝ, fU u := by
    rw [hrhs_polar]
    have hθ_int_m : Measurable fun θ : ℝ =>
        (Ioo (-Real.pi) Real.pi).indicator
          (fun θ => ∫⁻ ur in Ioo (0 : ℝ) 1,
            ENNReal.ofReal ur * fU (ur * Real.cos θ, ur * Real.sin θ)) θ := by
      have hpair_m : Measurable (Function.uncurry fun ur θ : ℝ =>
          (Ioo (0 : ℝ) 1).indicator
            (fun ur => ENNReal.ofReal ur * fU (ur * Real.cos θ, ur * Real.sin θ)) ur) := by
        have h2 : Measurable fun p : ℝ × ℝ =>
            ENNReal.ofReal p.1 * fU (p.1 * Real.cos p.2, p.1 * Real.sin p.2) :=
          (ENNReal.measurable_ofReal.comp measurable_fst).mul
            (hfU_m.comp
              ((measurable_fst.mul (Real.continuous_cos.measurable.comp measurable_snd)).prodMk
                (measurable_fst.mul (Real.continuous_sin.measurable.comp measurable_snd))))
        have heq_ind : (Function.uncurry fun ur θ : ℝ =>
            (Ioo (0 : ℝ) 1).indicator
              (fun ur => ENNReal.ofReal ur * fU (ur * Real.cos θ, ur * Real.sin θ)) ur) =
            (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)).indicator
              (fun p => ENNReal.ofReal p.1 * fU (p.1 * Real.cos p.2, p.1 * Real.sin p.2)) := by
          ext ⟨ur, θ⟩
          dsimp only [Function.uncurry]
          by_cases h : ur ∈ Ioo (0 : ℝ) 1
          · have hp : (ur, θ) ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨h, trivial⟩
            rw [indicator_of_mem h, indicator_of_mem hp]
          · have hp : (ur, θ) ∉ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun hm => h hm.1
            rw [indicator_of_notMem h, indicator_of_notMem hp]
        rw [heq_ind]
        exact h2.indicator (measurableSet_Ioo.prod MeasurableSet.univ)
      have hl : Measurable fun θ : ℝ =>
          ∫⁻ ur in Ioo (0 : ℝ) 1, ENNReal.ofReal ur * fU (ur * Real.cos θ, ur * Real.sin θ) := by
        have : (fun θ : ℝ =>
            ∫⁻ ur in Ioo (0 : ℝ) 1, ENNReal.ofReal ur * fU (ur * Real.cos θ, ur * Real.sin θ)) =
            fun θ => ∫⁻ ur : ℝ, (Ioo (0 : ℝ) 1).indicator
              (fun ur => ENNReal.ofReal ur * fU (ur * Real.cos θ, ur * Real.sin θ)) ur := by
          ext θ; rw [lintegral_indicator measurableSet_Ioo]
        rw [this]
        exact hpair_m.lintegral_prod_left
      exact hl.indicator measurableSet_Ioo
    rw [← lintegral_const_mul _ hθ_int_m]
    -- Now transform volume Qpos on the LHS
    let g_p : ℝ × ℝ → ENNReal := fun p => ∫⁻ z : ℝ, Qpos.indicator 1 (z, p)
    have hgp_m : Measurable g_p :=
      Measurable.lintegral_prod_left (f := fun z p => Qpos.indicator 1 (z, p))
        (measurable_one.indicator hQpos_o.measurableSet)
    have hswap1 : Measurable fun rθ : ℝ × ℝ =>
        (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi).indicator
          (fun p => ENNReal.ofReal p.1 • g_p (polarCoord.symm p)) rθ :=
      ((ENNReal.measurable_ofReal.comp measurable_fst).smul
        (hgp_m.comp measurable_polarCoord_symm) :
          Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 • g_p (polarCoord.symm p)).indicator
        (measurableSet_Ioi.prod measurableSet_Ioo)
    have hQ_lhs : volume Qpos = ∫⁻ θ : ℝ, ∫⁻ ρ : ℝ,
        (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi).indicator
          (fun p => ENNReal.ofReal p.1 • g_p (polarCoord.symm p)) (ρ, θ) := by
      calc volume Qpos
          = ∫⁻ q : ℝ × (ℝ × ℝ), Qpos.indicator 1 q :=
              (lintegral_indicator_one hQpos_o.measurableSet).symm
        _ = ∫⁻ p : ℝ × ℝ, g_p p := by
              rw [Measure.volume_eq_prod]
              exact lintegral_prod_symm _ (measurable_one.indicator hQpos_o.measurableSet).aemeasurable
        _ = ∫⁻ rθ : ℝ × ℝ,
              (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi).indicator
                (fun p => ENNReal.ofReal p.1 • g_p (polarCoord.symm p)) rθ := by
              rw [← lintegral_comp_polarCoord_symm g_p,
                ← lintegral_indicator polarCoord.open_target.measurableSet, polarCoord_target]
        _ = ∫⁻ θ : ℝ, ∫⁻ ρ : ℝ,
              (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi).indicator
                (fun p => ENNReal.ofReal p.1 • g_p (polarCoord.symm p)) (ρ, θ) := by
              rw [Measure.volume_eq_prod]
              exact lintegral_prod_symm _ hswap1.aemeasurable
    rw [hQ_lhs]
    refine lintegral_congr fun θ => ?_
    by_cases hθ : θ ∈ Ioo (-Real.pi) Real.pi
    · rw [indicator_of_mem hθ]
      have hlhs_2d : (∫⁻ ρ : ℝ,
          (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi).indicator
            (fun p => ENNReal.ofReal p.1 • g_p (polarCoord.symm p)) (ρ, θ)) =
          ∫⁻ zρ : ℝ × ℝ,
            if 0 < zρ.1 ∧ 0 < zρ.2 ∧ zρ.1 ^ 2 + zρ.2 ^ 2 < 1 ∧
              (zρ.2 * Real.cos θ / √(zρ.1 ^ 2 + zρ.2 ^ 2),
               zρ.2 * Real.sin θ / √(zρ.1 ^ 2 + zρ.2 ^ 2)) ∈ U₂
            then ENNReal.ofReal zρ.2 else 0 := by
        have hmeas_ite : Measurable fun zρ : ℝ × ℝ =>
            if 0 < zρ.1 ∧ 0 < zρ.2 ∧ zρ.1 ^ 2 + zρ.2 ^ 2 < 1 ∧
              (zρ.2 * Real.cos θ / √(zρ.1 ^ 2 + zρ.2 ^ 2),
               zρ.2 * Real.sin θ / √(zρ.1 ^ 2 + zρ.2 ^ 2)) ∈ U₂
            then ENNReal.ofReal zρ.2 else 0 := by
          let S_zρ : Set (ℝ × ℝ) :=
            {zρ | (zρ.1, (zρ.2 * Real.cos θ, zρ.2 * Real.sin θ)) ∈ Qpos ∧ 0 < zρ.2}
          have hSo : IsOpen S_zρ :=
            (hQpos_o.preimage
              (continuous_fst.prodMk
                ((continuous_snd.mul continuous_const).prodMk
                  (continuous_snd.mul continuous_const)))).inter
              (isOpen_lt continuous_const continuous_snd)
          have heq_fn : (fun zρ : ℝ × ℝ =>
              if 0 < zρ.1 ∧ 0 < zρ.2 ∧ zρ.1 ^ 2 + zρ.2 ^ 2 < 1 ∧
                (zρ.2 * Real.cos θ / √(zρ.1 ^ 2 + zρ.2 ^ 2),
                 zρ.2 * Real.sin θ / √(zρ.1 ^ 2 + zρ.2 ^ 2)) ∈ U₂
              then ENNReal.ofReal zρ.2 else 0) =
              S_zρ.indicator (fun zρ => ENNReal.ofReal zρ.2) := by
            ext ⟨z, ρ⟩
            have htrig : (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2 = ρ ^ 2 := by
              calc (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2
                  = ρ ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
                _ = ρ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
            have hiff : (0 < z ∧ 0 < ρ ∧ z ^ 2 + ρ ^ 2 < 1 ∧
                (ρ * Real.cos θ / √(z ^ 2 + ρ ^ 2),
                 ρ * Real.sin θ / √(z ^ 2 + ρ ^ 2)) ∈ U₂) ↔ (z, ρ) ∈ S_zρ := by
              change _ ↔ ((0 < z ∧ 0 < (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2 ∧
                z ^ 2 + (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2 < 1 ∧
                (ρ * Real.cos θ / √(z ^ 2 + (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2),
                 ρ * Real.sin θ / √(z ^ 2 + (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2)) ∈ U₂) ∧ 0 < ρ)
              rw [htrig, add_assoc (z ^ 2), htrig]
              exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, sq_pos_of_pos h2, h3, h4⟩, h2⟩,
                fun ⟨⟨h1, _, h3, h4⟩, h2⟩ => ⟨h1, h2, h3, h4⟩⟩
            by_cases hc : (z, ρ) ∈ S_zρ
            · have hp : 0 < z ∧ 0 < ρ ∧ z ^ 2 + ρ ^ 2 < 1 ∧
                  (ρ * Real.cos θ / √(z ^ 2 + ρ ^ 2),
                   ρ * Real.sin θ / √(z ^ 2 + ρ ^ 2)) ∈ U₂ := hiff.mpr hc
              simp only [hp, and_self, ↓reduceIte, indicator_of_mem hc]
            · have hnp : ¬ (0 < z ∧ 0 < ρ ∧ z ^ 2 + ρ ^ 2 < 1 ∧
                  (ρ * Real.cos θ / √(z ^ 2 + ρ ^ 2),
                   ρ * Real.sin θ / √(z ^ 2 + ρ ^ 2)) ∈ U₂) := fun h => hc (hiff.mp h)
              simp only [hnp, ↓reduceIte, indicator_of_notMem hc]
          rw [heq_fn]
          exact (ENNReal.measurable_ofReal.comp measurable_snd).indicator hSo.measurableSet
        rw [Measure.volume_eq_prod, lintegral_prod_symm _ hmeas_ite.aemeasurable]
        refine lintegral_congr fun ρ => ?_
        by_cases hρ : 0 < ρ
        · have hm : (ρ, θ) ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := ⟨hρ, hθ⟩
          rw [indicator_of_mem hm, polarCoord_symm_apply, smul_eq_mul]
          dsimp [g_p]
          have hz_m : Measurable fun z : ℝ =>
              Qpos.indicator (1 : ℝ × (ℝ × ℝ) → ENNReal) (z, (ρ * Real.cos θ, ρ * Real.sin θ)) :=
            ((measurable_one : Measurable (1 : ℝ × (ℝ × ℝ) → ENNReal)).indicator
              hQpos_o.measurableSet).comp (measurable_id.prodMk measurable_const)
          rw [← lintegral_const_mul _ hz_m]
          refine lintegral_congr fun z => ?_
          have htrig : (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2 = ρ ^ 2 := by
            calc (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2
                = ρ ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
              _ = ρ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
          have hiff : (z, (ρ * Real.cos θ, ρ * Real.sin θ)) ∈ Qpos ↔
              (0 < z ∧ 0 < ρ ∧ z ^ 2 + ρ ^ 2 < 1 ∧
                (ρ * Real.cos θ / √(z ^ 2 + ρ ^ 2),
                 ρ * Real.sin θ / √(z ^ 2 + ρ ^ 2)) ∈ U₂) := by
            change (0 < z ∧ 0 < (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2 ∧
                z ^ 2 + (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2 < 1 ∧
                (ρ * Real.cos θ / √(z ^ 2 + (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2),
                 ρ * Real.sin θ / √(z ^ 2 + (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2)) ∈ U₂) ↔ _
            rw [htrig, add_assoc (z ^ 2), htrig]
            exact ⟨fun ⟨h1, _, h3, h4⟩ => ⟨h1, hρ, h3, h4⟩,
              fun ⟨h1, _, h3, h4⟩ => ⟨h1, sq_pos_of_pos hρ, h3, h4⟩⟩
          by_cases hq : (z, (ρ * Real.cos θ, ρ * Real.sin θ)) ∈ Qpos
          · have hp := hiff.mp hq
            simp only [indicator_of_mem hq, Pi.one_apply, mul_one, hp, and_self, ↓reduceIte]
          · have hnp : ¬ (0 < z ∧ 0 < ρ ∧ z ^ 2 + ρ ^ 2 < 1 ∧
                (ρ * Real.cos θ / √(z ^ 2 + ρ ^ 2),
                 ρ * Real.sin θ / √(z ^ 2 + ρ ^ 2)) ∈ U₂) := fun h => hq (hiff.mpr h)
            simp only [indicator_of_notMem hq, mul_zero, hnp, ↓reduceIte]
        · have hm : (ρ, θ) ∉ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := fun h => hρ h.1
          rw [indicator_of_notMem hm]
          have : ∀ z : ℝ, (if 0 < z ∧ 0 < ρ ∧ z ^ 2 + ρ ^ 2 < 1 ∧
              (ρ * Real.cos θ / √(z ^ 2 + ρ ^ 2),
               ρ * Real.sin θ / √(z ^ 2 + ρ ^ 2)) ∈ U₂
              then ENNReal.ofReal ρ else 0) = 0 := by
            intro z
            have hnp : ¬ (0 < z ∧ 0 < ρ ∧ z ^ 2 + ρ ^ 2 < 1 ∧
                (ρ * Real.cos θ / √(z ^ 2 + ρ ^ 2),
                 ρ * Real.sin θ / √(z ^ 2 + ρ ^ 2)) ∈ U₂) := fun h => hρ h.2.1
            simp only [hnp, ↓reduceIte]
          simp_rw [this, lintegral_zero]
      rw [hlhs_2d, ← lintegral_comp_polarCoord_symm,
        ← lintegral_indicator polarCoord.open_target.measurableSet]
      have hpolar_simp : polarCoord.target.indicator
          (fun p : ℝ × ℝ => ENNReal.ofReal p.1 •
            (if 0 < (polarCoord.symm p).1 ∧ 0 < (polarCoord.symm p).2 ∧
                (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 < 1 ∧
                ((polarCoord.symm p).2 * Real.cos θ /
                  √((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2),
                 (polarCoord.symm p).2 * Real.sin θ /
                  √((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2)) ∈ U₂
             then ENNReal.ofReal (polarCoord.symm p).2 else 0)) =
          fun sα : ℝ × ℝ =>
            (Ioo (0 : ℝ) 1).indicator (fun s => ENNReal.ofReal (s ^ 2)) sα.1 *
            (Ioo (0 : ℝ) (Real.pi / 2)).indicator
              (fun α => if (Real.sin α * Real.cos θ, Real.sin α * Real.sin θ) ∈ U₂
                        then ENNReal.ofReal (Real.sin α) else 0) sα.2 := by
        ext ⟨s, α⟩
        by_cases hp : (s, α) ∈ polarCoord.target
        · have hp' := hp
          rw [polarCoord_target, mem_prod, mem_Ioi, mem_Ioo] at hp'
          have hs_pos : 0 < s := hp'.1
          rw [indicator_of_mem hp, polarCoord_symm_apply]
          dsimp only []
          have htrig : (s * Real.cos α) ^ 2 + (s * Real.sin α) ^ 2 = s ^ 2 := by
            calc (s * Real.cos α) ^ 2 + (s * Real.sin α) ^ 2
                = s ^ 2 * (Real.cos α ^ 2 + Real.sin α ^ 2) := by ring
              _ = s ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
          rw [htrig, Real.sqrt_sq hs_pos.le]
          have hdiv1 : s * Real.sin α * Real.cos θ / s = Real.sin α * Real.cos θ := by
            field_simp [hs_pos.ne']
          have hdiv2 : s * Real.sin α * Real.sin θ / s = Real.sin α * Real.sin θ := by
            field_simp [hs_pos.ne']
          rw [hdiv1, hdiv2]
          have hang_iff : (0 < s * Real.cos α ∧ 0 < s * Real.sin α) ↔ α ∈ Ioo 0 (Real.pi / 2) := by
            constructor
            · rintro ⟨hc, hs_sin⟩
              have hcos_pos : 0 < Real.cos α := pos_of_mul_pos_right hc hs_pos.le
              have hsin_pos : 0 < Real.sin α := pos_of_mul_pos_right hs_sin hs_pos.le
              refine ⟨?_, ?_⟩
              · by_contra hle
                have hnonpos : Real.sin α ≤ 0 := by
                  have hneg_sin : -Real.sin α = Real.sin (-α) := (Real.sin_neg α).symm
                  have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (x := -α)
                    (by linarith) (by linarith [hp'.2.1])
                  linarith
                linarith
              · by_contra hge
                have hnonpos : Real.cos α ≤ 0 :=
                  Real.cos_nonpos_of_pi_div_two_le_of_le (le_of_not_gt hge)
                    (by linarith [hp'.2.2, Real.pi_pos])
                linarith
            · rintro ⟨ha0, ha2⟩
              exact ⟨mul_pos hs_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ha2⟩),
                mul_pos hs_pos (Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith [Real.pi_pos]))⟩
          have hs_iff : s ^ 2 < 1 ↔ s ∈ Ioo 0 1 :=
            ⟨fun h => ⟨hs_pos, by nlinarith⟩, fun h => by nlinarith [h.1, h.2]⟩
          by_cases hs1 : s ∈ Ioo 0 1 <;> by_cases hα1 : α ∈ Ioo 0 (Real.pi / 2)
          · rw [indicator_of_mem hs1, indicator_of_mem hα1]
            have hc1 : 0 < s * Real.cos α := (hang_iff.mpr hα1).1
            have hc2 : 0 < s * Real.sin α := (hang_iff.mpr hα1).2
            have hc3 : s ^ 2 < 1 := hs_iff.mpr hs1
            by_cases hU : (Real.sin α * Real.cos θ, Real.sin α * Real.sin θ) ∈ U₂
            · have hall : 0 < s * Real.cos α ∧ 0 < s * Real.sin α ∧ s ^ 2 < 1 ∧
                  (Real.sin α * Real.cos θ, Real.sin α * Real.sin θ) ∈ U₂ := ⟨hc1, hc2, hc3, hU⟩
              simp only [hall, and_self, ↓reduceIte, smul_eq_mul]
              rw [← ENNReal.ofReal_mul hs_pos.le, ← ENNReal.ofReal_mul (sq_nonneg s)]
              congr 1; ring
            · have hnall : ¬ (0 < s * Real.cos α ∧ 0 < s * Real.sin α ∧ s ^ 2 < 1 ∧
                  (Real.sin α * Real.cos θ, Real.sin α * Real.sin θ) ∈ U₂) := fun h => hU h.2.2.2
              rw [ite_eq_right_iff.mpr fun h => (hnall h).elim,
                ite_eq_right_iff.mpr fun h => (hU h).elim, smul_zero, mul_zero]
          · have hnall : ¬ (0 < s * Real.cos α ∧ 0 < s * Real.sin α ∧ s ^ 2 < 1 ∧
                (Real.sin α * Real.cos θ, Real.sin α * Real.sin θ) ∈ U₂) :=
              fun h => hα1 (hang_iff.mp ⟨h.1, h.2.1⟩)
            rw [ite_eq_right_iff.mpr fun h => (hnall h).elim,
              indicator_of_notMem hα1, smul_zero, mul_zero]
          · have hnall : ¬ (0 < s * Real.cos α ∧ 0 < s * Real.sin α ∧ s ^ 2 < 1 ∧
                (Real.sin α * Real.cos θ, Real.sin α * Real.sin θ) ∈ U₂) :=
              fun h => hs1 (hs_iff.mp h.2.2.1)
            rw [ite_eq_right_iff.mpr fun h => (hnall h).elim,
              indicator_of_notMem hs1, smul_zero, zero_mul]
          · have hnall : ¬ (0 < s * Real.cos α ∧ 0 < s * Real.sin α ∧ s ^ 2 < 1 ∧
                (Real.sin α * Real.cos θ, Real.sin α * Real.sin θ) ∈ U₂) :=
              fun h => hs1 (hs_iff.mp h.2.2.1)
            rw [ite_eq_right_iff.mpr fun h => (hnall h).elim,
              indicator_of_notMem hs1, smul_zero, zero_mul]
        · have hnot : ¬ (s ∈ Ioo 0 1 ∧ α ∈ Ioo 0 (Real.pi / 2)) := by
            rintro ⟨hs1, hα1⟩
            apply hp
            rw [polarCoord_target]
            exact ⟨hs1.1, by linarith [Real.pi_pos, hα1.1], by linarith [Real.pi_pos, hα1.2]⟩
          rw [indicator_of_notMem hp]
          by_cases hs1 : s ∈ Ioo 0 1
          · have hα1 : α ∉ Ioo 0 (Real.pi / 2) := fun h => hnot ⟨hs1, h⟩
            rw [indicator_of_notMem hα1, mul_zero]
          · rw [indicator_of_notMem hs1, zero_mul]
      have hα_m : Measurable fun α : ℝ =>
          if (Real.sin α * Real.cos θ, Real.sin α * Real.sin θ) ∈ U₂
          then ENNReal.ofReal (Real.sin α) else 0 := by
        have hSα : MeasurableSet {α : ℝ | (Real.sin α * Real.cos θ, Real.sin α * Real.sin θ) ∈ U₂} :=
          (hU₂o.preimage
            ((Real.continuous_sin.mul continuous_const).prodMk
              (Real.continuous_sin.mul continuous_const))).measurableSet
        have heq_i : (fun α : ℝ =>
            if (Real.sin α * Real.cos θ, Real.sin α * Real.sin θ) ∈ U₂
            then ENNReal.ofReal (Real.sin α) else 0) =
            {α : ℝ | (Real.sin α * Real.cos θ, Real.sin α * Real.sin θ) ∈ U₂}.indicator
              (fun α => ENNReal.ofReal (Real.sin α)) := by
          ext α
          rw [indicator_apply]
          rfl
        rw [heq_i]
        exact (ENNReal.measurable_ofReal.comp Real.continuous_sin.measurable).indicator hSα
      have hs2_m : Measurable fun s : ℝ => ENNReal.ofReal (s ^ 2) :=
        ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)
      rw [hpolar_simp, Measure.volume_eq_prod,
        lintegral_prod_mul
          (hs2_m.indicator measurableSet_Ioo).aemeasurable
          (hα_m.indicator measurableSet_Ioo).aemeasurable,
        lintegral_indicator measurableSet_Ioo, lintegral_indicator measurableSet_Ioo]
      have hs_int : (∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (s ^ 2)) = ENNReal.ofReal (1 / 3) := by
        rw [lintegral_Ioo_ofReal_eq_intervalIntegral (f := fun s => s ^ 2)
          (by norm_num) (continuous_pow 2).continuousOn (fun _ _ => sq_nonneg _),
          integral_pow]
        congr 1; norm_num
      rw [hs_int]
      congr 1
      have hsin_img : Real.sin '' Ioo 0 (Real.pi / 2) = Ioo 0 1 := by
        ext ur
        constructor
        · rintro ⟨α, ⟨h1, h2⟩, rfl⟩
          refine ⟨Real.sin_pos_of_pos_of_lt_pi h1 (by linarith [Real.pi_pos]), ?_⟩
          rw [← Real.sin_pi_div_two]
          exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) le_rfl h2
        · rintro ⟨h1, h2⟩
          refine ⟨Real.arcsin ur, ⟨Real.arcsin_pos.mpr h1, Real.arcsin_lt_pi_div_two.mpr h2⟩,
            Real.sin_arcsin (by linarith) h2.le⟩
      have hsin_inj : Set.InjOn Real.sin (Ioo 0 (Real.pi / 2)) := by
        intro a ha b hb hab
        exact Real.injOn_sin
          ⟨by linarith [Real.pi_pos, ha.1], ha.2.le⟩
          ⟨by linarith [Real.pi_pos, hb.1], hb.2.le⟩ hab
      rw [← hsin_img,
        lintegral_image_eq_lintegral_abs_deriv_mul (f := Real.sin) (f' := Real.cos)
          measurableSet_Ioo
          (fun α _ => (Real.hasDerivAt_sin α).hasDerivWithinAt) hsin_inj]
      refine (setLIntegral_congr_fun measurableSet_Ioo fun α hα => ?_).symm
      have hcos_pos : 0 < Real.cos α :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hα.1], hα.2⟩
      have hsin_pos : 0 < Real.sin α :=
        Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [Real.pi_pos, hα.2])
      rw [abs_of_pos hcos_pos]
      dsimp only [fU]
      by_cases hU : (Real.sin α * Real.cos θ, Real.sin α * Real.sin θ) ∈ U₂
      · simp only [hU, ↓reduceIte, indicator_of_mem hU]
        have hrad : √(1 - (Real.sin α * Real.cos θ) ^ 2 - (Real.sin α * Real.sin θ) ^ 2) =
            Real.cos α := by
          have hpoly : 1 - (Real.sin α * Real.cos θ) ^ 2 - (Real.sin α * Real.sin θ) ^ 2 =
              Real.cos α ^ 2 := by
            have h1 := Real.cos_sq_add_sin_sq θ
            have h2 := Real.cos_sq_add_sin_sq α
            calc 1 - (Real.sin α * Real.cos θ) ^ 2 - (Real.sin α * Real.sin θ) ^ 2
                = 1 - Real.sin α ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
              _ = 1 - Real.sin α ^ 2 := by rw [h1, mul_one]
              _ = Real.cos α ^ 2 := by linarith [h2]
          rw [hpoly, Real.sqrt_sq hcos_pos.le]
        rw [hrad, ← ENNReal.ofReal_mul hsin_pos.le, ← ENNReal.ofReal_mul hcos_pos.le]
        congr 1; field_simp [hcos_pos.ne']
      · simp only [hU, ↓reduceIte, indicator_of_notMem hU, mul_zero]
    · rw [indicator_of_notMem hθ, mul_zero]
      have : ∀ ρ : ℝ,
          (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi).indicator
            (fun p => ENNReal.ofReal p.1 • g_p (polarCoord.symm p)) (ρ, θ) = 0 :=
        fun ρ => indicator_of_notMem
          (fun (h : (ρ, θ) ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) => hθ h.2) _
      simp_rw [this, lintegral_zero]
  have hvol_le : (2 : ENNReal) * volume Qpos ≤ volume (radialCone W) := by
    calc (2 : ENNReal) * volume Qpos
        = volume Qpos + volume Qneg := by rw [two_mul, hvol_neg_eq]
      _ = volume (Qpos ∪ Qneg) :=
          (measure_union hdisj_pn hQneg_o.measurableSet).symm
      _ = volume (ec ⁻¹' (Qpos ∪ Qneg)) :=
          (hmp.measure_preimage (hQpos_o.union hQneg_o).measurableSet.nullMeasurableSet).symm
      _ ≤ volume (radialCone W) := measure_mono hsub_cone
  have hcone_fin : volume (radialCone W) ≠ ⊤ :=
    (((measure_mono fun _ hx => hx.1) :
      volume (radialCone W) ≤ volume (Metric.ball (0 : E3) 1)).trans_lt measure_ball_lt_top).ne
  have hto := ENNReal.toReal_mono hcone_fin hvol_le
  rw [hvol_pos_eq, ← mul_assoc, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (by norm_num)] at hto
  unfold coneFraction
  have hdiv := div_le_div_of_nonneg_right hto (by positivity : (0 : ℝ) ≤ 4 * Real.pi / 3)
  calc ((∫⁻ u : ℝ × ℝ, fU u).toReal) / (2 * Real.pi)
      = (2 * (1 / 3) * (∫⁻ u : ℝ × ℝ, fU u).toReal) / (4 * Real.pi / 3) := by
          field_simp [Real.pi_pos.ne']; ring
    _ ≤ coneFraction W := hdiv

/-! ## 2D Shifted-Apex Disk Integral Lower Bound -/

private lemma disk_projection_wedge_lintegral_ge (q₀ : ℝ × ℝ)
    (he_pos : 0 < √(q₀.1 ^ 2 + q₀.2 ^ 2)) (he_lt1 : √(q₀.1 ^ 2 + q₀.2 ^ 2) < 1) :
    let e := √(q₀.1 ^ 2 + q₀.2 ^ 2)
    let U₂ : Set (ℝ × ℝ) := {u | u.1 ^ 2 + u.2 ^ 2 < 1 ∧ √2 * |u.2 - q₀.2| < u.1 - q₀.1}
    wedgeSurfaceLower e ≤
      ((∫⁻ u : ℝ × ℝ, U₂.indicator
        (fun u => ENNReal.ofReal (1 / √(1 - u.1 ^ 2 - u.2 ^ 2))) u).toReal) / (2 * Real.pi) := by
  intro e U₂
  have he_ne : e ≠ 0 := he_pos.ne'
  have hU₂o : IsOpen U₂ :=
    (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).inter
      (isOpen_lt
        (continuous_const.mul (continuous_abs.comp (continuous_snd.sub continuous_const)))
        (continuous_fst.sub continuous_const))
  let fU : ℝ × ℝ → ENNReal :=
    U₂.indicator (fun u => ENNReal.ofReal (1 / √(1 - u.1 ^ 2 - u.2 ^ 2)))
  let w₀ : ℝ × ℝ := (q₀.1 / e, q₀.2 / e)
  have hw₀ : w₀.1 ^ 2 + w₀.2 ^ 2 = 1 := by
    dsimp [w₀]
    have he2 : q₀.1 ^ 2 + q₀.2 ^ 2 = e ^ 2 := (Real.sq_sqrt (by positivity)).symm
    rw [div_pow, div_pow, ← add_div, he2, div_self (pow_ne_zero 2 he_ne)]
  have hI_eq : (∫⁻ u : ℝ × ℝ, fU u) =
      ENNReal.ofReal (∫ φ in (-dihedralTheta / 2)..(dihedralTheta / 2),
        wedgeRayKernel e (w₀.1 * Real.cos φ + w₀.2 * Real.sin φ)) := by
    rw [← lintegral_add_left_eq_self fU q₀,
      ← lintegral_comp_polarCoord_symm (fun v => fU (q₀ + v)),
      ← lintegral_indicator polarCoord.open_target.measurableSet, polarCoord_target]
    have hfU_m : Measurable fU :=
      (ENNReal.measurable_ofReal.comp
        (measurable_const.div
          (Real.continuous_sqrt.measurable.comp
            ((measurable_fst.pow_const 2).const_sub 1 |>.sub
              (measurable_snd.pow_const 2))))).indicator hU₂o.measurableSet
    have hpol_m : Measurable fun tφ : ℝ × ℝ =>
        (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi).indicator
          (fun p => ENNReal.ofReal p.1 • fU (q₀ + polarCoord.symm p)) tφ :=
      ((ENNReal.measurable_ofReal.comp measurable_fst).smul
        (hfU_m.comp (measurable_const.add measurable_polarCoord_symm)) :
          Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 • fU (q₀ + polarCoord.symm p)).indicator
        (measurableSet_Ioi.prod measurableSet_Ioo)
    rw [Measure.volume_eq_prod, lintegral_prod_symm _ hpol_m.aemeasurable]
    have hθ_pos : 0 < dihedralTheta := by have := dihedralTheta_ge_rat; linarith
    have hθ_lt : dihedralTheta < 2 * Real.pi := by
      have := dihedralTheta_le_rat; have := pi_gt_rat; linarith
    have hφ_congr : (fun φ : ℝ =>
        ∫⁻ t : ℝ, (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi).indicator
          (fun p => ENNReal.ofReal p.1 • fU (q₀ + polarCoord.symm p)) (t, φ)) =
        (Ioo (-dihedralTheta / 2) (dihedralTheta / 2)).indicator
          (fun φ => ENNReal.ofReal
            (wedgeRayKernel e (w₀.1 * Real.cos φ + w₀.2 * Real.sin φ))) := by
      ext φ
      by_cases hφ_in : φ ∈ Ioo (-dihedralTheta / 2) (dihedralTheta / 2)
      · rw [indicator_of_mem hφ_in]
        have hφ_pi : φ ∈ Ioo (-Real.pi) Real.pi :=
          ⟨by linarith [hφ_in.1], by linarith [hφ_in.2]⟩
        set zφ := w₀.1 * Real.cos φ + w₀.2 * Real.sin φ
        set Rz := √(1 - e ^ 2 + e ^ 2 * zφ ^ 2)
        rw [← lintegral_ray_radial_eq he_pos he_lt1 zφ,
          ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun t => ?_
        by_cases ht_pos : 0 < t
        · have hm : (t, φ) ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := ⟨ht_pos, hφ_pi⟩
          rw [indicator_of_mem hm, polarCoord_symm_apply]
          have hq_norm : (q₀.1 + t * Real.cos φ) ^ 2 + (q₀.2 + t * Real.sin φ) ^ 2 =
              e ^ 2 + 2 * e * t * zφ + t ^ 2 := by
            have he2 : q₀.1 ^ 2 + q₀.2 ^ 2 = e ^ 2 := (Real.sq_sqrt (by positivity)).symm
            have hq1 : q₀.1 = e * w₀.1 := by dsimp [w₀]; exact (mul_div_cancel₀ _ he_ne).symm
            have hq2 : q₀.2 = e * w₀.2 := by dsimp [w₀]; exact (mul_div_cancel₀ _ he_ne).symm
            have hcs := Real.cos_sq_add_sin_sq φ
            calc (q₀.1 + t * Real.cos φ) ^ 2 + (q₀.2 + t * Real.sin φ) ^ 2
                = (q₀.1 ^ 2 + q₀.2 ^ 2) + 2 * t * (q₀.1 * Real.cos φ + q₀.2 * Real.sin φ) +
                    t ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
              _ = e ^ 2 + 2 * e * t * zφ + t ^ 2 := by
                  rw [he2, hcs, mul_one, hq1, hq2]; dsimp [zφ]; ring
          have hd_iff : (q₀.1 + t * Real.cos φ) ^ 2 + (q₀.2 + t * Real.sin φ) ^ 2 < 1 ↔
              t < Rz - e * zφ := by
            rw [hq_norm]
            have h1me2 : 0 < 1 - e ^ 2 := by nlinarith
            have hRz2_pos : 0 < 1 - e ^ 2 + e ^ 2 * zφ ^ 2 := by
              nlinarith [sq_nonneg (e * zφ)]
            have hRz_pos : 0 < Rz := Real.sqrt_pos.mpr hRz2_pos
            have hRz_sq : Rz ^ 2 = 1 - e ^ 2 + e ^ 2 * zφ ^ 2 := Real.sq_sqrt hRz2_pos.le
            have habs_ez : |e * zφ| < Rz := by
              rw [← Real.sqrt_sq_eq_abs]
              refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
              rw [mul_pow]; linarith
            constructor
            · intro hlt
              have hsq_lt : (t + e * zφ) ^ 2 < Rz ^ 2 := by nlinarith
              nlinarith
            · intro hlt
              have hgt : -Rz < t + e * zφ := by
                have := (abs_lt.mp habs_ez).1; linarith
              have hsq_lt : (t + e * zφ) ^ 2 < Rz ^ 2 := by nlinarith
              nlinarith
          have hang_true : √2 * |t * Real.sin φ| < t * Real.cos φ := by
            rw [abs_mul, abs_of_pos ht_pos]
            have := (centralWedge_polar_iff hφ_pi.1 hφ_pi.2).mpr hφ_in
            nlinarith
          have hU_iff : q₀ + (t * Real.cos φ, t * Real.sin φ) ∈ U₂ ↔
              t ∈ Ioo 0 (Rz - e * zφ) := by
            change ((q₀.1 + t * Real.cos φ) ^ 2 + (q₀.2 + t * Real.sin φ) ^ 2 < 1 ∧
              √2 * |(q₀.2 + t * Real.sin φ) - q₀.2| < (q₀.1 + t * Real.cos φ) - q₀.1) ↔ _
            rw [add_sub_cancel_left, add_sub_cancel_left, hd_iff]
            exact ⟨fun h => ⟨ht_pos, h.1⟩, fun h => ⟨h.2, hang_true⟩⟩
          dsimp only [fU]
          by_cases ht_in : t ∈ Ioo 0 (Rz - e * zφ)
          · rw [indicator_of_mem (hU_iff.mpr ht_in), indicator_of_mem ht_in, smul_eq_mul,
              ← ENNReal.ofReal_mul ht_pos.le]
            congr 1
            change t * (1 / √(1 - (q₀.1 + t * Real.cos φ) ^ 2 -
              (q₀.2 + t * Real.sin φ) ^ 2)) = _
            have hrad : 1 - (q₀.1 + t * Real.cos φ) ^ 2 - (q₀.2 + t * Real.sin φ) ^ 2 =
                1 - e ^ 2 - 2 * e * t * zφ - t ^ 2 := by
              linarith [hq_norm]
            rw [hrad]; ring
          · rw [indicator_of_notMem fun h => ht_in (hU_iff.mp h),
              indicator_of_notMem ht_in, smul_zero]
        · have hm : (t, φ) ∉ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := fun h => ht_pos h.1
          have ht_in : t ∉ Ioo 0 (Rz - e * zφ) := fun h => ht_pos h.1
          rw [indicator_of_notMem hm, indicator_of_notMem ht_in]
      · rw [indicator_of_notMem hφ_in]
        have hzero : ∀ t : ℝ,
            (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi).indicator
              (fun p => ENNReal.ofReal p.1 • fU (q₀ + polarCoord.symm p)) (t, φ) = 0 := by
          intro t
          by_cases hm : (t, φ) ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi
          · rw [indicator_of_mem hm, polarCoord_symm_apply]
            have ht_pos : 0 < t := hm.1
            have hnU : q₀ + (t * Real.cos φ, t * Real.sin φ) ∉ U₂ := by
              intro hU
              have hang : √2 * |t * Real.sin φ| < t * Real.cos φ := by
                have h2 := hU.2
                change √2 * |(q₀.2 + t * Real.sin φ) - q₀.2| <
                  (q₀.1 + t * Real.cos φ) - q₀.1 at h2
                rwa [add_sub_cancel_left, add_sub_cancel_left] at h2
              rw [abs_mul, abs_of_pos ht_pos] at hang
              have hlt : √2 * |Real.sin φ| < Real.cos φ :=
                lt_of_mul_lt_mul_left (by linarith) ht_pos.le
              exact hφ_in ((centralWedge_polar_iff hm.2.1 hm.2.2).mp hlt)
            dsimp [fU]; rw [indicator_of_notMem hnU, mul_zero]
          · exact indicator_of_notMem hm _
        simp_rw [hzero, lintegral_zero]
    have hG_cont : Continuous (fun φ : ℝ =>
        wedgeRayKernel e (w₀.1 * Real.cos φ + w₀.2 * Real.sin φ)) :=
      (continuous_iff_continuousAt.mpr fun z =>
        (hasDerivAt_wedgeRayKernel he_pos he_lt1 z).continuousAt).comp
        ((continuous_const.mul Real.continuous_cos).add
          (continuous_const.mul Real.continuous_sin))
    rw [hφ_congr, lintegral_indicator measurableSet_Ioo,
      lintegral_Ioo_ofReal_eq_intervalIntegral
        (f := fun φ => wedgeRayKernel e (w₀.1 * Real.cos φ + w₀.2 * Real.sin φ))
        (by linarith) hG_cont.continuousOn
        (fun _ _ => wedgeRayKernel_nonneg he_pos he_lt1 _)]
  have hθ_pos : 0 < dihedralTheta := by have := dihedralTheta_ge_rat; linarith
  have hθ_lt : dihedralTheta < Real.pi := by
    have := dihedralTheta_le_rat; have := pi_gt_rat; linarith
  have hG_c : Continuous (wedgeRayKernel e) :=
    continuous_iff_continuousAt.mpr fun z =>
      (hasDerivAt_wedgeRayKernel he_pos he_lt1 z).continuousAt
  have hG_cont_w : Continuous (fun φ : ℝ =>
      wedgeRayKernel e (w₀.1 * Real.cos φ + w₀.2 * Real.sin φ)) :=
    hG_c.comp ((continuous_const.mul Real.continuous_cos).add
      (continuous_const.mul Real.continuous_sin))
  have hG_cont_m : Continuous (fun φ : ℝ =>
      wedgeRayKernel e (w₀.1 * Real.cos φ - w₀.2 * Real.sin φ)) :=
    hG_c.comp ((continuous_const.mul Real.continuous_cos).sub
      (continuous_const.mul Real.continuous_sin))
  have hG_cont_0 : Continuous (fun φ : ℝ => wedgeRayKernel e (Real.cos φ)) :=
    hG_c.comp Real.continuous_cos
  have hint_ge : 2 * Real.pi * wedgeSurfaceLower e ≤
      ∫ φ in (-dihedralTheta / 2)..(dihedralTheta / 2),
        wedgeRayKernel e (w₀.1 * Real.cos φ + w₀.2 * Real.sin φ) := by
    rw [← integral_add_adjacent_intervals
      (hG_cont_w.intervalIntegrable (-dihedralTheta / 2) 0)
      (hG_cont_w.intervalIntegrable 0 (dihedralTheta / 2))]
    have hneg_int : (∫ φ in (-dihedralTheta / 2)..0,
        wedgeRayKernel e (w₀.1 * Real.cos φ + w₀.2 * Real.sin φ)) =
        ∫ φ in (0 : ℝ)..(dihedralTheta / 2),
          wedgeRayKernel e (w₀.1 * Real.cos φ - w₀.2 * Real.sin φ) := by
      have hcomp := intervalIntegral.integral_comp_neg
        (f := fun φ => wedgeRayKernel e (w₀.1 * Real.cos φ + w₀.2 * Real.sin φ))
        (a := (0 : ℝ)) (b := dihedralTheta / 2)
      rw [neg_zero, show -(dihedralTheta / 2) = -dihedralTheta / 2 by ring] at hcomp
      rw [← hcomp]
      refine integral_congr fun φ _ => ?_
      rw [Real.cos_neg, Real.sin_neg]
      congr 1; ring
    rw [hneg_int, ← integral_add
      (hG_cont_m.intervalIntegrable 0 (dihedralTheta / 2))
      (hG_cont_w.intervalIntegrable 0 (dihedralTheta / 2))]
    have hle_int : (∫ φ in (0 : ℝ)..(dihedralTheta / 2),
        2 * wedgeRayKernel e (Real.cos φ)) ≤
        ∫ φ in (0 : ℝ)..(dihedralTheta / 2),
          (wedgeRayKernel e (w₀.1 * Real.cos φ - w₀.2 * Real.sin φ) +
           wedgeRayKernel e (w₀.1 * Real.cos φ + w₀.2 * Real.sin φ)) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        ((continuous_const.mul hG_cont_0).intervalIntegrable 0 (dihedralTheta / 2))
        ((hG_cont_m.add hG_cont_w).intervalIntegrable 0 (dihedralTheta / 2))
        fun φ hφ => ?_
      have hcos_nn : 0 ≤ Real.cos φ :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], by linarith [hφ.2]⟩).le
      linarith [wedgeRayKernel_symm_pair_ge he_pos he_lt1 w₀ hw₀ hcos_nn]
    rw [intervalIntegral.integral_const_mul, integral_wedgeRayKernel_cos_eq he_pos he_lt1]
      at hle_int
    linarith
  rw [hI_eq, ENNReal.toReal_ofReal
    (le_trans (mul_nonneg (by positivity) (wedgeSurfaceLower_nonneg e)) hint_ge)]
  exact (le_div_iff₀ (by positivity)).mpr (by linarith)

/-! ## Main Off-Center Wedge and Cap Surface Lower Bounds -/

/-- **Off-Center Wedge Surface Lower Bound**: For any `IsTetrahedralPair n₁ n₂`, any offsets
`a₁, a₂ : ℝ`, and any `0 ≤ r`, if `(openWedge n₁ n₂ a₁ a₂ ∩ Metric.ball 0 r).Nonempty`, then
`wedgeSurfaceLower r ≤ coneFraction (openWedge n₁ n₂ a₁ a₂)`. -/
theorem wedgeSurfaceLower_le_coneFraction_openWedge {n₁ n₂ : E3} (h : IsTetrahedralPair n₁ n₂)
    (a₁ a₂ : ℝ) {r : ℝ} (_hr : 0 ≤ r)
    (hne : (openWedge n₁ n₂ a₁ a₂ ∩ Metric.ball (0 : E3) r).Nonempty) :
    wedgeSurfaceLower r ≤ coneFraction (openWedge n₁ n₂ a₁ a₂) := by
  rcases hne with ⟨p₀, hp₀W, hp₀B⟩
  rw [Metric.mem_ball, dist_zero_right] at hp₀B
  have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg p₀) hp₀B
  by_cases hr1 : 1 ≤ r
  · have h0 : wedgeSurfaceLower r = 0 := by
      unfold wedgeSurfaceLower
      have hnot : ¬ (r ≤ 0) := not_le.mpr hr_pos
      simp only [hnot, hr1, ↓reduceIte]
    rw [h0]; exact coneFraction_nonneg _
  · have hr_lt1 : r < 1 := lt_of_not_ge hr1
    let W' := openWedge n₁ n₂ (@inner ℝ E3 _ p₀ n₁) (@inner ℝ E3 _ p₀ n₂)
    have hW'_sub : W' ⊆ openWedge n₁ n₂ a₁ a₂ := fun _ hx =>
      ⟨lt_trans hx.1 hp₀W.1, lt_trans hx.2 hp₀W.2⟩
    refine le_trans ?_ (coneFraction_mono hW'_sub)
    let u₀ := wedgeBisectorU0 n₁ n₂
    let u₁ := wedgeBisectorU1 n₁ n₂
    have hu0 := norm_wedgeBisectorU0 h
    have hu1 := norm_wedgeBisectorU1 h
    have h01 := inner_wedgeBisector h
    let q₀ : ℝ × ℝ := (@inner ℝ E3 _ u₀ p₀, @inner ℝ E3 _ u₁ p₀)
    let e := √(q₀.1 ^ 2 + q₀.2 ^ 2)
    have he_nn : 0 ≤ e := Real.sqrt_nonneg _
    have he_lt_r : e < r := by
      have hnorm_p0 := norm_sq_eq_orthoCoordEquiv u₀ u₁ hu0 hu1 h01 p₀
      rw [orthoCoordEquiv_apply] at hnorm_p0
      have hle : e ^ 2 ≤ ‖p₀‖ ^ 2 := by
        dsimp [e, q₀]; rw [Real.sq_sqrt (by positivity)]
        nlinarith [sq_nonneg (@inner ℝ E3 _ (crossVec3 u₀ u₁) p₀)]
      have hlt : e ^ 2 < r ^ 2 := lt_of_le_of_lt hle (by nlinarith [norm_nonneg p₀])
      nlinarith
    have he_lt1 : e < 1 := lt_trans he_lt_r hr_lt1
    refine le_trans (antitone_wedgeSurfaceLower he_lt_r.le) ?_
    have hs3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
    have h23 : √(2 / 3 : ℝ) = √2 / √3 := Real.sqrt_div (by norm_num) 3
    have hW'_char : ∀ x : E3,
        √2 * |@inner ℝ E3 _ u₁ x - q₀.2| < @inner ℝ E3 _ u₀ x - q₀.1 → x ∈ W' := by
      intro x hlt
      have habs : -(@inner ℝ E3 _ u₀ x - q₀.1) < √2 * (@inner ℝ E3 _ u₁ x - q₀.2) ∧
          √2 * (@inner ℝ E3 _ u₁ x - q₀.2) < @inner ℝ E3 _ u₀ x - q₀.1 := by
        rcases le_or_gt 0 (@inner ℝ E3 _ u₁ x - q₀.2) with hnn | hneg
        · rw [abs_of_nonneg hnn] at hlt
          exact ⟨by nlinarith [Real.sqrt_nonneg 2], hlt⟩
        · rw [abs_of_neg hneg] at hlt
          exact ⟨by linarith, by nlinarith [Real.sqrt_nonneg 2]⟩
      constructor
      · change @inner ℝ E3 _ x n₁ < @inner ℝ E3 _ p₀ n₁
        rw [inner_wedge_n1 n₁ n₂ x, inner_wedge_n1 n₁ n₂ p₀, h23]
        dsimp [q₀] at habs
        have hn : (-(@inner ℝ E3 _ u₀ x - @inner ℝ E3 _ u₀ p₀) -
            √2 * (@inner ℝ E3 _ u₁ x - @inner ℝ E3 _ u₁ p₀)) / √3 < 0 :=
          div_neg_of_neg_of_pos (by linarith) hs3
        have hdiff : (-(1 / √3) * @inner ℝ E3 _ u₀ x - √2 / √3 * @inner ℝ E3 _ u₁ x) -
            (-(1 / √3) * @inner ℝ E3 _ u₀ p₀ - √2 / √3 * @inner ℝ E3 _ u₁ p₀) =
            (-(@inner ℝ E3 _ u₀ x - @inner ℝ E3 _ u₀ p₀) -
              √2 * (@inner ℝ E3 _ u₁ x - @inner ℝ E3 _ u₁ p₀)) / √3 := by
          field_simp [hs3.ne']; ring
        linarith
      · change @inner ℝ E3 _ x n₂ < @inner ℝ E3 _ p₀ n₂
        rw [inner_wedge_n2 n₁ n₂ x, inner_wedge_n2 n₁ n₂ p₀, h23]
        dsimp [q₀] at habs
        have hn : (-(@inner ℝ E3 _ u₀ x - @inner ℝ E3 _ u₀ p₀) +
            √2 * (@inner ℝ E3 _ u₁ x - @inner ℝ E3 _ u₁ p₀)) / √3 < 0 :=
          div_neg_of_neg_of_pos (by linarith) hs3
        have hdiff : (-(1 / √3) * @inner ℝ E3 _ u₀ x + √2 / √3 * @inner ℝ E3 _ u₁ x) -
            (-(1 / √3) * @inner ℝ E3 _ u₀ p₀ + √2 / √3 * @inner ℝ E3 _ u₁ p₀) =
            (-(@inner ℝ E3 _ u₀ x - @inner ℝ E3 _ u₀ p₀) +
              √2 * (@inner ℝ E3 _ u₁ x - @inner ℝ E3 _ u₁ p₀)) / √3 := by
          field_simp [hs3.ne']; ring
        linarith
    rcases eq_or_lt_of_le he_nn with he0_eq | he_pos
    · have hq0_sq : q₀.1 ^ 2 + q₀.2 ^ 2 = 0 := by
        by_contra hne0
        have : 0 < e := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hne0))
        linarith
      have hq01 : q₀.1 = 0 := by nlinarith [sq_nonneg q₀.1, sq_nonneg q₀.2]
      have hq02 : q₀.2 = 0 := by nlinarith [sq_nonneg q₀.1, sq_nonneg q₀.2]
      have h0_sub : openWedge n₁ n₂ 0 0 ⊆ W' := by
        intro x hx
        apply hW'_char x
        rw [hq01, hq02, sub_zero, sub_zero]
        have h1 := hx.1; have h2 := hx.2
        change @inner ℝ E3 _ x n₁ < 0 at h1
        change @inner ℝ E3 _ x n₂ < 0 at h2
        rw [inner_wedge_n1 n₁ n₂ x, h23] at h1
        rw [inner_wedge_n2 n₁ n₂ x, h23] at h2
        have hm1 := mul_lt_mul_of_pos_left h1 hs3
        have hm2 := mul_lt_mul_of_pos_left h2 hs3
        have he1 : √3 * (-(1 / √3) * @inner ℝ E3 _ u₀ x - √2 / √3 * @inner ℝ E3 _ u₁ x) =
            -@inner ℝ E3 _ u₀ x - √2 * @inner ℝ E3 _ u₁ x := by field_simp [hs3.ne']
        have he2 : √3 * (-(1 / √3) * @inner ℝ E3 _ u₀ x + √2 / √3 * @inner ℝ E3 _ u₁ x) =
            -@inner ℝ E3 _ u₀ x + √2 * @inner ℝ E3 _ u₁ x := by field_simp [hs3.ne']
        rw [he1, mul_zero] at hm1; rw [he2, mul_zero] at hm2
        rcases le_or_gt 0 (@inner ℝ E3 _ u₁ x) with hnn | hneg
        · rw [abs_of_nonneg hnn]; linarith
        · rw [abs_of_neg hneg]; linarith
      rw [← he0_eq]
      have hA0 : wedgeSurfaceLower 0 = dihedralAlpha := by
        unfold wedgeSurfaceLower; simp
      rw [hA0, ← coneFraction_openWedge_zero h]
      exact coneFraction_mono h0_sub
    · let U₂ : Set (ℝ × ℝ) :=
        {u | u.1 ^ 2 + u.2 ^ 2 < 1 ∧ √2 * |u.2 - q₀.2| < u.1 - q₀.1}
      have hU₂o : IsOpen U₂ :=
        (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).inter
          (isOpen_lt
            (continuous_const.mul (continuous_abs.comp (continuous_snd.sub continuous_const)))
            (continuous_fst.sub continuous_const))
      exact le_trans
        (disk_projection_wedge_lintegral_ge q₀ he_pos he_lt1)
        (coneFraction_ge_disk_projection u₀ u₁ hu0 hu1 h01 W' U₂ hU₂o
          (fun _ hu => hu.1) (fun x _ hu => hW'_char x hu.2))

/-- **Off-Center Cap Surface Lower Bound**: Any open half-space `openHalfSpace m a` (`‖m‖ = 1`)
meeting `Metric.ball 0 r` (`0 ≤ r`) also satisfies
`wedgeSurfaceLower r ≤ coneFraction (openHalfSpace m a)`. -/
theorem wedgeSurfaceLower_le_coneFraction_openHalfSpace {m : E3} (hm : ‖m‖ = 1)
    (a : ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hne : (openHalfSpace m a ∩ Metric.ball (0 : E3) r).Nonempty) :
    wedgeSurfaceLower r ≤ coneFraction (openHalfSpace m a) := by
  rcases hne with ⟨p₀, hp₀C, hp₀B⟩
  obtain ⟨u, hu, hmu⟩ := exists_unit_orthog m hm
  let n₂ : E3 := -(1 / 3 : ℝ) • m + (√8 / 3 : ℝ) • u
  have hpair : IsTetrahedralPair m n₂ := by
    refine ⟨hm, ?_, ?_⟩
    · have hsq : ‖n₂‖ ^ 2 = 1 := by
        dsimp [n₂]
        rw [@norm_add_sq_real E3, norm_smul, norm_smul, hm, hu, mul_one, mul_one,
          inner_smul_left, inner_smul_right, hmu]
        simp only [Real.norm_eq_abs, sq_abs, mul_zero]
        rw [div_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith [norm_nonneg n₂]
    · dsimp [n₂]
      rw [inner_add_right, inner_smul_right, inner_smul_right,
        real_inner_self_eq_norm_sq, hm, hmu]
      norm_num
  let W := openWedge m n₂ a (@inner ℝ E3 _ p₀ n₂ + 1)
  have hp₀W : p₀ ∈ W ∩ Metric.ball (0 : E3) r := ⟨⟨hp₀C, by linarith⟩, hp₀B⟩
  have hW_sub : W ⊆ openHalfSpace m a := fun _ hx => hx.1
  exact le_trans
    (wedgeSurfaceLower_le_coneFraction_openWedge hpair a (@inner ℝ E3 _ p₀ n₂ + 1) hr ⟨p₀, hp₀W⟩)
    (coneFraction_mono hW_sub)

end TruthMines.Results.TetrahedronPackingDensity
