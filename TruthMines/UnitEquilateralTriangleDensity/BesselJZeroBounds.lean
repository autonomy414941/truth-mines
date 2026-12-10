import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Cylindrical Bessel Functions `J₀`, `J₁` from the Circle Integral

Defines `besselDeriv k x = (2π)⁻¹ ∫₀²π cos(x cos θ + k π/2) cosᵏ θ dθ`, `besselJ0 = besselDeriv 0`,
and `besselJ1 = -besselDeriv 1`, and proves from first principles:
1. Rotational average `(2π)⁻¹ ∫₀²π cos(r (a cos θ + b sin θ)) dθ = besselJ0 (√(a² + b²) r)`.
2. Termwise derivatives `HasDerivAt (besselDeriv k) (besselDeriv (k + 1) x) x` and uniform bounds
   `|besselDeriv k x| ≤ 1` and `|besselDeriv 2 x| ≤ 1 / 2`.
3. Iterated Bessel ODE `x g_{n+2}(x) + (n + 1) g_{n+1}(x) + x g_n(x) + n g_{n-1}(x) = 0`.
4. Degree-`n` Taylor remainder `|g_m(c + s) - ∑_{k≤n} g_{m+k}(c) sᵏ / k!| ≤ |s|^{n+1} / (n + 1)!`,
   exact alternating series enclosures for `J₀` and `J₁`, and `|J₀(x)| ≤ 1 / √x` for all `x ≥ 1`.
5. Piecewise-linear secant interpolation lower bound with `M h² / 8` curvature error.
-/

set_option autoImplicit false

namespace TruthMines.UnitEquilateralTriangleDensity

noncomputable section

/-- `k`-th derivative of `J₀(x)` represented directly via the circle integral. -/
def besselDeriv (k : ℕ) (x : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
    Real.cos (x * Real.cos θ + (k : ℝ) * (Real.pi / 2)) * (Real.cos θ) ^ k

/-- Bessel function of the first kind of order zero `J₀(x)`. -/
def besselJ0 (x : ℝ) : ℝ := besselDeriv 0 x

/-- Bessel function of the first kind of order one `J₁(x) = -J₀'(x)`. -/
def besselJ1 (x : ℝ) : ℝ := -besselDeriv 1 x

/-- Shifted index `g_{n-1}(x)` (`0` when `n = 0`) for the differentiated Bessel ODE. -/
def besselPrev : ℕ → ℝ → ℝ
  | 0, _ => 0
  | m + 1, x => besselDeriv m x

theorem besselJ0_zero : besselJ0 0 = 1 := by
  unfold besselJ0 besselDeriv
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [Nat.cast_zero, zero_mul, add_zero, Real.cos_zero, pow_zero, mul_one,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [hpi]

theorem besselDeriv_one_zero : besselDeriv 1 0 = 0 := by
  unfold besselDeriv
  simp [Real.cos_pi_div_two]

theorem besselJ1_zero : besselJ1 0 = 0 := by
  unfold besselJ1
  rw [besselDeriv_one_zero, neg_zero]

private lemma abs_cos_sub_cos_le (u v : ℝ) : |Real.cos u - Real.cos v| ≤ |u - v| := by
  have hd : ∀ t ∈ (Set.univ : Set ℝ), HasDerivWithinAt Real.cos (-Real.sin t) Set.univ t :=
    fun t _ => (Real.hasDerivAt_cos t).hasDerivWithinAt
  have hb : ∀ t ∈ (Set.univ : Set ℝ), ‖-Real.sin t‖ ≤ (1 : ℝ) := by
    intro t _
    rw [norm_neg, Real.norm_eq_abs]
    exact Real.abs_sin_le_one t
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (Set.mem_univ v)
    (Set.mem_univ u)
  simpa [Real.norm_eq_abs] using h

private lemma abs_besselIntegrand_le_one (k : ℕ) (x θ : ℝ) :
    |Real.cos (x * Real.cos θ + (k : ℝ) * (Real.pi / 2)) * (Real.cos θ) ^ k| ≤ 1 := by
  rw [abs_mul, abs_pow]
  have h1 : |Real.cos (x * Real.cos θ + (k : ℝ) * (Real.pi / 2))| ≤ 1 := Real.abs_cos_le_one _
  have h2 : |Real.cos θ| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ)
  nlinarith [abs_nonneg (Real.cos (x * Real.cos θ + (k : ℝ) * (Real.pi / 2)))]

theorem abs_besselDeriv_le_one (k : ℕ) (x : ℝ) : |besselDeriv k x| ≤ 1 := by
  unfold besselDeriv
  have hpi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hpi_pos), one_div_mul_eq_div]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 2 * Real.pi) (C := (1 : ℝ))
    (f := fun θ => Real.cos (x * Real.cos θ + (k : ℝ) * (Real.pi / 2)) * (Real.cos θ) ^ k)
    (fun θ _ => by simpa [Real.norm_eq_abs] using abs_besselIntegrand_le_one k x θ)
  simp only [Real.norm_eq_abs, sub_zero, abs_of_pos hpi_pos, one_mul] at hint
  exact (div_le_one hpi_pos).mpr hint

theorem abs_besselJ0_le_one (x : ℝ) : |besselJ0 x| ≤ 1 := abs_besselDeriv_le_one 0 x

theorem abs_besselJ1_le_one (x : ℝ) : |besselJ1 x| ≤ 1 := by
  unfold besselJ1
  rw [abs_neg]
  exact abs_besselDeriv_le_one 1 x

theorem abs_besselDeriv_two_le_half (x : ℝ) : |besselDeriv 2 x| ≤ 1 / 2 := by
  unfold besselDeriv
  have hpi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hpi_pos)]
  have hle_int :
      |∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.cos (x * Real.cos θ + ((2 : ℕ) : ℝ) * (Real.pi / 2)) * (Real.cos θ) ^ 2| ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ) ^ 2 := by
    have h := intervalIntegral.norm_integral_le_integral_norm
      (μ := MeasureTheory.volume)
      (f := fun θ : ℝ =>
        Real.cos (x * Real.cos θ + ((2 : ℕ) : ℝ) * (Real.pi / 2)) * (Real.cos θ) ^ 2)
      (le_of_lt hpi_pos)
    simp only [Real.norm_eq_abs] at h
    refine h.trans (intervalIntegral.integral_mono_on (le_of_lt hpi_pos) ?_ ?_ fun θ _ => ?_)
    · exact (Continuous.abs (by fun_prop)).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun θ : ℝ => (Real.cos θ) ^ 2).intervalIntegrable _ _
    · have hsq_abs : |(Real.cos θ) ^ 2| = (Real.cos θ) ^ 2 := abs_of_nonneg (sq_nonneg _)
      rw [abs_mul, hsq_abs]
      exact mul_le_of_le_one_left (sq_nonneg _) (Real.abs_cos_le_one _)
  have hcos_sq_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ) ^ 2 = Real.pi := by
    let F : ℝ → ℝ := fun θ => θ / 2 + Real.sin (2 * θ) / 4
    have hF : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt F ((Real.cos θ) ^ 2) θ := by
      intro θ _
      have hd1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) θ := by
        simpa using (hasDerivAt_id θ).div_const (2 : ℝ)
      have hlin : HasDerivAt (fun t : ℝ => 2 * t) 2 θ := by
        simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)
      have hd2 : HasDerivAt (fun t : ℝ => Real.sin (2 * t) / 4) (Real.cos (2 * θ) * 2 / 4) θ :=
        (hlin.sin).div_const 4
      convert hd1.add hd2 using 1
      rw [Real.cos_two_mul]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((by fun_prop : Continuous fun θ : ℝ => (Real.cos θ) ^ 2).intervalIntegrable _ _)]
    dsimp [F]
    have hsin4 : Real.sin (2 * (2 * Real.pi)) = 0 := by
      have heq : 2 * (2 * Real.pi) = 2 * Real.pi + 2 * Real.pi := by ring
      rw [heq, Real.sin_add_two_pi, Real.sin_two_pi]
    rw [hsin4, mul_zero, Real.sin_zero]
    ring
  rw [hcos_sq_int] at hle_int
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  calc (1 / (2 * Real.pi)) * |∫ θ in (0 : ℝ)..(2 * Real.pi),
          Real.cos (x * Real.cos θ + ((2 : ℕ) : ℝ) * (Real.pi / 2)) * (Real.cos θ) ^ 2|
      ≤ (1 / (2 * Real.pi)) * Real.pi :=
        mul_le_mul_of_nonneg_left hle_int (by positivity)
    _ = 1 / 2 := by field_simp [hpi]

theorem hasDerivAt_besselDeriv (k : ℕ) (x₀ : ℝ) :
    HasDerivAt (besselDeriv k) (besselDeriv (k + 1) x₀) x₀ := by
  unfold besselDeriv
  let F : ℝ → ℝ → ℝ := fun x θ =>
    Real.cos (x * Real.cos θ + (k : ℝ) * (Real.pi / 2)) * (Real.cos θ) ^ k
  let F' : ℝ → ℝ := fun θ =>
    Real.cos (x₀ * Real.cos θ + ((k + 1 : ℕ) : ℝ) * (Real.pi / 2)) * (Real.cos θ) ^ (k + 1)
  have hmain := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_lip
    (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := 2 * Real.pi)
    (s := (Set.univ : Set ℝ)) (bound := fun _ : ℝ => (1 : ℝ))
    (F := F) (F' := F') (x₀ := x₀) Filter.univ_mem
    (Filter.Eventually.of_forall fun x =>
      (by fun_prop : Continuous (F x)).aestronglyMeasurable)
    ((by fun_prop : Continuous (F x₀)).intervalIntegrable _ _)
    (by fun_prop : Continuous F').aestronglyMeasurable
    (MeasureTheory.ae_of_all _ fun θ _ => by
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro x _ y _
      have hnn1 : ((Real.nnabs (1 : ℝ) : NNReal) : ℝ) = 1 := by
        change |(1 : ℝ)| = 1; norm_num
      rw [hnn1, one_mul, Real.dist_eq, Real.dist_eq]
      dsimp [F]
      rw [← sub_mul, abs_mul, abs_pow]
      have h1 := abs_cos_sub_cos_le
        (x * Real.cos θ + (k : ℝ) * (Real.pi / 2))
        (y * Real.cos θ + (k : ℝ) * (Real.pi / 2))
      have hsub : (x * Real.cos θ + (k : ℝ) * (Real.pi / 2)) -
          (y * Real.cos θ + (k : ℝ) * (Real.pi / 2)) = (x - y) * Real.cos θ := by ring
      rw [hsub, abs_mul] at h1
      have hc1 : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
      have hck : |Real.cos θ| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg _) hc1
      have h2 : |x - y| * |Real.cos θ| ≤ |x - y| :=
        mul_le_of_le_one_right (abs_nonneg _) hc1
      exact (mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)).trans
        (mul_le_of_le_one_right (abs_nonneg (x - y)) hck))
    (intervalIntegrable_const)
    (MeasureTheory.ae_of_all _ fun θ _ => by
      dsimp [F, F']
      have hlin : HasDerivAt (fun x : ℝ => x * Real.cos θ + (k : ℝ) * (Real.pi / 2))
          (Real.cos θ) x₀ := by
        simpa using ((hasDerivAt_id x₀).mul_const (Real.cos θ)).add_const
          ((k : ℝ) * (Real.pi / 2))
      have hcos := (hlin.cos).mul_const ((Real.cos θ) ^ k)
      convert hcos using 1
      have hshift : x₀ * Real.cos θ + ((k + 1 : ℕ) : ℝ) * (Real.pi / 2) =
          (x₀ * Real.cos θ + (k : ℝ) * (Real.pi / 2)) + Real.pi / 2 := by
        push_cast; ring
      rw [hshift, Real.cos_add_pi_div_two]
      ring)).2
  exact hmain.const_mul (1 / (2 * Real.pi))

theorem hasDerivAt_besselJ0 (x : ℝ) : HasDerivAt besselJ0 (-besselJ1 x) x := by
  unfold besselJ0 besselJ1
  rw [neg_neg]
  exact hasDerivAt_besselDeriv 0 x

theorem hasDerivAt_besselJ1 (x : ℝ) : HasDerivAt besselJ1 (-besselDeriv 2 x) x :=
  (hasDerivAt_besselDeriv 1 x).neg

/-- Rotational average of `cos (r (a cos θ + b sin θ))` over `[0, 2π]` equals `J₀(√(a² + b²) r)`. -/
theorem integral_cos_linear_eq_besselJ0 (a b r : ℝ) :
    (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.cos (r * (a * Real.cos θ + b * Real.sin θ)) =
      besselJ0 (Real.sqrt (a ^ 2 + b ^ 2) * r) := by
  set ρ : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
  by_cases hρ : ρ = 0
  · have hab : a ^ 2 + b ^ 2 = 0 := by
      have hsq : ρ ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
      rw [hρ] at hsq; linarith
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    subst ha; subst hb
    rw [hρ, zero_mul, besselJ0_zero]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    simp only [zero_mul, mul_zero, add_zero, Real.cos_zero, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul]
    field_simp [hpi]
  · let z : ℂ := ⟨a, b⟩
    have hz_norm : ‖z‖ = ρ := by
      rw [Complex.norm_def, Complex.normSq_mk]
      dsimp [ρ]; ring_nf
    have hz_ne : z ≠ 0 := by
      intro h0
      apply hρ
      rw [← hz_norm, h0, norm_zero]
    let φ : ℝ := Complex.arg z
    have hca : a = ρ * Real.cos φ := by
      have hc := Complex.cos_arg hz_ne
      dsimp [φ, z] at hc ⊢
      rw [hz_norm] at hc
      field_simp [hρ] at hc ⊢
      linarith
    have hsa : b = ρ * Real.sin φ := by
      have hs := Complex.sin_arg z
      dsimp [φ, z] at hs ⊢
      rw [hz_norm] at hs
      field_simp [hρ] at hs ⊢
      linarith
    have hrew : ∀ θ : ℝ,
        Real.cos (r * (a * Real.cos θ + b * Real.sin θ)) =
        Real.cos ((ρ * r) * Real.cos (θ + (-φ))) := by
      intro θ
      congr 1
      have hsub : θ + (-φ) = θ - φ := by ring
      rw [hsub, Real.cos_sub, hca, hsa]
      ring
    simp_rw [hrew]
    let g : ℝ → ℝ := fun θ => Real.cos ((ρ * r) * Real.cos θ)
    have hper : Function.Periodic g (2 * Real.pi) := by
      intro θ
      dsimp [g]
      rw [Real.cos_periodic θ]
    have hint_eq : ∫ θ in (0 : ℝ)..(2 * Real.pi), g (θ + (-φ)) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
      rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (2 * Real.pi) (-φ)]
      simpa [zero_add] using hper.intervalIntegral_add_eq (-φ) 0
    unfold besselJ0 besselDeriv
    simp only [Nat.cast_zero, zero_mul, add_zero, pow_zero, mul_one]
    dsimp [g] at hint_eq
    rw [hint_eq]

/-- Bessel's differential equation `x J₀''(x) + J₀'(x) + x J₀(x) = 0`. -/
theorem bessel_ode_zero (x : ℝ) :
    x * besselDeriv 2 x + besselDeriv 1 x + x * besselDeriv 0 x = 0 := by
  let Φ : ℝ → ℝ := fun θ => Real.sin (x * Real.cos θ) * Real.sin θ
  let φ' : ℝ → ℝ := fun θ =>
    -x * Real.cos (x * Real.cos θ) * (1 - (Real.cos θ) ^ 2) +
      Real.sin (x * Real.cos θ) * Real.cos θ
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt Φ (φ' θ) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t : ℝ => x * Real.cos t) (x * (-Real.sin θ)) θ :=
      (Real.hasDerivAt_cos θ).const_mul x
    refine ((h1.sin).mul (Real.hasDerivAt_sin θ)).congr_deriv ?_
    dsimp [φ']
    rw [← Real.sin_sq θ]
    ring
  have hint0 : ∫ θ in (0 : ℝ)..(2 * Real.pi), φ' θ = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous φ').intervalIntegrable _ _)]
    dsimp [Φ]
    rw [Real.sin_two_pi, Real.sin_zero, mul_zero, mul_zero, sub_self]
  let f0 : ℝ → ℝ := fun θ =>
    Real.cos (x * Real.cos θ + ((0 : ℕ) : ℝ) * (Real.pi / 2)) * (Real.cos θ) ^ 0
  let f1 : ℝ → ℝ := fun θ =>
    Real.cos (x * Real.cos θ + ((1 : ℕ) : ℝ) * (Real.pi / 2)) * (Real.cos θ) ^ 1
  let f2 : ℝ → ℝ := fun θ =>
    Real.cos (x * Real.cos θ + ((2 : ℕ) : ℝ) * (Real.pi / 2)) * (Real.cos θ) ^ 2
  have hrel : ∀ θ : ℝ, φ' θ = (-x) * f0 θ + ((-1 : ℝ) * f1 θ + (-x) * f2 θ) := by
    intro θ
    dsimp [φ', f0, f1, f2]
    have hc1 : Real.cos (x * Real.cos θ + 1 * (Real.pi / 2)) = -Real.sin (x * Real.cos θ) := by
      rw [one_mul, Real.cos_add_pi_div_two]
    have hc2 : Real.cos (x * Real.cos θ + 2 * (Real.pi / 2)) = -Real.cos (x * Real.cos θ) := by
      have h2 : 2 * (Real.pi / 2) = Real.pi := by ring
      rw [h2, Real.cos_add_pi]
    simp only [Nat.cast_zero, Nat.cast_one, zero_mul, add_zero, pow_zero, pow_one]
    rw [hc1, hc2]
    ring
  have hi0 : IntervalIntegrable f0 MeasureTheory.volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous f0).intervalIntegrable _ _
  have hi1 : IntervalIntegrable f1 MeasureTheory.volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous f1).intervalIntegrable _ _
  have hi2 : IntervalIntegrable f2 MeasureTheory.volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous f2).intervalIntegrable _ _
  simp_rw [hrel] at hint0
  rw [intervalIntegral.integral_add (hi0.const_mul (-x))
      ((hi1.const_mul (-1)).add (hi2.const_mul (-x))),
    intervalIntegral.integral_add (hi1.const_mul (-1)) (hi2.const_mul (-x)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hint0
  unfold besselDeriv
  dsimp [f0, f1, f2] at hint0
  have hmul := congrArg (fun v => -(1 / (2 * Real.pi)) * v) hint0
  simp only [mul_zero] at hmul
  linarith

/-- Iterated `n`-th derivative of Bessel's ODE:
`x g_{n+2}(x) + (n + 1) g_{n+1}(x) + x g_n(x) + n g_{n-1}(x) = 0`. -/
theorem bessel_iterated_ode (n : ℕ) :
    ∀ x : ℝ,
      x * besselDeriv (n + 2) x + ((n + 1 : ℕ) : ℝ) * besselDeriv (n + 1) x +
        x * besselDeriv n x + (n : ℝ) * besselPrev n x = 0 := by
  induction n with
  | zero =>
      intro x
      simp [besselPrev, bessel_ode_zero x]
  | succ m ih =>
      intro x
      let H : ℝ → ℝ := fun t =>
        t * besselDeriv (m + 2) t + ((m + 1 : ℕ) : ℝ) * besselDeriv (m + 1) t +
          t * besselDeriv m t + (m : ℝ) * besselPrev m t
      have hH0 : H = fun _ => 0 := funext ih
      have hd_zero : HasDerivAt H 0 x := by rw [hH0]; exact hasDerivAt_const x 0
      have hd_prev : HasDerivAt (fun t => (m : ℝ) * besselPrev m t)
          ((m : ℝ) * besselDeriv m x + 0) x := by
        cases m with
        | zero =>
            simpa [besselPrev] using hasDerivAt_const x (0 : ℝ)
        | succ r =>
            have h1 := (hasDerivAt_besselDeriv r x).const_mul (((r + 1 : ℕ) : ℝ))
            simpa [besselPrev] using h1
      have hd1 : HasDerivAt (fun t => t * besselDeriv (m + 2) t)
          (1 * besselDeriv (m + 2) x + x * besselDeriv (m + 3) x) x :=
        (hasDerivAt_id x).mul (hasDerivAt_besselDeriv (m + 2) x)
      have hd2 : HasDerivAt (fun t => ((m + 1 : ℕ) : ℝ) * besselDeriv (m + 1) t)
          (((m + 1 : ℕ) : ℝ) * besselDeriv (m + 2) x) x :=
        (hasDerivAt_besselDeriv (m + 1) x).const_mul _
      have hd3 : HasDerivAt (fun t => t * besselDeriv m t)
          (1 * besselDeriv m x + x * besselDeriv (m + 1) x) x :=
        (hasDerivAt_id x).mul (hasDerivAt_besselDeriv m x)
      have hd_full := ((hd1.add hd2).add hd3).add hd_prev
      have heq := hd_full.unique hd_zero
      dsimp [besselPrev]
      push_cast at heq ⊢
      linarith

theorem continuous_besselDeriv (k : ℕ) : Continuous (besselDeriv k) :=
  (show Differentiable ℝ (besselDeriv k) from fun x =>
    (hasDerivAt_besselDeriv k x).differentiableAt).continuous

/-- Degree-`n` Taylor remainder bound for `besselDeriv m` around any center `c`:
`|g_m(c + s) - ∑_{k=0}^n (g_{m+k}(c) / k!) s^k| ≤ |s|^{n+1} / (n + 1)!`. -/
theorem abs_besselDeriv_sub_taylor_le (m n : ℕ) (c s : ℝ) :
    |besselDeriv m (c + s) -
      ∑ k ∈ Finset.range (n + 1),
        (besselDeriv (m + k) c / (Nat.factorial k : ℝ)) * s ^ k| ≤
      |s| ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
  let Φ : ℝ → ℝ := fun t =>
    ∑ k ∈ Finset.range (n + 1),
      (besselDeriv (m + k) (c + s - t) / (Nat.factorial k : ℝ)) * t ^ k
  let φ' : ℝ → ℝ := fun t =>
    -(besselDeriv (m + (n + 1)) (c + s - t) / (Nat.factorial n : ℝ)) * t ^ n
  have hΦ_deriv : ∀ t : ℝ, HasDerivAt Φ (φ' t) t := by
    intro t
    have hterm : ∀ k : ℕ,
        HasDerivAt (fun u : ℝ => (besselDeriv (m + k) (c + s - u) / (Nat.factorial k : ℝ)) * u ^ k)
          ((-besselDeriv (m + k + 1) (c + s - t) / (Nat.factorial k : ℝ)) * t ^ k +
            (if k = 0 then 0 else
              (besselDeriv (m + k) (c + s - t) / (Nat.factorial (k - 1) : ℝ)) * t ^ (k - 1))) t := by
      intro k
      have hsub : HasDerivAt (fun u : ℝ => c + s - u) (-1) t :=
        ((hasDerivAt_const t (c + s)).sub (hasDerivAt_id t)).congr_deriv (by ring)
      have hg : HasDerivAt (fun u : ℝ => besselDeriv (m + k) (c + s - u) / (Nat.factorial k : ℝ))
          (-besselDeriv (m + k + 1) (c + s - t) / (Nat.factorial k : ℝ)) t := by
        have hcomp : HasDerivAt (fun u : ℝ => besselDeriv (m + k) (c + s - u))
            (besselDeriv (m + k + 1) (c + s - t) * (-1)) t :=
          (hasDerivAt_besselDeriv (m + k) (c + s - t)).comp t hsub
        have hdiv := hcomp.div_const (Nat.factorial k : ℝ)
        exact hdiv.congr_deriv (by ring)
      cases k with
      | zero =>
          simpa using hg
      | succ r =>
          have hp : HasDerivAt (fun u : ℝ => u ^ (r + 1)) (((r + 1 : ℕ) : ℝ) * t ^ r) t :=
            hasDerivAt_pow (r + 1) t
          refine (hg.mul hp).congr_deriv ?_
          simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.factorial_succ]
          have hfr : (Nat.factorial r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
          have hr1 : ((r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
          push_cast
          field_simp [hfr, hr1]
    have hsum := HasDerivAt.fun_sum (u := Finset.range (n + 1))
      (A := fun k u => (besselDeriv (m + k) (c + s - u) / (Nat.factorial k : ℝ)) * u ^ k)
      (fun k _ => hterm k)
    refine hsum.congr_deriv ?_
    change (∑ k ∈ Finset.range (n + 1),
        ((-besselDeriv (m + k + 1) (c + s - t) / (Nat.factorial k : ℝ)) * t ^ k +
          (if k = 0 then 0 else
            (besselDeriv (m + k) (c + s - t) / (Nat.factorial (k - 1) : ℝ)) * t ^ (k - 1)))) =
      -(besselDeriv (m + (n + 1)) (c + s - t) / (Nat.factorial n : ℝ)) * t ^ n
    clear hsum hterm Φ φ'
    induction n with
    | zero =>
        simp [Nat.add_assoc]
    | succ r ihr =>
        rw [Finset.sum_range_succ, ihr]
        simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.add_assoc]
        ring
  have hΦ0 : Φ 0 = besselDeriv m (c + s) := by
    dsimp [Φ]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0
      rw [zero_pow hk0, mul_zero]
    · intro h0; exact False.elim (h0 (Finset.mem_range.mpr (Nat.succ_pos n)))
  have hΦs : Φ s = ∑ k ∈ Finset.range (n + 1),
      (besselDeriv (m + k) c / (Nat.factorial k : ℝ)) * s ^ k := by
    dsimp [Φ]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [add_sub_cancel_right]
  have hφ_cont : Continuous φ' := by
    dsimp [φ']
    exact (((continuous_besselDeriv (m + (n + 1))).comp (by fun_prop)).div_const _).neg.mul
      (continuous_pow n)
  have hdiff_eq : besselDeriv m (c + s) -
      ∑ k ∈ Finset.range (n + 1), (besselDeriv (m + k) c / (Nat.factorial k : ℝ)) * s ^ k =
      -(∫ t in (0 : ℝ)..s, φ' t) := by
    rw [← hΦ0, ← hΦs,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hΦ_deriv t)
        (hφ_cont.intervalIntegrable _ _)]
    ring
  rw [hdiff_eq, abs_neg]
  have hφ_le : ∀ t : ℝ, |φ' t| ≤ |t| ^ n / (Nat.factorial n : ℝ) := by
    intro t
    dsimp [φ']
    rw [abs_mul, abs_neg, abs_div, abs_pow]
    have hfac_abs : |(Nat.factorial n : ℝ)| = (Nat.factorial n : ℝ) :=
      abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos n))
    rw [hfac_abs]
    have hb1 : |besselDeriv (m + (n + 1)) (c + s - t)| ≤ 1 := abs_besselDeriv_le_one _ _
    calc (|besselDeriv (m + (n + 1)) (c + s - t)| / (Nat.factorial n : ℝ)) * |t| ^ n
        ≤ (1 / (Nat.factorial n : ℝ)) * |t| ^ n :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hb1 (Nat.cast_nonneg _)) (by positivity)
      _ = |t| ^ n / (Nat.factorial n : ℝ) := by ring
  rcases le_total 0 s with hs | hs
  · have h1 := (intervalIntegral.norm_integral_le_integral_norm
        (μ := MeasureTheory.volume) hs (f := φ')).trans
      (intervalIntegral.integral_mono_on hs
        (hφ_cont.abs.intervalIntegrable _ _)
        ((by fun_prop : Continuous fun t : ℝ => t ^ n / (Nat.factorial n : ℝ)).intervalIntegrable _ _)
        fun t ht => by
          simp only [Real.norm_eq_abs]
          have hle_t := hφ_le t
          rwa [abs_of_nonneg ht.1] at hle_t)
    simp only [Real.norm_eq_abs] at h1
    have hpow_int : ∫ t in (0 : ℝ)..s, t ^ n / (Nat.factorial n : ℝ) =
        s ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
      let P : ℝ → ℝ := fun t => t ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)
      have hP : ∀ t ∈ Set.uIcc (0 : ℝ) s, HasDerivAt P (t ^ n / (Nat.factorial n : ℝ)) t := by
        intro t _
        have hp := (hasDerivAt_pow (n + 1) t).div_const (Nat.factorial (n + 1) : ℝ)
        refine hp.congr_deriv ?_
        rw [Nat.factorial_succ]
        have hfn : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        push_cast; field_simp [hfn, hn1]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP
        ((by fun_prop : Continuous fun t : ℝ => t ^ n / (Nat.factorial n : ℝ)).intervalIntegrable _ _)]
      dsimp [P]
      rw [zero_pow (Nat.succ_ne_zero n), zero_div, sub_zero]
    rw [hpow_int] at h1
    simpa [abs_of_nonneg hs] using h1
  · rw [intervalIntegral.integral_symm, abs_neg]
    have h1 := (intervalIntegral.norm_integral_le_integral_norm
        (μ := MeasureTheory.volume) hs (f := φ')).trans
      (intervalIntegral.integral_mono_on hs
        (hφ_cont.abs.intervalIntegrable _ _)
        ((by fun_prop : Continuous fun t : ℝ => (-t) ^ n / (Nat.factorial n : ℝ)).intervalIntegrable _ _)
        fun t ht => by
          simp only [Real.norm_eq_abs]
          have hle_t := hφ_le t
          rwa [abs_of_nonpos ht.2] at hle_t)
    simp only [Real.norm_eq_abs] at h1
    have hpow_int : ∫ t in s..(0 : ℝ), (-t) ^ n / (Nat.factorial n : ℝ) =
        (-s) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
      let P : ℝ → ℝ := fun t => -((-t) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ))
      have hP : ∀ t ∈ Set.uIcc s (0 : ℝ), HasDerivAt P ((-t) ^ n / (Nat.factorial n : ℝ)) t := by
        intro t _
        have hneg : HasDerivAt (fun u : ℝ => -u) (-1) t := (hasDerivAt_id t).neg
        have hp := (((hasDerivAt_pow (n + 1) (-t)).comp t hneg).div_const
          (Nat.factorial (n + 1) : ℝ)).neg
        refine hp.congr_deriv ?_
        rw [Nat.factorial_succ]
        have hfn : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        push_cast; field_simp [hfn, hn1]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP
        ((by fun_prop : Continuous fun t : ℝ => (-t) ^ n / (Nat.factorial n : ℝ)).intervalIntegrable _ _)]
      dsimp [P]
      rw [neg_zero, zero_pow (Nat.succ_ne_zero n), zero_div, neg_zero, zero_sub, neg_neg]
    rw [hpow_int, ← abs_of_nonpos hs] at h1
    exact h1

/-- Odd derivatives of `J₀` vanish at `0`. -/
theorem besselDeriv_odd_zero (k : ℕ) : besselDeriv (2 * k + 1) 0 = 0 := by
  induction k with
  | zero => exact besselDeriv_one_zero
  | succ m ih =>
      have hode := bessel_iterated_ode (2 * m + 2) 0
      simp only [zero_mul, zero_add, add_zero, besselPrev] at hode
      have hpos : ((2 * m + 3 : ℕ) : ℝ) ≠ 0 := by positivity
      have heq : 2 * m + 2 + 1 = 2 * (m + 1) + 1 := by omega
      rw [heq] at hode
      rw [ih, mul_zero, add_zero] at hode
      exact (mul_eq_zero.mp hode).resolve_left hpos

/-- Unsigned `k`-th term `(x / 2)^{2k} / (k!)^2` of the `J₀(x)` alternating series. -/
def j0Term (x : ℝ) (k : ℕ) : ℝ :=
  (x / 2) ^ (2 * k) / ((Nat.factorial k : ℝ) ^ 2)

/-- Unsigned `k`-th term `(x / 2)^{2k+1} / (k! (k + 1)!)` of the `J₁(x)` alternating series. -/
def j1Term (x : ℝ) (k : ℕ) : ℝ :=
  (x / 2) ^ (2 * k + 1) / ((Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ))

theorem besselDeriv_even_zero_div_fac (k : ℕ) :
    besselDeriv (2 * k) 0 / (Nat.factorial (2 * k) : ℝ) =
      (-1 : ℝ) ^ k / (4 ^ k * ((Nat.factorial k : ℝ) ^ 2)) := by
  induction k with
  | zero =>
      simpa [besselJ0] using besselJ0_zero
  | succ m ih =>
      have hode := bessel_iterated_ode (2 * m + 1) 0
      simp only [zero_mul, zero_add, add_zero, besselPrev] at hode
      have h2m2 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
      rw [h2m2] at hode
      have hm2_ne : ((2 * m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hm1_ne : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hrel : besselDeriv (2 * (m + 1)) 0 =
          -(((2 * m + 1 : ℕ) : ℝ) / ((2 * m + 2 : ℕ) : ℝ)) * besselDeriv (2 * m) 0 := by
        have hc_eq : ((2 * (m + 1) : ℕ) : ℝ) = ((2 * m + 2 : ℕ) : ℝ) := by push_cast; ring
        rw [hc_eq] at hode
        field_simp [hm2_ne]
        linarith
      have hfac : (Nat.factorial (2 * (m + 1)) : ℝ) =
          ((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 1 : ℕ) : ℝ) * (Nat.factorial (2 * m) : ℝ) := by
        have hstep : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
        rw [hstep, Nat.factorial_succ, Nat.factorial_succ]
        push_cast; ring
      rw [hrel, hfac]
      have hf_ne : (Nat.factorial (2 * m) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hcalc : -(((2 * m + 1 : ℕ) : ℝ) / ((2 * m + 2 : ℕ) : ℝ)) * besselDeriv (2 * m) 0 /
          (((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 1 : ℕ) : ℝ) * (Nat.factorial (2 * m) : ℝ)) =
          (-1 / (((2 * m + 2 : ℕ) : ℝ) ^ 2)) *
            (besselDeriv (2 * m) 0 / (Nat.factorial (2 * m) : ℝ)) := by
        field_simp [hm2_ne, hm1_ne, hf_ne]
      rw [hcalc, ih, Nat.factorial_succ, pow_succ, pow_succ]
      have hfm_ne : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hm_succ_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h2m2_eq : ((2 * m + 2 : ℕ) : ℝ) = 2 * ((m + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [h2m2_eq]
      push_cast
      field_simp [hfm_ne, hm_succ_ne]
      ring

private lemma taylor_zero_j0_even (M : ℕ) (x : ℝ) :
    ∑ r ∈ Finset.range (2 * M), (besselDeriv r 0 / (Nat.factorial r : ℝ)) * x ^ r =
      ∑ k ∈ Finset.range M, (-1 : ℝ) ^ k * j0Term x k := by
  induction M with
  | zero => simp
  | succ m ih =>
      have hsplit : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
        besselDeriv_odd_zero m, zero_div, zero_mul, add_zero, besselDeriv_even_zero_div_fac m]
      congr 1
      unfold j0Term
      have h4 : (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) := by
        have h42 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        rw [h42, ← pow_mul]
      rw [h4, div_pow]
      have hfm : ((Nat.factorial m : ℝ) ^ 2) ≠ 0 := by positivity
      have h2 : ((2 : ℝ) ^ (2 * m)) ≠ 0 := by positivity
      field_simp [hfm, h2]

private lemma taylor_zero_j1_even (M : ℕ) (x : ℝ) :
    -(∑ r ∈ Finset.range (2 * M), (besselDeriv (1 + r) 0 / (Nat.factorial r : ℝ)) * x ^ r) =
      ∑ k ∈ Finset.range M, (-1 : ℝ) ^ k * j1Term x k := by
  induction M with
  | zero => simp
  | succ m ih =>
      have hsplit : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ, neg_add_rev, neg_add_rev]
      have hih_eq : -(∑ r ∈ Finset.range (2 * m),
          (besselDeriv (1 + r) 0 / (Nat.factorial r : ℝ)) * x ^ r) =
          ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * j1Term x k := ih
      have heven0 : besselDeriv (1 + 2 * m) 0 = 0 := by
        have h1 : 1 + 2 * m = 2 * m + 1 := by omega
        rw [h1]; exact besselDeriv_odd_zero m
      rw [heven0, zero_div, zero_mul, neg_zero, zero_add, add_comm (-_), hih_eq,
        Finset.sum_range_succ]
      congr 1
      have h1 : 1 + (2 * m + 1) = 2 * (m + 1) := by omega
      rw [h1]
      have hfac_rel : besselDeriv (2 * (m + 1)) 0 / (Nat.factorial (2 * m + 1) : ℝ) =
          ((2 * (m + 1) : ℕ) : ℝ) *
            (besselDeriv (2 * (m + 1)) 0 / (Nat.factorial (2 * (m + 1)) : ℝ)) := by
        have hfac_eq : (Nat.factorial (2 * (m + 1)) : ℝ) =
            ((2 * (m + 1) : ℕ) : ℝ) * (Nat.factorial (2 * m + 1) : ℝ) := by
          have hstep : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
          rw [hstep, Nat.factorial_succ]
          push_cast; ring
        have hf_ne : (Nat.factorial (2 * m + 1) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hm_ne : ((2 * (m + 1) : ℕ) : ℝ) ≠ 0 := by positivity
        rw [hfac_eq]
        field_simp [hf_ne, hm_ne]
      rw [hfac_rel, besselDeriv_even_zero_div_fac (m + 1)]
      unfold j1Term
      have h4 : (4 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ (2 * m + 1) := by
        have h42 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        rw [h42, ← pow_mul, show 2 * (m + 1) = 1 + (2 * m + 1) by omega, pow_add, pow_one]
      rw [h4, div_pow, pow_succ (-1 : ℝ), Nat.factorial_succ]
      have hfm : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h2 : ((2 : ℝ) ^ (2 * m + 1)) ≠ 0 := by positivity
      push_cast
      field_simp [hfm, hm1, h2]

theorem tendsto_j0_partial_sums (x : ℝ) :
    Filter.Tendsto (fun M : ℕ => ∑ k ∈ Finset.range M, (-1 : ℝ) ^ k * j0Term x k)
      Filter.atTop (nhds (besselJ0 x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlim := (Real.summable_pow_div_factorial |x|).tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨N, hN⟩ := hlim ε hε
  refine ⟨N + 1, fun M hM => ?_⟩
  rw [Real.dist_eq, abs_sub_comm]
  rcases M with _ | m
  · omega
  have h2m : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
  rw [← taylor_zero_j0_even (m + 1) x, h2m]
  have hb := abs_besselDeriv_sub_taylor_le 0 (2 * m + 1) 0 x
  simp only [zero_add] at hb
  have hb0 : |besselJ0 x - ∑ k ∈ Finset.range ((2 * m + 1) + 1),
      (besselDeriv k 0 / (Nat.factorial k : ℝ)) * x ^ k| ≤
      |x| ^ (2 * m + 2) / (Nat.factorial (2 * m + 2) : ℝ) := hb
  have hN_le : N ≤ 2 * m + 2 := by omega
  have hdist := hN (2 * m + 2) hN_le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
  exact lt_of_le_of_lt hb0 hdist

theorem tendsto_j1_partial_sums (x : ℝ) :
    Filter.Tendsto (fun M : ℕ => ∑ k ∈ Finset.range M, (-1 : ℝ) ^ k * j1Term x k)
      Filter.atTop (nhds (besselJ1 x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlim := (Real.summable_pow_div_factorial |x|).tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨N, hN⟩ := hlim ε hε
  refine ⟨N + 1, fun M hM => ?_⟩
  rw [Real.dist_eq, abs_sub_comm]
  rcases M with _ | m
  · omega
  have h2m : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
  rw [← taylor_zero_j1_even (m + 1) x, h2m]
  unfold besselJ1
  have hneg : -besselDeriv 1 x - -(∑ r ∈ Finset.range ((2 * m + 1) + 1),
      (besselDeriv (1 + r) 0 / (Nat.factorial r : ℝ)) * x ^ r) =
      -(besselDeriv 1 x - ∑ r ∈ Finset.range ((2 * m + 1) + 1),
        (besselDeriv (1 + r) 0 / (Nat.factorial r : ℝ)) * x ^ r) := by ring
  rw [hneg, abs_neg]
  have hb := abs_besselDeriv_sub_taylor_le 1 (2 * m + 1) 0 x
  simp only [zero_add] at hb
  have hN_le : N ≤ 2 * m + 2 := by omega
  have hdist := hN (2 * m + 2) hN_le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
  exact lt_of_le_of_lt hb hdist

private lemma neg_one_pow_mul_even (M r : ℕ) :
    (-1 : ℝ) ^ M * (-1 : ℝ) ^ (M + 2 * r) = 1 := by
  rw [← pow_add]
  exact Even.neg_one_pow ⟨M + r, by omega⟩

/-- General alternating-series remainder enclosure: if `t k ≥ 0`, `t (k + 1) ≤ t k` for all `k ≥ M`,
and `S N = ∑_{k < N} (-1)^k t k → L`, then `0 ≤ (-1)^M * (L - S M) ≤ t M`. -/
theorem alternating_tail_bounds {t : ℕ → ℝ} {L : ℝ} (M : ℕ)
    (hnn : ∀ k : ℕ, 0 ≤ t k)
    (hmono : ∀ k : ℕ, M ≤ k → t (k + 1) ≤ t k)
    (hlim : Filter.Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * t k)
      Filter.atTop (nhds L)) :
    0 ≤ (-1 : ℝ) ^ M * (L - ∑ k ∈ Finset.range M, (-1 : ℝ) ^ k * t k) ∧
      (-1 : ℝ) ^ M * (L - ∑ k ∈ Finset.range M, (-1 : ℝ) ^ k * t k) ≤ t M := by
  let S : ℕ → ℝ := fun N => ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * t k
  have hpair : ∀ d : ℕ,
      0 ≤ (-1 : ℝ) ^ M * (S (M + 2 * d) - S M) ∧
        (-1 : ℝ) ^ M * (S (M + 2 * d) - S M) ≤ t M := by
    intro d
    constructor
    · induction d with
      | zero => simp
      | succ r ihr =>
          have hstep : M + 2 * (r + 1) = (M + 2 * r + 1) + 1 := by omega
          have hdiff : S (M + 2 * (r + 1)) - S M =
              (S (M + 2 * r) - S M) +
                ((-1 : ℝ) ^ (M + 2 * r) * t (M + 2 * r) +
                 (-1 : ℝ) ^ (M + 2 * r + 1) * t (M + 2 * r + 1)) := by
            dsimp [S]
            rw [hstep, Finset.sum_range_succ, Finset.sum_range_succ]
            ring
          rw [hdiff, mul_add]
          have hsign : (-1 : ℝ) ^ M * ((-1 : ℝ) ^ (M + 2 * r) * t (M + 2 * r) +
              (-1 : ℝ) ^ (M + 2 * r + 1) * t (M + 2 * r + 1)) =
              t (M + 2 * r) - t (M + 2 * r + 1) := by
            have hp1 := neg_one_pow_mul_even M r
            have hp2 : (-1 : ℝ) ^ M * (-1 : ℝ) ^ (M + 2 * r + 1) = -1 := by
              rw [pow_succ (-1 : ℝ) (M + 2 * r), ← mul_assoc, hp1, one_mul]
            linear_combination t (M + 2 * r) * hp1 + t (M + 2 * r + 1) * hp2
          rw [hsign]
          have hm := hmono (M + 2 * r) (by omega)
          linarith
    · cases d with
      | zero =>
          simp [hnn M]
      | succ r =>
          have hodd_le : ∀ q : ℕ, (-1 : ℝ) ^ M * (S (M + 2 * q + 1) - S M) ≤ t M := by
            intro q
            induction q with
            | zero =>
                dsimp [S]
                rw [Finset.sum_range_succ]
                have hp : (-1 : ℝ) ^ M * (-1 : ℝ) ^ M = 1 := by
                  simpa using neg_one_pow_mul_even M 0
                linear_combination t M * hp
            | succ p ihp =>
                have hstep : M + 2 * (p + 1) + 1 = (M + 2 * p + 2) + 1 := by omega
                have h2 : M + 2 * p + 2 = (M + 2 * p + 1) + 1 := by omega
                have hdiff : S (M + 2 * (p + 1) + 1) - S M =
                    (S (M + 2 * p + 1) - S M) +
                      ((-1 : ℝ) ^ (M + 2 * p + 1) * t (M + 2 * p + 1) +
                       (-1 : ℝ) ^ (M + 2 * p + 2) * t (M + 2 * p + 2)) := by
                  dsimp [S]
                  rw [hstep, Finset.sum_range_succ, h2, Finset.sum_range_succ]
                  ring
                rw [hdiff, mul_add]
                have hp1 := neg_one_pow_mul_even M p
                have hsign : (-1 : ℝ) ^ M * ((-1 : ℝ) ^ (M + 2 * p + 1) * t (M + 2 * p + 1) +
                    (-1 : ℝ) ^ (M + 2 * p + 2) * t (M + 2 * p + 2)) =
                    -(t (M + 2 * p + 1) - t (M + 2 * p + 2)) := by
                  have hpa : (-1 : ℝ) ^ M * (-1 : ℝ) ^ (M + 2 * p + 1) = -1 := by
                    rw [pow_succ, ← mul_assoc, hp1, one_mul]
                  have hpb : (-1 : ℝ) ^ M * (-1 : ℝ) ^ (M + 2 * p + 2) = 1 := by
                    rw [h2, pow_succ, ← mul_assoc, hpa]; norm_num
                  linear_combination t (M + 2 * p + 1) * hpa + t (M + 2 * p + 2) * hpb
                rw [hsign]
                have hm := hmono (M + 2 * p + 1) (by omega)
                linarith
          have hlast : M + 2 * (r + 1) = (M + 2 * r + 1) + 1 := by omega
          have hsub_last : S (M + 2 * (r + 1)) - S M =
              (S (M + 2 * r + 1) - S M) + (-1 : ℝ) ^ (M + 2 * r + 1) * t (M + 2 * r + 1) := by
            dsimp [S]; rw [hlast, Finset.sum_range_succ]; ring
          rw [hsub_last, mul_add]
          have hp1 := neg_one_pow_mul_even M r
          have hpa : (-1 : ℝ) ^ M * ((-1 : ℝ) ^ (M + 2 * r + 1) * t (M + 2 * r + 1)) =
              -t (M + 2 * r + 1) := by
            rw [pow_succ (-1 : ℝ) (M + 2 * r), ← mul_assoc, ← mul_assoc, hp1, one_mul]
            ring
          rw [hpa]
          linarith [hodd_le r, hnn (M + 2 * r + 1)]
  have hsub_lim : Filter.Tendsto (fun d : ℕ => (-1 : ℝ) ^ M * (S (M + 2 * d) - S M))
      Filter.atTop (nhds ((-1 : ℝ) ^ M * (L - S M))) := by
    have hidx : Filter.Tendsto (fun d : ℕ => M + 2 * d) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      exact fun b => ⟨b, fun d hd => by omega⟩
    exact ((hlim.comp hidx).sub_const (S M)).const_mul ((-1 : ℝ) ^ M)
  exact ⟨ge_of_tendsto hsub_lim (Filter.Eventually.of_forall fun d => (hpair d).1),
         le_of_tendsto hsub_lim (Filter.Eventually.of_forall fun d => (hpair d).2)⟩

theorem j0Term_nonneg {x : ℝ} (_hx : 0 ≤ x) (k : ℕ) : 0 ≤ j0Term x k := by
  unfold j0Term
  have hpow : (x / 2) ^ (2 * k) = ((x / 2) ^ k) ^ 2 := by ring
  rw [hpow]
  positivity

theorem j1Term_nonneg {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : 0 ≤ j1Term x k := by
  unfold j1Term
  positivity

theorem j0Term_succ_le {x : ℝ} {k : ℕ}
    (hk : x ^ 2 ≤ 4 * ((k + 1 : ℕ) : ℝ) ^ 2) : j0Term x (k + 1) ≤ j0Term x k := by
  unfold j0Term
  have hrel : (x / 2) ^ (2 * (k + 1)) / ((Nat.factorial (k + 1) : ℝ) ^ 2) =
      ((x ^ 2) / (4 * ((k + 1 : ℕ) : ℝ) ^ 2)) *
        ((x / 2) ^ (2 * k) / ((Nat.factorial k : ℝ) ^ 2)) := by
    rw [Nat.factorial_succ]
    have hfk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hp : (x / 2) ^ (2 * (k + 1)) = (x / 2) ^ (2 * k) * (x ^ 2 / 4) := by ring
    rw [hp]
    push_cast
    field_simp [hfk, hk1]
  rw [hrel]
  have hratio : (x ^ 2) / (4 * ((k + 1 : ℕ) : ℝ) ^ 2) ≤ 1 :=
    (div_le_one (by positivity)).mpr hk
  have hbase : 0 ≤ (x / 2) ^ (2 * k) / ((Nat.factorial k : ℝ) ^ 2) := by
    have hpow : (x / 2) ^ (2 * k) = ((x / 2) ^ k) ^ 2 := by ring
    rw [hpow]; positivity
  exact mul_le_of_le_one_left hbase hratio

theorem j1Term_succ_le {x : ℝ} (hx : 0 ≤ x) {k : ℕ}
    (hk : x ^ 2 ≤ 4 * ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) :
    j1Term x (k + 1) ≤ j1Term x k := by
  unfold j1Term
  have hrel : (x / 2) ^ (2 * (k + 1) + 1) /
        ((Nat.factorial (k + 1) : ℝ) * (Nat.factorial (k + 2) : ℝ)) =
      ((x ^ 2) / (4 * ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ))) *
        ((x / 2) ^ (2 * k + 1) / ((Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ))) := by
    have hf2 : Nat.factorial (k + 2) = (k + 2) * Nat.factorial (k + 1) := Nat.factorial_succ (k + 1)
    have hf1 : Nat.factorial (k + 1) = (k + 1) * Nat.factorial k := Nat.factorial_succ k
    rw [hf2]
    nth_rw 1 [hf1]
    have hfk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hfk1 : (Nat.factorial (k + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hk2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hp : (x / 2) ^ (2 * (k + 1) + 1) = (x / 2) ^ (2 * k + 1) * (x ^ 2 / 4) := by ring
    rw [hp]
    push_cast
    field_simp [hfk, hfk1, hk1, hk2]
  rw [hrel]
  have hratio : (x ^ 2) / (4 * ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) ≤ 1 :=
    (div_le_one (by positivity)).mpr hk
  exact mul_le_of_le_one_left (by positivity) hratio

/-- Enclosures `3 / 4 ≤ J₀(1) ≤ 49 / 64` and `7 / 16 ≤ J₁(1) ≤ 1 / 2` at `x = 1`. -/
theorem besselJ0_one_bounds : (3 / 4 : ℝ) ≤ besselJ0 1 ∧ besselJ0 1 ≤ 49 / 64 := by
  have hb2 := alternating_tail_bounds (t := j0Term 1) (L := besselJ0 1) 2
    (j0Term_nonneg (by norm_num))
    (fun k hk => j0Term_succ_le (by
      have hk1 : (3 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hk
      nlinarith))
    (tendsto_j0_partial_sums 1)
  have hsum2 : ∑ k ∈ Finset.range 2, (-1 : ℝ) ^ k * j0Term 1 k = 3 / 4 := by
    simp [Finset.sum_range_succ, j0Term, Nat.factorial]
    norm_num
  have ht2 : j0Term 1 2 = 1 / 64 := by
    simp [j0Term, Nat.factorial]
    norm_num
  rw [hsum2, ht2] at hb2
  have hp : (-1 : ℝ) ^ 2 = 1 := by norm_num
  rw [hp, one_mul] at hb2
  exact ⟨by linarith [hb2.1], by linarith [hb2.2]⟩

theorem besselJ1_one_bounds : (7 / 16 : ℝ) ≤ besselJ1 1 ∧ besselJ1 1 ≤ 1 / 2 := by
  have hb1 := alternating_tail_bounds (t := j1Term 1) (L := besselJ1 1) 1
    (j1Term_nonneg (by norm_num))
    (fun k hk => j1Term_succ_le (by norm_num) (by
      have hk1 : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hk
      have hk2 : (3 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hk 2
      nlinarith))
    (tendsto_j1_partial_sums 1)
  have hsum1 : ∑ k ∈ Finset.range 1, (-1 : ℝ) ^ k * j1Term 1 k = 1 / 2 := by
    simp [j1Term, Nat.factorial]
  have ht1 : j1Term 1 1 = 1 / 16 := by
    simp [j1Term, Nat.factorial]
    norm_num
  rw [hsum1, ht1] at hb1
  have hp : (-1 : ℝ) ^ 1 = -1 := by norm_num
  rw [hp] at hb1
  exact ⟨by linarith [hb1.2], by linarith [hb1.1]⟩

/-- Square-root-free Lyapunov energy `V(x) = (x + 1/(2x)) J₀(x)² - J₀(x) J₁(x) + x J₁(x)²`. -/
def besselEnergy (x : ℝ) : ℝ :=
  (x + (2 * x)⁻¹) * (besselDeriv 0 x) ^ 2 +
    besselDeriv 0 x * besselDeriv 1 x + x * (besselDeriv 1 x) ^ 2

private lemma hasDerivAt_besselEnergy {x : ℝ} (hx : 0 < x) :
    HasDerivAt besselEnergy (-(besselDeriv 0 x) ^ 2 / (2 * x ^ 2)) x := by
  have hx_ne : x ≠ 0 := ne_of_gt hx
  have h2x_ne : 2 * x ≠ 0 := by positivity
  have h2t : HasDerivAt (fun t : ℝ => 2 * t) 2 x :=
    ((hasDerivAt_id x).const_mul (2 : ℝ)).congr_deriv (by ring)
  have hinv : HasDerivAt (fun t : ℝ => (2 * t)⁻¹) (-(2 / (2 * x) ^ 2)) x := by
    refine (h2t.fun_inv h2x_ne).congr_deriv ?_
    ring
  have hc1 : HasDerivAt (fun t : ℝ => t + (2 * t)⁻¹) (1 + -(2 / (2 * x) ^ 2)) x :=
    (hasDerivAt_id x).add hinv
  have hg0 := hasDerivAt_besselDeriv 0 x
  have hg1 := hasDerivAt_besselDeriv 1 x
  have hd_g0_sq : HasDerivAt (fun t => (besselDeriv 0 t) ^ 2)
      (2 * besselDeriv 0 x * besselDeriv 1 x) x :=
    (hg0.fun_pow 2).congr_deriv (by push_cast; ring)
  have hd_g1_sq : HasDerivAt (fun t => (besselDeriv 1 t) ^ 2)
      (2 * besselDeriv 1 x * besselDeriv 2 x) x :=
    (hg1.fun_pow 2).congr_deriv (by push_cast; ring)
  have hterm1 : HasDerivAt (fun t => (t + (2 * t)⁻¹) * (besselDeriv 0 t) ^ 2)
      ((1 + -(2 / (2 * x) ^ 2)) * (besselDeriv 0 x) ^ 2 +
        (x + (2 * x)⁻¹) * (2 * besselDeriv 0 x * besselDeriv 1 x)) x :=
    hc1.mul hd_g0_sq
  have hterm2 : HasDerivAt (fun t => besselDeriv 0 t * besselDeriv 1 t)
      (besselDeriv 1 x * besselDeriv 1 x + besselDeriv 0 x * besselDeriv 2 x) x :=
    hg0.mul hg1
  have hterm3 : HasDerivAt (fun t => t * (besselDeriv 1 t) ^ 2)
      (1 * (besselDeriv 1 x) ^ 2 + x * (2 * besselDeriv 1 x * besselDeriv 2 x)) x :=
    (hasDerivAt_id x).mul hd_g1_sq
  have hfull : HasDerivAt besselEnergy _ x := (hterm1.add hterm2).add hterm3
  refine hfull.congr_deriv ?_
  have hode := bessel_ode_zero x
  have hgoal :
      ((1 + -(2 / (2 * x) ^ 2)) * (besselDeriv 0 x) ^ 2 +
        (x + (2 * x)⁻¹) * (2 * besselDeriv 0 x * besselDeriv 1 x) +
        (besselDeriv 1 x * besselDeriv 1 x + besselDeriv 0 x * besselDeriv 2 x) +
        (1 * (besselDeriv 1 x) ^ 2 + x * (2 * besselDeriv 1 x * besselDeriv 2 x))) -
      (-(besselDeriv 0 x) ^ 2 / (2 * x ^ 2)) =
      (besselDeriv 0 x / x + 2 * besselDeriv 1 x) *
        (x * besselDeriv 2 x + besselDeriv 1 x + x * besselDeriv 0 x) := by
    field_simp [hx_ne]
    ring
  linarith [show (besselDeriv 0 x / x + 2 * besselDeriv 1 x) *
      (x * besselDeriv 2 x + besselDeriv 1 x + x * besselDeriv 0 x) = 0 by
    rw [hode, mul_zero]]

/-- **Asymptotic Bessel Bound (`x ≥ 1`):** `|J₀(x)| ≤ 1 / √x`. -/
theorem abs_besselJ0_le_inv_sqrt {x : ℝ} (hx : 1 ≤ x) :
    |besselJ0 x| ≤ 1 / Real.sqrt x := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hV_le : besselEnergy x ≤ besselEnergy 1 := by
    let v' : ℝ → ℝ := fun t => -(besselDeriv 0 t) ^ 2 / (2 * t ^ 2)
    have hv_deriv : ∀ t ∈ Set.uIcc (1 : ℝ) x, HasDerivAt besselEnergy (v' t) t := by
      intro t ht
      rw [Set.uIcc_of_le hx] at ht
      exact hasDerivAt_besselEnergy (lt_of_lt_of_le zero_lt_one ht.1)
    have hv_cont : ContinuousOn v' (Set.uIcc (1 : ℝ) x) := by
      rw [Set.uIcc_of_le hx]
      have hc0 : ContinuousOn (fun t : ℝ => -(besselDeriv 0 t) ^ 2) (Set.Icc (1 : ℝ) x) :=
        ((continuous_besselDeriv 0).pow 2).neg.continuousOn
      have hc1 : ContinuousOn (fun t : ℝ => 2 * t ^ 2) (Set.Icc (1 : ℝ) x) :=
        (continuous_const.mul (continuous_pow 2)).continuousOn
      exact hc0.div hc1 fun t ht => by
        have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
        positivity
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hv_deriv hv_cont.intervalIntegrable
    have hle0 : ∫ t in (1 : ℝ)..x, v' t ≤ ∫ _t in (1 : ℝ)..x, (0 : ℝ) := by
      refine intervalIntegral.integral_mono_on hx hv_cont.intervalIntegrable
        intervalIntegrable_const fun t ht => ?_
      dsimp [v']
      rw [neg_div]
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
      have hnn : 0 ≤ (besselDeriv 0 t) ^ 2 / (2 * t ^ 2) := by positivity
      linarith
    simp only [intervalIntegral.integral_const, smul_zero] at hle0
    linarith
  have hV1_lt : besselEnergy 1 ≤ 1 := by
    unfold besselEnergy
    have hj0 := besselJ0_one_bounds
    have hj1 := besselJ1_one_bounds
    unfold besselJ0 at hj0
    unfold besselJ1 at hj1
    have hg0_sq : (besselDeriv 0 1) ^ 2 ≤ (49 / 64 : ℝ) ^ 2 := by nlinarith
    have hg1_sq : (besselDeriv 1 1) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith
    have hprod : besselDeriv 0 1 * besselDeriv 1 1 ≤ -(3 / 4 : ℝ) * (7 / 16 : ℝ) := by
      nlinarith
    nlinarith
  have hx_sq_le : x * (besselJ0 x) ^ 2 ≤ besselEnergy x := by
    unfold besselEnergy besselJ0
    have hdiff_sq :
        ((x + (2 * x)⁻¹) * (besselDeriv 0 x) ^ 2 +
          besselDeriv 0 x * besselDeriv 1 x + x * (besselDeriv 1 x) ^ 2) -
        x * (besselDeriv 0 x) ^ 2 =
        ((besselDeriv 0 x) ^ 2 + (besselDeriv 0 x + 2 * x * besselDeriv 1 x) ^ 2) / (4 * x) := by
      field_simp [ne_of_gt hx_pos]; ring
    have hnn : 0 ≤ ((besselDeriv 0 x) ^ 2 +
        (besselDeriv 0 x + 2 * x * besselDeriv 1 x) ^ 2) / (4 * x) := by positivity
    linarith
  have hsq1 : (besselJ0 x) ^ 2 ≤ 1 / x := by
    rw [le_div_iff₀' hx_pos]
    exact hx_sq_le.trans (hV_le.trans hV1_lt)
  have hinv_sq : (1 / Real.sqrt x) ^ 2 = 1 / x := by
    rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hx_pos)]
  rw [← hinv_sq] at hsq1
  have hpos_rhs : 0 ≤ 1 / Real.sqrt x := by positivity
  nlinarith [sq_abs (besselJ0 x), abs_nonneg (besselJ0 x)]

/-- Second-derivative upper bound for `f(u)` around `t`: if `|f''| ≤ M` on `[a, b]`, then
`f u ≤ f t + f' t * (u - t) + M * (u - t) ^ 2 / 2`. -/
private lemma quad_upper_of_abs_deriv2_le {f f' f'' : ℝ → ℝ} {a b M : ℝ}
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Icc a b, HasDerivAt f' (f'' x) x)
    (hcont'' : ContinuousOn f'' (Set.Icc a b))
    (hM : ∀ x ∈ Set.Icc a b, |f'' x| ≤ M)
    {t u : ℝ} (ht : t ∈ Set.Icc a b) (hu : u ∈ Set.Icc a b) :
    f u ≤ f t + f' t * (u - t) + M * (u - t) ^ 2 / 2 := by
  let Φ : ℝ → ℝ := fun s => f s + f' s * (u - s)
  let φ' : ℝ → ℝ := fun s => f'' s * (u - s)
  have hΦ : ∀ s ∈ Set.Icc a b, HasDerivAt Φ (φ' s) s := by
    intro s hs
    have hlin : HasDerivAt (fun r : ℝ => u - r) (-1) s :=
      ((hasDerivAt_const s u).sub (hasDerivAt_id s)).congr_deriv (by ring)
    exact ((hf s hs).add ((hf' s hs).mul hlin)).congr_deriv (by dsimp [φ']; ring)
  have hsub_uIcc : Set.uIcc t u ⊆ Set.Icc a b := Set.uIcc_subset_Icc ht hu
  have hφ_int : IntervalIntegrable φ' MeasureTheory.volume t u :=
    ((hcont''.mono hsub_uIcc).mul (continuousOn_const.sub continuousOn_id)).intervalIntegrable
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hΦ s (hsub_uIcc hs)) hφ_int
  have hΦu : Φ u = f u := by dsimp [Φ]; ring
  have hΦt : Φ t = f t + f' t * (u - t) := rfl
  rw [hΦu, hΦt] at hint
  have hdiff : f u - (f t + f' t * (u - t)) ≤ |∫ s in t..u, φ' s| := by
    rw [hint]; exact le_abs_self _
  rcases le_total t u with htu | hut
  · have h1 := (intervalIntegral.norm_integral_le_integral_norm
        (μ := MeasureTheory.volume) htu (f := φ')).trans
      (intervalIntegral.integral_mono_on htu
        (hφ_int.norm)
        ((by fun_prop : Continuous fun s : ℝ => M * (u - s)).intervalIntegrable _ _)
        fun s hs => by
          have hs_ab : s ∈ Set.Icc a b := ⟨le_trans ht.1 hs.1, le_trans hs.2 hu.2⟩
          simp only [Real.norm_eq_abs, φ', abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2)]
          exact mul_le_mul_of_nonneg_right (hM s hs_ab) (sub_nonneg.mpr hs.2))
    simp only [Real.norm_eq_abs] at h1
    have hquad : ∫ s in t..u, M * (u - s) = M * (u - t) ^ 2 / 2 := by
      let Q : ℝ → ℝ := fun s => -M * (u - s) ^ 2 / 2
      have hQ : ∀ s ∈ Set.uIcc t u, HasDerivAt Q (M * (u - s)) s := by
        intro s _
        have hlin : HasDerivAt (fun r : ℝ => u - r) (-1) s :=
          ((hasDerivAt_const s u).sub (hasDerivAt_id s)).congr_deriv (by ring)
        exact ((((hasDerivAt_pow 2 (u - s)).comp s hlin).const_mul (-M)).div_const 2).congr_deriv
          (by push_cast; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hQ
        ((by fun_prop : Continuous fun s : ℝ => M * (u - s)).intervalIntegrable _ _)]
      dsimp [Q]; ring
    rw [hquad] at h1
    linarith
  · rw [intervalIntegral.integral_symm, abs_neg] at hdiff
    have h1 := (intervalIntegral.norm_integral_le_integral_norm
        (μ := MeasureTheory.volume) hut (f := φ')).trans
      (intervalIntegral.integral_mono_on hut
        (hφ_int.symm.norm)
        ((by fun_prop : Continuous fun s : ℝ => M * (s - u)).intervalIntegrable _ _)
        fun s hs => by
          have hs_ab : s ∈ Set.Icc a b := ⟨le_trans hu.1 hs.1, le_trans hs.2 ht.2⟩
          have habs : |u - s| = s - u := by
            rw [abs_sub_comm]; exact abs_of_nonneg (sub_nonneg.mpr hs.1)
          simp only [Real.norm_eq_abs, φ', abs_mul, habs]
          exact mul_le_mul_of_nonneg_right (hM s hs_ab) (sub_nonneg.mpr hs.1))
    simp only [Real.norm_eq_abs] at h1
    have hquad : ∫ s in u..t, M * (s - u) = M * (u - t) ^ 2 / 2 := by
      let Q : ℝ → ℝ := fun s => M * (s - u) ^ 2 / 2
      have hQ : ∀ s ∈ Set.uIcc u t, HasDerivAt Q (M * (s - u)) s := by
        intro s _
        have hlin : HasDerivAt (fun r : ℝ => r - u) 1 s := by
          simpa using (hasDerivAt_id s).sub_const u
        refine (((hlin.fun_pow 2).const_mul M).div_const 2).congr_deriv ?_
        push_cast; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hQ
        ((by fun_prop : Continuous fun s : ℝ => M * (s - u)).intervalIntegrable _ _)]
      dsimp [Q]; ring
    rw [hquad] at h1
    linarith

/-- **Piecewise-Linear Secant Lower Bound:**
If `|H''(t)| ≤ M` (`M ≥ 0`) on `[a, b]` and `H(a) ≥ L`, `H(b) ≥ L`, then
`H(t) ≥ L - M * (b - a) ^ 2 / 8` for every `t ∈ [a, b]`. -/
theorem secant_lower_bound_of_abs_deriv2_le {H H' H'' : ℝ → ℝ} {a b M L : ℝ}
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt H (H' x) x)
    (hf' : ∀ x ∈ Set.Icc a b, HasDerivAt H' (H'' x) x)
    (hcont'' : ContinuousOn H'' (Set.Icc a b))
    (hM : ∀ x ∈ Set.Icc a b, |H'' x| ≤ M) (hM0 : 0 ≤ M)
    (ha : L ≤ H a) (hb : L ≤ H b)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    L - M * (b - a) ^ 2 / 8 ≤ H t := by
  have hab : a ≤ b := le_trans ht.1 ht.2
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hta : t = a := le_antisymm ht.2 ht.1
    subst hta; simpa using ha
  · have hba_pos : 0 < b - a := sub_pos.mpr hlt
    have hqa := quad_upper_of_abs_deriv2_le hf hf' hcont'' hM ht ⟨le_rfl, hab⟩
    have hqb := quad_upper_of_abs_deriv2_le hf hf' hcont'' hM ht ⟨hab, le_rfl⟩
    set wa : ℝ := (b - t) / (b - a)
    set wb : ℝ := (t - a) / (b - a)
    have hwa0 : 0 ≤ wa := div_nonneg (sub_nonneg.mpr ht.2) (le_of_lt hba_pos)
    have hwb0 : 0 ≤ wb := div_nonneg (sub_nonneg.mpr ht.1) (le_of_lt hba_pos)
    have hw_sum : wa + wb = 1 := by dsimp [wa, wb]; field_simp [ne_of_gt hba_pos]; ring
    have hw_lin : wa * (a - t) + wb * (b - t) = 0 := by
      dsimp [wa, wb]; field_simp [ne_of_gt hba_pos]; ring
    have hw_quad : wa * (a - t) ^ 2 + wb * (b - t) ^ 2 = (t - a) * (b - t) := by
      dsimp [wa, wb]; field_simp [ne_of_gt hba_pos]; ring
    have hcomb : wa * H a + wb * H b ≤ H t + M * ((t - a) * (b - t)) / 2 := by
      have h1 := mul_le_mul_of_nonneg_left hqa hwa0
      have h2 := mul_le_mul_of_nonneg_left hqb hwb0
      have hsum := add_le_add h1 h2
      have hrhs : wa * (H t + H' t * (a - t) + M * (a - t) ^ 2 / 2) +
          wb * (H t + H' t * (b - t) + M * (b - t) ^ 2 / 2) =
          (wa + wb) * H t + H' t * (wa * (a - t) + wb * (b - t)) +
            M * (wa * (a - t) ^ 2 + wb * (b - t) ^ 2) / 2 := by ring
      rw [hrhs, hw_sum, hw_lin, hw_quad] at hsum
      linarith
    have hL_le : L ≤ wa * H a + wb * H b := by
      calc L = (wa + wb) * L := by rw [hw_sum, one_mul]
        _ = wa * L + wb * L := by ring
        _ ≤ wa * H a + wb * H b :=
          add_le_add (mul_le_mul_of_nonneg_left ha hwa0) (mul_le_mul_of_nonneg_left hb hwb0)
    have hmid : (t - a) * (b - t) ≤ (b - a) ^ 2 / 4 := by
      have hsq : 0 ≤ (t - (a + b) / 2) ^ 2 := sq_nonneg _
      linarith
    have herr : M * ((t - a) * (b - t)) / 2 ≤ M * (b - a) ^ 2 / 8 := by
      nlinarith
    linarith

end

end TruthMines.UnitEquilateralTriangleDensity
