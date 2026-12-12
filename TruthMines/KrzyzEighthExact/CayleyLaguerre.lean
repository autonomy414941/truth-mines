import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Cayley–Laguerre Transfer, Horner $H^2$ Subordination, and 1D Polynomial Completion

This module develops the one-dimensional complex-analytic and Laguerre-polynomial machinery for
settling Krzyż's conjecture at `n = 8` (following Section 5 of Xie, `arXiv:2611.00397v1`, with a
direct Horner-induction proof of Littlewood $H^2$ polynomial subordination and differential/algebraic
recurrence derivations of all Laguerre and derivative coefficients):

* `taylorCoeff`, `taylorCoeff_eq_circle_integral`, `taylorCoeff_eq_zero_of_norm_le_pow`, and
  `taylor_remainder_bound_half`: Cauchy integral representation of Taylor coefficients at `0`,
  vanishing of `O(‖z‖^m)` remainders below order `m`, and explicit `O(‖w‖^(m+1))` Taylor remainder
  bounds on `‖w‖ ≤ 1 / 4` via Cauchy's integral formula on `|ζ| = 1 / 2`.
* `horner_subordination_l2`: Littlewood's $H^2$ polynomial subordination inequality
  `(1 / (2π)) * ∫_0^{2π} ‖∑_{k=0}^d c_k (ω(r e^{iθ}))^k‖^2 dθ ≤ ∑_{k=0}^d ‖c_k‖^2` for any
  holomorphic `ω : 𝔻 → 𝔻` with `ω(0) = 0`, proved in 20 lines by Horner induction.
* `taylorCoeff_poly_comp_mul_le` and `taylorCoeff_poly_comp_one_le`: unified square-difference
  polynomial completion upper bounds (covering `B_0`, `B_scalar` eq. (19), and `B_2`).
* `pPoly`, `dPoly`, `bL2Sq`, and `bL2Sq_antitone`: exact Laguerre and derivative recurrences for
  `K_l(x, w) = (-(1 + w)/(1 - w))^l exp(-2 x w / (1 - w))`, derivative identity
  `d/dx (e^{-x} d_{k,l}(x)) = e^{-x} d_{k,l+1}(x)`, and exact negative-square proof of $L^2$
  monotonicity `d/dx ∑_{k=0}^m (e^{-x} d_{k,l}(x))^2 = -2 (∑_{k=0}^m e^{-x} d_{k,l}(x))^2 ≤ 0`
  (Xie Lemma 5.2).
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.KrzyzEighthExact

/-- Normalized `k`-th Taylor coefficient `g^{(k)}(0) / k!` of `g : ℂ → ℂ` at the origin. -/
noncomputable def taylorCoeff (g : ℂ → ℂ) (k : ℕ) : ℂ :=
  iteratedDeriv k g 0 / (k.factorial : ℂ)

/-- Point `r e^{iθ}` on the circle of radius `r` centered at `0`. -/
noncomputable def circlePt (r θ : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

lemma norm_circlePt {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖circlePt r θ‖ = r := by
  unfold circlePt
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr, Complex.norm_exp_ofReal_mul_I, mul_one]

lemma circlePt_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    circlePt r θ ∈ Metric.ball (0 : ℂ) 1 := by
  rw [Metric.mem_ball, dist_zero_right, norm_circlePt hr0 θ]
  exact hr1

lemma continuous_circlePt (r : ℝ) : Continuous (circlePt r) := by
  unfold circlePt
  fun_prop

/-- Cauchy's circle integral formula for the `k`-th Taylor coefficient of a function holomorphic
on `Metric.ball (0 : ℂ) R` along a circle of radius `0 < r < R`. -/
theorem taylorCoeff_eq_circle_integral_of_ball
    {g : ℂ → ℂ} {R : ℝ} (hg : DifferentiableOn ℂ g (Metric.ball 0 R))
    {r : ℝ} (hr0 : 0 < r) (hrR : r < R) (k : ℕ) :
    taylorCoeff g k =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          g (circlePt r θ) * (((r : ℂ) ^ k)⁻¹ * Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I)) := by
  have hsub : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) R :=
    Metric.closedBall_subset_ball hrR
  have hdiff_r : DifferentiableOn ℂ g (Metric.closedBall 0 r) := hg.mono hsub
  have hci := hdiff_r.circleIntegral_one_div_sub_center_pow_smul hr0 k
  let F : ℝ → ℂ := fun θ =>
    g (circlePt r θ) * (((r : ℂ) ^ k)⁻¹ * Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I))
  have hrew :
      (∮ z in C(0, r), (1 / (z - 0) ^ (k + 1)) • g z) =
        Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ := by
    rw [circleIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hcm : circleMap 0 r θ = circlePt r θ := by
      simp [circleMap, circlePt]
    have hdcm : deriv (circleMap 0 r) θ = circlePt r θ * Complex.I := by
      simp [deriv_circleMap, circleMap, circlePt]
    rw [hcm, hdcm]
    have hcm_ne : circlePt r θ ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hr0.ne') (Complex.exp_ne_zero _)
    have hpow :
        circlePt r θ * ((circlePt r θ) ^ (k + 1))⁻¹ =
          ((r : ℂ) ^ k)⁻¹ * Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) := by
      unfold circlePt at hcm_ne ⊢
      rw [pow_succ', mul_inv, ← mul_assoc, mul_inv_cancel₀ hcm_ne, one_mul, mul_pow, mul_inv,
        ← Complex.exp_nat_mul, ← Complex.exp_neg]
      congr 2
      ring
    simp only [sub_zero, smul_eq_mul, one_div, F]
    calc
      circlePt r θ * Complex.I * (((circlePt r θ) ^ (k + 1))⁻¹ * g (circlePt r θ))
          = Complex.I * (g (circlePt r θ) * (circlePt r θ * ((circlePt r θ) ^ (k + 1))⁻¹)) := by
            ring
      _ = Complex.I *
            (g (circlePt r θ) *
              (((r : ℂ) ^ k)⁻¹ * Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I))) := by
            rw [hpow]
  rw [hrew] at hci
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hI_eq :
      Complex.I * ((2 * Real.pi : ℂ) * taylorCoeff g k) =
        Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ := by
    calc
      Complex.I * ((2 * Real.pi : ℂ) * taylorCoeff g k)
          = (2 * Real.pi * Complex.I / (k.factorial : ℂ)) * iteratedDeriv k g 0 := by
            unfold taylorCoeff
            ring
      _ = Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ := hci.symm
  have hmul_eq := mul_left_cancel₀ Complex.I_ne_zero hI_eq
  calc
    taylorCoeff g k = (1 / (2 * Real.pi : ℂ)) * ((2 * Real.pi : ℂ) * taylorCoeff g k) := by
      field_simp [h2pi_ne]
    _ = (1 / (2 * Real.pi : ℂ)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ := by
      rw [hmul_eq]

theorem taylorCoeff_eq_circle_integral
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (k : ℕ) :
    taylorCoeff g k =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          g (circlePt r θ) * (((r : ℂ) ^ k)⁻¹ * Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I)) :=
  taylorCoeff_eq_circle_integral_of_ball hg hr0 hr1 k

lemma taylorCoeff_zero (g : ℂ → ℂ) : taylorCoeff g 0 = g 0 := by
  simp [taylorCoeff]

/-- If `g` is holomorphic near `0` and `‖g(z)‖ ≤ C * ‖z‖^m` on `‖z‖ ≤ δ`, then all Taylor
coefficients of `g` of order `k < m` vanish. -/
theorem taylorCoeff_eq_zero_of_norm_le_pow
    {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R) (hg : DifferentiableOn ℂ g (Metric.ball 0 R))
    {C δ : ℝ} (hC : 0 ≤ C) (hδ0 : 0 < δ) (hδR : δ < R) {m : ℕ}
    (hbound : ∀ z : ℂ, ‖z‖ ≤ δ → ‖g z‖ ≤ C * ‖z‖ ^ m)
    {k : ℕ} (hk : k < m) :
    taylorCoeff g k = 0 := by
  by_contra hne
  have hpos : 0 < ‖taylorCoeff g k‖ := norm_pos_iff.mpr hne
  -- Choose a small radius `0 < r ≤ δ` so that `C * r^(m - k) < ‖taylorCoeff g k‖`.
  let r : ℝ := min δ (min (R / 2) (‖taylorCoeff g k‖ / (C + 1)))
  have hr_pos : 0 < r := by
    refine lt_min hδ0 (lt_min (by linarith) ?_)
    positivity
  have hr_le_δ : r ≤ δ := min_le_left _ _
  have hr_lt_R : r < R := lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (by linarith)
  let r₁ : ℝ := min r (1 / 2)
  have hr₁_pos : 0 < r₁ := lt_min hr_pos (by norm_num)
  have hr₁_le_r : r₁ ≤ r := min_le_left _ _
  have hr₁_le_δ : r₁ ≤ δ := le_trans hr₁_le_r hr_le_δ
  have hr₁_lt_R : r₁ < R := lt_of_le_of_lt hr₁_le_r hr_lt_R
  have hr₁_le_one : r₁ ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
  have hrep := taylorCoeff_eq_circle_integral_of_ball hg hr₁_pos hr₁_lt_R k
  have hnorm_int :
      ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
          g (circlePt r₁ θ) * (((r₁ : ℂ) ^ k)⁻¹ * Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I))‖ ≤
        (C * r₁ ^ (m - k)) * (2 * Real.pi) := by
    have hpt :
        ∀ θ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi),
          ‖g (circlePt r₁ θ) * (((r₁ : ℂ) ^ k)⁻¹ * Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I))‖ ≤
            C * r₁ ^ (m - k) := by
      intro θ _
      rw [norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr₁_pos.le]
      have hexp : ‖Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
        have : -(k : ℂ) * (θ : ℂ) * Complex.I = ((-(k : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [hexp, mul_one]
      have hnorm_pt : ‖circlePt r₁ θ‖ = r₁ := norm_circlePt hr₁_pos.le θ
      have hgz : ‖g (circlePt r₁ θ)‖ ≤ C * r₁ ^ m := by
        have h1 := hbound (circlePt r₁ θ) (by rw [hnorm_pt]; exact hr₁_le_δ)
        rwa [hnorm_pt] at h1
      have hm_split : r₁ ^ m * (r₁ ^ k)⁻¹ = r₁ ^ (m - k) := by
        have hmk : m - k + k = m := Nat.sub_add_cancel hk.le
        conv_lhs => rw [← hmk, pow_add, mul_inv_cancel_right₀ (pow_ne_zero k hr₁_pos.ne')]
      calc
        ‖g (circlePt r₁ θ)‖ * (r₁ ^ k)⁻¹ ≤ (C * r₁ ^ m) * (r₁ ^ k)⁻¹ :=
          mul_le_mul_of_nonneg_right hgz (by positivity)
        _ = C * (r₁ ^ m * (r₁ ^ k)⁻¹) := by ring
        _ = C * r₁ ^ (m - k) := by rw [hm_split]
    have h2pi_pos : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    simpa [Real.norm_of_nonneg h2pi_pos] using
      intervalIntegral.norm_integral_le_of_norm_le_const hpt
  have hnorm_tc : ‖taylorCoeff g k‖ ≤ C * r₁ ^ (m - k) := by
    rw [hrep, norm_mul]
    have h1 : ‖(1 / (2 * Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      rw [one_div, norm_inv, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
        Real.norm_of_nonneg h2pi.le, one_div]
    rw [h1]
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    calc
      1 / (2 * Real.pi) *
          ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
            g (circlePt r₁ θ) * (((r₁ : ℂ) ^ k)⁻¹ * Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I))‖
          ≤ 1 / (2 * Real.pi) * ((C * r₁ ^ (m - k)) * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hnorm_int (by positivity)
      _ = C * r₁ ^ (m - k) := by field_simp [h2pi_pos.ne']
  have hpow_le : r₁ ^ (m - k) ≤ r₁ :=
    pow_le_of_le_one hr₁_pos.le hr₁_le_one (Nat.sub_pos_of_lt hk).ne'
  have hr₁_lt_bound : r₁ ≤ ‖taylorCoeff g k‖ / (C + 1) :=
    le_trans hr₁_le_r (le_trans (min_le_right _ _) (min_le_right _ _))
  have hlt : C * r₁ ^ (m - k) < ‖taylorCoeff g k‖ := by
    calc
      C * r₁ ^ (m - k) ≤ C * r₁ := mul_le_mul_of_nonneg_left hpow_le hC
      _ ≤ C * (‖taylorCoeff g k‖ / (C + 1)) := mul_le_mul_of_nonneg_left hr₁_lt_bound hC
      _ < (C + 1) * (‖taylorCoeff g k‖ / (C + 1)) := by
        have hq : 0 < ‖taylorCoeff g k‖ / (C + 1) := by positivity
        nlinarith
      _ = ‖taylorCoeff g k‖ := by field_simp [show (C + 1 : ℝ) ≠ 0 by linarith]
  linarith

/-- Linearity of `taylorCoeff` on functions holomorphic on `Metric.ball 0 R` (`R > 0`), proved
directly from the Cauchy circle integral at radius `R / 2`. -/
lemma taylorCoeff_add_of_ball
    {f g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 R)) (k : ℕ) :
    taylorCoeff (fun z => f z + g z) k = taylorCoeff f k + taylorCoeff g k := by
  let r : ℝ := R / 2
  have hr0 : 0 < r := by dsimp [r]; linarith
  have hrR : r < R := by dsimp [r]; linarith
  have hmem : ∀ θ : ℝ, circlePt r θ ∈ Metric.ball (0 : ℂ) R := by
    intro θ
    rw [Metric.mem_ball, dist_zero_right, norm_circlePt hr0.le θ]
    exact hrR
  let K : ℝ → ℂ := fun θ => ((r : ℂ) ^ k)⁻¹ * Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I)
  have hK_cont : Continuous K := by
    dsimp [K]
    fun_prop
  have hf_int : IntervalIntegrable (fun θ => f (circlePt r θ) * K θ) MeasureTheory.volume 0 (2 * Real.pi) :=
    ((hf.continuousOn.comp_continuous (continuous_circlePt r) hmem).mul hK_cont).intervalIntegrable _ _
  have hg_int : IntervalIntegrable (fun θ => g (circlePt r θ) * K θ) MeasureTheory.volume 0 (2 * Real.pi) :=
    ((hg.continuousOn.comp_continuous (continuous_circlePt r) hmem).mul hK_cont).intervalIntegrable _ _
  rw [taylorCoeff_eq_circle_integral_of_ball (show DifferentiableOn ℂ (fun z => f z + g z) _ from hf.add hg) hr0 hrR k,
    taylorCoeff_eq_circle_integral_of_ball hf hr0 hrR k,
    taylorCoeff_eq_circle_integral_of_ball hg hr0 hrR k]
  simp_rw [add_mul]
  rw [intervalIntegral.integral_add hf_int hg_int, mul_add]

lemma taylorCoeff_sub_of_ball
    {f g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 R)) (k : ℕ) :
    taylorCoeff (fun z => f z - g z) k = taylorCoeff f k - taylorCoeff g k := by
  let r : ℝ := R / 2
  have hr0 : 0 < r := by dsimp [r]; linarith
  have hrR : r < R := by dsimp [r]; linarith
  have hmem : ∀ θ : ℝ, circlePt r θ ∈ Metric.ball (0 : ℂ) R := by
    intro θ
    rw [Metric.mem_ball, dist_zero_right, norm_circlePt hr0.le θ]
    exact hrR
  let K : ℝ → ℂ := fun θ => ((r : ℂ) ^ k)⁻¹ * Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I)
  have hK_cont : Continuous K := by dsimp [K]; fun_prop
  have hf_int : IntervalIntegrable (fun θ => f (circlePt r θ) * K θ) MeasureTheory.volume 0 (2 * Real.pi) :=
    ((hf.continuousOn.comp_continuous (continuous_circlePt r) hmem).mul hK_cont).intervalIntegrable _ _
  have hg_int : IntervalIntegrable (fun θ => g (circlePt r θ) * K θ) MeasureTheory.volume 0 (2 * Real.pi) :=
    ((hg.continuousOn.comp_continuous (continuous_circlePt r) hmem).mul hK_cont).intervalIntegrable _ _
  rw [taylorCoeff_eq_circle_integral_of_ball (show DifferentiableOn ℂ (fun z => f z - g z) _ from hf.sub hg) hr0 hrR k,
    taylorCoeff_eq_circle_integral_of_ball hf hr0 hrR k,
    taylorCoeff_eq_circle_integral_of_ball hg hr0 hrR k]
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub hf_int hg_int, mul_sub]

lemma taylorCoeff_const_mul_of_ball
    (c : ℂ) {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) (k : ℕ) :
    taylorCoeff (fun z => c * f z) k = c * taylorCoeff f k := by
  let r : ℝ := R / 2
  have hr0 : 0 < r := by dsimp [r]; linarith
  have hrR : r < R := by dsimp [r]; linarith
  rw [taylorCoeff_eq_circle_integral_of_ball
      (show DifferentiableOn ℂ (fun z => c * f z) _ from (differentiableOn_const c).mul hf) hr0 hrR k,
    taylorCoeff_eq_circle_integral_of_ball hf hr0 hrR k]
  simp_rw [mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  ring

lemma taylorCoeff_finset_sum_of_ball
    {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) (Metric.ball 0 R)) (k : ℕ) :
    taylorCoeff (fun z => ∑ i ∈ s, f i z) k = ∑ i ∈ s, taylorCoeff (f i) k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hr0 : (0 : ℝ) < R / 2 := by linarith
    have hrR : R / 2 < R := by linarith
    rw [taylorCoeff_eq_circle_integral_of_ball (differentiableOn_const 0) hr0 hrR k]
    simp
  | @insert a s ha ih =>
    have hfa : DifferentiableOn ℂ (f a) (Metric.ball 0 R) := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, DifferentiableOn ℂ (f i) (Metric.ball 0 R) :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_diff : DifferentiableOn ℂ (fun z => ∑ i ∈ s, f i z) (Metric.ball 0 R) :=
      DifferentiableOn.fun_sum hfs
    simp_rw [Finset.sum_insert ha]
    rw [taylorCoeff_add_of_ball hR hfa hsum_diff k, ih hfs]

/-- Elementary `L^1`-`L^2` Cauchy–Schwarz on `[0, 2π]` via `f ≤ (s / 2) f^2 + 1 / (2 s)`. -/
lemma circle_avg_le_sqrt_l2
    {f : ℝ → ℝ} (hf_cont : Continuous f) :
    (1 / (2 * Real.pi)) * (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) ≤
      Real.sqrt ((1 / (2 * Real.pi)) * (∫ θ in (0 : ℝ)..(2 * Real.pi), (f θ) ^ 2)) := by
  let I₁ : ℝ := (1 / (2 * Real.pi)) * (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ)
  let I₂ : ℝ := (1 / (2 * Real.pi)) * (∫ θ in (0 : ℝ)..(2 * Real.pi), (f θ) ^ 2)
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hI₂_nonneg : 0 ≤ I₂ := by
    refine mul_nonneg (by positivity) ?_
    exact intervalIntegral.integral_nonneg h2pi.le (fun θ _ => sq_nonneg (f θ))
  have hquad : ∀ s : ℝ, 0 < s → I₁ ≤ (s / 2) * I₂ + 1 / (2 * s) := by
    intro s hs
    have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), f θ ≤ (s / 2) * (f θ) ^ 2 + 1 / (2 * s) := by
      intro θ _
      have hsq : 0 ≤ (s * f θ - 1) ^ 2 := sq_nonneg (s * f θ - 1)
      have hdiv : f θ ≤ ((s * f θ) ^ 2 + 1) / (2 * s) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      calc
        f θ ≤ ((s * f θ) ^ 2 + 1) / (2 * s) := hdiv
        _ = (s / 2) * (f θ) ^ 2 + 1 / (2 * s) := by
          field_simp [hs.ne']
    have hf_int : IntervalIntegrable f MeasureTheory.volume 0 (2 * Real.pi) :=
      hf_cont.intervalIntegrable _ _
    have hf2_part : IntervalIntegrable (fun θ => (s / 2) * (f θ) ^ 2) MeasureTheory.volume 0 (2 * Real.pi) :=
      (continuous_const.mul (hf_cont.pow 2)).intervalIntegrable _ _
    have hf2_int : IntervalIntegrable (fun θ => (s / 2) * (f θ) ^ 2 + 1 / (2 * s))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      hf2_part.add intervalIntegrable_const
    have hint_le := intervalIntegral.integral_mono_on h2pi.le hf_int hf2_int hpt
    have hint_rhs :
        (∫ θ in (0 : ℝ)..(2 * Real.pi), ((s / 2) * (f θ) ^ 2 + 1 / (2 * s))) =
          (s / 2) * (∫ θ in (0 : ℝ)..(2 * Real.pi), (f θ) ^ 2) + (1 / (2 * s)) * (2 * Real.pi) := by
      rw [intervalIntegral.integral_add hf2_part intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul, mul_comm (2 * Real.pi)]
    dsimp [I₁, I₂]
    calc
      1 / (2 * Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ
          ≤ 1 / (2 * Real.pi) * ((s / 2) * (∫ θ in (0 : ℝ)..(2 * Real.pi), (f θ) ^ 2) +
              (1 / (2 * s)) * (2 * Real.pi)) := by
            rw [← hint_rhs]
            exact mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = (s / 2) * (1 / (2 * Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (f θ) ^ 2) + 1 / (2 * s) := by
            field_simp [h2pi.ne']
  change I₁ ≤ Real.sqrt I₂
  rcases eq_or_lt_of_le hI₂_nonneg with hzero | hpos
  · rw [← hzero, Real.sqrt_zero]
    by_contra hgt
    have hgt' : 0 < I₁ := lt_of_not_ge hgt
    have hs_pos : 0 < 1 / I₁ := by positivity
    have hq := hquad (1 / I₁) hs_pos
    rw [← hzero, mul_zero, zero_add] at hq
    have hsim : 1 / (2 * (1 / I₁)) = I₁ / 2 := by field_simp [hgt'.ne']
    rw [hsim] at hq
    linarith
  · have hsqrt_pos : 0 < Real.sqrt I₂ := Real.sqrt_pos.mpr hpos
    have hq := hquad (1 / Real.sqrt I₂) (by positivity)
    calc
      I₁ ≤ (1 / Real.sqrt I₂ / 2) * I₂ + 1 / (2 * (1 / Real.sqrt I₂)) := hq
      _ = Real.sqrt I₂ := by
        have hsq : Real.sqrt I₂ * Real.sqrt I₂ = I₂ := Real.mul_self_sqrt hI₂_nonneg
        field_simp [hsqrt_pos.ne']
        nlinarith

/-- **Littlewood $H^2$ Polynomial Subordination via Horner Induction**:
For any holomorphic `ω : 𝔻 → 𝔻` (`‖ω(z)‖ ≤ 1`) with `ω(0) = 0`, any polynomial
`A(w) = ∑_{k=0}^d c_k w^k`, and any radius `0 < r < 1`,
`(1 / (2π)) * ∫_0^{2π} ‖A(ω(r e^{iθ}))‖^2 dθ ≤ ∑_{k=0}^d ‖c_k‖^2`. -/
theorem horner_subordination_l2
    {ω : ℂ → ℂ} (hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1))
    (hω0 : ω 0 = 0) (hω_le : ∀ z ∈ Metric.ball 0 1, ‖ω z‖ ≤ 1)
    (c : ℕ → ℂ) (d : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (1 / (2 * Real.pi)) *
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖∑ k ∈ Finset.range (d + 1), c k * (ω (circlePt r θ)) ^ k‖ ^ 2) ≤
      ∑ k ∈ Finset.range (d + 1), ‖c k‖ ^ 2 := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hω_cont : Continuous (fun θ : ℝ => ω (circlePt r θ)) :=
    hω_diff.continuousOn.comp_continuous (continuous_circlePt r)
      (fun θ => circlePt_mem_ball hr0.le hr1 θ)
  induction d generalizing c with
  | zero =>
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [h2pi.ne']
    exact le_rfl
  | succ d ih =>
    let B : ℂ → ℂ := fun w => ∑ k ∈ Finset.range (d + 1), c (k + 1) * w ^ k
    let G : ℂ → ℂ := fun z => ω z * B (ω z)
    have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 1) := by
      refine hω_diff.mul ?_
      refine DifferentiableOn.fun_sum fun k _ => ?_
      exact (differentiableOn_const _).mul (hω_diff.pow k)
    have hG0 : G 0 = 0 := by simp [G, hω0]
    have hG_avg :
        (1 / (2 * Real.pi : ℂ)) * (∫ θ in (0 : ℝ)..(2 * Real.pi), G (circlePt r θ)) = 0 := by
      have htc := taylorCoeff_eq_circle_integral hG_diff hr0 hr1 0
      rw [taylorCoeff_zero, hG0] at htc
      simpa using htc.symm
    have hB_cont : Continuous (fun θ : ℝ => B (ω (circlePt r θ))) :=
      continuous_finsetSum _ fun k _ => continuous_const.mul (hω_cont.pow k)
    have hG_circle_cont : Continuous (fun θ : ℝ => G (circlePt r θ)) := hω_cont.mul hB_cont
    have hcross_zero :
        (∫ θ in (0 : ℝ)..(2 * Real.pi), (starRingEnd ℂ (c 0) * G (circlePt r θ)).re) = 0 := by
      have hint : IntervalIntegrable (fun θ : ℝ => starRingEnd ℂ (c 0) * G (circlePt r θ))
          MeasureTheory.volume 0 (2 * Real.pi) :=
        (continuous_const.mul hG_circle_cont).intervalIntegrable _ _
      have hre := intervalIntegral.intervalIntegral_re hint
      simp only [RCLike.re_to_complex] at hre
      rw [hre, intervalIntegral.integral_const_mul]
      have hint_zero : (∫ θ in (0 : ℝ)..(2 * Real.pi), G (circlePt r θ)) = 0 := by
        have h2pi_c : (1 / (2 * Real.pi : ℂ)) ≠ 0 :=
          one_div_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        exact (mul_eq_zero.mp hG_avg).resolve_left h2pi_c
      rw [hint_zero, mul_zero, Complex.zero_re]
    have hhorner :
        ∀ w : ℂ, (∑ k ∈ Finset.range (d + 2), c k * w ^ k) = c 0 + w * B w := by
      intro w
      rw [Finset.sum_range_succ', add_comm]
      simp only [pow_zero, mul_one, B, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ']
      ring
    have hnorm_expand :
        ∀ θ : ℝ,
          ‖∑ k ∈ Finset.range (d + 2), c k * (ω (circlePt r θ)) ^ k‖ ^ 2 ≤
            ‖c 0‖ ^ 2 + ‖B (ω (circlePt r θ))‖ ^ 2 +
              2 * (starRingEnd ℂ (c 0) * G (circlePt r θ)).re := by
      intro θ
      rw [hhorner (ω (circlePt r θ))]
      let u : ℂ := c 0
      let v : ℂ := G (circlePt r θ)
      have huv : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 * (starRingEnd ℂ u * v).re := by
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_add]
        simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      have hv_le : ‖v‖ ^ 2 ≤ ‖B (ω (circlePt r θ))‖ ^ 2 := by
        dsimp [v, G]
        rw [norm_mul, mul_pow]
        have hw1 : ‖ω (circlePt r θ)‖ ≤ 1 := hω_le _ (circlePt_mem_ball hr0.le hr1 θ)
        have hw_sq : ‖ω (circlePt r θ)‖ ^ 2 ≤ 1 := by
          nlinarith [norm_nonneg (ω (circlePt r θ))]
        nlinarith [sq_nonneg ‖B (ω (circlePt r θ))‖]
      change ‖u + v‖ ^ 2 ≤ ‖c 0‖ ^ 2 + ‖B (ω (circlePt r θ))‖ ^ 2 + 2 * (starRingEnd ℂ u * v).re
      rw [huv]
      linarith
    have hsum_cont :
        Continuous (fun θ : ℝ => ∑ k ∈ Finset.range (d + 2), c k * (ω (circlePt r θ)) ^ k) :=
      continuous_finsetSum _ fun k _ => continuous_const.mul (hω_cont.pow k)
    have hlhs_cont :
        Continuous (fun θ : ℝ => ‖∑ k ∈ Finset.range (d + 2), c k * (ω (circlePt r θ)) ^ k‖ ^ 2) :=
      hsum_cont.norm.pow 2
    have hrhs_cont :
        Continuous (fun θ : ℝ =>
          ‖c 0‖ ^ 2 + ‖B (ω (circlePt r θ))‖ ^ 2 +
            2 * (starRingEnd ℂ (c 0) * G (circlePt r θ)).re) :=
      (continuous_const.add (hB_cont.norm.pow 2)).add
        (continuous_const.mul (Complex.continuous_re.comp (continuous_const.mul hG_circle_cont)))
    have hint_mono :=
      intervalIntegral.integral_mono (μ := MeasureTheory.volume) h2pi.le
        (hlhs_cont.intervalIntegrable _ _) (hrhs_cont.intervalIntegrable _ _) hnorm_expand
    have hint_split :
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
            (‖c 0‖ ^ 2 + ‖B (ω (circlePt r θ))‖ ^ 2 +
              2 * (starRingEnd ℂ (c 0) * G (circlePt r θ)).re)) =
          ‖c 0‖ ^ 2 * (2 * Real.pi) +
            ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖B (ω (circlePt r θ))‖ ^ 2 := by
      have hi1 : IntervalIntegrable (fun θ : ℝ => ‖B (ω (circlePt r θ))‖ ^ 2)
          MeasureTheory.volume 0 (2 * Real.pi) := (hB_cont.norm.pow 2).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun θ : ℝ => ‖c 0‖ ^ 2 + ‖B (ω (circlePt r θ))‖ ^ 2)
          MeasureTheory.volume 0 (2 * Real.pi) := intervalIntegrable_const.add hi1
      have hi3 : IntervalIntegrable (fun θ : ℝ => 2 * (starRingEnd ℂ (c 0) * G (circlePt r θ)).re)
          MeasureTheory.volume 0 (2 * Real.pi) :=
        (continuous_const.mul
          (Complex.continuous_re.comp (continuous_const.mul hG_circle_cont))).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hi2 hi3,
        intervalIntegral.integral_add intervalIntegrable_const hi1,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm (2 * Real.pi),
        intervalIntegral.integral_const_mul, hcross_zero, mul_zero, add_zero]
    have hih := ih (fun k => c (k + 1))
    rw [Finset.sum_range_succ', add_comm _ (‖c 0‖ ^ 2)]
    calc
      1 / (2 * Real.pi) *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖∑ k ∈ Finset.range (d + 2), c k * (ω (circlePt r θ)) ^ k‖ ^ 2
          ≤ 1 / (2 * Real.pi) *
              (‖c 0‖ ^ 2 * (2 * Real.pi) +
                ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖B (ω (circlePt r θ))‖ ^ 2) := by
            rw [← hint_split]
            exact mul_le_mul_of_nonneg_left hint_mono (by positivity)
      _ = ‖c 0‖ ^ 2 +
            1 / (2 * Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖B (ω (circlePt r θ))‖ ^ 2 := by
            field_simp [h2pi.ne']
      _ ≤ ‖c 0‖ ^ 2 + ∑ k ∈ Finset.range (d + 1), ‖c (k + 1)‖ ^ 2 :=
            add_le_add_right hih (‖c 0‖ ^ 2)

/-- Passing `r → 1⁻` in `horner_subordination_l2` bounds `‖taylorCoeff ((A ∘ ω)^2 * g) n‖` by
`∑_{k=0}^d ‖c_k‖^2` whenever `‖g‖ ≤ 1` on `𝔻`. -/
theorem norm_taylorCoeff_poly_sq_mul_le
    {ω g : ℂ → ℂ} (hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1))
    (hω0 : ω 0 = 0) (hω_le : ∀ z ∈ Metric.ball 0 1, ‖ω z‖ ≤ 1)
    (hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hg_le : ∀ z ∈ Metric.ball 0 1, ‖g z‖ ≤ 1)
    (c : ℕ → ℂ) (d n : ℕ) :
    ‖taylorCoeff (fun z => (∑ k ∈ Finset.range (d + 1), c k * (ω z) ^ k) ^ 2 * g z) n‖ ≤
      ∑ k ∈ Finset.range (d + 1), ‖c k‖ ^ 2 := by
  let A : ℂ → ℂ := fun z => ∑ k ∈ Finset.range (d + 1), c k * (ω z) ^ k
  have hA_diff : DifferentiableOn ℂ A (Metric.ball 0 1) :=
    DifferentiableOn.fun_sum fun k _ => (differentiableOn_const _).mul (hω_diff.pow k)
  have hfg_diff : DifferentiableOn ℂ (fun z => (A z) ^ 2 * g z) (Metric.ball 0 1) :=
    (hA_diff.pow 2).mul hg_diff
  have hrad : ∀ r : ℝ, 0 < r → r < 1 →
      r ^ n * ‖taylorCoeff (fun z => (A z) ^ 2 * g z) n‖ ≤
        ∑ k ∈ Finset.range (d + 1), ‖c k‖ ^ 2 := by
    intro r hr0 hr1
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have htc := taylorCoeff_eq_circle_integral hfg_diff hr0 hr1 n
    have hA_cont : Continuous (fun θ : ℝ => A (circlePt r θ)) :=
      hA_diff.continuousOn.comp_continuous (continuous_circlePt r)
        (fun θ => circlePt_mem_ball hr0.le hr1 θ)
    have hg_cont : Continuous (fun θ : ℝ => g (circlePt r θ)) :=
      hg_diff.continuousOn.comp_continuous (continuous_circlePt r)
        (fun θ => circlePt_mem_ball hr0.le hr1 θ)
    let K : ℝ → ℂ := fun θ => ((r : ℂ) ^ n)⁻¹ * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)
    have hK_cont : Continuous K := by dsimp [K]; fun_prop
    have hnorm_int :=
      intervalIntegral.norm_integral_le_integral_norm
        (f := fun θ : ℝ => ((A (circlePt r θ)) ^ 2 * g (circlePt r θ)) * K θ)
        (μ := MeasureTheory.volume) h2pi.le
    have hpt : ∀ θ : ℝ,
        ‖((A (circlePt r θ)) ^ 2 * g (circlePt r θ)) * K θ‖ ≤
          (r ^ n)⁻¹ * ‖A (circlePt r θ)‖ ^ 2 := by
      intro θ
      dsimp [K]
      rw [norm_mul, norm_mul, norm_pow, norm_mul, norm_inv, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hr0.le]
      have hexp : ‖Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
        have : -(n : ℂ) * (θ : ℂ) * Complex.I = ((-(n : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [hexp, mul_one]
      have hgl : ‖g (circlePt r θ)‖ ≤ 1 := hg_le _ (circlePt_mem_ball hr0.le hr1 θ)
      have h1 : ‖A (circlePt r θ)‖ ^ 2 * ‖g (circlePt r θ)‖ ≤ ‖A (circlePt r θ)‖ ^ 2 := by
        nlinarith [sq_nonneg ‖A (circlePt r θ)‖]
      calc
        (‖A (circlePt r θ)‖ ^ 2 * ‖g (circlePt r θ)‖) * (r ^ n)⁻¹
            ≤ ‖A (circlePt r θ)‖ ^ 2 * (r ^ n)⁻¹ :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (r ^ n)⁻¹ * ‖A (circlePt r θ)‖ ^ 2 := mul_comm _ _
    have hint_mono :=
      intervalIntegral.integral_mono (μ := MeasureTheory.volume) h2pi.le
        ((((hA_cont.pow 2).mul hg_cont).mul hK_cont).norm.intervalIntegrable _ _)
        ((continuous_const.mul (hA_cont.norm.pow 2)).intervalIntegrable _ _) hpt
    dsimp only [Pi.mul_apply, Pi.pow_apply] at hint_mono
    rw [intervalIntegral.integral_const_mul] at hint_mono
    have htc_norm :
        ‖taylorCoeff (fun z => (A z) ^ 2 * g z) n‖ ≤
          (r ^ n)⁻¹ * ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖A (circlePt r θ)‖ ^ 2) := by
      rw [htc, norm_mul]
      have h1 : ‖(1 / (2 * Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
        rw [one_div, norm_inv, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
          Real.norm_of_nonneg h2pi.le, one_div]
      rw [h1]
      calc
        1 / (2 * Real.pi) *
            ‖∫ θ in (0 : ℝ)..(2 * Real.pi), ((A (circlePt r θ)) ^ 2 * g (circlePt r θ)) * K θ‖
            ≤ 1 / (2 * Real.pi) * ((r ^ n)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖A (circlePt r θ)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hnorm_int.trans hint_mono) (by positivity)
        _ = (r ^ n)⁻¹ * ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖A (circlePt r θ)‖ ^ 2) := by
          ring
    have hsub := horner_subordination_l2 hω_diff hω0 hω_le c d hr0 hr1
    calc
      r ^ n * ‖taylorCoeff (fun z => (A z) ^ 2 * g z) n‖
          ≤ r ^ n * ((r ^ n)⁻¹ * ((1 / (2 * Real.pi)) *
              ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖A (circlePt r θ)‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left htc_norm (by positivity)
      _ = (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖A (circlePt r θ)‖ ^ 2 := by
            rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hr0.ne'), one_mul]
      _ ≤ ∑ k ∈ Finset.range (d + 1), ‖c k‖ ^ 2 := hsub
  let rseq : ℕ → ℝ := fun m => 1 - 1 / ((m : ℝ) + 2)
  have hr_pos : ∀ m : ℕ, 0 < rseq m := by
    intro m; dsimp [rseq]
    have hdiv : 1 / ((m : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
    linarith
  have hr_lt : ∀ m : ℕ, rseq m < 1 := by
    intro m; dsimp [rseq]
    have : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
    linarith
  have hr_tendsto : Filter.Tendsto rseq Filter.atTop (nhds (1 : ℝ)) := by
    have hinv : Filter.Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 2)) Filter.atTop (nhds (0 : ℝ)) := by
      have h :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
      refine h.congr fun m => ?_
      dsimp only [Function.comp_def]
      push_cast; ring
    simpa [rseq] using tendsto_const_nhds.sub hinv
  have hlim :
      Filter.Tendsto (fun m : ℕ => (rseq m) ^ n * ‖taylorCoeff (fun z => (A z) ^ 2 * g z) n‖)
        Filter.atTop (nhds ‖taylorCoeff (fun z => (A z) ^ 2 * g z) n‖) := by
    simpa using (hr_tendsto.pow n).mul tendsto_const_nhds
  exact le_of_tendsto hlim (Filter.Eventually.of_forall fun m => hrad (rseq m) (hr_pos m) (hr_lt m))

/-- Passing `r → 1⁻` in `circle_avg_le_sqrt_l2` and `horner_subordination_l2` bounds
`‖taylorCoeff ((R ∘ ω) * g) n‖` by `√(∑_{k=0}^d ‖c_k‖^2)` whenever `‖g‖ ≤ 1` on `𝔻`. -/
theorem norm_taylorCoeff_poly_mul_le
    {ω g : ℂ → ℂ} (hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1))
    (hω0 : ω 0 = 0) (hω_le : ∀ z ∈ Metric.ball 0 1, ‖ω z‖ ≤ 1)
    (hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hg_le : ∀ z ∈ Metric.ball 0 1, ‖g z‖ ≤ 1)
    (c : ℕ → ℂ) (d n : ℕ) :
    ‖taylorCoeff (fun z => (∑ k ∈ Finset.range (d + 1), c k * (ω z) ^ k) * g z) n‖ ≤
      Real.sqrt (∑ k ∈ Finset.range (d + 1), ‖c k‖ ^ 2) := by
  let A : ℂ → ℂ := fun z => ∑ k ∈ Finset.range (d + 1), c k * (ω z) ^ k
  have hA_diff : DifferentiableOn ℂ A (Metric.ball 0 1) :=
    DifferentiableOn.fun_sum fun k _ => (differentiableOn_const _).mul (hω_diff.pow k)
  have hfg_diff : DifferentiableOn ℂ (fun z => A z * g z) (Metric.ball 0 1) :=
    hA_diff.mul hg_diff
  have hrad : ∀ r : ℝ, 0 < r → r < 1 →
      r ^ n * ‖taylorCoeff (fun z => A z * g z) n‖ ≤
        Real.sqrt (∑ k ∈ Finset.range (d + 1), ‖c k‖ ^ 2) := by
    intro r hr0 hr1
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have htc := taylorCoeff_eq_circle_integral hfg_diff hr0 hr1 n
    have hA_cont : Continuous (fun θ : ℝ => A (circlePt r θ)) :=
      hA_diff.continuousOn.comp_continuous (continuous_circlePt r)
        (fun θ => circlePt_mem_ball hr0.le hr1 θ)
    have hg_cont : Continuous (fun θ : ℝ => g (circlePt r θ)) :=
      hg_diff.continuousOn.comp_continuous (continuous_circlePt r)
        (fun θ => circlePt_mem_ball hr0.le hr1 θ)
    let K : ℝ → ℂ := fun θ => ((r : ℂ) ^ n)⁻¹ * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)
    have hK_cont : Continuous K := by dsimp [K]; fun_prop
    have hnorm_int :=
      intervalIntegral.norm_integral_le_integral_norm
        (f := fun θ : ℝ => (A (circlePt r θ) * g (circlePt r θ)) * K θ)
        (μ := MeasureTheory.volume) h2pi.le
    have hpt : ∀ θ : ℝ,
        ‖(A (circlePt r θ) * g (circlePt r θ)) * K θ‖ ≤
          (r ^ n)⁻¹ * ‖A (circlePt r θ)‖ := by
      intro θ
      dsimp [K]
      rw [norm_mul, norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hr0.le]
      have hexp : ‖Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
        have : -(n : ℂ) * (θ : ℂ) * Complex.I = ((-(n : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [hexp, mul_one]
      have hgl : ‖g (circlePt r θ)‖ ≤ 1 := hg_le _ (circlePt_mem_ball hr0.le hr1 θ)
      have h1 : ‖A (circlePt r θ)‖ * ‖g (circlePt r θ)‖ ≤ ‖A (circlePt r θ)‖ := by
        nlinarith [norm_nonneg (A (circlePt r θ))]
      calc
        (‖A (circlePt r θ)‖ * ‖g (circlePt r θ)‖) * (r ^ n)⁻¹
            ≤ ‖A (circlePt r θ)‖ * (r ^ n)⁻¹ :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (r ^ n)⁻¹ * ‖A (circlePt r θ)‖ := mul_comm _ _
    have hint_mono :=
      intervalIntegral.integral_mono (μ := MeasureTheory.volume) h2pi.le
        (((hA_cont.mul hg_cont).mul hK_cont).norm.intervalIntegrable _ _)
        ((continuous_const.mul hA_cont.norm).intervalIntegrable _ _) hpt
    dsimp only [Pi.mul_apply, Pi.pow_apply] at hint_mono
    rw [intervalIntegral.integral_const_mul] at hint_mono
    have htc_norm :
        ‖taylorCoeff (fun z => A z * g z) n‖ ≤
          (r ^ n)⁻¹ * ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖A (circlePt r θ)‖) := by
      rw [htc, norm_mul]
      have h1 : ‖(1 / (2 * Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
        rw [one_div, norm_inv, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
          Real.norm_of_nonneg h2pi.le, one_div]
      rw [h1]
      calc
        1 / (2 * Real.pi) *
            ‖∫ θ in (0 : ℝ)..(2 * Real.pi), (A (circlePt r θ) * g (circlePt r θ)) * K θ‖
            ≤ 1 / (2 * Real.pi) * ((r ^ n)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖A (circlePt r θ)‖) :=
          mul_le_mul_of_nonneg_left (hnorm_int.trans hint_mono) (by positivity)
        _ = (r ^ n)⁻¹ * ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖A (circlePt r θ)‖) := by
          ring
    have hcs := circle_avg_le_sqrt_l2 hA_cont.norm
    have hsub := horner_subordination_l2 hω_diff hω0 hω_le c d hr0 hr1
    calc
      r ^ n * ‖taylorCoeff (fun z => A z * g z) n‖
          ≤ r ^ n * ((r ^ n)⁻¹ * ((1 / (2 * Real.pi)) *
              ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖A (circlePt r θ)‖)) :=
            mul_le_mul_of_nonneg_left htc_norm (by positivity)
      _ = (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖A (circlePt r θ)‖ := by
            rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hr0.ne'), one_mul]
      _ ≤ Real.sqrt ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖A (circlePt r θ)‖ ^ 2) := hcs
      _ ≤ Real.sqrt (∑ k ∈ Finset.range (d + 1), ‖c k‖ ^ 2) := Real.sqrt_le_sqrt hsub
  let rseq : ℕ → ℝ := fun m => 1 - 1 / ((m : ℝ) + 2)
  have hr_pos : ∀ m : ℕ, 0 < rseq m := by
    intro m; dsimp [rseq]
    have hdiv : 1 / ((m : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
    linarith
  have hr_lt : ∀ m : ℕ, rseq m < 1 := by
    intro m; dsimp [rseq]
    have : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
    linarith
  have hr_tendsto : Filter.Tendsto rseq Filter.atTop (nhds (1 : ℝ)) := by
    have hinv : Filter.Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 2)) Filter.atTop (nhds (0 : ℝ)) := by
      have h :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
      refine h.congr fun m => ?_
      dsimp only [Function.comp_def]
      push_cast; ring
    simpa [rseq] using tendsto_const_nhds.sub hinv
  have hlim :
      Filter.Tendsto (fun m : ℕ => (rseq m) ^ n * ‖taylorCoeff (fun z => A z * g z) n‖)
        Filter.atTop (nhds ‖taylorCoeff (fun z => A z * g z) n‖) := by
    simpa using (hr_tendsto.pow n).mul tendsto_const_nhds
  exact le_of_tendsto hlim (Filter.Eventually.of_forall fun m => hrad (rseq m) (hr_pos m) (hr_lt m))

/-- Local `O(‖z‖)` Lipschitz bound near `0` for any holomorphic `ω` on `Metric.ball 0 1`
satisfying `ω 0 = 0`. -/
lemma exists_lipschitz_zero_of_holomorphic
    {ω : ℂ → ℂ} (hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1)) (hω0 : ω 0 = 0) :
    ∃ (C δ : ℝ), 0 ≤ C ∧ 0 < δ ∧ δ < 1 ∧ ∀ z : ℂ, ‖z‖ ≤ δ → ‖ω z‖ ≤ C * ‖z‖ := by
  have hd0 : DifferentiableAt ℂ ω 0 :=
    hω_diff.differentiableAt (Metric.ball_mem_nhds 0 zero_lt_one)
  have hlim := hd0.hasDerivAt.tendsto_slope_zero
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hlim 1 zero_lt_one
  let δ : ℝ := min (δ₀ / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  refine ⟨‖deriv ω 0‖ + 1, δ, by positivity, hδ_pos, hδ_lt1, ?_⟩
  intro z hz
  rcases eq_or_ne z 0 with rfl | hzne
  · simp [hω0]
  · have hz_lt : dist z 0 < δ₀ := by
      rw [dist_zero_right]
      exact lt_of_le_of_lt hz (lt_of_le_of_lt (min_le_left _ _) (by linarith))
    have hmem : z ∈ ({0} : Set ℂ)ᶜ := Set.mem_compl_singleton_iff.mpr hzne
    have hslope := hδ₀ hmem hz_lt
    rw [dist_eq_norm, zero_add] at hslope
    have hval : z⁻¹ • (ω z - ω 0) = ω z / z := by
      rw [hω0, sub_zero, smul_eq_mul, div_eq_inv_mul]
    rw [hval] at hslope
    have hq_le : ‖ω z / z‖ ≤ ‖deriv ω 0‖ + 1 := by
      have htri := norm_le_insert' (ω z / z) (deriv ω 0)
      linarith
    have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hzne
    rw [norm_div, div_le_iff₀ hnorm_pos] at hq_le
    exact hq_le

/-- Any power `(ω z)^k * g z` with `k > n` has zero `n`-th Taylor coefficient at `0` whenever
`ω(0) = 0` and `g` is bounded on `𝔻`. -/
lemma taylorCoeff_omega_pow_mul_eq_zero
    {ω g : ℂ → ℂ} (hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1)) (hω0 : ω 0 = 0)
    (hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hg_le : ∀ z ∈ Metric.ball 0 1, ‖g z‖ ≤ 1)
    {n k : ℕ} (hnk : n < k) :
    taylorCoeff (fun z => (ω z) ^ k * g z) n = 0 := by
  obtain ⟨C, δ, hC0, hδ0, hδ1, hlip⟩ := exists_lipschitz_zero_of_holomorphic hω_diff hω0
  refine taylorCoeff_eq_zero_of_norm_le_pow zero_lt_one ((hω_diff.pow k).mul hg_diff)
    (C := C ^ k) (δ := δ) (pow_nonneg hC0 k) hδ0 hδ1 ?_ hnk
  intro z hz
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt hz hδ1
  change ‖(ω z) ^ k * g z‖ ≤ C ^ k * ‖z‖ ^ k
  rw [norm_mul, norm_pow]
  have hωz : ‖ω z‖ ^ k ≤ (C * ‖z‖) ^ k :=
    pow_le_pow_left₀ (norm_nonneg _) (hlip z hz) k
  have hgz : ‖g z‖ ≤ 1 := hg_le z hz_ball
  calc
    ‖ω z‖ ^ k * ‖g z‖ ≤ (C * ‖z‖) ^ k * 1 :=
      mul_le_mul hωz hgz (norm_nonneg _) (pow_nonneg (mul_nonneg hC0 (norm_nonneg z)) k)
    _ = C ^ k * ‖z‖ ^ k := by rw [mul_one, mul_pow]

/-- `k`-th Cauchy-product coefficient of `∑_s (L_s(w)^2 - M_s(w)^2)` for degree-`d` real factor
arrays `L, M : Fin r → Fin (d + 1) → ℝ`. -/
def sqDiffCoeff {d r : ℕ} (L M : Fin r → Fin (d + 1) → ℝ) (k : ℕ) : ℝ :=
  ∑ s : Fin r, ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
    if (i : ℕ) + (j : ℕ) = k then L s i * L s j - M s i * M s j else 0

lemma sqDiffCoeff_poly_identity {d r : ℕ} (L M : Fin r → Fin (d + 1) → ℝ) (w : ℂ) :
    (∑ s : Fin r, (∑ i : Fin (d + 1), (L s i : ℂ) * w ^ (i : ℕ)) ^ 2) -
      (∑ s : Fin r, (∑ i : Fin (d + 1), (M s i : ℂ) * w ^ (i : ℕ)) ^ 2) =
      ∑ k ∈ Finset.range (2 * d + 1), (sqDiffCoeff L M k : ℂ) * w ^ k := by
  have hpair : ∀ (A : Fin (d + 1) → ℝ),
      (∑ i : Fin (d + 1), (A i : ℂ) * w ^ (i : ℕ)) ^ 2 =
        ∑ k ∈ Finset.range (2 * d + 1),
          (∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
            if (i : ℕ) + (j : ℕ) = k then (A i * A j : ℂ) else 0) * w ^ k := by
    intro A
    rw [sq, Finset.sum_mul]
    have h1 :
        (∑ i : Fin (d + 1), (A i : ℂ) * w ^ (i : ℕ) * ∑ j : Fin (d + 1), (A j : ℂ) * w ^ (j : ℕ)) =
          ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
            ∑ k ∈ Finset.range (2 * d + 1),
              (if (i : ℕ) + (j : ℕ) = k then (A i * A j : ℂ) else 0) * w ^ k := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hij : (i : ℕ) + (j : ℕ) ∈ Finset.range (2 * d + 1) := by
        rw [Finset.mem_range]
        omega
      simp_rw [ite_mul, zero_mul]
      rw [Finset.sum_ite_eq (Finset.range (2 * d + 1)) ((i : ℕ) + (j : ℕ))
        (fun k => (A i * A j : ℂ) * w ^ k)]
      simp only [hij, ↓reduceIte, pow_add]
      ring
    rw [h1]
    conv_lhs =>
      arg 2
      ext i
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
  simp_rw [hpair]
  rw [← Finset.sum_sub_distrib]
  have hswap :
      (∑ s : Fin r,
          ((∑ k ∈ Finset.range (2 * d + 1),
              (∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
                if (i : ℕ) + (j : ℕ) = k then ((L s i : ℂ) * (L s j : ℂ)) else 0) * w ^ k) -
            (∑ k ∈ Finset.range (2 * d + 1),
              (∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
                if (i : ℕ) + (j : ℕ) = k then ((M s i : ℂ) * (M s j : ℂ)) else 0) * w ^ k))) =
        ∑ s : Fin r, ∑ k ∈ Finset.range (2 * d + 1),
          (∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
            if (i : ℕ) + (j : ℕ) = k then ((L s i * L s j - M s i * M s j : ℝ) : ℂ) else 0) * w ^ k := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← sub_mul]
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> push_cast <;> ring
  rw [hswap, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold sqDiffCoeff
  rw [Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> push_cast <;> rfl

private noncomputable def polyCompSqTerm {d : ℕ} (A : Fin (d + 1) → ℝ) (ω g : ℂ → ℂ) (z : ℂ) : ℂ :=
  (∑ i : Fin (d + 1), (A i : ℂ) * (ω z) ^ (i : ℕ)) ^ 2 * g z

private noncomputable def polyCompRem {d r : ℕ} (c : ℕ → ℝ) (L M : Fin r → Fin (d + 1) → ℝ)
    (ω g : ℂ → ℂ) (z : ℂ) : ℂ :=
  (∑ k ∈ Finset.range (d + 1), ((c k - sqDiffCoeff L M k : ℝ) : ℂ) * (ω z) ^ k) * g z

private noncomputable def polyCompTail {d r : ℕ} (L M : Fin r → Fin (d + 1) → ℝ)
    (ω g : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.Ico (d + 1) (2 * d + 1), ((sqDiffCoeff L M k : ℂ) * ((ω z) ^ k * g z))

/-- **Unified 1D Square-Difference Polynomial Completion Upper Bound (degree `d`, `‖g‖ ≤ 1`)**:
Bounds `‖taylorCoeff ((∑_{k=0}^d c_k ω^k) * g) d‖` for any holomorphic `ω : 𝔻 → 𝔻` (`ω(0) = 0`)
and `g : 𝔻 → 𝔻`. -/
theorem poly_completion_mul_bound_deg
    {d : ℕ} {ω g : ℂ → ℂ} (hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1))
    (hω0 : ω 0 = 0) (hω_le : ∀ z ∈ Metric.ball 0 1, ‖ω z‖ ≤ 1)
    (hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hg_le : ∀ z ∈ Metric.ball 0 1, ‖g z‖ ≤ 1)
    (c : ℕ → ℝ) {r : ℕ} (L M : Fin r → Fin (d + 1) → ℝ) :
    ‖taylorCoeff (fun z => (∑ k ∈ Finset.range (d + 1), (c k : ℂ) * (ω z) ^ k) * g z) d‖ ≤
      (∑ s : Fin r, ∑ i : Fin (d + 1), ((L s i) ^ 2 + (M s i) ^ 2)) +
        Real.sqrt (∑ k ∈ Finset.range (d + 1), (c k - sqDiffCoeff L M k) ^ 2) := by
  have hitem_diff : ∀ k : ℕ, DifferentiableOn ℂ (fun z => (ω z) ^ k) (Metric.ball 0 1) := by
    intro k
    have h1 : (fun z => (ω z) ^ k) = ω ^ k := rfl
    rw [h1]; exact hω_diff.pow k
  have hcmul_diff : ∀ (a : ℂ) {f : ℂ → ℂ}, DifferentiableOn ℂ f (Metric.ball 0 1) →
      DifferentiableOn ℂ (fun z => a * f z) (Metric.ball 0 1) := by
    intro a f hf
    have h1 : (fun z => a * f z) = (fun _ => a) * f := rfl
    rw [h1]; exact (differentiableOn_const a).mul hf
  have hmul_diff : ∀ {f₁ f₂ : ℂ → ℂ}, DifferentiableOn ℂ f₁ (Metric.ball 0 1) →
      DifferentiableOn ℂ f₂ (Metric.ball 0 1) →
      DifferentiableOn ℂ (fun z => f₁ z * f₂ z) (Metric.ball 0 1) := by
    intro f₁ f₂ h1 h2
    have he : (fun z => f₁ z * f₂ z) = f₁ * f₂ := rfl
    rw [he]; exact h1.mul h2
  have hsq_diff : ∀ {f₁ : ℂ → ℂ}, DifferentiableOn ℂ f₁ (Metric.ball 0 1) →
      DifferentiableOn ℂ (fun z => (f₁ z) ^ 2) (Metric.ball 0 1) := by
    intro f₁ h1
    have he : (fun z => (f₁ z) ^ 2) = f₁ ^ 2 := rfl
    rw [he]; exact h1.pow 2
  have hPL_diff : ∀ s : Fin r, DifferentiableOn ℂ (polyCompSqTerm (L s) ω g) (Metric.ball 0 1) := by
    intro s; unfold polyCompSqTerm
    exact hmul_diff (hsq_diff (DifferentiableOn.fun_sum fun i _ => hcmul_diff _ (hitem_diff (i : ℕ)))) hg_diff
  have hPM_diff : ∀ s : Fin r, DifferentiableOn ℂ (polyCompSqTerm (M s) ω g) (Metric.ball 0 1) := by
    intro s; unfold polyCompSqTerm
    exact hmul_diff (hsq_diff (DifferentiableOn.fun_sum fun i _ => hcmul_diff _ (hitem_diff (i : ℕ)))) hg_diff
  have hRem_diff : DifferentiableOn ℂ (polyCompRem c L M ω g) (Metric.ball 0 1) := by
    unfold polyCompRem
    exact hmul_diff (DifferentiableOn.fun_sum fun k _ => hcmul_diff _ (hitem_diff k)) hg_diff
  have hTail_diff : DifferentiableOn ℂ (polyCompTail L M ω g) (Metric.ball 0 1) := by
    unfold polyCompTail
    exact DifferentiableOn.fun_sum fun k _ => hcmul_diff _ (hmul_diff (hitem_diff k) hg_diff)
  have hfun_eq :
      (fun z : ℂ => (∑ k ∈ Finset.range (d + 1), (c k : ℂ) * (ω z) ^ k) * g z) =
        fun z : ℂ =>
          ((∑ s : Fin r, polyCompSqTerm (L s) ω g z) -
            (∑ s : Fin r, polyCompSqTerm (M s) ω g z) -
            polyCompTail L M ω g z) + polyCompRem c L M ω g z := by
    funext z
    unfold polyCompSqTerm polyCompRem polyCompTail
    have hid := sqDiffCoeff_poly_identity L M (ω z)
    have hsplit :
        (∑ k ∈ Finset.range (2 * d + 1), (sqDiffCoeff L M k : ℂ) * (ω z) ^ k) =
          (∑ k ∈ Finset.range (d + 1), (sqDiffCoeff L M k : ℂ) * (ω z) ^ k) +
            ∑ k ∈ Finset.Ico (d + 1) (2 * d + 1), (sqDiffCoeff L M k : ℂ) * (ω z) ^ k := by
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : d + 1 ≤ 2 * d + 1)]
    have hL_mul :
        (∑ s : Fin r, (∑ i : Fin (d + 1), (L s i : ℂ) * (ω z) ^ (i : ℕ)) ^ 2 * g z) =
          (∑ s : Fin r, (∑ i : Fin (d + 1), (L s i : ℂ) * (ω z) ^ (i : ℕ)) ^ 2) * g z := by
      rw [Finset.sum_mul]
    have hM_mul :
        (∑ s : Fin r, (∑ i : Fin (d + 1), (M s i : ℂ) * (ω z) ^ (i : ℕ)) ^ 2 * g z) =
          (∑ s : Fin r, (∑ i : Fin (d + 1), (M s i : ℂ) * (ω z) ^ (i : ℕ)) ^ 2) * g z := by
      rw [Finset.sum_mul]
    have hT_mul :
        (∑ k ∈ Finset.Ico (d + 1) (2 * d + 1), (sqDiffCoeff L M k : ℂ) * ((ω z) ^ k * g z)) =
          (∑ k ∈ Finset.Ico (d + 1) (2 * d + 1), (sqDiffCoeff L M k : ℂ) * (ω z) ^ k) * g z := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hL_mul, hM_mul, hT_mul, ← sub_mul, hid, hsplit]
    have hRem_alg :
        (∑ k ∈ Finset.range (d + 1), (c k : ℂ) * (ω z) ^ k) =
          ((∑ k ∈ Finset.range (d + 1), (sqDiffCoeff L M k : ℂ) * (ω z) ^ k) +
            (∑ k ∈ Finset.Ico (d + 1) (2 * d + 1), (sqDiffCoeff L M k : ℂ) * (ω z) ^ k) -
            (∑ k ∈ Finset.Ico (d + 1) (2 * d + 1), (sqDiffCoeff L M k : ℂ) * (ω z) ^ k)) +
          (∑ k ∈ Finset.range (d + 1), ((c k - sqDiffCoeff L M k : ℝ) : ℂ) * (ω z) ^ k) := by
      rw [add_sub_cancel_right, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast; ring
    conv_lhs => rw [hRem_alg]
    ring
  have hTail_zero : taylorCoeff (polyCompTail L M ω g) d = 0 := by
    unfold polyCompTail
    rw [taylorCoeff_finset_sum_of_ball _ zero_lt_one
      (fun k _ => hcmul_diff _ (hmul_diff (hitem_diff k) hg_diff)) d]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk_gt : d < k := by
      have := (Finset.mem_Ico.mp hk).1
      omega
    rw [taylorCoeff_const_mul_of_ball _ zero_lt_one (hmul_diff (hitem_diff k) hg_diff) d,
      taylorCoeff_omega_pow_mul_eq_zero hω_diff hω0 hg_diff hg_le hk_gt, mul_zero]
  rw [hfun_eq]
  have hsumL_diff : DifferentiableOn ℂ (fun z => ∑ s : Fin r, polyCompSqTerm (L s) ω g z) (Metric.ball 0 1) :=
    DifferentiableOn.fun_sum fun s _ => hPL_diff s
  have hsumM_diff : DifferentiableOn ℂ (fun z => ∑ s : Fin r, polyCompSqTerm (M s) ω g z) (Metric.ball 0 1) :=
    DifferentiableOn.fun_sum fun s _ => hPM_diff s
  have hsub_diff : ∀ {f₁ f₂ : ℂ → ℂ}, DifferentiableOn ℂ f₁ (Metric.ball 0 1) →
      DifferentiableOn ℂ f₂ (Metric.ball 0 1) →
      DifferentiableOn ℂ (fun z => f₁ z - f₂ z) (Metric.ball 0 1) := by
    intro f₁ f₂ h1 h2; have he : (fun z => f₁ z - f₂ z) = f₁ - f₂ := rfl; rw [he]; exact h1.sub h2
  rw [taylorCoeff_add_of_ball zero_lt_one
      (hsub_diff (hsub_diff hsumL_diff hsumM_diff) hTail_diff) hRem_diff d,
    taylorCoeff_sub_of_ball zero_lt_one (hsub_diff hsumL_diff hsumM_diff) hTail_diff d,
    hTail_zero, sub_zero,
    taylorCoeff_sub_of_ball zero_lt_one hsumL_diff hsumM_diff d,
    taylorCoeff_finset_sum_of_ball _ zero_lt_one (fun s _ => hPL_diff s) d,
    taylorCoeff_finset_sum_of_ball _ zero_lt_one (fun s _ => hPM_diff s) d]
  have hfind_eq : ∀ (A : Fin (d + 1) → ℝ) (z : ℂ),
      (∑ i : Fin (d + 1), (A i : ℂ) * (ω z) ^ (i : ℕ)) =
        ∑ k ∈ Finset.range (d + 1), ((if h : k < d + 1 then A ⟨k, h⟩ else 0 : ℝ) : ℂ) * (ω z) ^ k := by
    intro A z
    rw [← Fin.sum_univ_eq_sum_range (fun k =>
      ((if h : k < d + 1 then A ⟨k, h⟩ else 0 : ℝ) : ℂ) * (ω z) ^ k) (d + 1)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [i.isLt]
  have hL_bound : ∀ s : Fin r, ‖taylorCoeff (polyCompSqTerm (L s) ω g) d‖ ≤ ∑ i : Fin (d + 1), (L s i) ^ 2 := by
    intro s
    unfold polyCompSqTerm
    simp_rw [hfind_eq (L s)]
    have hb := norm_taylorCoeff_poly_sq_mul_le hω_diff hω0 hω_le hg_diff hg_le
      (fun k => ((if h : k < d + 1 then L s ⟨k, h⟩ else 0 : ℝ) : ℂ)) d d
    have hrhs :
        (∑ k ∈ Finset.range (d + 1), ‖((if h : k < d + 1 then L s ⟨k, h⟩ else 0 : ℝ) : ℂ)‖ ^ 2) =
          ∑ i : Fin (d + 1), (L s i) ^ 2 := by
      rw [← Fin.sum_univ_eq_sum_range
        (fun k => ‖((if h : k < d + 1 then L s ⟨k, h⟩ else 0 : ℝ) : ℂ)‖ ^ 2) (d + 1)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [i.isLt, Complex.norm_real, sq_abs]
    exact hb.trans_eq hrhs
  have hM_bound : ∀ s : Fin r, ‖taylorCoeff (polyCompSqTerm (M s) ω g) d‖ ≤ ∑ i : Fin (d + 1), (M s i) ^ 2 := by
    intro s
    unfold polyCompSqTerm
    simp_rw [hfind_eq (M s)]
    have hb := norm_taylorCoeff_poly_sq_mul_le hω_diff hω0 hω_le hg_diff hg_le
      (fun k => ((if h : k < d + 1 then M s ⟨k, h⟩ else 0 : ℝ) : ℂ)) d d
    have hrhs :
        (∑ k ∈ Finset.range (d + 1), ‖((if h : k < d + 1 then M s ⟨k, h⟩ else 0 : ℝ) : ℂ)‖ ^ 2) =
          ∑ i : Fin (d + 1), (M s i) ^ 2 := by
      rw [← Fin.sum_univ_eq_sum_range
        (fun k => ‖((if h : k < d + 1 then M s ⟨k, h⟩ else 0 : ℝ) : ℂ)‖ ^ 2) (d + 1)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [i.isLt, Complex.norm_real, sq_abs]
    exact hb.trans_eq hrhs
  have hRem_bound :
      ‖taylorCoeff (polyCompRem c L M ω g) d‖ ≤
        Real.sqrt (∑ k ∈ Finset.range (d + 1), (c k - sqDiffCoeff L M k) ^ 2) := by
    unfold polyCompRem
    have hb := norm_taylorCoeff_poly_mul_le hω_diff hω0 hω_le hg_diff hg_le
      (fun k => ((c k - sqDiffCoeff L M k : ℝ) : ℂ)) d d
    have hrhs :
        (∑ k ∈ Finset.range (d + 1), ‖((c k - sqDiffCoeff L M k : ℝ) : ℂ)‖ ^ 2) =
          ∑ k ∈ Finset.range (d + 1), (c k - sqDiffCoeff L M k) ^ 2 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rwa [hrhs] at hb
  calc
    ‖(∑ s : Fin r, taylorCoeff (polyCompSqTerm (L s) ω g) d) -
        (∑ s : Fin r, taylorCoeff (polyCompSqTerm (M s) ω g) d) +
        taylorCoeff (polyCompRem c L M ω g) d‖
        ≤ ‖(∑ s : Fin r, taylorCoeff (polyCompSqTerm (L s) ω g) d) -
            (∑ s : Fin r, taylorCoeff (polyCompSqTerm (M s) ω g) d)‖ +
            ‖taylorCoeff (polyCompRem c L M ω g) d‖ := norm_add_le _ _
    _ ≤ (‖∑ s : Fin r, taylorCoeff (polyCompSqTerm (L s) ω g) d‖ +
          ‖∑ s : Fin r, taylorCoeff (polyCompSqTerm (M s) ω g) d‖) +
          ‖taylorCoeff (polyCompRem c L M ω g) d‖ := add_le_add_left (norm_sub_le _ _) _
    _ ≤ ((∑ s : Fin r, ‖taylorCoeff (polyCompSqTerm (L s) ω g) d‖) +
          (∑ s : Fin r, ‖taylorCoeff (polyCompSqTerm (M s) ω g) d‖)) +
          ‖taylorCoeff (polyCompRem c L M ω g) d‖ :=
        add_le_add_left (add_le_add (norm_sum_le _ _) (norm_sum_le _ _)) _
    _ ≤ ((∑ s : Fin r, ∑ i : Fin (d + 1), (L s i) ^ 2) + (∑ s : Fin r, ∑ i : Fin (d + 1), (M s i) ^ 2)) +
          Real.sqrt (∑ k ∈ Finset.range (d + 1), (c k - sqDiffCoeff L M k) ^ 2) :=
        add_le_add
          (add_le_add (Finset.sum_le_sum fun s _ => hL_bound s)
            (Finset.sum_le_sum fun s _ => hM_bound s))
          hRem_bound
    _ = (∑ s : Fin r, ∑ i : Fin (d + 1), ((L s i) ^ 2 + (M s i) ^ 2)) +
          Real.sqrt (∑ k ∈ Finset.range (d + 1), (c k - sqDiffCoeff L M k) ^ 2) := by
        simp_rw [Finset.sum_add_distrib]

/-- Degree-8 specialization of `poly_completion_mul_bound_deg`. -/
theorem poly_completion_mul_bound
    {ω g : ℂ → ℂ} (hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1))
    (hω0 : ω 0 = 0) (hω_le : ∀ z ∈ Metric.ball 0 1, ‖ω z‖ ≤ 1)
    (hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hg_le : ∀ z ∈ Metric.ball 0 1, ‖g z‖ ≤ 1)
    (c : ℕ → ℝ) {r : ℕ} (L M : Fin r → Fin 9 → ℝ) :
    ‖taylorCoeff (fun z => (∑ k ∈ Finset.range 9, (c k : ℂ) * (ω z) ^ k) * g z) 8‖ ≤
      (∑ s : Fin r, ∑ i : Fin 9, ((L s i) ^ 2 + (M s i) ^ 2)) +
        Real.sqrt (∑ k ∈ Finset.range 9, (c k - sqDiffCoeff L M k) ^ 2) :=
  poly_completion_mul_bound_deg (d := 8) hω_diff hω0 hω_le hg_diff hg_le c L M

/-- **1D Square-Difference Polynomial Completion with `g = 1` (Xie Section 5.2 eq. (19))**:
When `g ≡ 1` and `d ≥ 1`, the `k = 0` constant term has `d`-th Taylor coefficient `0`, so the
remainder Euclidean norm sums only over `1 ≤ k ≤ d` (`Finset.Icc 1 d`). -/
theorem poly_completion_one_bound_deg
    {d : ℕ} (hd : 1 ≤ d)
    {ω : ℂ → ℂ} (hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1))
    (hω0 : ω 0 = 0) (hω_le : ∀ z ∈ Metric.ball 0 1, ‖ω z‖ ≤ 1)
    (c : ℕ → ℝ) {r : ℕ} (L M : Fin r → Fin (d + 1) → ℝ) :
    ‖taylorCoeff (fun z => ∑ k ∈ Finset.range (d + 1), (c k : ℂ) * (ω z) ^ k) d‖ ≤
      (∑ s : Fin r, ∑ i : Fin (d + 1), ((L s i) ^ 2 + (M s i) ^ 2)) +
        Real.sqrt (∑ k ∈ Finset.Icc 1 d, (c k - sqDiffCoeff L M k) ^ 2) := by
  let c' : ℕ → ℝ := fun k => if k = 0 then sqDiffCoeff L M 0 else c k
  let P : ℂ → ℂ := fun z => ∑ k ∈ Finset.range (d + 1), (c k : ℂ) * (ω z) ^ k
  let P' : ℂ → ℂ := fun z => (∑ k ∈ Finset.range (d + 1), (c' k : ℂ) * (ω z) ^ k) * 1
  have hP_diff : DifferentiableOn ℂ P (Metric.ball 0 1) := by
    refine DifferentiableOn.fun_sum fun k _ => ?_
    have he : (fun z => (c k : ℂ) * (ω z) ^ k) = (fun _ => (c k : ℂ)) * (ω ^ k) := rfl
    rw [he]; exact (differentiableOn_const _).mul (hω_diff.pow k)
  have hP'_diff : DifferentiableOn ℂ P' (Metric.ball 0 1) := by
    have hsum : DifferentiableOn ℂ (fun z => ∑ k ∈ Finset.range (d + 1), (c' k : ℂ) * (ω z) ^ k) (Metric.ball 0 1) := by
      refine DifferentiableOn.fun_sum fun k _ => ?_
      have he : (fun z => (c' k : ℂ) * (ω z) ^ k) = (fun _ => (c' k : ℂ)) * (ω ^ k) := rfl
      rw [he]; exact (differentiableOn_const _).mul (hω_diff.pow k)
    have he2 : P' = (fun z => ∑ k ∈ Finset.range (d + 1), (c' k : ℂ) * (ω z) ^ k) * (fun _ => (1 : ℂ)) := rfl
    rw [he2]; exact hsum.mul (differentiableOn_const 1)
  have hdiff_const :
      (fun z : ℂ => P z - P' z) = fun _ : ℂ => ((c 0 - sqDiffCoeff L M 0 : ℝ) : ℂ) := by
    funext z
    dsimp [P, P', c']
    rw [mul_one, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.succ_ne_zero, ↓reduceIte, pow_zero, mul_one]
    push_cast
    ring
  have hconst_tc : taylorCoeff (fun _ : ℂ => ((c 0 - sqDiffCoeff L M 0 : ℝ) : ℂ)) d = 0 := by
    unfold taylorCoeff
    rw [iteratedDeriv_const, ite_eq_right_iff.mpr (fun h => absurd h (by omega)), zero_div]
  have htc_eq : taylorCoeff P d = taylorCoeff P' d := by
    have hsub := taylorCoeff_sub_of_ball zero_lt_one hP_diff hP'_diff d
    rw [hdiff_const, hconst_tc] at hsub
    exact sub_eq_zero.mp hsub.symm
  rw [show taylorCoeff (fun z => ∑ k ∈ Finset.range (d + 1), (c k : ℂ) * (ω z) ^ k) d =
      taylorCoeff P' d from htc_eq]
  have hb := poly_completion_mul_bound_deg hω_diff hω0 hω_le
    (differentiableOn_const (1 : ℂ)) (fun _ _ => by simp) c' L M
  have hsum_eq :
      (∑ k ∈ Finset.range (d + 1), (c' k - sqDiffCoeff L M k) ^ 2) =
        ∑ k ∈ Finset.Icc 1 d, (c k - sqDiffCoeff L M k) ^ 2 := by
    rw [Finset.sum_range_succ']
    have h0 : (c' 0 - sqDiffCoeff L M 0) ^ 2 = 0 := by simp [c']
    rw [h0, add_zero]
    have hico : Finset.Icc 1 d = Finset.Ico 1 (d + 1) := rfl
    rw [hico, Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [c', add_comm 1 k]
  rwa [hsum_eq] at hb

/-- Degree-8 specialization of `poly_completion_one_bound_deg`. -/
theorem poly_completion_one_bound
    {ω : ℂ → ℂ} (hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1))
    (hω0 : ω 0 = 0) (hω_le : ∀ z ∈ Metric.ball 0 1, ‖ω z‖ ≤ 1)
    (c : ℕ → ℝ) {r : ℕ} (L M : Fin r → Fin 9 → ℝ) :
    ‖taylorCoeff (fun z => ∑ k ∈ Finset.range 9, (c k : ℂ) * (ω z) ^ k) 8‖ ≤
      (∑ s : Fin r, ∑ i : Fin 9, ((L s i) ^ 2 + (M s i) ^ 2)) +
        Real.sqrt (∑ k ∈ Finset.Icc 1 8, (c k - sqDiffCoeff L M k) ^ 2) :=
  poly_completion_one_bound_deg (d := 8) (by omega) hω_diff hω0 hω_le c L M

end TruthMines.KrzyzEighthExact
