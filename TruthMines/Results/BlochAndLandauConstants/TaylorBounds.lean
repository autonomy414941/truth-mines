module

public import Mathlib.Analysis.Complex.TaylorSeries
public import TruthMines.Results.BlochAndLandauConstants.HyperbolicReduction

/-!
# Taylor Series, Rational Cauchy Coefficient Bounds, and 3D Symmetry Reduction

Develops the power-series and symmetry machinery for `IsNormalizedBlochDeriv`:

1. `hasSum_taylorCoeff`, `hasSum_dirRealCoeff_radial_point`, and
   `hasSum_dirRealCoeff_radial_integral`: Taylor series of `f = deriv G` and direct evaluation of
   the radial integral $\int_0^r \operatorname{Re} G'(t u)\,dt = \sum_{k \ge 0} b_k(G', u) \frac{r^{k+1}}{k+1}$
   via the Taylor series of the holomorphic antiderivative `G` (avoiding term-by-term interchange
   of infinite series and integration).
2. `norm_taylorCoeff_le` and `norm_taylorCoeff_two_le_one`: rational-radius Cauchy coefficient
   bounds $|a_k| \le \frac{1}{R^k(1 - R^2)}$ and the sharp second-coefficient inequality
   $|a_2| \le 1$.
3. `le_blochConstant_of_symm_normalized`: purely algebraic rotation and conjugation reduction
   normalizing $a_2 = -r_2 \in [-1, 0]$ and $a_3 = u_3 + i v_3$ with $u_3, v_3 \ge 0$.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.BlochAndLandauConstants

open Metric Set Filter

/-- The `k`-th Taylor coefficient $a_k(f) = \frac{f^{(k)}(0)}{k!}$ at the origin. -/
noncomputable def taylorCoeff (f : ℂ → ℂ) (k : ℕ) : ℂ :=
  ((k.factorial : ℂ))⁻¹ * iteratedDeriv k f 0

/-- Directional real Taylor coefficient $b_k(f, u) = \operatorname{Re}(a_k(f) u^k)$. -/
noncomputable def dirRealCoeff (f : ℂ → ℂ) (u : ℂ) (k : ℕ) : ℝ :=
  (taylorCoeff f k * u ^ k).re

@[simp]
lemma taylorCoeff_zero_eq (f : ℂ → ℂ) : taylorCoeff f 0 = f 0 := by
  simp [taylorCoeff]

@[simp]
lemma taylorCoeff_one_eq (f : ℂ → ℂ) : taylorCoeff f 1 = deriv f 0 := by
  simp [taylorCoeff]

lemma IsNormalizedBlochDeriv.taylorCoeff_zero {f : ℂ → ℂ} (hf : IsNormalizedBlochDeriv f) :
    taylorCoeff f 0 = 1 := by
  simp [hf.map_zero]

lemma IsNormalizedBlochDeriv.taylorCoeff_one {f : ℂ → ℂ} (hf : IsNormalizedBlochDeriv f) :
    taylorCoeff f 1 = 0 := by
  simp [hf.deriv_zero]

lemma IsNormalizedBlochDeriv.dirRealCoeff_zero {f : ℂ → ℂ} (hf : IsNormalizedBlochDeriv f)
    (u : ℂ) : dirRealCoeff f u 0 = 1 := by
  simp [dirRealCoeff, hf.taylorCoeff_zero]

lemma IsNormalizedBlochDeriv.dirRealCoeff_one {f : ℂ → ℂ} (hf : IsNormalizedBlochDeriv f)
    (u : ℂ) : dirRealCoeff f u 1 = 0 := by
  simp [dirRealCoeff, hf.taylorCoeff_one]

/-- Convergent Taylor series expansion on `ball 0 1`. -/
theorem hasSum_taylorCoeff {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ => taylorCoeff f k * z ^ k) (f z) := by
  have h := Complex.hasSum_taylorSeries_on_ball hf hz
  convert h using 1
  ext k
  unfold taylorCoeff
  simp only [sub_zero, smul_eq_mul]
  ring

/-- Radial point evaluation $\operatorname{Re} f(x u) = \sum_{k \ge 0} b_k(f, u) x^k$ for
`‖u‖ = 1` and `|x| < 1`. -/
theorem hasSum_dirRealCoeff_radial_point {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    {u : ℂ} (hu : ‖u‖ = 1) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ => dirRealCoeff f u k * x ^ k) (f ((x : ℂ) * u)).re := by
  have hmem : (x : ℂ) * u ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, hu, mul_one]
    exact hx
  have hre := Complex.hasSum_re (hasSum_taylorCoeff hf hmem)
  convert hre using 1
  ext k
  symm
  have hpow : ((x : ℂ) * u) ^ k = u ^ k * ((x ^ k : ℝ) : ℂ) := by
    rw [mul_pow, mul_comm, Complex.ofReal_pow]
  rw [hpow, ← mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rfl

/-- Radial integral series expansion
$\int_0^r \operatorname{Re} G'(t u)\,dt = \sum_{k \ge 0} b_k(G', u) \frac{r^{k+1}}{k+1}$
obtained directly from the Taylor series of `G` at `z = r u`. -/
theorem hasSum_dirRealCoeff_radial_integral {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G (ball 0 1)) (hG0 : G 0 = 0)
    {u : ℂ} (hu : ‖u‖ = 1) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    HasSum (fun k : ℕ => dirRealCoeff (deriv G) u k * (r ^ (k + 1) / (k + 1 : ℝ)))
      (∫ t in (0 : ℝ)..r, (deriv G ((t : ℂ) * u)).re) := by
  have hdG_cont : ContinuousOn (deriv G) (ball 0 1) :=
    (hG.analyticOnNhd isOpen_ball).deriv.continuousOn
  have huu : star u * u = 1 := by
    have : ((‖u‖ ^ 2 : ℝ) : ℂ) = star u * u := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]
      rfl
    rw [← this, hu]
    norm_num
  have hproj : (star u * G ((r : ℂ) * u)).re = ∫ t in (0 : ℝ)..r, (deriv G ((t : ℂ) * u)).re := by
    let h_rad : ℝ → ℝ := fun t => (star u * G ((t : ℂ) * u)).re
    let h_rad' : ℝ → ℝ := fun t => (deriv G ((t : ℂ) * u)).re
    have h_deriv : ∀ t ∈ uIcc (0 : ℝ) r, HasDerivAt h_rad (h_rad' t) t := by
      intro t ht
      rw [uIcc_of_le hr0.le] at ht
      have htu_mem : (t : ℂ) * u ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg ht.1, hu, mul_one]
        linarith [ht.2]
      have hG_at : HasDerivAt G (deriv G ((t : ℂ) * u)) ((t : ℂ) * u) :=
        (hG.differentiableAt (isOpen_ball.mem_nhds htu_mem)).hasDerivAt
      have hlin : HasDerivAt (fun x : ℝ => (x : ℂ) * u) u t := by
        have h1 := (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const u
        have heq : Complex.ofRealCLM 1 * u = u := by simp
        rw [heq] at h1
        exact h1
      have hc1 := (hG_at.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin
      change HasDerivAt (G ∘ fun x : ℝ => (x : ℂ) * u)
        ((ContinuousLinearMap.toSpanSingleton ℂ (deriv G ((t : ℂ) * u))) u) t at hc1
      rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at hc1
      have hc2 := hc1.const_mul (star u)
      have hc3 := (Complex.reCLM.hasFDerivAt
        (x := star u * G ((t : ℂ) * u))).comp_hasDerivAt t hc2
      have hre_eq : Complex.reCLM (star u * (u * deriv G ((t : ℂ) * u))) = h_rad' t := by
        change (star u * (u * deriv G ((t : ℂ) * u))).re = h_rad' t
        rw [← mul_assoc, huu, one_mul]
      rw [hre_eq] at hc3
      exact hc3
    have h_cont : ContinuousOn h_rad' (uIcc (0 : ℝ) r) := by
      rw [uIcc_of_le hr0.le]
      have hmap_cont : ContinuousOn (fun t : ℝ => (t : ℂ) * u) (Icc 0 r) :=
        (Complex.continuous_ofReal.continuousOn).mul continuousOn_const
      have hmap_sub : MapsTo (fun t : ℝ => (t : ℂ) * u) (Icc 0 r) (ball 0 1) := by
        intro t ht
        rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg ht.1, hu, mul_one]
        linarith [ht.2]
      exact Complex.continuous_re.comp_continuousOn (hdG_cont.comp hmap_cont hmap_sub)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv h_cont.intervalIntegrable
    have hr0_val : h_rad 0 = 0 := by simp [h_rad, hG0]
    have hrr_val : h_rad r = (star u * G ((r : ℂ) * u)).re := rfl
    linarith
  have hru_mem : (r : ℂ) * u ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, hu,
      mul_one]
    exact hr1
  have hsumG := (hasSum_taylorCoeff hG hru_mem).const_smul (star u)
  simp only [smul_eq_mul] at hsumG
  have hsumRe := Complex.hasSum_re hsumG
  have hshift := (hasSum_nat_add_iff' (f := fun n : ℕ =>
    (star u * (taylorCoeff G n * ((r : ℂ) * u) ^ n)).re) 1).mpr hsumRe
  rw [Finset.sum_range_one, taylorCoeff_zero_eq, hG0] at hshift
  simp only [zero_mul, mul_zero, Complex.zero_re, sub_zero, hproj] at hshift
  convert hshift using 1
  ext k
  symm
  unfold taylorCoeff
  rw [Nat.factorial_succ, Nat.cast_mul, mul_inv_rev, iteratedDeriv_succ', mul_pow,
    ← Complex.ofReal_pow]
  have halg : star u * ((((k.factorial : ℂ))⁻¹ * (((k + 1 : ℕ) : ℂ))⁻¹ *
        iteratedDeriv k (deriv G) 0) * (((r ^ (k + 1) : ℝ) : ℂ) * u ^ (k + 1))) =
      (((k.factorial : ℂ))⁻¹ * iteratedDeriv k (deriv G) 0 * u ^ k) *
        (((r ^ (k + 1) / (k + 1 : ℝ) : ℝ) : ℂ)) := by
    rw [pow_succ u k]
    push_cast
    calc star u * ((((k.factorial : ℂ))⁻¹ * ((k : ℂ) + 1)⁻¹ * iteratedDeriv k (deriv G) 0) *
            (((r : ℂ) ^ (k + 1)) * (u ^ k * u)))
        = (star u * u) * (((k.factorial : ℂ))⁻¹ * iteratedDeriv k (deriv G) 0 * u ^ k) *
            (((r : ℂ) ^ (k + 1)) * ((k : ℂ) + 1)⁻¹) := by ring
      _ = (((k.factorial : ℂ))⁻¹ * iteratedDeriv k (deriv G) 0 * u ^ k) *
            ((r : ℂ) ^ (k + 1) / ((k : ℂ) + 1)) := by
          rw [huu, one_mul, div_eq_mul_inv]
  rw [halg, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rfl

/-- Cauchy estimate for `IsNormalizedBlochDeriv`: on any circle of radius `R ∈ (0, 1)`,
$\|a_k(f)\| \le \frac{1}{R^k(1 - R^2)}$. -/
theorem norm_taylorCoeff_le {f : ℂ → ℂ} (hf : IsNormalizedBlochDeriv f)
    (k : ℕ) {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) :
    ‖taylorCoeff f k‖ ≤ 1 / (R ^ k * (1 - R ^ 2)) := by
  have h1mR2 : 0 < 1 - R ^ 2 := by nlinarith
  have hdiff : DiffContOnCl ℂ f (ball (0 : ℂ) R) :=
    (hf.differentiableOn.mono (by
      rw [closure_ball (0 : ℂ) hR0.ne']
      exact closedBall_subset_ball hR1)).diffContOnCl
  have hsph : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ 1 / (1 - R ^ 2) := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    have hz_ball : z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball, dist_zero_right, hz]
      exact hR1
    have hb := hf.hyperbolic_bound z hz_ball
    rw [hz] at hb
    exact (le_div_iff₀' h1mR2).mpr hb
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR0 hdiff hsph
  unfold taylorCoeff
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  calc (k.factorial : ℝ)⁻¹ * ‖iteratedDeriv k f 0‖
      ≤ (k.factorial : ℝ)⁻¹ * ((k.factorial : ℝ) * (1 / (1 - R ^ 2)) / R ^ k) :=
        mul_le_mul_of_nonneg_left hcauchy (inv_nonneg.mpr hfac_pos.le)
    _ = 1 / (R ^ k * (1 - R ^ 2)) := by
        field_simp [hfac_pos.ne', hR0.ne', h1mR2.ne']

/-- Real directional coefficient bound $|b_k(f, u)| \le \frac{1}{R^k(1 - R^2)}$ for `‖u‖ = 1`. -/
theorem abs_dirRealCoeff_le {f : ℂ → ℂ} (hf : IsNormalizedBlochDeriv f)
    {u : ℂ} (hu : ‖u‖ = 1) (k : ℕ) {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) :
    |dirRealCoeff f u k| ≤ 1 / (R ^ k * (1 - R ^ 2)) := by
  unfold dirRealCoeff
  calc |(taylorCoeff f k * u ^ k).re|
      ≤ ‖taylorCoeff f k * u ^ k‖ := Complex.abs_re_le_norm _
    _ = ‖taylorCoeff f k‖ := by rw [norm_mul, norm_pow, hu, one_pow, mul_one]
    _ ≤ 1 / (R ^ k * (1 - R ^ 2)) := norm_taylorCoeff_le hf k hR0 hR1

/-- Elementary algebraic square root on the unit circle (`‖w‖ = 1 → ∃ u, ‖u‖ = 1 ∧ u^2 = w`),
avoiding `Complex.exp` and `Complex.arg`. -/
theorem exists_sq_eq_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ u ^ 2 = w := by
  by_cases hw1 : w = -1
  · subst hw1
    exact ⟨Complex.I, Complex.norm_I, by simp⟩
  · have h1pw_ne : 1 + w ≠ 0 := by
      intro h
      exact hw1 (eq_neg_of_add_eq_zero_right h)
    have h1pw_pos : 0 < ‖1 + w‖ := norm_pos_iff.mpr h1pw_ne
    let u : ℂ := ((‖1 + w‖⁻¹ : ℝ) : ℂ) * (1 + w)
    have hu_norm : ‖u‖ = 1 := by
      change ‖((‖1 + w‖⁻¹ : ℝ) : ℂ) * (1 + w)‖ = 1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr h1pw_pos.le),
        inv_mul_cancel₀ h1pw_pos.ne']
    have hw_sq : w.re ^ 2 + w.im ^ 2 = 1 := by
      have h := complex_norm_sq_eq w
      rw [hw] at h
      linarith
    have hnorm_1pw_sq : ‖1 + w‖ ^ 2 = 2 * (1 + w.re) := by
      rw [complex_norm_sq_eq (1 + w)]
      simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, zero_add]
      linarith [hw_sq]
    have hsq_1pw : (1 + w) ^ 2 = ((2 * (1 + w.re) : ℝ) : ℂ) * w := by
      apply Complex.ext
      · simp only [sq, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.one_re,
          Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, zero_add, zero_mul, sub_zero]
        linarith [hw_sq]
      · simp only [sq, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.one_re,
          Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, zero_add, zero_mul]
        ring
    refine ⟨u, hu_norm, ?_⟩
    dsimp [u]
    calc (((‖1 + w‖⁻¹ : ℝ) : ℂ) * (1 + w)) ^ 2
        = ((((‖1 + w‖ ^ 2)⁻¹ : ℝ) : ℂ)) * (1 + w) ^ 2 := by
            push_cast; ring
      _ = ((((‖1 + w‖ ^ 2)⁻¹ * (2 * (1 + w.re)) : ℝ) : ℂ)) * w := by
            rw [hsq_1pw, ← mul_assoc]; push_cast; rfl
      _ = 1 * w := by
            congr 1
            rw [← hnorm_1pw_sq]
            have hsq_ne : ‖1 + w‖ ^ 2 ≠ 0 := pow_ne_zero 2 h1pw_pos.ne'
            push_cast
            exact inv_mul_cancel₀ (by exact_mod_cast hsq_ne)
      _ = w := one_mul w

/-- Sharp second-coefficient inequality $\|a_2(f)\| \le 1$ for `IsNormalizedBlochDeriv f`. -/
theorem norm_taylorCoeff_two_le_one {f : ℂ → ℂ} (hf : IsNormalizedBlochDeriv f) :
    ‖taylorCoeff f 2‖ ≤ 1 := by
  have hdir_le : ∀ {u : ℂ}, ‖u‖ = 1 → dirRealCoeff f u 2 ≤ 1 := by
    intro u hu
    have h_for_r : ∀ r ∈ Ioo (0 : ℝ) (1 / 2),
        dirRealCoeff f u 2 ≤ 1 / (1 - r ^ 2) + 17 * r := by
      intro r ⟨hr0, hr_half⟩
      have hr1 : |r| < 1 := by rw [abs_of_pos hr0]; linarith
      have hsum := hasSum_dirRealCoeff_radial_point hf.differentiableOn hu hr1
      have hshift := (hasSum_nat_add_iff' (f := fun k : ℕ => dirRealCoeff f u k * r ^ k) 3).mpr hsum
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
        hf.dirRealCoeff_zero u, hf.dirRealCoeff_one u] at hshift
      simp only [pow_zero, mul_one, pow_one, zero_mul, add_zero] at hshift
      let q : ℝ := 4 * r / 3
      have hq0 : 0 ≤ q := by dsimp [q]; positivity
      have hq1 : q < 1 := by dsimp [q]; linarith
      have hgeom : HasSum (fun m : ℕ => (16 / 7 : ℝ) * q ^ 3 * q ^ m)
          ((16 / 7 : ℝ) * q ^ 3 * (1 - q)⁻¹) :=
        (hasSum_geometric_of_lt_one hq0 hq1).mul_left ((16 / 7 : ℝ) * q ^ 3)
      have hterm_le : ∀ m : ℕ,
          -(16 / 7 : ℝ) * q ^ 3 * q ^ m ≤ dirRealCoeff f u (m + 3) * r ^ (m + 3) := by
        intro m
        have habs := abs_dirRealCoeff_le hf hu (m + 3) (R := (3 / 4 : ℝ))
          (by norm_num) (by norm_num)
        have h1 : |dirRealCoeff f u (m + 3) * r ^ (m + 3)| ≤ (16 / 7 : ℝ) * q ^ 3 * q ^ m := by
          rw [abs_mul, abs_of_pos (pow_pos hr0 (m + 3))]
          have h34 : (1 : ℝ) - (3 / 4 : ℝ) ^ 2 = 7 / 16 := by norm_num
          set p : ℝ := (3 / 4 : ℝ) ^ (m + 3)
          have hp_ne : p ≠ 0 := pow_ne_zero _ (by norm_num)
          have hr_div : r / (3 / 4 : ℝ) = q := by dsimp [q]; ring
          calc |dirRealCoeff f u (m + 3)| * r ^ (m + 3)
              ≤ (1 / (p * (1 - (3 / 4 : ℝ) ^ 2))) * r ^ (m + 3) :=
                mul_le_mul_of_nonneg_right habs (by positivity)
            _ = (16 / 7 : ℝ) * (r ^ (m + 3) / p) := by
                rw [h34]
                field_simp [hp_ne]
            _ = (16 / 7 : ℝ) * (r / (3 / 4 : ℝ)) ^ (m + 3) := by
                dsimp [p]
                rw [← div_pow]
            _ = (16 / 7 : ℝ) * q ^ 3 * q ^ m := by
                rw [hr_div, pow_add]; ring
        linarith [(abs_le.mp h1).1]
      have htail_ge :
          -((16 / 7 : ℝ) * q ^ 3 * (1 - q)⁻¹) ≤
            (f ((r : ℂ) * u)).re - (1 + dirRealCoeff f u 2 * r ^ 2) :=
        hasSum_le (fun m => by
          have := hterm_le m
          linarith) hgeom.neg hshift
      have htail_17 : (16 / 7 : ℝ) * q ^ 3 * (1 - q)⁻¹ ≤ 17 * r ^ 3 := by
        have h1mq_pos : 0 < 1 - q := by linarith
        have h1mq_ge : (1 / 3 : ℝ) ≤ 1 - q := by dsimp [q]; linarith
        have hinv_le : (1 - q)⁻¹ ≤ 3 := by
          rw [inv_le_iff_one_le_mul₀' h1mq_pos]
          linarith
        calc (16 / 7 : ℝ) * q ^ 3 * (1 - q)⁻¹
            ≤ (16 / 7 : ℝ) * q ^ 3 * 3 :=
              mul_le_mul_of_nonneg_left hinv_le (by positivity)
          _ = (3072 / 189 : ℝ) * r ^ 3 := by dsimp [q]; ring
          _ ≤ 17 * r ^ 3 := by
              have : (3072 / 189 : ℝ) ≤ 17 := by norm_num
              exact mul_le_mul_of_nonneg_right this (by positivity)
      have hf_ub : (f ((r : ℂ) * u)).re ≤ 1 / (1 - r ^ 2) := by
        have hmem : (r : ℂ) * u ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hr0.le, hu, mul_one]
          linarith
        have hb := hf.hyperbolic_bound ((r : ℂ) * u) hmem
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, hu, mul_one] at hb
        have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith
        exact (le_div_iff₀' h1mr2).mpr
          ((mul_le_mul_of_nonneg_left (Complex.re_le_norm _) h1mr2.le).trans hb)
      have h1mr2_pos : 0 < 1 - r ^ 2 := by nlinarith
      have hcomb : dirRealCoeff f u 2 * r ^ 2 ≤ (1 / (1 - r ^ 2) - 1) + 17 * r ^ 3 := by
        linarith
      have hsub1 : 1 / (1 - r ^ 2) - 1 = r ^ 2 / (1 - r ^ 2) := by
        field_simp [h1mr2_pos.ne']
        ring
      rw [hsub1] at hcomb
      have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr0
      have hdiv : (dirRealCoeff f u 2) * r ^ 2 ≤ (1 / (1 - r ^ 2) + 17 * r) * r ^ 2 := by
        calc dirRealCoeff f u 2 * r ^ 2 ≤ r ^ 2 / (1 - r ^ 2) + 17 * r ^ 3 := hcomb
          _ = (1 / (1 - r ^ 2) + 17 * r) * r ^ 2 := by ring
      exact le_of_mul_le_mul_right hdiv hr2_pos
    have htend : Tendsto (fun r : ℝ => 1 / (1 - r ^ 2) + 17 * r)
        (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds 1) := by
      have hcont : ContinuousAt (fun r : ℝ => 1 / (1 - r ^ 2) + 17 * r) 0 := by
        refine ContinuousAt.add ?_ (continuousAt_const.mul continuousAt_id)
        refine ContinuousAt.div continuousAt_const ?_ (by norm_num)
        exact continuousAt_const.sub (continuousAt_id.pow 2)
      have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      have hval : (1 : ℝ) / (1 - (0 : ℝ) ^ 2) + 17 * 0 = 1 := by norm_num
      rwa [hval] at ht
    have hev : ∀ᶠ r in nhdsWithin (0 : ℝ) (Ioi 0),
        dirRealCoeff f u 2 ≤ 1 / (1 - r ^ 2) + 17 * r := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with r hr
      exact h_for_r r hr
    exact ge_of_tendsto htend hev
  set a₂ := taylorCoeff f 2
  by_cases ha2 : a₂ = 0
  · simp [ha2]
  · have hpos : 0 < ‖a₂‖ := norm_pos_iff.mpr ha2
    let w : ℂ := ((‖a₂‖⁻¹ : ℝ) : ℂ) * star a₂
    have hw_norm : ‖w‖ = 1 := by
      change ‖((‖a₂‖⁻¹ : ℝ) : ℂ) * star a₂‖ = 1
      rw [norm_mul, Complex.norm_real, norm_star, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        inv_mul_cancel₀ hpos.ne']
    rcases exists_sq_eq_of_norm_eq_one hw_norm with ⟨u, hu_norm, hu_sq⟩
    have hre : dirRealCoeff f u 2 = ‖a₂‖ := by
      unfold dirRealCoeff
      change (a₂ * u ^ 2).re = ‖a₂‖
      rw [hu_sq]
      have hsq : a₂.re * a₂.re + a₂.im * a₂.im = ‖a₂‖ ^ 2 := by
        linarith [complex_norm_sq_eq a₂]
      change (a₂ * (((‖a₂‖⁻¹ : ℝ) : ℂ) * star a₂)).re = ‖a₂‖
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im, zero_mul, sub_zero, add_zero]
      calc a₂.re * (‖a₂‖⁻¹ * a₂.re) - a₂.im * (‖a₂‖⁻¹ * -a₂.im)
          = ‖a₂‖⁻¹ * (a₂.re * a₂.re + a₂.im * a₂.im) := by ring
        _ = ‖a₂‖⁻¹ * ‖a₂‖ ^ 2 := by rw [hsq]
        _ = ‖a₂‖ := by field_simp [hpos.ne']
    rw [← hre]
    exact hdir_le hu_norm

/-- Complex derivative of the Schwarz reflection `z ↦ star (h (star z))`. -/
lemma hasDerivAt_conj_conj {h : ℂ → ℂ} {d z : ℂ} (hd : HasDerivAt h d (star z)) :
    HasDerivAt (fun w : ℂ => star (h (star w))) (star d) z := by
  rw [hasDerivAt_iff_tendsto] at hd ⊢
  have hcont : ContinuousAt (star : ℂ → ℂ) z := Complex.continuous_conj.continuousAt
  have hcomp : Tendsto
      ((fun u : ℂ => ‖u - star z‖⁻¹ * ‖h u - h (star z) - (u - star z) • d‖) ∘ (star : ℂ → ℂ))
      (nhds z) (nhds 0) :=
    hd.comp hcont
  refine hcomp.congr fun w => ?_
  simp only [Function.comp_apply, smul_eq_mul]
  have h1 : ‖star w - star z‖ = ‖w - z‖ := by
    rw [← star_sub, norm_star]
  have h2 : ‖h (star w) - h (star z) - (star w - star z) * d‖ =
      ‖star (h (star w)) - star (h (star z)) - (w - z) * star d‖ := by
    have : star (h (star w) - h (star z) - (star w - star z) * d) =
        star (h (star w)) - star (h (star z)) - (w - z) * star d := by
      simp [star_mul, mul_comm]
    rw [← norm_star, this]
  rw [h1, h2]

lemma iteratedDeriv_rotate_on_ball {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    {u : ℂ} (hu : ‖u‖ = 1) :
    ∀ k : ℕ, DifferentiableOn ℂ (iteratedDeriv k f) (ball 0 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, iteratedDeriv k (fun w => f (u * w)) z =
        u ^ k * iteratedDeriv k f (u * z) := by
  intro k
  induction k with
  | zero =>
      refine ⟨hf, fun z _ => by simp⟩
  | succ k ih =>
      rcases ih with ⟨hdiff_k, heq_k⟩
      have hdiff_succ : DifferentiableOn ℂ (iteratedDeriv (k + 1) f) (ball 0 1) := by
        rw [iteratedDeriv_succ]
        exact (hdiff_k.analyticOnNhd isOpen_ball).deriv.differentiableOn
      refine ⟨hdiff_succ, fun z hz => ?_⟩
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      have huz : u * z ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball, dist_zero_right] at hz ⊢
        rw [norm_mul, hu, one_mul]
        exact hz
      have hev : iteratedDeriv k (fun w => f (u * w)) =ᶠ[nhds z]
          fun w => u ^ k * iteratedDeriv k f (u * w) := by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw
        exact heq_k w hw
      rw [hev.deriv_eq]
      have h1 : HasDerivAt (iteratedDeriv k f) (deriv (iteratedDeriv k f) (u * z)) (u * z) :=
        (hdiff_k.differentiableAt (isOpen_ball.mem_nhds huz)).hasDerivAt
      have h2 : HasDerivAt (fun w : ℂ => u * w) u z := by
        simpa using (hasDerivAt_id z).const_mul u
      have h3 := (h1.comp z h2).const_mul (u ^ k)
      change HasDerivAt (fun w => u ^ k * iteratedDeriv k f (u * w))
        (u ^ k * (deriv (iteratedDeriv k f) (u * z) * u)) z at h3
      rw [h3.deriv]
      ring

lemma taylorCoeff_rotate {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    {u : ℂ} (hu : ‖u‖ = 1) (k : ℕ) :
    taylorCoeff (fun w => f (u * w)) k = u ^ k * taylorCoeff f k := by
  unfold taylorCoeff
  rw [(iteratedDeriv_rotate_on_ball hf hu k).2 0 (mem_ball_self zero_lt_one), mul_zero]
  ring

lemma iteratedDeriv_conj_on_ball {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) :
    ∀ k : ℕ, DifferentiableOn ℂ (iteratedDeriv k f) (ball 0 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, iteratedDeriv k (fun w => star (f (star w))) z =
        star (iteratedDeriv k f (star z)) := by
  intro k
  induction k with
  | zero =>
      refine ⟨hf, fun z _ => by simp⟩
  | succ k ih =>
      rcases ih with ⟨hdiff_k, heq_k⟩
      have hdiff_succ : DifferentiableOn ℂ (iteratedDeriv (k + 1) f) (ball 0 1) := by
        rw [iteratedDeriv_succ]
        exact (hdiff_k.analyticOnNhd isOpen_ball).deriv.differentiableOn
      refine ⟨hdiff_succ, fun z hz => ?_⟩
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      have hsz : star z ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball, dist_zero_right] at hz ⊢
        rwa [norm_star]
      have hev : iteratedDeriv k (fun w => star (f (star w))) =ᶠ[nhds z]
          fun w => star (iteratedDeriv k f (star w)) := by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw
        exact heq_k w hw
      rw [hev.deriv_eq]
      have h1 : HasDerivAt (iteratedDeriv k f) (deriv (iteratedDeriv k f) (star z)) (star z) :=
        (hdiff_k.differentiableAt (isOpen_ball.mem_nhds hsz)).hasDerivAt
      exact (hasDerivAt_conj_conj h1).deriv

lemma taylorCoeff_conj {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) (k : ℕ) :
    taylorCoeff (fun w => star (f (star w))) k = star (taylorCoeff f k) := by
  unfold taylorCoeff
  rw [(iteratedDeriv_conj_on_ball hf k).2 0 (mem_ball_self zero_lt_one), star_zero, star_mul,
    star_inv₀, star_natCast]
  ring

/-- `IsNormalizedBlochDeriv` is invariant under Schwarz reflection `z ↦ star (f (star z))`. -/
theorem IsNormalizedBlochDeriv.conjSymm {f : ℂ → ℂ} (hf : IsNormalizedBlochDeriv f) :
    IsNormalizedBlochDeriv (fun z => star (f (star z))) where
  differentiableOn := by
    intro z hz
    have hsz : star z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball, dist_zero_right] at hz ⊢
      rwa [norm_star]
    have h1 := (hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hsz)).hasDerivAt
    exact (hasDerivAt_conj_conj h1).differentiableAt.differentiableWithinAt
  map_zero := by simp [hf.map_zero]
  hyperbolic_bound := by
    intro z hz
    have hsz : star z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball, dist_zero_right] at hz ⊢
      rwa [norm_star]
    have hb := hf.hyperbolic_bound (star z) hsz
    simpa [norm_star] using hb

private lemma schlicht_transfer_rotate {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (ball 0 1))
    {u : ℂ} (hu : ‖u‖ = 1) {B : ℝ}
    (h : ∃ S, IsOpen S ∧ S ⊆ ball 0 1 ∧
      ∃ x, (fun z => star u * G (u * z)) '' S = ball x B ∧
        InjOn (fun z => star u * G (u * z)) S) :
    ∃ S, IsOpen S ∧ S ⊆ ball 0 1 ∧ ∃ x, G '' S = ball x B ∧ InjOn G S := by
  rcases h with ⟨S, hSo, hSs, x, hGS, hGi⟩
  have huu : u * star u = 1 := by
    have : ((‖u‖ ^ 2 : ℝ) : ℂ) = u * star u := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      rfl
    rw [← this, hu]; norm_num
  have hsuu : star u * u = 1 := by rw [mul_comm]; exact huu
  let S' : Set ℂ := {w : ℂ | star u * w ∈ S}
  have hS'_open : IsOpen S' :=
    hSo.preimage (continuous_const.mul continuous_id)
  have hS'_sub : S' ⊆ ball (0 : ℂ) 1 := by
    intro w hw
    have hmem := hSs hw
    rw [mem_ball, dist_zero_right] at hmem ⊢
    rwa [norm_mul, norm_star, hu, one_mul] at hmem
  have hG_inj : InjOn G S' := by
    intro w₁ hw₁ w₂ hw₂ hEq
    have h1 : star u * G (u * (star u * w₁)) = star u * G (u * (star u * w₂)) := by
      rw [← mul_assoc, ← mul_assoc, huu, one_mul, one_mul, hEq]
    have h2 := hGi hw₁ hw₂ h1
    calc w₁ = u * (star u * w₁) := by rw [← mul_assoc, huu, one_mul]
      _ = u * (star u * w₂) := by rw [h2]
      _ = w₂ := by rw [← mul_assoc, huu, one_mul]
  have hGS' : G '' S' = ball (u * x) B := by
    ext y
    constructor
    · rintro ⟨w, hw, hw_eq⟩
      subst hw_eq
      have hmem : star u * G (u * (star u * w)) ∈ ball x B := by
        rw [← hGS]
        exact ⟨star u * w, hw, rfl⟩
      rw [← mul_assoc, huu, one_mul, mem_ball, dist_eq_norm] at hmem
      rw [mem_ball, dist_eq_norm]
      have : G w - u * x = u * (star u * G w - x) := by
        rw [mul_sub, ← mul_assoc, huu, one_mul]
      rw [this, norm_mul, hu, one_mul]
      exact hmem
    · intro hy
      rw [mem_ball, dist_eq_norm] at hy
      have hy' : star u * y ∈ ball x B := by
        rw [mem_ball, dist_eq_norm]
        have : star u * y - x = star u * (y - u * x) := by
          rw [mul_sub, ← mul_assoc, hsuu, one_mul]
        rw [this, norm_mul, norm_star, hu, one_mul]
        exact hy
      rw [← hGS] at hy'
      rcases hy' with ⟨z, hzS, hGz⟩
      dsimp only at hGz
      refine ⟨u * z, ?_, ?_⟩
      · show star u * (u * z) ∈ S
        rwa [← mul_assoc, hsuu, one_mul]
      · calc G (u * z) = u * (star u * G (u * z)) := by rw [← mul_assoc, huu, one_mul]
          _ = u * (star u * y) := by rw [hGz]
          _ = y := by rw [← mul_assoc, huu, one_mul]
  let _ := hG
  exact ⟨S', hS'_open, hS'_sub, u * x, hGS', hG_inj⟩

private lemma schlicht_transfer_conj {G : ℂ → ℂ} {B : ℝ}
    (h : ∃ S, IsOpen S ∧ S ⊆ ball 0 1 ∧
      ∃ x, (fun z => star (G (star z))) '' S = ball x B ∧
        InjOn (fun z => star (G (star z))) S) :
    ∃ S, IsOpen S ∧ S ⊆ ball 0 1 ∧ ∃ x, G '' S = ball x B ∧ InjOn G S := by
  rcases h with ⟨S, hSo, hSs, x, hGS, hGi⟩
  let S' : Set ℂ := {w : ℂ | star w ∈ S}
  have hS'_open : IsOpen S' := hSo.preimage Complex.continuous_conj
  have hS'_sub : S' ⊆ ball (0 : ℂ) 1 := by
    intro w hw
    have hmem := hSs hw
    rw [mem_ball, dist_zero_right] at hmem ⊢
    rwa [norm_star] at hmem
  have hG_inj : InjOn G S' := by
    intro w₁ hw₁ w₂ hw₂ hEq
    have h1 : star (G (star (star w₁))) = star (G (star (star w₂))) := by
      simp [hEq]
    exact star_injective (hGi hw₁ hw₂ h1)
  have hGS' : G '' S' = ball (star x) B := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hmem : star (G (star (star w))) ∈ ball x B := by
        rw [← hGS]
        exact ⟨star w, hw, rfl⟩
      rw [star_star, mem_ball, dist_eq_norm] at hmem
      rw [mem_ball, dist_eq_norm, ← norm_star, star_sub, star_star]
      exact hmem
    · intro hy
      rw [mem_ball, dist_eq_norm] at hy
      have hy' : star y ∈ ball x B := by
        rw [mem_ball, dist_eq_norm]
        have : star y - x = star (y - star x) := by simp
        rw [this, norm_star]
        exact hy
      rw [← hGS] at hy'
      rcases hy' with ⟨z, hzS, hGz⟩
      refine ⟨star z, ?_, ?_⟩
      · show star (star z) ∈ S
        rwa [star_star]
      · exact star_injective (by simpa using hGz)
  exact ⟨S', hS'_open, hS'_sub, star x, hGS', hG_inj⟩

/-- **3D Symmetry-Normalized Bloch Reduction**: to prove `B ≤ blochConstant` (`0 < B`), it suffices
to consider normalized functions `G` on `ball 0 1` with `G 0 = 0`,
`IsNormalizedBlochDeriv (deriv G)`, $a_2(G') = -r_2$ for some $r_2 \in [0, 1]$, and
$a_3(G') = u_3 + i v_3$ for some $u_3 \ge 0, v_3 \ge 0$. -/
theorem le_blochConstant_of_symm_normalized {B : ℝ} (hB : 0 < B)
    (h : ∀ (G : ℂ → ℂ) (r₂ u₃ v₃ : ℝ),
      DifferentiableOn ℂ G (ball 0 1) → G 0 = 0 →
      IsNormalizedBlochDeriv (deriv G) →
      0 ≤ r₂ → r₂ ≤ 1 → 0 ≤ u₃ → 0 ≤ v₃ →
      taylorCoeff (deriv G) 2 = -(r₂ : ℂ) →
      taylorCoeff (deriv G) 3 = (u₃ : ℂ) + (v₃ : ℂ) * Complex.I →
      ∃ S, IsOpen S ∧ S ⊆ ball 0 1 ∧ ∃ x, G '' S = ball x B ∧ InjOn G S) :
    B ≤ blochConstant := by
  refine le_blochConstant_of_normalized hB ?_
  intro G₀ hG₀ hG₀0 hf₀
  have hrot_step : ∀ {G : ℂ → ℂ} {u : ℂ},
      DifferentiableOn ℂ G (ball 0 1) → G 0 = 0 → IsNormalizedBlochDeriv (deriv G) →
      ‖u‖ = 1 →
      DifferentiableOn ℂ (fun z => star u * G (u * z)) (ball 0 1) ∧
        (fun z => star u * G (u * z)) 0 = 0 ∧
        (∀ z ∈ ball (0 : ℂ) 1, deriv (fun w => star u * G (u * w)) z = deriv G (u * z)) ∧
        IsNormalizedBlochDeriv (deriv (fun z => star u * G (u * z))) := by
    intro G u hG hG0 hf hu
    have huu : star u * u = 1 := by
      have : ((‖u‖ ^ 2 : ℝ) : ℂ) = star u * u := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]; rfl
      rw [← this, hu]; norm_num
    have hd_eq : ∀ z ∈ ball (0 : ℂ) 1,
        HasDerivAt (fun w => star u * G (u * w)) (deriv G (u * z)) z := by
      intro z hz
      have huz : u * z ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball, dist_zero_right] at hz ⊢; rwa [norm_mul, hu, one_mul]
      have h1 := (hG.differentiableAt (isOpen_ball.mem_nhds huz)).hasDerivAt
      have h2 : HasDerivAt (fun w : ℂ => u * w) u z := by
        simpa using (hasDerivAt_id z).const_mul u
      have h3 := (h1.comp z h2).const_mul (star u)
      change HasDerivAt (fun w => star u * G (u * w)) (star u * (deriv G (u * z) * u)) z at h3
      have heq : star u * (deriv G (u * z) * u) = deriv G (u * z) := by
        calc star u * (deriv G (u * z) * u) = (star u * u) * deriv G (u * z) := by ring
          _ = deriv G (u * z) := by rw [huu, one_mul]
      rwa [heq] at h3
    have hGr_diff : DifferentiableOn ℂ (fun w => star u * G (u * w)) (ball 0 1) :=
      fun z hz => (hd_eq z hz).differentiableAt.differentiableWithinAt
    have hGr_deriv : ∀ z ∈ ball (0 : ℂ) 1,
        deriv (fun w => star u * G (u * w)) z = deriv G (u * z) :=
      fun z hz => (hd_eq z hz).deriv
    have hrot_norm : IsNormalizedBlochDeriv (deriv (fun w => star u * G (u * w))) := by
      have hf_rot := hf.rotate hu
      refine ⟨(hGr_diff.analyticOnNhd isOpen_ball).deriv.differentiableOn, ?_, ?_⟩
      · rw [hGr_deriv 0 (mem_ball_self zero_lt_one), mul_zero, hf.map_zero]
      · intro z hz
        rw [hGr_deriv z hz]
        exact hf_rot.hyperbolic_bound z hz
    exact ⟨hGr_diff, by simp [hG0], hGr_deriv, hrot_norm⟩
  have htaylor_eq_on_ball : ∀ {f₁ f₂ : ℂ → ℂ},
      (∀ z ∈ ball (0 : ℂ) 1, f₁ z = f₂ z) → ∀ k : ℕ, taylorCoeff f₁ k = taylorCoeff f₂ k := by
    intro f₁ f₂ heq k
    unfold taylorCoeff
    have hev : f₁ =ᶠ[nhds (0 : ℂ)] f₂ := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz
      exact heq z hz
    rw [hev.iteratedDeriv_eq k]
  have h_ex_u1 : ∃ u₁ : ℂ, ‖u₁‖ = 1 ∧
      u₁ ^ 2 * taylorCoeff (deriv G₀) 2 = -((‖taylorCoeff (deriv G₀) 2‖ : ℝ) : ℂ) := by
    set a₂ := taylorCoeff (deriv G₀) 2
    by_cases ha2 : a₂ = 0
    · exact ⟨1, norm_one, by simp [ha2]⟩
    · have hpos : 0 < ‖a₂‖ := norm_pos_iff.mpr ha2
      let w : ℂ := -(((‖a₂‖⁻¹ : ℝ) : ℂ) * star a₂)
      have hw_norm : ‖w‖ = 1 := by
        change ‖-(((‖a₂‖⁻¹ : ℝ) : ℂ) * star a₂)‖ = 1
        rw [norm_neg, norm_mul, Complex.norm_real, norm_star,
          Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
      rcases exists_sq_eq_of_norm_eq_one hw_norm with ⟨u₁, hu₁_norm, hu₁_sq⟩
      refine ⟨u₁, hu₁_norm, ?_⟩
      rw [hu₁_sq]
      dsimp [w]
      have hmul : star a₂ * a₂ = ((‖a₂‖ ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]; rfl
      have hneC : ((‖a₂‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      calc -(((‖a₂‖⁻¹ : ℝ) : ℂ) * star a₂) * a₂
          = -(((‖a₂‖⁻¹ : ℝ) : ℂ) * (star a₂ * a₂)) := by ring
        _ = -(((‖a₂‖⁻¹ : ℝ) : ℂ) * ((‖a₂‖ ^ 2 : ℝ) : ℂ)) := by rw [hmul]
        _ = -((‖a₂‖ : ℝ) : ℂ) := by push_cast; field_simp [hneC]
  rcases h_ex_u1 with ⟨u₁, hu₁_norm, hu₁_a2⟩
  let r₂ : ℝ := ‖taylorCoeff (deriv G₀) 2‖
  have hr₂_nonneg : 0 ≤ r₂ := norm_nonneg _
  have hr₂_le_one : r₂ ≤ 1 := norm_taylorCoeff_two_le_one hf₀
  set G₁ : ℂ → ℂ := fun z => star u₁ * G₀ (u₁ * z)
  have hstep1 := hrot_step hG₀ hG₀0 hf₀ hu₁_norm
  have hG₁ : DifferentiableOn ℂ G₁ (ball 0 1) := hstep1.1
  have hG₁0 : G₁ 0 = 0 := hstep1.2.1
  have hdG₁_eq : ∀ z ∈ ball (0 : ℂ) 1, deriv G₁ z = deriv G₀ (u₁ * z) := hstep1.2.2.1
  have hf₁ : IsNormalizedBlochDeriv (deriv G₁) := hstep1.2.2.2
  refine schlicht_transfer_rotate hG₀ hu₁_norm ?_
  have ha2_G1 : taylorCoeff (deriv G₁) 2 = -(r₂ : ℂ) := by
    rw [htaylor_eq_on_ball hdG₁_eq 2, taylorCoeff_rotate hf₀.differentiableOn hu₁_norm 2]
    exact hu₁_a2
  set a₃_1 : ℂ := taylorCoeff (deriv G₁) 3
  let u₂ : ℂ := if 0 ≤ a₃_1.re then 1 else -1
  have hu₂_norm : ‖u₂‖ = 1 := by
    dsimp [u₂]; split_ifs <;> simp
  have hu₂_sq : u₂ ^ 2 = 1 := by
    dsimp [u₂]; split_ifs <;> norm_num
  set G₂ : ℂ → ℂ := fun z => star u₂ * G₁ (u₂ * z)
  have hstep2 := hrot_step hG₁ hG₁0 hf₁ hu₂_norm
  have hG₂ : DifferentiableOn ℂ G₂ (ball 0 1) := hstep2.1
  have hG₂0 : G₂ 0 = 0 := hstep2.2.1
  have hdG₂_eq : ∀ z ∈ ball (0 : ℂ) 1, deriv G₂ z = deriv G₁ (u₂ * z) := hstep2.2.2.1
  have hf₂ : IsNormalizedBlochDeriv (deriv G₂) := hstep2.2.2.2
  refine schlicht_transfer_rotate hG₁ hu₂_norm ?_
  have ha2_G2 : taylorCoeff (deriv G₂) 2 = -(r₂ : ℂ) := by
    rw [htaylor_eq_on_ball hdG₂_eq 2, taylorCoeff_rotate hf₁.differentiableOn hu₂_norm 2,
      hu₂_sq, one_mul, ha2_G1]
  have ha3_G2_re : 0 ≤ (taylorCoeff (deriv G₂) 3).re := by
    rw [htaylor_eq_on_ball hdG₂_eq 3, taylorCoeff_rotate hf₁.differentiableOn hu₂_norm 3]
    change 0 ≤ ((if 0 ≤ a₃_1.re then (1 : ℂ) else -1) ^ 3 * a₃_1).re
    split_ifs with hre
    · simpa using hre
    · have hneg : ((-1 : ℂ) ^ 3 * a₃_1).re = -a₃_1.re := by
        have : (-1 : ℂ) ^ 3 = -1 := by norm_num
        rw [this, neg_one_mul, Complex.neg_re]
      linarith
  by_cases him : 0 ≤ (taylorCoeff (deriv G₂) 3).im
  · let u₃ : ℝ := (taylorCoeff (deriv G₂) 3).re
    let v₃ : ℝ := (taylorCoeff (deriv G₂) 3).im
    have ha3_eq : taylorCoeff (deriv G₂) 3 = (u₃ : ℂ) + (v₃ : ℂ) * Complex.I :=
      (Complex.re_add_im _).symm
    exact h G₂ r₂ u₃ v₃ hG₂ hG₂0 hf₂ hr₂_nonneg hr₂_le_one ha3_G2_re him ha2_G2 ha3_eq
  · refine schlicht_transfer_conj ?_
    set G₃ : ℂ → ℂ := fun z => star (G₂ (star z))
    have hdG₃_hasDeriv : ∀ z ∈ ball (0 : ℂ) 1,
        HasDerivAt G₃ (star (deriv G₂ (star z))) z := by
      intro z hz
      have hsz : star z ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball, dist_zero_right] at hz ⊢; rwa [norm_star]
      exact hasDerivAt_conj_conj ((hG₂.differentiableAt (isOpen_ball.mem_nhds hsz)).hasDerivAt)
    have hG₃_diff : DifferentiableOn ℂ G₃ (ball 0 1) :=
      fun z hz => (hdG₃_hasDeriv z hz).differentiableAt.differentiableWithinAt
    have hdG₃_eq : ∀ z ∈ ball (0 : ℂ) 1, deriv G₃ z = star (deriv G₂ (star z)) :=
      fun z hz => (hdG₃_hasDeriv z hz).deriv
    have hf₃ : IsNormalizedBlochDeriv (deriv G₃) := by
      have hconj := hf₂.conjSymm
      refine ⟨(hG₃_diff.analyticOnNhd isOpen_ball).deriv.differentiableOn, ?_, ?_⟩
      · rw [hdG₃_eq 0 (mem_ball_self zero_lt_one), star_zero, hf₂.map_zero, star_one]
      · intro z hz
        rw [hdG₃_eq z hz]
        exact hconj.hyperbolic_bound z hz
    have ha2_G3 : taylorCoeff (deriv G₃) 2 = -(r₂ : ℂ) := by
      rw [htaylor_eq_on_ball hdG₃_eq 2, taylorCoeff_conj hf₂.differentiableOn 2, ha2_G2,
        star_neg, Complex.star_def, Complex.conj_ofReal]
    have ha3_G3 : taylorCoeff (deriv G₃) 3 = star (taylorCoeff (deriv G₂) 3) := by
      rw [htaylor_eq_on_ball hdG₃_eq 3, taylorCoeff_conj hf₂.differentiableOn 3]
    let u₃ : ℝ := (taylorCoeff (deriv G₂) 3).re
    let v₃ : ℝ := -(taylorCoeff (deriv G₂) 3).im
    have hv₃_nonneg : 0 ≤ v₃ := by dsimp [v₃]; linarith
    have ha3_eq : taylorCoeff (deriv G₃) 3 = (u₃ : ℂ) + (v₃ : ℂ) * Complex.I := by
      rw [ha3_G3]
      apply Complex.ext <;> simp [u₃, v₃]
    have hG₃0 : G₃ 0 = 0 := by
      change star (G₂ (star (0 : ℂ))) = 0
      rw [star_zero, hG₂0, star_zero]
    exact h G₃ r₂ u₃ v₃ hG₃_diff hG₃0 hf₃ hr₂_nonneg hr₂_le_one
      ha3_G2_re hv₃_nonneg ha2_G3 ha3_eq

end TruthMines.Results.BlochAndLandauConstants
