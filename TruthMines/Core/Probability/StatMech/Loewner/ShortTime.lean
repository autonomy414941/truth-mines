module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TruthMines.Core.Probability.StatMech.Loewner.AdditiveNoise
public import TruthMines.Core.Probability.StatMech.Loewner.SchrammLoewner

/-!
# Differential equations with additive Brownian noise for a short time

Let `Z` solve `Z_t = z + ∫₀ᵗ b (Z_s) ds + (B_t - B_0) v` for a Brownian motion `B` and a bounded
Lipschitz vector field `b`. Let `F` be of class `C³` with compact support, and let

`L F = ∂_b F + ½ ∂_v ∂_v F`

be the generator of the equation (`noiseGenerator`). Then for `h ≤ 1`

`E F (Z_h) ≤ F z + h (L F) z + C h^{3/2}`

with a constant `C` which does not depend on `z` (`exists_integral_noiseFlow_le`). The proof is a
Taylor expansion of `F`. It uses the moments of the increments of `B`, and no stochastic integral.

Reference: D. Revuz, M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Springer, 1999,
Section VII.1.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : E → E} {F : E → ℝ} {v z : E}
  {M : ℝ} {Λ : ℝ≥0}

/-! ## The generator and Taylor's formula -/

/-- The generator `L F = ∂_b F + ½ ∂_v ∂_v F` of the equation `dZ = b (Z) dt + v dB`. -/
noncomputable def noiseGenerator (b : E → E) (v : E) (F : E → ℝ) (z : E) : ℝ :=
  lineDeriv ℝ F z (b z) + 1 / 2 * lineDeriv ℝ (fun y ↦ lineDeriv ℝ F y v) z v

theorem noiseGenerator_eq (hF : ContDiff ℝ 3 F) :
    noiseGenerator b v F z =
      fderiv ℝ F z (b z) + 1 / 2 * fderiv ℝ (fun y ↦ fderiv ℝ F y v) z v := by
  have h1 : (fun y ↦ lineDeriv ℝ F y v) = fun y ↦ fderiv ℝ F y v :=
    funext fun y ↦ (hF.differentiable (by simp) y).lineDeriv_eq_fderiv
  have h2 : ContDiff ℝ 2 (fun y ↦ fderiv ℝ F y v) :=
    (hF.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  rw [noiseGenerator, h1, (hF.differentiable (by simp) z).lineDeriv_eq_fderiv,
    (h2.differentiable (by simp) z).lineDeriv_eq_fderiv]

/-- The generator, computed from derivatives along lines. -/
theorem noiseGenerator_eq_of_hasLineDerivAt {G : E → ℝ} {F₁ F₂ : ℝ}
    (h1 : HasLineDerivAt ℝ F F₁ z (b z)) (h2 : ∀ᶠ y in 𝓝 z, HasLineDerivAt ℝ F (G y) y v)
    (h3 : HasLineDerivAt ℝ G F₂ z v) : noiseGenerator b v F z = F₁ + 1 / 2 * F₂ := by
  have h4 : (fun y ↦ lineDeriv ℝ F y v) =ᶠ[𝓝 z] G := h2.mono fun y hy ↦ hy.lineDeriv
  rw [noiseGenerator, h1.lineDeriv, h4.lineDeriv_eq, h3.lineDeriv]

/-- The generator on the real line is `b F' + ½ v² F''`. -/
theorem noiseGenerator_real {b F F' : ℝ → ℝ} {v x F'' : ℝ} (h1 : ∀ᶠ y in 𝓝 x, HasDerivAt F (F' y) y)
    (h2 : HasDerivAt F' F'' x) :
    noiseGenerator b v F x = b x * F' x + v ^ 2 / 2 * F'' := by
  have key {f : ℝ → ℝ} {f' y : ℝ} (h : HasDerivAt f f' y) (w : ℝ) :
      HasLineDerivAt ℝ f (w * f') y w := by simpa using h.hasFDerivAt.hasLineDerivAt w
  rw [noiseGenerator_eq_of_hasLineDerivAt (key h1.self_of_nhds _) (h1.mono fun y hy ↦ key hy v)
    (key (h2.const_mul v) v)]
  ring

/-- Taylor's formula with a remainder which is uniform in the point. -/
theorem exists_taylor_le (hF : ContDiff ℝ 3 F) (hFc : HasCompactSupport F) (v : E) :
    ∃ C, 0 ≤ C ∧ ∀ (z d : E) (x : ℝ), F (z + d + x • v) ≤ F z + fderiv ℝ F z d +
      x * fderiv ℝ F z v + x ^ 2 * (1 / 2 * fderiv ℝ (fun y ↦ fderiv ℝ F y v) z v) +
      C * (‖d‖ ^ 2 + |x| * ‖d‖ + |x| ^ 3) := by
  have hF' : ContDiff ℝ 2 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  obtain ⟨C₁, hC₁⟩ := hF'.lipschitzWith_of_hasCompactSupport (hFc.fderiv ℝ) (by simp)
  have hG : ContDiff ℝ 2 fun y ↦ fderiv ℝ F y v := hF'.clm_apply contDiff_const
  have hGc : HasCompactSupport fun y ↦ fderiv ℝ F y v :=
    (hFc.fderiv ℝ).comp_left (g := fun A : E →L[ℝ] ℝ ↦ A v) (by simp)
  have hG' : ContDiff ℝ 1 (fderiv ℝ fun y ↦ fderiv ℝ F y v) := hG.fderiv_right (by norm_num)
  obtain ⟨C₂, hC₂⟩ := hG'.lipschitzWith_of_hasCompactSupport (hGc.fderiv ℝ) (by simp)
  -- the increment in the direction `d`
  have h1 (y d : E) : F (y + d) ≤ F y + fderiv ℝ F y d + C₁ * ‖d‖ ^ 2 := by
    have h := (convex_closedBall y ‖d‖).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := F) (f' := fderiv ℝ F) (φ := fderiv ℝ F y) (C := C₁ * ‖d‖) (x := y) (y := y + d)
      (fun x _ ↦ (hF.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt)
      (fun x hx ↦ (hC₁.norm_sub_le x y).trans (by
        gcongr; exact mem_closedBall_iff_norm.1 hx))
      (Metric.mem_closedBall_self (norm_nonneg d)) (by simp)
    rw [add_sub_cancel_left, Real.norm_eq_abs] at h
    nlinarith [(abs_le.1 h).2]
  -- the increment in the direction `v`
  have h2 (z : E) (x : ℝ) : F (z + x • v) ≤ F z + x * fderiv ℝ F z v +
      x ^ 2 * (1 / 2 * fderiv ℝ (fun y ↦ fderiv ℝ F y v) z v) + C₂ * ‖v‖ ^ 2 * |x| ^ 3 := by
    have hline (s : ℝ) : HasDerivAt (fun s : ℝ ↦ z + s • v) v s := by
      simpa using ((hasDerivAt_id s).smul_const v).const_add z
    set c := fderiv ℝ (fun y ↦ fderiv ℝ F y v) z v with hc
    -- the first derivative
    have h3 (s : ℝ) : ‖fderiv ℝ F (z + s • v) v - fderiv ℝ F z v - s * c‖ ≤
        C₂ * ‖v‖ ^ 2 * |s| * |s| := by
      have h := (convex_closedBall (0 : ℝ) |s|).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun r ↦ fderiv ℝ F (z + r • v) v - r * c)
        (f' := fun r ↦ fderiv ℝ (fun y ↦ fderiv ℝ F y v) (z + r • v) v - c)
        (C := C₂ * ‖v‖ ^ 2 * |s|) (x := 0) (y := s)
        (fun r _ ↦ (((hG.differentiable (by simp) (z + r • v)).hasFDerivAt.comp_hasDerivAt r
          (hline r)).sub (by simpa using (hasDerivAt_id r).mul_const c)).hasDerivWithinAt)
        (fun r hr ↦ by
          rw [hc, ← sub_apply]
          refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
          have h4 := hC₂.norm_sub_le (z + r • v) z
          rw [add_sub_cancel_left, norm_smul] at h4
          have h5 : ‖r‖ ≤ |s| := by simpa using hr
          calc _ ≤ C₂ * (‖r‖ * ‖v‖) * ‖v‖ := by gcongr
            _ ≤ C₂ * (|s| * ‖v‖) * ‖v‖ := by gcongr
            _ = _ := by ring)
        (by simp) (by simp)
      simpa [sub_right_comm] using h
    have h := (convex_closedBall (0 : ℝ) |x|).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r ↦ F (z + r • v) - r * fderiv ℝ F z v - r ^ 2 * (1 / 2 * c))
      (f' := fun r ↦ fderiv ℝ F (z + r • v) v - fderiv ℝ F z v - r * c)
      (C := C₂ * ‖v‖ ^ 2 * |x| * |x|) (x := 0) (y := x)
      (fun r _ ↦ by
        refine HasDerivAt.hasDerivWithinAt ?_
        refine (((hF.differentiable (by simp) (z + r • v)).hasFDerivAt.comp_hasDerivAt r
          (hline r)).sub (by simpa using (hasDerivAt_id r).mul_const _)).sub ?_
        refine (((hasDerivAt_id' r).pow 2).mul_const (1 / 2 * c)).congr_deriv ?_
        push_cast
        ring)
      (fun r hr ↦ (h3 r).trans (by
        have h5 : |r| ≤ |x| := by simpa using hr
        gcongr))
      (by simp) (by simp)
    simp only [zero_smul, add_zero, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Real.norm_eq_abs] at h
    have := (abs_le.1 h).2
    nlinarith [this]
  refine ⟨C₁ + C₁ * ‖v‖ + C₂ * ‖v‖ ^ 2, by positivity, fun z d x ↦ ?_⟩
  have h3 : fderiv ℝ F (z + x • v) d ≤ fderiv ℝ F z d + C₁ * ‖v‖ * (|x| * ‖d‖) := by
    have h4 := (ContinuousLinearMap.le_opNorm (fderiv ℝ F (z + x • v) - fderiv ℝ F z) d)
    have h5 := hC₁.norm_sub_le (z + x • v) z
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at h5
    rw [sub_apply, Real.norm_eq_abs] at h4
    have h6 : ‖fderiv ℝ F (z + x • v) - fderiv ℝ F z‖ * ‖d‖ ≤ C₁ * (|x| * ‖v‖) * ‖d‖ := by gcongr
    nlinarith [(abs_le.1 (h4.trans h6)).2]
  have h4 := h1 (z + x • v) d
  have h5 := h2 z x
  rw [show z + d + x • v = z + x • v + d by abel]
  have h6 : 0 ≤ (C₁ : ℝ) * (|x| * ‖d‖) := by positivity
  have h7 : 0 ≤ (C₁ : ℝ) * |x| ^ 3 := by positivity
  have h8 : 0 ≤ C₁ * ‖v‖ * ‖d‖ ^ 2 := by positivity
  have h9 : 0 ≤ C₁ * ‖v‖ * |x| ^ 3 := by positivity
  have h10 : 0 ≤ C₂ * ‖v‖ ^ 2 * ‖d‖ ^ 2 := by positivity
  have h11 : 0 ≤ C₂ * ‖v‖ ^ 2 * (|x| * ‖d‖) := by positivity
  linarith

/-! ## Increments of Brownian motion -/

/-- The increments of Brownian motion are centred Gaussian with variance `s`. -/
theorem hasLaw_wienerMeasure_sub (s : ℝ≥0) :
    HasLaw (fun B : C(ℝ≥0, ℝ) ↦ B s - B 0) ((gaussianReal 0 1).map (√(s : ℝ) * ·))
      wienerMeasure := by
  have h := isBrownianReal_wienerMeasure.toIsPreBrownianReal.hasLaw_sub s 0
  rw [gaussianReal_map_const_mul]
  convert h using 2
  · simp
  · ext
    simp [Real.sq_sqrt]

theorem integral_wienerMeasure_sub (φ : ℝ → ℝ) (hφ : Continuous φ) (s : ℝ≥0) :
    ∫ B, φ (B s - B 0) ∂wienerMeasure = ∫ x, φ (√(s : ℝ) * x) ∂gaussianReal 0 1 := by
  have h := (hasLaw_wienerMeasure_sub s).integral_comp (f := φ)
    hφ.aestronglyMeasurable
  rw [show (fun B : C(ℝ≥0, ℝ) ↦ φ (B s - B 0)) = φ ∘ fun B : C(ℝ≥0, ℝ) ↦ B s - B 0 from rfl, h,
    integral_map (by fun_prop) hφ.aestronglyMeasurable]

theorem integrable_abs_pow_gaussianReal (n : ℕ) :
    Integrable (fun x : ℝ ↦ |x| ^ n) (gaussianReal 0 1) := by
  simpa using (memLp_id_gaussianReal (μ := 0) (v := 1) (n : ℝ≥0)).integrable_norm_pow'

theorem integrable_abs_sub_pow_wienerMeasure (n : ℕ) (s : ℝ≥0) :
    Integrable (fun B : C(ℝ≥0, ℝ) ↦ |B s - B 0| ^ n) wienerMeasure := by
  have h1 : Integrable (fun x : ℝ ↦ |x| ^ n) ((gaussianReal 0 1).map (√(s : ℝ) * ·)) := by
    rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    simpa [Function.comp_def, abs_mul, mul_pow] using
      (integrable_abs_pow_gaussianReal n).const_mul (|√(s : ℝ)| ^ n)
  rw [← (hasLaw_wienerMeasure_sub s).map_eq] at h1
  exact h1.comp_measurable (by fun_prop)

theorem integral_abs_sub_pow_wienerMeasure (n : ℕ) (s : ℝ≥0) :
    ∫ B, |B s - B 0| ^ n ∂wienerMeasure = √(s : ℝ) ^ n * ∫ x, |x| ^ n ∂gaussianReal 0 1 := by
  rw [integral_wienerMeasure_sub (fun x ↦ |x| ^ n) (by fun_prop), ← integral_const_mul]
  simp [abs_mul, mul_pow, abs_of_nonneg (Real.sqrt_nonneg _)]

theorem integral_sub_wienerMeasure (s : ℝ≥0) : ∫ B, (B s - B 0) ∂wienerMeasure = 0 := by
  rw [integral_wienerMeasure_sub (fun x ↦ x) continuous_id, integral_const_mul]
  simp

theorem integral_sub_sq_wienerMeasure (s : ℝ≥0) :
    ∫ B, (B s - B 0) ^ 2 ∂wienerMeasure = s := by
  have h1 : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    have h := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral (by fun_prop)] at h
    simpa using h
  rw [integral_wienerMeasure_sub (fun x ↦ x ^ 2) (by fun_prop)]
  simp_rw [mul_pow]
  rw [integral_const_mul, h1, Real.sq_sqrt s.coe_nonneg, mul_one]

/-- The mean of the integral of `|B_s - B_0|` over `[0, h]` is of order `h^{3/2}`. -/
theorem integral_integral_abs_sub_le (h : ℝ≥0) :
    Integrable (fun B : C(ℝ≥0, ℝ) ↦ ∫ s in (0 : ℝ)..h, |drivingExt B s - B 0|) wienerMeasure ∧
      ∫ B, (∫ s in (0 : ℝ)..h, |drivingExt B s - B 0|) ∂wienerMeasure ≤
        h * √(h : ℝ) * ∫ x, |x| ∂gaussianReal 0 1 := by
  set c := ∫ x, |x| ∂gaussianReal 0 1 with hc
  have hc0 : 0 ≤ c := integral_nonneg fun x ↦ abs_nonneg x
  let f : ℝ × C(ℝ≥0, ℝ) → ℝ := fun p ↦ |drivingExt p.2 p.1 - p.2 0|
  have hf : Continuous f := by
    simp only [f, drivingExt]
    fun_prop
  have hint (s : ℝ) : ∫ B, f (s, B) ∂wienerMeasure = √(s.toNNReal : ℝ) * c := by
    simpa [f, drivingExt] using integral_abs_sub_pow_wienerMeasure 1 s.toNNReal
  have hi (s : ℝ) : Integrable (fun B ↦ f (s, B)) wienerMeasure := by
    simpa [f, drivingExt] using integrable_abs_sub_pow_wienerMeasure 1 s.toNNReal
  have hprod : Integrable f ((volume.restrict (Ioc (0 : ℝ) h)).prod wienerMeasure) := by
    rw [integrable_prod_iff hf.aestronglyMeasurable]
    refine ⟨ae_of_all _ hi, ?_⟩
    have h1 : (fun s ↦ ∫ B, ‖f (s, B)‖ ∂wienerMeasure) = fun s ↦ √(s.toNNReal : ℝ) * c := by
      ext s
      rw [← hint s]
      simp [f]
    rw [h1]
    have h2 : Continuous fun s : ℝ ↦ √(s.toNNReal : ℝ) * c := by fun_prop
    exact (h2.continuousOn.integrableOn_Icc (a := 0) (b := (h : ℝ))).mono_set Ioc_subset_Icc_self
  simp_rw [intervalIntegral.integral_of_le h.coe_nonneg]
  refine ⟨hprod.integral_prod_right, ?_⟩
  rw [← integral_integral_swap hprod]
  change ∫ s in Ioc (0 : ℝ) h, (∫ B, f (s, B) ∂wienerMeasure) ≤ _
  simp only [hint]
  have h1 : ∀ s ∈ Ioc (0 : ℝ) h, √(s.toNNReal : ℝ) * c ≤ √(h : ℝ) * c := fun s hs ↦ by
    rw [Real.coe_toNNReal s hs.1.le]
    gcongr
    exact hs.2
  have h2 : Continuous fun s : ℝ ↦ √(s.toNNReal : ℝ) * c := by fun_prop
  refine (setIntegral_mono_on ((h2.continuousOn.integrableOn_Icc (a := 0) (b := (h : ℝ))).mono_set
    Ioc_subset_Icc_self) ((continuousOn_const.integrableOn_Icc (a := 0) (b := (h : ℝ))).mono_set
    Ioc_subset_Icc_self) measurableSet_Ioc h1).trans ?_
  simp [mul_assoc]

/-! ## The short-time estimate -/

/-- For a short time `h`, the mean of `F (Z_h)` is at most `F z + h (L F) z + C h^{3/2}`, with a
constant which does not depend on the starting point `z`. -/
theorem exists_integral_noiseFlow_le [CompleteSpace E] (hb : LipschitzWith Λ b)
    (hM : ∀ x, ‖b x‖ ≤ M) (hF : ContDiff ℝ 3 F) (hFc : HasCompactSupport F) (v : E) :
    ∃ C, 0 ≤ C ∧ ∀ (z : E) (h : ℝ≥0), h ≤ 1 →
      ∫ B, F (noiseFlow b (noise v B) z h) ∂wienerMeasure ≤
        F z + h * noiseGenerator b v F z + C * (h * √(h : ℝ)) := by
  obtain ⟨C₀, hC₀, hT⟩ := exists_taylor_le hF hFc v
  obtain ⟨C₁, hC₁⟩ := hF.lipschitzWith_of_hasCompactSupport hFc (by simp)
  have hD (z : E) : ‖fderiv ℝ F z‖ ≤ C₁ := norm_fderiv_le_of_lipschitz ℝ hC₁
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set c₁ := ∫ x, |x| ∂gaussianReal 0 1 with hc₁
  set c₃ := ∫ x, |x| ^ 3 ∂gaussianReal 0 1 with hc₃
  have hc₁0 : 0 ≤ c₁ := integral_nonneg fun x ↦ abs_nonneg x
  have hc₃0 : 0 ≤ c₃ := integral_nonneg fun x ↦ by positivity
  refine ⟨C₁ * Λ * (M + ‖v‖ * c₁) + C₀ * (M ^ 2 + M * c₁ + c₃), by positivity, fun z h hh ↦ ?_⟩
  have hh1 : (h : ℝ) ≤ 1 := by exact_mod_cast hh
  have hh2 : (h : ℝ) ^ 2 ≤ h * √(h : ℝ) := by
    have h1 : √(h : ℝ) ≤ 1 := Real.sqrt_le_one.2 hh1
    calc (h : ℝ) ^ 2 = h * (√(h : ℝ) * √(h : ℝ)) := by
          rw [Real.mul_self_sqrt h.coe_nonneg, sq]
      _ ≤ h * (√(h : ℝ) * 1) := by gcongr
      _ = _ := by rw [mul_one]
  obtain ⟨hJi, hJ⟩ := integral_integral_abs_sub_le h
  set J : C(ℝ≥0, ℝ) → ℝ := fun B ↦ ∫ s in (0 : ℝ)..h, |drivingExt B s - B 0| with hJdef
  set p := fderiv ℝ F z (b z) with hp
  set a := fderiv ℝ F z v with ha
  set q := 1 / 2 * fderiv ℝ (fun y ↦ fderiv ℝ F y v) z v with hq
  -- the bound for a fixed path
  let G : C(ℝ≥0, ℝ) → ℝ := fun B ↦ F z + h * p + C₁ * (Λ * (M * h ^ 2 + ‖v‖ * J B)) +
    (B h - B 0) * a + (B h - B 0) ^ 2 * q +
      C₀ * ((M * h) ^ 2 + |B h - B 0| * (M * h) + |B h - B 0| ^ 3)
  have hpath (B : C(ℝ≥0, ℝ)) : F (noiseFlow b (noise v B) z h) ≤ G B := by
    have hZ := isNoiseSolution_noiseFlow hb hM (continuous_noise v B) h z
    set Z := noiseFlow b (noise v B) z
    have h0 : (0 : ℝ) ∈ Icc 0 (h : ℝ) := ⟨le_rfl, h.coe_nonneg⟩
    have hhm : (h : ℝ) ∈ Icc 0 (h : ℝ) := ⟨h.coe_nonneg, le_rfl⟩
    set d := ∫ s in (0 : ℝ)..h, b (Z s) with hd
    have hdn {s : ℝ} (hs : s ∈ Icc 0 (h : ℝ)) : ‖∫ r in (0 : ℝ)..s, b (Z r)‖ ≤ M * s := by
      simpa [abs_of_nonneg hs.1] using
        intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s) (C := M)
          (f := fun r ↦ b (Z r)) fun r _ ↦ hM _
    have hds : ‖d - (h : ℝ) • b z‖ ≤ Λ * (M * h ^ 2 + ‖v‖ * J B) := by
      have h1 : d - (h : ℝ) • b z = ∫ s in (0 : ℝ)..h, (b (Z s) - b z) := by
        rw [intervalIntegral.integral_sub (hZ.intervalIntegrable hb.continuous h0 hhm)
          (by simp)]
        simp [hd]
      have h2 : Continuous fun s ↦ |drivingExt B s - B 0| :=
        ((continuous_drivingExt B).sub continuous_const).abs
      have h3 : ∫ s in (0 : ℝ)..h, Λ * (M * h + ‖v‖ * |drivingExt B s - B 0|) =
          Λ * (M * h ^ 2 + ‖v‖ * J B) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (by simp)
          ((h2.intervalIntegrable _ _).const_mul _), intervalIntegral.integral_const_mul]
        simp only [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, sub_zero,
          smul_eq_mul, hJdef]
        ring
      rw [h1, ← h3]
      refine intervalIntegral.norm_integral_le_of_norm_le h.coe_nonneg
        (ae_of_all _ fun s hs ↦ ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)
      have hs' : s ∈ Icc 0 (h : ℝ) := ⟨hs.1.le, hs.2⟩
      refine (hb.norm_sub_le _ _).trans ?_
      gcongr
      rw [hZ.eq_add s hs', show z + (∫ r in (0 : ℝ)..s, b (Z r)) + noise v B s - z =
        (∫ r in (0 : ℝ)..s, b (Z r)) + noise v B s by abel]
      refine (norm_add_le _ _).trans ?_
      gcongr
      · refine (hdn hs').trans ?_
        gcongr
        exact hs.2
      · rw [noise, norm_smul, Real.norm_eq_abs, mul_comm]
    have h1 : Z h = z + d + (B h - B 0) • v := by
      rw [hZ.eq_add h hhm, noise_coe]
    have h2 : fderiv ℝ F z d ≤ h * p + C₁ * (Λ * (M * h ^ 2 + ‖v‖ * J B)) := by
      have h3 : fderiv ℝ F z d = h * p + fderiv ℝ F z (d - (h : ℝ) • b z) := by
        rw [map_sub, map_smul, smul_eq_mul]
        ring
      rw [h3]
      gcongr
      refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ F z).le_opNorm _).trans (mul_le_mul (hD z) hds (norm_nonneg _) C₁.2)
    have h3 : ‖d‖ ≤ M * h := hdn hhm
    rw [h1]
    refine (hT z d (B h - B 0)).trans ?_
    simp only [G]
    rw [← ha, ← hq]
    have h4 : C₀ * (‖d‖ ^ 2 + |B h - B 0| * ‖d‖ + |B h - B 0| ^ 3) ≤
        C₀ * ((M * h) ^ 2 + |B h - B 0| * (M * h) + |B h - B 0| ^ 3) := by gcongr
    linarith
  -- the mean of the bound
  have hi1 : Integrable (fun B : C(ℝ≥0, ℝ) ↦ B h - B 0) wienerMeasure := by
    have h1 := integrable_abs_sub_pow_wienerMeasure 1 h
    simp only [pow_one] at h1
    exact (integrable_norm_iff (Continuous.aestronglyMeasurable (by fun_prop))).1 h1
  have hi1' : Integrable (fun B : C(ℝ≥0, ℝ) ↦ |B h - B 0|) wienerMeasure := hi1.abs
  have hi2 : Integrable (fun B : C(ℝ≥0, ℝ) ↦ (B h - B 0) ^ 2) wienerMeasure := by
    simpa using integrable_abs_sub_pow_wienerMeasure 2 h
  have hi3 := integrable_abs_sub_pow_wienerMeasure 3 h
  have hG : Integrable G wienerMeasure := by
    refine ((((integrable_const _).add ?_).add (hi1.mul_const a)).add (hi2.mul_const q)).add ?_
    · exact (((integrable_const _).add (hJi.const_mul _)).const_mul _).const_mul _
    · exact (((integrable_const _).add (hi1'.mul_const _)).add hi3).const_mul _
  have hGint : ∫ B, G B ∂wienerMeasure = F z + h * p +
      C₁ * (Λ * (M * h ^ 2 + ‖v‖ * ∫ B, J B ∂wienerMeasure)) + h * q +
        C₀ * ((M * h) ^ 2 + √(h : ℝ) * c₁ * (M * h) + √(h : ℝ) ^ 3 * c₃) := by
    have e1 : ∫ B, (B h - B 0) ∂wienerMeasure = 0 := integral_sub_wienerMeasure h
    have e2 := integral_sub_sq_wienerMeasure h
    have e3 := integral_abs_sub_pow_wienerMeasure 3 h
    have e4 := integral_abs_sub_pow_wienerMeasure 1 h
    simp only [pow_one] at e4
    let T₁ : C(ℝ≥0, ℝ) → ℝ := fun B ↦ C₁ * (Λ * (M * h ^ 2 + ‖v‖ * J B))
    let T₂ : C(ℝ≥0, ℝ) → ℝ := fun B ↦ (M * h) ^ 2 + |B h - B 0| * (M * h)
    let T₃ : C(ℝ≥0, ℝ) → ℝ := fun B ↦ C₀ * (T₂ B + |B h - B 0| ^ 3)
    have i1 : Integrable T₁ wienerMeasure :=
      (((integrable_const _).add (hJi.const_mul _)).const_mul _).const_mul _
    have i2 : Integrable T₂ wienerMeasure := (integrable_const _).add (hi1'.mul_const _)
    have i3 : Integrable T₃ wienerMeasure := (i2.add hi3).const_mul _
    have j1 : Integrable (fun B ↦ F z + h * p + T₁ B) wienerMeasure := (integrable_const _).add i1
    have j2 : Integrable (fun B ↦ F z + h * p + T₁ B + (B h - B 0) * a) wienerMeasure :=
      j1.add (hi1.mul_const a)
    have j3 : Integrable (fun B ↦ F z + h * p + T₁ B + (B h - B 0) * a + (B h - B 0) ^ 2 * q)
      wienerMeasure := j2.add (hi2.mul_const q)
    have k1 : ∫ B, T₁ B ∂wienerMeasure =
        C₁ * (Λ * (M * h ^ 2 + ‖v‖ * ∫ B, J B ∂wienerMeasure)) := by
      simp only [T₁]
      rw [integral_const_mul, integral_const_mul,
        integral_add (integrable_const _) (hJi.const_mul _), integral_const_mul ‖v‖ J]
      simp
    have k2 : ∫ B, T₂ B ∂wienerMeasure = (M * h) ^ 2 + √(h : ℝ) * c₁ * (M * h) := by
      simp only [T₂]
      rw [integral_add (integrable_const _) (hi1'.mul_const _), integral_mul_const, e4]
      simp [hc₁]
    have k3 : ∫ B, T₃ B ∂wienerMeasure =
        C₀ * ((M * h) ^ 2 + √(h : ℝ) * c₁ * (M * h) + √(h : ℝ) ^ 3 * c₃) := by
      simp only [T₃]
      rw [integral_const_mul, integral_add i2 hi3, k2, e3]
    calc ∫ B, G B ∂wienerMeasure =
        ∫ B, (F z + h * p + T₁ B + (B h - B 0) * a + (B h - B 0) ^ 2 * q + T₃ B)
          ∂wienerMeasure := rfl
      _ = _ := by
        rw [integral_add j3 i3, integral_add j2 (hi2.mul_const q),
          integral_add j1 (hi1.mul_const a), integral_add (integrable_const _) i1,
          integral_mul_const, integral_mul_const, e1, e2, k1, k3]
        simp
  have hZi : Integrable (fun B ↦ F (noiseFlow b (noise v B) z h)) wienerMeasure := by
    obtain ⟨R, hR⟩ := hFc.exists_bound_of_continuous hF.continuous
    refine Integrable.of_bound (C := R) (Continuous.aestronglyMeasurable ?_)
      (ae_of_all _ fun B ↦ hR _)
    exact hF.continuous.comp ((continuous_noiseFlow hb hM v h).comp (by fun_prop :
      Continuous fun B : C(ℝ≥0, ℝ) ↦ (B, z)))
  refine (integral_mono hZi hG hpath).trans ?_
  rw [hGint, noiseGenerator_eq hF, ← hp, ← hq]
  have h3 : √(h : ℝ) ^ 3 = h * √(h : ℝ) := by
    rw [pow_succ, Real.sq_sqrt h.coe_nonneg]
  rw [h3]
  have hs0 := Real.sqrt_nonneg (h : ℝ)
  have h4 : C₁ * (Λ * (M * h ^ 2 + ‖v‖ * ∫ B, J B ∂wienerMeasure)) ≤
      C₁ * (Λ * (M * (h * √(h : ℝ)) + ‖v‖ * (h * √(h : ℝ) * c₁))) := by gcongr
  have h5 : C₀ * ((M * h) ^ 2 + √(h : ℝ) * c₁ * (M * h) + h * √(h : ℝ) * c₃) ≤
      C₀ * (M ^ 2 * (h * √(h : ℝ)) + √(h : ℝ) * c₁ * (M * h) + h * √(h : ℝ) * c₃) := by
    rw [mul_pow]
    gcongr
  linarith

end TruthMines.Core.Probability.StatMech
