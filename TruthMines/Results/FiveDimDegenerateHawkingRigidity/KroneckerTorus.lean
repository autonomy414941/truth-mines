/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.DiophantineSubsequence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2-Torus Kronecker Density and Liouville-Safe 2D Parseval Frequency Split

Provides two foundational `T² = (ℝ / 2πℤ)²` tools for 5D smooth (`C^∞`) degenerate Hawking rigidity:

1. **Kronecker `T²` Density (`constant_on_torus2_of_orbit_const`)**:
   when `Ω₁ ≠ 0` and `Irrational (Ω₂ / Ω₁)`, every continuous `(2π, 2π)`-periodic function
   `f : ℝ → ℝ → ℝ` constant along the single line `τ ↦ (τ Ω₁, τ Ω₂)` is constant on all of `ℝ × ℝ`.
   This promotes `ℒ_{Ω₁ Z₁ + Ω₂ Z₂} g = 0` to full `T²` Killing symmetry `ℒ_{Z₁} g = ℒ_{Z₂} g = 0`.
2. **2D Iterated Fourier Parseval & Liouville-Safe Carleman Frequency Split
   (`torus2_carleman_frequency_split`)**:
   combines iterated 1D `fourierCoeffOn` Parseval on `[0, 2π]²` with
   `exists_subsequence_carleman_parameter_5d` so that at record-jump parameters `(Q, τ)`, every
   zero-mean `C¹` `(2π, 2π)`-periodic profile `v` satisfies the real physical-space inequality
   `C_err τ² ∬ v² ≤ (τ / s²) ∬ (Ω₁ v₁ + Ω₂ v₂)² + τ³ √s ∬ v² + (2 C_err / M_high) ∬ (v₁² + v₂²)`
   without introducing Fourier truncation commutators into the variable-coefficient wave PDE.
-/

@[expose] public section

noncomputable section

open Complex Filter intervalIntegral MeasureTheory Real Set
open scoped Interval Real Topology

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

/-! ### 1. Kronecker Density of `τ ↦ (τ Ω₁, τ Ω₂) mod (2π, 2π)` -/

theorem periodic_two_pi_int_shift {g : ℝ → ℝ}
    (hper : ∀ x : ℝ, g (x + 2 * Real.pi) = g x) (x : ℝ) (m : ℤ) :
    g (x + 2 * Real.pi * (m : ℝ)) = g x := by
  have hp : Function.Periodic g (2 * Real.pi) := hper
  simpa [mul_comm (2 * Real.pi)] using hp.int_mul m x

/-- **Kronecker 2-Torus Density**: if `Ω₁ ≠ 0` and `Irrational (Ω₂ / Ω₁)`, the single orbit
`τ ↦ (τ Ω₁, τ Ω₂)` modulo `2πℤ × 2πℤ` comes arbitrarily close to every `(θ₁, θ₂) ∈ ℝ × ℝ`. -/
theorem exists_orbit_approx_torus2 {Ω₁ Ω₂ : ℝ} (hΩ₁ : Ω₁ ≠ 0) (hIrr : Irrational (Ω₂ / Ω₁))
    (θ₁ θ₂ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (τ : ℝ) (m j : ℤ),
      τ * Ω₁ - 2 * Real.pi * (m : ℝ) = θ₁ ∧
      |(τ * Ω₂ - 2 * Real.pi * (j : ℝ)) - θ₂| < ε := by
  set ξ : ℝ := Ω₂ / Ω₁
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * Real.pi / ε)
  have hN2_pos : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  have hdir := minDistSucc_le_dirichlet ξ N
  obtain ⟨k, hk1, _, hkeq⟩ := exists_attains_minDistSucc ξ N
  have hdist_pos : 0 < distInt ξ k := distInt_pos hIrr hk1
  have hdist_lt : distInt ξ k < ε / (2 * Real.pi) := by
    have h1 : 1 / ((N : ℝ) + 2) < ε / (2 * Real.pi) := by
      rw [div_lt_div_iff₀ hN2_pos h2pi]
      have hN' : 2 * Real.pi < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
      linarith
    exact (hkeq ▸ hdir).trans_lt h1
  set p₀ : ℤ := round ((k : ℝ) * ξ)
  set step : ℝ := (k : ℝ) * ξ - (p₀ : ℝ)
  have hstep_abs : |step| = distInt ξ k := rfl
  have hstep_ne : step ≠ 0 := abs_pos.mp (hstep_abs.symm ▸ hdist_pos)
  set t₀ : ℝ := θ₁ / Ω₁
  set Δ : ℝ := (θ₂ - t₀ * Ω₂) / (2 * Real.pi)
  set r : ℤ := round (Δ / step)
  let m : ℤ := r * (k : ℤ)
  let j : ℤ := r * p₀
  let τ : ℝ := t₀ + (2 * Real.pi * (m : ℝ)) / Ω₁
  refine ⟨τ, m, j, ?_, ?_⟩
  · dsimp [τ, t₀]
    field_simp [hΩ₁]
    ring
  · have hdiff :
        (τ * Ω₂ - 2 * Real.pi * (j : ℝ)) - θ₂ =
          2 * Real.pi * ((r : ℝ) * step - Δ) := by
      dsimp [τ, t₀, Δ, m, j, step, ξ]
      push_cast
      field_simp [hΩ₁, h2pi.ne']
      ring
    rw [hdiff, abs_mul, abs_of_pos h2pi]
    have hround_half : |Δ / step - (r : ℝ)| ≤ (1 / 2 : ℝ) := abs_sub_round (Δ / step)
    have hr_diff : |(r : ℝ) * step - Δ| ≤ |step| * (1 / 2 : ℝ) := by
      have hrew : (r : ℝ) * step - Δ = -step * (Δ / step - (r : ℝ)) := by
        field_simp [hstep_ne]; ring
      rw [hrew, abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_left hround_half (abs_nonneg step)
    have hlt_step : |step| * (1 / 2 : ℝ) < ε / (2 * Real.pi) := by
      rw [hstep_abs]
      linarith
    have hmul := mul_lt_mul_of_pos_left (hr_diff.trans_lt hlt_step) h2pi
    simpa [mul_div_cancel₀ _ h2pi.ne'] using hmul

/-- Any continuous `(2π, 2π)`-periodic function `f : ℝ → ℝ → ℝ` constant along the single
irrational-slope line `τ ↦ (τ Ω₁, τ Ω₂)` is constant everywhere on `ℝ × ℝ`. -/
theorem constant_on_torus2_of_orbit_const {Ω₁ Ω₂ : ℝ}
    (hΩ₁ : Ω₁ ≠ 0) (hIrr : Irrational (Ω₂ / Ω₁))
    {f : ℝ → ℝ → ℝ}
    (hcont : Continuous (Function.uncurry f))
    (hper1 : ∀ x y : ℝ, f (x + 2 * Real.pi) y = f x y)
    (hper2 : ∀ x y : ℝ, f x (y + 2 * Real.pi) = f x y)
    (horb : ∀ τ : ℝ, f (τ * Ω₁) (τ * Ω₂) = f 0 0) :
    ∀ θ₁ θ₂ : ℝ, f θ₁ θ₂ = f 0 0 := by
  intro θ₁ θ₂
  by_contra hne
  set δ₀ : ℝ := |f θ₁ θ₂ - f 0 0|
  have hδ0 : 0 < δ₀ := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hc_y : ContinuousAt (fun y : ℝ => f θ₁ y) θ₂ :=
    (hcont.comp (continuous_const.prodMk continuous_id)).continuousAt
  rw [Metric.continuousAt_iff] at hc_y
  obtain ⟨ε, hε_pos, hε_ball⟩ := hc_y δ₀ hδ0
  obtain ⟨τ, m, j, h1, h2⟩ := exists_orbit_approx_torus2 hΩ₁ hIrr θ₁ θ₂ hε_pos
  have hval : f θ₁ (τ * Ω₂ - 2 * Real.pi * (j : ℝ)) = f 0 0 := by
    have hp1 : f (θ₁ + 2 * Real.pi * (m : ℝ)) (τ * Ω₂ - 2 * Real.pi * (j : ℝ)) =
        f θ₁ (τ * Ω₂ - 2 * Real.pi * (j : ℝ)) :=
      periodic_two_pi_int_shift
        (g := fun x => f x (τ * Ω₂ - 2 * Real.pi * (j : ℝ))) (fun x => hper1 x _) θ₁ m
    have hp2 : f (τ * Ω₁) (τ * Ω₂ - 2 * Real.pi * (j : ℝ) + 2 * Real.pi * (j : ℝ)) =
        f (τ * Ω₁) (τ * Ω₂ - 2 * Real.pi * (j : ℝ)) :=
      periodic_two_pi_int_shift
        (g := fun y => f (τ * Ω₁) y) (fun y => hper2 (τ * Ω₁) y) _ j
    have hx_eq : θ₁ + 2 * Real.pi * (m : ℝ) = τ * Ω₁ := by linarith
    calc
      f θ₁ (τ * Ω₂ - 2 * Real.pi * (j : ℝ))
          = f (θ₁ + 2 * Real.pi * (m : ℝ)) (τ * Ω₂ - 2 * Real.pi * (j : ℝ)) := hp1.symm
      _ = f (τ * Ω₁) (τ * Ω₂ - 2 * Real.pi * (j : ℝ)) := by rw [hx_eq]
      _ = f (τ * Ω₁) (τ * Ω₂) := by simpa using hp2.symm
      _ = f 0 0 := horb τ
  have hdist_lt : dist (f θ₁ (τ * Ω₂ - 2 * Real.pi * (j : ℝ))) (f θ₁ θ₂) < δ₀ := by
    apply hε_ball
    rw [Real.dist_eq]
    convert h2 using 2
  rw [hval, Real.dist_eq, abs_sub_comm] at hdist_lt
  exact lt_irrefl δ₀ hdist_lt

/-! ### 2. Iterated 2D Fourier Coefficients on `[0, 2π]²`, Parseval, and Frequency Split -/

lemma hasDerivAt_parametric_int_complex {F F' : ℝ → ℝ → ℂ}
    (hF : Continuous (Function.uncurry F))
    (hF' : Continuous (Function.uncurry F'))
    (hderiv : ∀ x t : ℝ, HasDerivAt (fun z => F z t) (F' x t) x)
    (b₁ b₂ x₀ : ℝ) :
    HasDerivAt (fun x => ∫ t in b₁..b₂, F x t) (∫ t in b₁..b₂, F' x₀ t) x₀ := by
  let K : Set (ℝ × ℝ) := Metric.closedBall x₀ 1 ×ˢ Set.uIcc b₁ b₂
  have hK : IsCompact K := (isCompact_closedBall x₀ 1).prod isCompact_uIcc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hF'.continuousOn
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.closedBall x₀ 1)
    (bound := fun _ => M)
    (Metric.closedBall_mem_nhds x₀ zero_lt_one)
    (Filter.Eventually.of_forall fun x =>
      (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable b₁ b₂)
    ((hF'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t ht x hx =>
      hM (x, t) ⟨hx, Set.uIoc_subset_uIcc ht⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun t _ x _ => hderiv x t)).2

lemma hab_two_pi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos

/-- Inner (`y`-slot) 1D Fourier coefficient on `[0, 2π]` of a real-valued profile `f x y`. -/
def fourierRowY (f : ℝ → ℝ → ℝ) (m₂ : ℤ) (x : ℝ) : ℂ :=
  fourierCoeffOn hab_two_pi (fun y => (f x y : ℂ)) m₂

/-- 2D Fourier coefficient on `[0, 2π]²` obtained by iterating `fourierCoeffOn` in `y` and `x`. -/
def torus2FourierCoeff (f : ℝ → ℝ → ℝ) (m₁ m₂ : ℤ) : ℂ :=
  fourierCoeffOn hab_two_pi (fourierRowY f m₂) m₁

lemma fourierRowY_eq_integral (f : ℝ → ℝ → ℝ) (m₂ : ℤ) (x : ℝ) :
    fourierRowY f m₂ x =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ y in (0 : ℝ)..(2 * Real.pi),
          fourier (-m₂) (y : AddCircle (2 * Real.pi)) * (f x y : ℂ) := by
  unfold fourierRowY
  rw [fourierCoeffOn_eq_integral]
  simp [sub_zero, Complex.real_smul, smul_eq_mul]

lemma continuous_fourierRowY {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) (m₂ : ℤ) :
    Continuous (fourierRowY f m₂) := by
  have hfun : fourierRowY f m₂ = fun x =>
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ y in (0 : ℝ)..(2 * Real.pi),
          fourier (-m₂) (y : AddCircle (2 * Real.pi)) * (f x y : ℂ) := by
    ext x; exact fourierRowY_eq_integral f m₂ x
  rw [hfun]
  have hker : Continuous fun y : ℝ => fourier (-m₂) (y : AddCircle (2 * Real.pi)) :=
    (map_continuous (fourier (-m₂))).comp (AddCircle.continuous_mk' (2 * Real.pi))
  have hint : Continuous (Function.uncurry fun x y : ℝ =>
      fourier (-m₂) (y : AddCircle (2 * Real.pi)) * (f x y : ℂ)) :=
    (hker.comp continuous_snd).mul (Complex.continuous_ofReal.comp hf)
  exact continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hint 0 (2 * Real.pi))

private lemma memLp_two_of_continuous {g : ℝ → ℂ} (hg : Continuous g) :
    MemLp g 2 (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) (2 * Real.pi)) hg.continuousOn
  have : Fact (volume (Ioc (0 : ℝ) (2 * Real.pi)) < ⊤) :=
    ⟨by simp [ENNReal.mul_lt_top]⟩
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) :=
    ⟨by simp [ENNReal.mul_lt_top]⟩
  exact MemLp.of_bound hg.aestronglyMeasurable C
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => hC x (Ioc_subset_Icc_self hx))

lemma tsum_sq_fourierRowY {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) (x : ℝ) :
    (∑' m₂ : ℤ, ‖fourierRowY f m₂ x‖ ^ 2) =
      (2 * Real.pi)⁻¹ * ∫ y in (0 : ℝ)..(2 * Real.pi), (f x y) ^ 2 := by
  have hc : Continuous (fun y : ℝ => (f x y : ℂ)) :=
    Complex.continuous_ofReal.comp (hf.comp (continuous_const.prodMk continuous_id))
  have hts := tsum_sq_fourierCoeffOn hab_two_pi (memLp_two_of_continuous hc)
  unfold fourierRowY
  rw [hts]
  simp only [sub_zero, smul_eq_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **Iterated 2D Parseval Identity and Summability on `[0, 2π]²`**. -/
theorem summable_and_tsum_sq_torus2FourierCoeff {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) :
    (∀ m₂ : ℤ, Summable (fun m₁ : ℤ => ‖torus2FourierCoeff f m₁ m₂‖ ^ 2)) ∧
    Summable (fun m₂ : ℤ => ∑' m₁ : ℤ, ‖torus2FourierCoeff f m₁ m₂‖ ^ 2) ∧
    (2 * Real.pi) ^ 2 * (∑' m₂ : ℤ, ∑' m₁ : ℤ, ‖torus2FourierCoeff f m₁ m₂‖ ^ 2) =
      ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), (f x y) ^ 2 := by
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  have h1 : ∀ m₂ : ℤ, Summable (fun m₁ : ℤ => ‖torus2FourierCoeff f m₁ m₂‖ ^ 2) := fun m₂ =>
    (hasSum_sq_fourierCoeffOn hab_two_pi
      (memLp_two_of_continuous (continuous_fourierRowY hf m₂))).summable
  have hrow_parseval : ∀ m₂ : ℤ,
      (∑' m₁ : ℤ, ‖torus2FourierCoeff f m₁ m₂‖ ^ 2) =
        (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), ‖fourierRowY f m₂ x‖ ^ 2 := by
    intro m₂
    have hc := continuous_fourierRowY hf m₂
    have hts := tsum_sq_fourierCoeffOn hab_two_pi (memLp_two_of_continuous hc)
    unfold torus2FourierCoeff
    simpa [sub_zero, smul_eq_mul] using hts
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  let G : ℝ → ℝ := fun x => (2 * Real.pi)⁻¹ * ∫ y in (0 : ℝ)..(2 * Real.pi), (f x y) ^ 2
  have hG_cont : Continuous G :=
    continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (hf.pow 2) 0 (2 * Real.pi))
  have hG_nonneg : ∀ x : ℝ, 0 ≤ G x := fun x =>
    mul_nonneg (inv_nonneg.mpr h2pi.le)
      (intervalIntegral.integral_nonneg h2pi.le fun _ _ => sq_nonneg _)
  have hG_int : Integrable G μ := hG_cont.integrableOn_Ioc
  have hg_cont : ∀ m₂ : ℤ, Continuous (fun x => ‖fourierRowY f m₂ x‖ ^ 2) :=
    fun m₂ => (continuous_fourierRowY hf m₂).norm.pow 2
  have hpoint_enn : ∀ x : ℝ,
      (∑' m₂ : ℤ, ENNReal.ofReal (‖fourierRowY f m₂ x‖ ^ 2)) = ENNReal.ofReal (G x) := by
    intro x
    have hsum_x : HasSum (fun m₂ : ℤ => ‖fourierRowY f m₂ x‖ ^ 2) (G x) := by
      have hc : Continuous (fun y : ℝ => (f x y : ℂ)) :=
        Complex.continuous_ofReal.comp (hf.comp (continuous_const.prodMk continuous_id))
      have hx1 := hasSum_sq_fourierCoeffOn hab_two_pi (memLp_two_of_continuous hc)
      unfold fourierRowY
      convert hx1 using 1
      change (2 * Real.pi)⁻¹ * ∫ y in (0 : ℝ)..(2 * Real.pi), (f x y) ^ 2 = _
      simp [sub_zero, smul_eq_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsum_x.summable, hsum_x.tsum_eq]
  have hlin :
      (∑' m₂ : ℤ, ∫⁻ x, ENNReal.ofReal (‖fourierRowY f m₂ x‖ ^ 2) ∂μ) =
        ∫⁻ x, ENNReal.ofReal (G x) ∂μ := by
    have hae : ∀ m₂ : ℤ, AEMeasurable (fun x => ENNReal.ofReal (‖fourierRowY f m₂ x‖ ^ 2)) μ :=
      fun m₂ => ((hg_cont m₂).measurable.ennreal_ofReal).aemeasurable
    rw [← lintegral_tsum hae]
    exact lintegral_congr hpoint_enn
  have hfin_G : (∫⁻ x, ENNReal.ofReal (G x) ∂μ) ≠ ⊤ :=
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hG_nonneg)).mp hG_int.hasFiniteIntegral |>.ne
  have hconv_g : ∀ m₂ : ℤ,
      (∫ x in (0 : ℝ)..(2 * Real.pi), ‖fourierRowY f m₂ x‖ ^ 2) =
        (∫⁻ x, ENNReal.ofReal (‖fourierRowY f m₂ x‖ ^ 2) ∂μ).toReal := by
    intro m₂
    rw [intervalIntegral.integral_of_le h2pi.le,
        integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
          (hg_cont m₂).aestronglyMeasurable]
  have hterm_ne_top : ∀ m₂ : ℤ, (∫⁻ x, ENNReal.ofReal (‖fourierRowY f m₂ x‖ ^ 2) ∂μ) ≠ ⊤ := by
    intro m₂
    have hle : (∫⁻ x, ENNReal.ofReal (‖fourierRowY f m₂ x‖ ^ 2) ∂μ) ≤
        ∑' k : ℤ, ∫⁻ x, ENNReal.ofReal (‖fourierRowY f k x‖ ^ 2) ∂μ :=
      ENNReal.le_tsum
        (f := fun k : ℤ => ∫⁻ x, ENNReal.ofReal (‖fourierRowY f k x‖ ^ 2) ∂μ) m₂
    rw [hlin] at hle
    exact ne_top_of_le_ne_top hfin_G hle
  have hsum2 : Summable (fun m₂ : ℤ => ∑' m₁ : ℤ, ‖torus2FourierCoeff f m₁ m₂‖ ^ 2) := by
    have hfn : (fun m₂ : ℤ => ∑' m₁ : ℤ, ‖torus2FourierCoeff f m₁ m₂‖ ^ 2) =
        fun m₂ : ℤ => (2 * Real.pi)⁻¹ *
          (∫⁻ x, ENNReal.ofReal (‖fourierRowY f m₂ x‖ ^ 2) ∂μ).toReal := by
      ext m₂; rw [hrow_parseval m₂, hconv_g m₂]
    rw [hfn]
    exact (ENNReal.summable_toReal (by rw [hlin]; exact hfin_G)).mul_left _
  refine ⟨h1, hsum2, ?_⟩
  simp_rw [hrow_parseval, tsum_mul_left, hconv_g]
  have hconv_G :
      (∫ x in (0 : ℝ)..(2 * Real.pi), G x) = (∫⁻ x, ENNReal.ofReal (G x) ∂μ).toReal := by
    rw [intervalIntegral.integral_of_le h2pi.le,
        integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hG_nonneg)
          hG_cont.aestronglyMeasurable]
  rw [← ENNReal.tsum_toReal_eq hterm_ne_top, hlin, ← hconv_G]
  change (2 * Real.pi) ^ 2 * ((2 * Real.pi)⁻¹ *
    ∫ x in (0 : ℝ)..(2 * Real.pi), ((2 * Real.pi)⁻¹ * ∫ y in (0 : ℝ)..(2 * Real.pi), (f x y) ^ 2)) = _
  rw [intervalIntegral.integral_const_mul]
  field_simp [h2pi.ne']

theorem tsum_sq_torus2FourierCoeff {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    (2 * Real.pi) ^ 2 * (∑' m₂ : ℤ, ∑' m₁ : ℤ, ‖torus2FourierCoeff f m₁ m₂‖ ^ 2) =
      ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), (f x y) ^ 2 :=
  (summable_and_tsum_sq_torus2FourierCoeff hf).2.2

/-- 1D periodic Fourier derivative identity on `[0, 2π]`: if `g` is `C¹` with `g (2π) = g 0`,
then `fourierCoeffOn hab_two_pi g' n = (I * n) * fourierCoeffOn hab_two_pi g n` for ALL `n : ℤ`. -/
lemma fourierCoeffOn_two_pi_deriv {g g' : ℝ → ℂ}
    (hg' : Continuous g')
    (hderiv : ∀ x : ℝ, HasDerivAt g (g' x) x)
    (hper : g (2 * Real.pi) = g 0) (n : ℤ) :
    fourierCoeffOn hab_two_pi g' n =
      (Complex.I * (n : ℂ)) * fourierCoeffOn hab_two_pi g n := by
  have h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne'
  by_cases hn : n = 0
  · subst hn
    rw [fourierCoeffOn_eq_integral]
    simp only [Int.cast_zero, mul_zero, zero_mul, neg_zero, fourier_zero, one_smul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
        (hg'.intervalIntegrable _ _), hper, sub_self, smul_zero]
  · have h := fourierCoeffOn_of_hasDerivAt hab_two_pi hn (fun x _ => hderiv x)
        (hg'.intervalIntegrable _ _)
    simp only [hper, sub_self, mul_zero, zero_sub, Complex.ofReal_zero, sub_zero] at h
    push_cast at h h2pi_ne ⊢
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hn_ne : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
    have hI_ne : Complex.I ≠ 0 := Complex.I_ne_zero
    rw [h]
    field_simp [hpi_ne, hn_ne, hI_ne]

lemma torus2FourierCoeff_deriv2 {v v₂ : ℝ → ℝ → ℝ}
    (hv₂ : Continuous (Function.uncurry v₂))
    (hderiv2 : ∀ x y : ℝ, HasDerivAt (fun z => v x z) (v₂ x y) y)
    (hper2 : ∀ x : ℝ, v x (2 * Real.pi) = v x 0)
    (m₁ m₂ : ℤ) :
    torus2FourierCoeff v₂ m₁ m₂ = (Complex.I * (m₂ : ℂ)) * torus2FourierCoeff v m₁ m₂ := by
  have hrow : fourierRowY v₂ m₂ = fun x => (Complex.I * (m₂ : ℂ)) * fourierRowY v m₂ x := by
    ext x
    have hc2 : Continuous (fun y : ℝ => (v₂ x y : ℂ)) :=
      Complex.continuous_ofReal.comp (hv₂.comp (continuous_const.prodMk continuous_id))
    have hd : ∀ y : ℝ, HasDerivAt (fun z => (v x z : ℂ)) (v₂ x y : ℂ) y :=
      fun y => (hderiv2 x y).ofReal_comp
    have hp : (v x (2 * Real.pi) : ℂ) = (v x 0 : ℂ) := congrArg Complex.ofReal (hper2 x)
    exact fourierCoeffOn_two_pi_deriv hc2 hd hp m₂
  unfold torus2FourierCoeff
  rw [hrow, fourierCoeffOn.const_mul]

lemma torus2FourierCoeff_deriv1 {v v₁ : ℝ → ℝ → ℝ}
    (hv : Continuous (Function.uncurry v))
    (hv₁ : Continuous (Function.uncurry v₁))
    (hderiv1 : ∀ x y : ℝ, HasDerivAt (fun z => v z y) (v₁ x y) x)
    (hper1 : ∀ y : ℝ, v (2 * Real.pi) y = v 0 y)
    (m₁ m₂ : ℤ) :
    torus2FourierCoeff v₁ m₁ m₂ = (Complex.I * (m₁ : ℂ)) * torus2FourierCoeff v m₁ m₂ := by
  have hker : Continuous fun y : ℝ => fourier (-m₂) (y : AddCircle (2 * Real.pi)) :=
    (map_continuous (fourier (-m₂))).comp (AddCircle.continuous_mk' (2 * Real.pi))
  have hF : Continuous (Function.uncurry fun x y : ℝ =>
      fourier (-m₂) (y : AddCircle (2 * Real.pi)) * (v x y : ℂ)) :=
    (hker.comp continuous_snd).mul (Complex.continuous_ofReal.comp hv)
  have hF' : Continuous (Function.uncurry fun x y : ℝ =>
      fourier (-m₂) (y : AddCircle (2 * Real.pi)) * (v₁ x y : ℂ)) :=
    (hker.comp continuous_snd).mul (Complex.continuous_ofReal.comp hv₁)
  have hrow_deriv : ∀ x : ℝ, HasDerivAt (fourierRowY v m₂) (fourierRowY v₁ m₂ x) x := by
    intro x
    have hfun : fourierRowY v m₂ = fun z =>
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ y in (0 : ℝ)..(2 * Real.pi),
            fourier (-m₂) (y : AddCircle (2 * Real.pi)) * (v z y : ℂ) := by
      ext z; exact fourierRowY_eq_integral v m₂ z
    rw [hfun, fourierRowY_eq_integral v₁ m₂ x]
    refine (hasDerivAt_parametric_int_complex hF hF' ?_ 0 (2 * Real.pi) x).const_mul _
    intro z y
    exact ((hderiv1 z y).ofReal_comp).const_mul (fourier (-m₂) (y : AddCircle (2 * Real.pi)))
  have hrow_per : fourierRowY v m₂ (2 * Real.pi) = fourierRowY v m₂ 0 := by
    rw [fourierRowY_eq_integral, fourierRowY_eq_integral]
    congr 2; ext y; rw [hper1 y]
  unfold torus2FourierCoeff
  exact fourierCoeffOn_two_pi_deriv (continuous_fourierRowY hv₁ m₂) hrow_deriv hrow_per m₁

lemma torus2FourierCoeff_linComb {v₁ v₂ : ℝ → ℝ → ℝ}
    (hv₁ : Continuous (Function.uncurry v₁))
    (hv₂ : Continuous (Function.uncurry v₂))
    (Ω₁ Ω₂ : ℝ) (m₁ m₂ : ℤ) :
    torus2FourierCoeff (fun x y => Ω₁ * v₁ x y + Ω₂ * v₂ x y) m₁ m₂ =
      (Ω₁ : ℂ) * torus2FourierCoeff v₁ m₁ m₂ + (Ω₂ : ℂ) * torus2FourierCoeff v₂ m₁ m₂ := by
  have hker : ∀ m : ℤ, Continuous fun z : ℝ => fourier (-m) (z : AddCircle (2 * Real.pi)) :=
    fun m => (map_continuous (fourier (-m))).comp (AddCircle.continuous_mk' (2 * Real.pi))
  have hrow : fourierRowY (fun x y => Ω₁ * v₁ x y + Ω₂ * v₂ x y) m₂ =
      fun x => (Ω₁ : ℂ) * fourierRowY v₁ m₂ x + (Ω₂ : ℂ) * fourierRowY v₂ m₂ x := by
    ext x
    rw [fourierRowY_eq_integral, fourierRowY_eq_integral, fourierRowY_eq_integral]
    have c1 : Continuous fun y : ℝ =>
        fourier (-m₂) (y : AddCircle (2 * Real.pi)) * (v₁ x y : ℂ) :=
      (hker m₂).mul (Complex.continuous_ofReal.comp (hv₁.comp (continuous_const.prodMk continuous_id)))
    have c2 : Continuous fun y : ℝ =>
        fourier (-m₂) (y : AddCircle (2 * Real.pi)) * (v₂ x y : ℂ) :=
      (hker m₂).mul (Complex.continuous_ofReal.comp (hv₂.comp (continuous_const.prodMk continuous_id)))
    have hint_eq :
        (∫ y in (0 : ℝ)..(2 * Real.pi),
          fourier (-m₂) (y : AddCircle (2 * Real.pi)) * ((Ω₁ * v₁ x y + Ω₂ * v₂ x y : ℝ) : ℂ)) =
        ∫ y in (0 : ℝ)..(2 * Real.pi),
          ((Ω₁ : ℂ) * (fourier (-m₂) (y : AddCircle (2 * Real.pi)) * (v₁ x y : ℂ)) +
           (Ω₂ : ℂ) * (fourier (-m₂) (y : AddCircle (2 * Real.pi)) * (v₂ x y : ℂ))) :=
      intervalIntegral.integral_congr fun y _ => by push_cast; ring
    have c1_int : IntervalIntegrable
        (fun y : ℝ => (Ω₁ : ℂ) * (fourier (-m₂) (y : AddCircle (2 * Real.pi)) * (v₁ x y : ℂ)))
        volume 0 (2 * Real.pi) :=
      (continuous_const.mul c1).intervalIntegrable _ _
    have c2_int : IntervalIntegrable
        (fun y : ℝ => (Ω₂ : ℂ) * (fourier (-m₂) (y : AddCircle (2 * Real.pi)) * (v₂ x y : ℂ)))
        volume 0 (2 * Real.pi) :=
      (continuous_const.mul c2).intervalIntegrable _ _
    rw [hint_eq, intervalIntegral.integral_add c1_int c2_int,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  have hfc : ∀ g : ℝ → ℂ,
      fourierCoeffOn hab_two_pi g m₁ =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ x in (0 : ℝ)..(2 * Real.pi),
            fourier (-m₁) (x : AddCircle (2 * Real.pi)) * g x := fun g => by
    rw [fourierCoeffOn_eq_integral]
    simp [sub_zero, Complex.real_smul, smul_eq_mul]
  unfold torus2FourierCoeff
  rw [hrow, hfc, hfc, hfc]
  have r1 : Continuous fun x : ℝ =>
      fourier (-m₁) (x : AddCircle (2 * Real.pi)) * fourierRowY v₁ m₂ x :=
    (hker m₁).mul (continuous_fourierRowY hv₁ m₂)
  have r2 : Continuous fun x : ℝ =>
      fourier (-m₁) (x : AddCircle (2 * Real.pi)) * fourierRowY v₂ m₂ x :=
    (hker m₁).mul (continuous_fourierRowY hv₂ m₂)
  have r1_int : IntervalIntegrable
      (fun x : ℝ => (Ω₁ : ℂ) * (fourier (-m₁) (x : AddCircle (2 * Real.pi)) * fourierRowY v₁ m₂ x))
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul r1).intervalIntegrable _ _
  have r2_int : IntervalIntegrable
      (fun x : ℝ => (Ω₂ : ℂ) * (fourier (-m₁) (x : AddCircle (2 * Real.pi)) * fourierRowY v₂ m₂ x))
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul r2).intervalIntegrable _ _
  have hint_eq2 :
      (∫ x in (0 : ℝ)..(2 * Real.pi),
        fourier (-m₁) (x : AddCircle (2 * Real.pi)) *
          ((Ω₁ : ℂ) * fourierRowY v₁ m₂ x + (Ω₂ : ℂ) * fourierRowY v₂ m₂ x)) =
      ∫ x in (0 : ℝ)..(2 * Real.pi),
        ((Ω₁ : ℂ) * (fourier (-m₁) (x : AddCircle (2 * Real.pi)) * fourierRowY v₁ m₂ x) +
         (Ω₂ : ℂ) * (fourier (-m₁) (x : AddCircle (2 * Real.pi)) * fourierRowY v₂ m₂ x)) :=
    intervalIntegral.integral_congr fun x _ => by ring
  rw [hint_eq2, intervalIntegral.integral_add r1_int r2_int,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

lemma torus2FourierCoeff_zero_zero_of_mean_zero {v : ℝ → ℝ → ℝ}
    (hmean : (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), v x y) = 0) :
    torus2FourierCoeff v 0 0 = 0 := by
  unfold torus2FourierCoeff
  rw [fourierCoeffOn_eq_integral]
  simp only [sub_zero, neg_zero, fourier_zero, one_smul, Complex.real_smul]
  have hrow0 : (fun x : ℝ => fourierRowY v 0 x) =
      fun x : ℝ => ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ((∫ y in (0 : ℝ)..(2 * Real.pi), v x y : ℝ) : ℂ) := by
    ext x
    rw [fourierRowY_eq_integral]
    simp only [neg_zero, fourier_zero, one_mul]
    rw [← intervalIntegral.integral_ofReal]
  have houter :
      (∫ x in (0 : ℝ)..(2 * Real.pi), ((∫ y in (0 : ℝ)..(2 * Real.pi), v x y : ℝ) : ℂ)) =
        ((∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), v x y : ℝ) : ℂ) :=
    intervalIntegral.integral_ofReal
  rw [hrow0, intervalIntegral.integral_const_mul, houter, hmean]
  simp

/-- **Liouville-Safe 2D Physical-Space Torus Carleman Frequency Split**:
At any `(Q, τ)` produced by `exists_subsequence_carleman_parameter_5d` (`Ω₁ ≠ 0`,
`Irrational (Ω₂ / Ω₁)`), **every** `C¹` `(2π, 2π)`-periodic zero-mean profile `v : ℝ → ℝ → ℝ`
and **every** radial scale `s > 0` satisfy:
`C_err * τ² ∬ v² ≤ (τ / s²) ∬ (Ω₁ v₁ + Ω₂ v₂)² + τ³ √s ∬ v² + (2 C_err / M_high) ∬ (v₁² + v₂²)`. -/
theorem torus2_carleman_frequency_split
    {Ω₁ Ω₂ M_high C_err : ℝ} {Q : ℕ} {τ : ℝ}
    (hM : 0 < M_high) (hC : 0 < C_err) (hτ : 0 ≤ τ)
    (hlow : ∀ (m₁ m₂ : ℤ), (m₁ ≠ 0 ∨ m₂ ≠ 0) → m₁.natAbs + m₂.natAbs ≤ Q →
      ∀ s : ℝ, 0 < s →
        C_err * τ ^ 2 ≤
          τ * ((m₁ : ℝ) * Ω₁ + (m₂ : ℝ) * Ω₂) ^ 2 / s ^ 2 + τ ^ 3 * Real.sqrt s)
    (hhigh : ∀ (m₁ m₂ : ℤ), Q < m₁.natAbs + m₂.natAbs →
      (M_high / 2) * τ ^ 2 < (m₁ : ℝ) ^ 2 + (m₂ : ℝ) ^ 2)
    {v v₁ v₂ : ℝ → ℝ → ℝ}
    (hv : Continuous (Function.uncurry v))
    (hv₁ : Continuous (Function.uncurry v₁))
    (hv₂ : Continuous (Function.uncurry v₂))
    (hderiv1 : ∀ x y : ℝ, HasDerivAt (fun z => v z y) (v₁ x y) x)
    (hderiv2 : ∀ x y : ℝ, HasDerivAt (fun z => v x z) (v₂ x y) y)
    (hper1 : ∀ y : ℝ, v (2 * Real.pi) y = v 0 y)
    (hper2 : ∀ x : ℝ, v x (2 * Real.pi) = v x 0)
    (hmean : (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), v x y) = 0)
    {s : ℝ} (hs : 0 < s) :
    C_err * τ ^ 2 *
        (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), (v x y) ^ 2) ≤
      (τ / s ^ 2) *
        (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
          (Ω₁ * v₁ x y + Ω₂ * v₂ x y) ^ 2) +
      (τ ^ 3 * Real.sqrt s) *
        (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), (v x y) ^ 2) +
      (2 * C_err / M_high) *
        (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
          ((v₁ x y) ^ 2 + (v₂ x y) ^ 2)) := by
  -- Express every double integral via tsum_sq_torus2FourierCoeff!
  let vω : ℝ → ℝ → ℝ := fun x y => Ω₁ * v₁ x y + Ω₂ * v₂ x y
  have hvω : Continuous (Function.uncurry vω) :=
    (continuous_const.mul hv₁).add (continuous_const.mul hv₂)
  have hp_v := (tsum_sq_torus2FourierCoeff hv).symm
  have hp_v1 := (tsum_sq_torus2FourierCoeff hv₁).symm
  have hp_v2 := (tsum_sq_torus2FourierCoeff hv₂).symm
  have hp_vω := (tsum_sq_torus2FourierCoeff hvω).symm
  have hsum_v12 :
      (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
        ((v₁ x y) ^ 2 + (v₂ x y) ^ 2)) =
        (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), (v₁ x y) ^ 2) +
        (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), (v₂ x y) ^ 2) := by
    have hin : ∀ x : ℝ,
        (∫ y in (0 : ℝ)..(2 * Real.pi), ((v₁ x y) ^ 2 + (v₂ x y) ^ 2)) =
          (∫ y in (0 : ℝ)..(2 * Real.pi), (v₁ x y) ^ 2) +
            (∫ y in (0 : ℝ)..(2 * Real.pi), (v₂ x y) ^ 2) := fun x =>
      intervalIntegral.integral_add
        (((hv₁.comp (continuous_const.prodMk continuous_id)).pow 2).intervalIntegrable _ _)
        (((hv₂.comp (continuous_const.prodMk continuous_id)).pow 2).intervalIntegrable _ _)
    simp_rw [hin]
    exact intervalIntegral.integral_add
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hv₁.pow 2) 0 (2 * Real.pi)).intervalIntegrable _ _)
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hv₂.pow 2) 0 (2 * Real.pi)).intervalIntegrable _ _)
  rw [hsum_v12, hp_v, hp_vω, hp_v1, hp_v2]
  -- Pointwise mode-by-mode inequality for all (m₁, m₂) ∈ ℤ × ℤ:
  have hmode : ∀ m₁ m₂ : ℤ,
      C_err * τ ^ 2 * ‖torus2FourierCoeff v m₁ m₂‖ ^ 2 ≤
        (τ / s ^ 2) * ‖torus2FourierCoeff vω m₁ m₂‖ ^ 2 +
          (τ ^ 3 * Real.sqrt s) * ‖torus2FourierCoeff v m₁ m₂‖ ^ 2 +
          (2 * C_err / M_high) *
            (‖torus2FourierCoeff v₁ m₁ m₂‖ ^ 2 + ‖torus2FourierCoeff v₂ m₁ m₂‖ ^ 2) := by
    intro m₁ m₂
    have hd1 := torus2FourierCoeff_deriv1 hv hv₁ hderiv1 hper1 m₁ m₂
    have hd2 := torus2FourierCoeff_deriv2 hv₂ hderiv2 hper2 m₁ m₂
    have hdω : torus2FourierCoeff vω m₁ m₂ =
        (Complex.I * (((m₁ : ℝ) * Ω₁ + (m₂ : ℝ) * Ω₂ : ℝ) : ℂ)) *
          torus2FourierCoeff v m₁ m₂ := by
      dsimp [vω]
      rw [torus2FourierCoeff_linComb hv₁ hv₂ Ω₁ Ω₂ m₁ m₂, hd1, hd2]
      push_cast; ring
    have hn1 : ‖torus2FourierCoeff v₁ m₁ m₂‖ ^ 2 = (m₁ : ℝ) ^ 2 * ‖torus2FourierCoeff v m₁ m₂‖ ^ 2 := by
      have hnm : ‖(m₁ : ℂ)‖ = |(m₁ : ℝ)| := by simp
      rw [hd1, norm_mul, norm_mul, Complex.norm_I, one_mul, hnm, mul_pow, sq_abs]
    have hn2 : ‖torus2FourierCoeff v₂ m₁ m₂‖ ^ 2 = (m₂ : ℝ) ^ 2 * ‖torus2FourierCoeff v m₁ m₂‖ ^ 2 := by
      have hnm : ‖(m₂ : ℂ)‖ = |(m₂ : ℝ)| := by simp
      rw [hd2, norm_mul, norm_mul, Complex.norm_I, one_mul, hnm, mul_pow, sq_abs]
    have hnω : ‖torus2FourierCoeff vω m₁ m₂‖ ^ 2 =
        ((m₁ : ℝ) * Ω₁ + (m₂ : ℝ) * Ω₂) ^ 2 * ‖torus2FourierCoeff v m₁ m₂‖ ^ 2 := by
      rw [hdω, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hn1, hn2, hnω]
    by_cases hzero : m₁ = 0 ∧ m₂ = 0
    · rcases hzero with ⟨rfl, rfl⟩
      rw [torus2FourierCoeff_zero_zero_of_mean_zero hmean, norm_zero]
      simp
    · have hne : m₁ ≠ 0 ∨ m₂ ≠ 0 := by tauto
      by_cases hle : m₁.natAbs + m₂.natAbs ≤ Q
      · have hl := hlow m₁ m₂ hne hle s hs
        have h1 : C_err * τ ^ 2 * ‖torus2FourierCoeff v m₁ m₂‖ ^ 2 ≤
            (τ * ((m₁ : ℝ) * Ω₁ + (m₂ : ℝ) * Ω₂) ^ 2 / s ^ 2 + τ ^ 3 * Real.sqrt s) *
              ‖torus2FourierCoeff v m₁ m₂‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hl (sq_nonneg _)
        have hnn : 0 ≤ (2 * C_err / M_high) *
            ((m₁ : ℝ) ^ 2 * ‖torus2FourierCoeff v m₁ m₂‖ ^ 2 +
             (m₂ : ℝ) ^ 2 * ‖torus2FourierCoeff v m₁ m₂‖ ^ 2) := by positivity
        linarith [show (τ * ((m₁ : ℝ) * Ω₁ + (m₂ : ℝ) * Ω₂) ^ 2 / s ^ 2 + τ ^ 3 * Real.sqrt s) *
            ‖torus2FourierCoeff v m₁ m₂‖ ^ 2 =
          (τ / s ^ 2) * (((m₁ : ℝ) * Ω₁ + (m₂ : ℝ) * Ω₂) ^ 2 * ‖torus2FourierCoeff v m₁ m₂‖ ^ 2) +
            (τ ^ 3 * Real.sqrt s) * ‖torus2FourierCoeff v m₁ m₂‖ ^ 2 by ring]
      · have hgt : Q < m₁.natAbs + m₂.natAbs := not_le.mp hle
        have hh := hhigh m₁ m₂ hgt
        have hcoef : C_err * τ ^ 2 ≤ (2 * C_err / M_high) * ((m₁ : ℝ) ^ 2 + (m₂ : ℝ) ^ 2) := by
          have h1 := mul_le_mul_of_nonneg_left hh.le (by positivity : 0 ≤ 2 * C_err / M_high)
          have h2 : (2 * C_err / M_high) * ((M_high / 2) * τ ^ 2) = C_err * τ ^ 2 := by
            field_simp [hM.ne']
          rwa [h2] at h1
        have hmul := mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖torus2FourierCoeff v m₁ m₂‖)
        have hnn1 : 0 ≤ (τ / s ^ 2) *
            (((m₁ : ℝ) * Ω₁ + (m₂ : ℝ) * Ω₂) ^ 2 * ‖torus2FourierCoeff v m₁ m₂‖ ^ 2) +
          (τ ^ 3 * Real.sqrt s) * ‖torus2FourierCoeff v m₁ m₂‖ ^ 2 := by positivity
        linarith [show (2 * C_err / M_high) * ((m₁ : ℝ) ^ 2 + (m₂ : ℝ) ^ 2) *
            ‖torus2FourierCoeff v m₁ m₂‖ ^ 2 =
          (2 * C_err / M_high) *
            ((m₁ : ℝ) ^ 2 * ‖torus2FourierCoeff v m₁ m₂‖ ^ 2 +
             (m₂ : ℝ) ^ 2 * ‖torus2FourierCoeff v m₁ m₂‖ ^ 2) by ring]
  obtain ⟨hs1_v, hs2_v, _⟩ := summable_and_tsum_sq_torus2FourierCoeff hv
  obtain ⟨hs1_v1, hs2_v1, _⟩ := summable_and_tsum_sq_torus2FourierCoeff hv₁
  obtain ⟨hs1_v2, hs2_v2, _⟩ := summable_and_tsum_sq_torus2FourierCoeff hv₂
  obtain ⟨hs1_vω, hs2_vω, _⟩ := summable_and_tsum_sq_torus2FourierCoeff hvω
  have hrow_ineq : ∀ m₂ : ℤ,
      C_err * τ ^ 2 * (∑' m₁ : ℤ, ‖torus2FourierCoeff v m₁ m₂‖ ^ 2) ≤
        (τ / s ^ 2) * (∑' m₁ : ℤ, ‖torus2FourierCoeff vω m₁ m₂‖ ^ 2) +
        (τ ^ 3 * Real.sqrt s) * (∑' m₁ : ℤ, ‖torus2FourierCoeff v m₁ m₂‖ ^ 2) +
        (2 * C_err / M_high) *
          ((∑' m₁ : ℤ, ‖torus2FourierCoeff v₁ m₁ m₂‖ ^ 2) +
           (∑' m₁ : ℤ, ‖torus2FourierCoeff v₂ m₁ m₂‖ ^ 2)) := by
    intro m₂
    have hL : Summable (fun m₁ : ℤ => C_err * τ ^ 2 * ‖torus2FourierCoeff v m₁ m₂‖ ^ 2) :=
      (hs1_v m₂).mul_left _
    have hR1 : Summable (fun m₁ : ℤ => (τ / s ^ 2) * ‖torus2FourierCoeff vω m₁ m₂‖ ^ 2) :=
      (hs1_vω m₂).mul_left _
    have hR2 : Summable (fun m₁ : ℤ => (τ ^ 3 * Real.sqrt s) * ‖torus2FourierCoeff v m₁ m₂‖ ^ 2) :=
      (hs1_v m₂).mul_left _
    have hR3 : Summable (fun m₁ : ℤ => (2 * C_err / M_high) *
        (‖torus2FourierCoeff v₁ m₁ m₂‖ ^ 2 + ‖torus2FourierCoeff v₂ m₁ m₂‖ ^ 2)) :=
      ((hs1_v1 m₂).add (hs1_v2 m₂)).mul_left _
    have hts := hL.tsum_le_tsum (fun m₁ => hmode m₁ m₂) ((hR1.add hR2).add hR3)
    rw [tsum_mul_left, ((hR1.add hR2)).tsum_add hR3, hR1.tsum_add hR2,
        tsum_mul_left, tsum_mul_left, tsum_mul_left, (hs1_v1 m₂).tsum_add (hs1_v2 m₂)] at hts
    exact hts
  have hL2 : Summable (fun m₂ : ℤ => C_err * τ ^ 2 * ∑' m₁ : ℤ, ‖torus2FourierCoeff v m₁ m₂‖ ^ 2) :=
    hs2_v.mul_left _
  have hR2_1 : Summable (fun m₂ : ℤ => (τ / s ^ 2) * ∑' m₁ : ℤ, ‖torus2FourierCoeff vω m₁ m₂‖ ^ 2) :=
    hs2_vω.mul_left _
  have hR2_2 : Summable (fun m₂ : ℤ => (τ ^ 3 * Real.sqrt s) * ∑' m₁ : ℤ, ‖torus2FourierCoeff v m₁ m₂‖ ^ 2) :=
    hs2_v.mul_left _
  have hR2_3 : Summable (fun m₂ : ℤ => (2 * C_err / M_high) *
      ((∑' m₁ : ℤ, ‖torus2FourierCoeff v₁ m₁ m₂‖ ^ 2) +
       (∑' m₁ : ℤ, ‖torus2FourierCoeff v₂ m₁ m₂‖ ^ 2))) :=
    (hs2_v1.add hs2_v2).mul_left _
  have hts2 := hL2.tsum_le_tsum hrow_ineq ((hR2_1.add hR2_2).add hR2_3)
  rw [tsum_mul_left, (hR2_1.add hR2_2).tsum_add hR2_3, hR2_1.tsum_add hR2_2,
      tsum_mul_left, tsum_mul_left, tsum_mul_left, hs2_v1.tsum_add hs2_v2] at hts2
  have h2pi2 : 0 ≤ (2 * Real.pi) ^ 2 := sq_nonneg _
  have hfin := mul_le_mul_of_nonneg_left hts2 h2pi2
  linarith

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
