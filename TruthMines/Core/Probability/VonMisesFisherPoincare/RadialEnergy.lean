/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.VonMisesFisherPoincare.RadialField
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Radial weighted Poincare estimate

Integrate the differentiated radial form through the explicit
Poisson field, rather than postulating existence of a radial
eigenfunction. The Barta test for the differentiated operator gives
a lower bound for the field energy. Integration by parts and the
nonnegative square of the test-function derivative plus the field
yield the Poincare estimate for the original mean-zero function.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Core.Probability.VonMisesFisher

open Real Set Filter _root_.MeasureTheory intervalIntegral
open scoped Topology

noncomputable section

private def PolarRegular (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Ioo (0 : ℝ) Real.pi) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ ∈ Ioo (0 : ℝ) Real.pi, |f θ| ≤ C

private theorem PolarRegular.of_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    PolarRegular f := by
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) Real.pi)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨hf.continuousOn, max C 0, le_max_right _ _, fun θ hθ => ?_⟩
  have hh : |f θ| ≤ C := by simpa only [Real.norm_eq_abs] using hC θ ⟨hθ.1.le, hθ.2.le⟩
  exact hh.trans (le_max_left _ _)

private theorem PolarRegular.add {f g : ℝ → ℝ} (hf : PolarRegular f) (hg : PolarRegular g) :
    PolarRegular (fun θ => f θ + g θ) := by
  obtain ⟨hfc,C,hC,hfb⟩ := hf
  obtain ⟨hgc,D,hD,hgb⟩ := hg
  exact ⟨hfc.add hgc, C+D, add_nonneg hC hD, fun θ hθ =>
    (abs_add_le _ _).trans (add_le_add (hfb θ hθ) (hgb θ hθ))⟩

private theorem PolarRegular.mul {f g : ℝ → ℝ} (hf : PolarRegular f) (hg : PolarRegular g) :
    PolarRegular (fun θ => f θ * g θ) := by
  obtain ⟨hfc,C,hC,hfb⟩ := hf
  obtain ⟨hgc,D,hD,hgb⟩ := hg
  refine ⟨hfc.mul hgc, C*D, mul_nonneg hC hD, fun θ hθ => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hfb θ hθ) (hgb θ hθ) (abs_nonneg _) hC

private theorem PolarRegular.pow {f : ℝ → ℝ} (hf : PolarRegular f) (n : ℕ) :
    PolarRegular (fun θ => f θ ^ n) := by
  obtain ⟨hfc,C,hC,hfb⟩ := hf
  refine ⟨hfc.pow n, C^n, pow_nonneg hC _, fun θ hθ => ?_⟩
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hfb θ hθ) _

private theorem PolarRegular.congr {f g : ℝ → ℝ} (hf : PolarRegular f)
    (h : EqOn g f (Ioo (0 : ℝ) Real.pi)) : PolarRegular g := by
  obtain ⟨hfc,C,hC,hfb⟩ := hf
  exact ⟨hfc.congr h,C,hC,fun θ hθ => by rw [h hθ]; exact hfb θ hθ⟩

private theorem PolarRegular.integrable {f : ℝ → ℝ} (hf : PolarRegular f) :
    IntervalIntegrable f volume 0 Real.pi := by
  obtain ⟨hfc,C,_,hfb⟩ := hf
  exact polar_intervalIntegrable_of_bounded hfc ⟨C,hfb⟩

private theorem hasDerivAt_polarDrift (d : ℕ) (κ θ : ℝ) (hs : Real.sin θ ≠ 0) :
    HasDerivAt (polarDrift d κ)
      (-(d : ℝ) / Real.sin θ ^ 2 - κ * Real.cos θ) θ := by
  have h₁ : HasDerivAt (fun x => Real.cos x / Real.sin x)
      (-(1 / Real.sin θ ^ 2)) θ := by
    have he : polarBartaLog 0 κ = fun x => Real.cos x / Real.sin x := by
      funext x
      simp [polarBartaLog]
    rw [← he]
    simpa only [zero_mul, zero_add, add_zero] using
      hasDerivAt_polarBartaLog 0 κ θ hs
  have h₂ := (Real.hasDerivAt_sin θ).const_mul κ
  convert (h₁.const_mul (d : ℝ)).sub h₂ using 1
  · funext x
    rfl
  · ring

private def polarDriftFlux (d : ℕ) (κ θ : ℝ) : ℝ :=
  (d : ℝ) * polarBartaFlux d (-(d : ℝ)⁻¹) κ θ

private theorem polarDriftFlux_contDiff (d : ℕ) (κ : ℝ) :
    ContDiff ℝ ⊤ (polarDriftFlux d κ) :=
  contDiff_const.mul (polarBartaFlux_contDiff d (-(d : ℝ)⁻¹) κ)

private theorem polarDriftFlux_eq (d : ℕ) (κ θ : ℝ)
    (hd : 0 < d) (hs : Real.sin θ ≠ 0) :
    polarDriftFlux d κ θ = polarWeight d κ θ * polarDrift d κ θ := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [polarDriftFlux, polarBartaFlux_eq d _ κ θ hd hs]
  unfold polarDrift polarBartaLog
  field_simp [hs,hd']
  ring

private theorem hasDerivAt_polarDriftFlux (d : ℕ) (κ θ : ℝ)
    (hd : 0 < d) (hs : Real.sin θ ≠ 0) :
    HasDerivAt (polarDriftFlux d κ)
      (polarWeight d κ θ * (polarDrift d κ θ ^ 2 -
        (d : ℝ) / Real.sin θ ^ 2 - κ * Real.cos θ)) θ := by
  have h := (hasDerivAt_polarWeight d κ θ hd hs).mul (hasDerivAt_polarDrift d κ θ hs)
  have h' : HasDerivAt (fun x => polarWeight d κ x * polarDrift d κ x)
      (polarWeight d κ θ * (polarDrift d κ θ ^ 2 -
        (d : ℝ) / Real.sin θ ^ 2 - κ * Real.cos θ)) θ := by
    convert h using 1
    ring
  apply h'.congr_of_eventuallyEq
  filter_upwards [Real.continuous_sin.continuousAt.eventually_ne hs] with x hx
  exact polarDriftFlux_eq d κ x hd hx

/-- Mean-zero Poincare inequality for the actual polar density. -/
theorem polar_radial_poincare (d : ℕ) (κ : ℝ) (hd : 0 < d)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hmean : polarPrimitive d κ f Real.pi = 0) :
    ((d : ℝ) + 1) * (∫ θ in 0..Real.pi, polarWeight d κ θ * f θ ^ 2) ≤
      ∫ θ in 0..Real.pi, polarWeight d κ θ * deriv f θ ^ 2 := by
  let u := polarPoissonField d κ f
  let u' := polarPoissonDerivative d κ f
  let w := polarWeight d κ
  let gap : ℝ := (d : ℝ) + 1
  let c : ℝ := 2 / ((d : ℝ) + 3)
  have hgap : 0 < gap := by dsimp [gap]; positivity
  have hc₀ : 0 ≤ c := by dsimp [c]; positivity
  have hc₁ : c ≤ 1 := by
    dsimp [c]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [show (0 : ℝ) ≤ (d : ℝ) by positivity]
  have hc : ((d : ℝ) + 3) * c = (1 : ℝ) + 1 := by
    dsimp [c]; field_simp; norm_num
  have huDeriv : ∀ θ ∈ Ioo (0 : ℝ) Real.pi, HasDerivAt u (u' θ) θ :=
    fun θ hθ => hasDerivAt_polarPoissonField d κ hd hf.continuous hθ
  have hucont : ContinuousOn u (Ioo (0 : ℝ) Real.pi) :=
    fun θ hθ => (huDeriv θ hθ).continuousAt.continuousWithinAt
  obtain ⟨C,hC,hfield⟩ := polarPoissonField_abs_le_sin d κ hf.continuous hmean
  have hureg : PolarRegular u := ⟨hucont,C,hC,fun θ hθ =>
    (hfield θ hθ).trans (mul_le_of_le_one_right hC (Real.sin_le_one θ))⟩
  have huDcont : ContinuousOn u' (Ioo (0 : ℝ) Real.pi) := by
    unfold u' polarPoissonDerivative
    exact hf.continuous.continuousOn.sub
      (((continuous_const.continuousOn.mul
        (Real.continuous_cos.continuousOn.div Real.continuous_sin.continuousOn
          (fun θ hθ => (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'))).sub
        (continuous_const.continuousOn.mul Real.continuous_sin.continuousOn)).mul hucont)
  obtain ⟨D,hD⟩ := polarPoissonDerivative_bounded d κ hf.continuous hmean
  have huDreg : PolarRegular u' := ⟨huDcont,max D 0,le_max_right _ _,
    fun θ hθ => (hD θ hθ).trans (le_max_left _ _)⟩
  have hudivreg : PolarRegular (fun θ => u θ / Real.sin θ) := by
    refine ⟨hucont.div Real.continuous_sin.continuousOn
      (fun θ hθ => (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'),
      C,hC,fun θ hθ => ?_⟩
    rw [abs_div, abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)]
    exact (div_le_iff₀ (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)).2 (hfield θ hθ)
  have hwreg : PolarRegular w := PolarRegular.of_continuous (polarWeight_contDiff d κ).continuous
  have hfreg : PolarRegular f := PolarRegular.of_continuous hf.continuous
  have hfDreg : PolarRegular (deriv f) := PolarRegular.of_continuous hf.continuous_deriv_one
  have hEreg : PolarRegular (polarEnergy d 1 κ u u') := by
    have h1 := (PolarRegular.of_continuous (continuous_const : Continuous (fun _ : ℝ => (d : ℝ))))
      |>.mul (hudivreg.pow 2)
    have h2 := (PolarRegular.of_continuous (continuous_const.mul Real.continuous_cos :
      Continuous (fun θ => κ * Real.cos θ))).mul (hureg.pow 2)
    apply (hwreg.mul ((huDreg.pow 2).add (h1.add h2))).congr
    intro θ hθ
    unfold polarEnergy w
    simp only [Pi.mul_apply]
    ring
  have hΦreg : PolarRegular (polarBartaFlux d c κ) :=
    PolarRegular.of_continuous (polarBartaFlux_contDiff d c κ).continuous
  have hΦDreg : PolarRegular (deriv (polarBartaFlux d c κ)) :=
    PolarRegular.of_continuous ((polarBartaFlux_contDiff d c κ).continuous_deriv (by simp))
  have h2reg : PolarRegular (fun _ : ℝ => (2 : ℝ)) := PolarRegular.of_continuous continuous_const
  have hfluxreg : PolarRegular (polarFluxDerivative d c κ u u') :=
    (hΦDreg.mul (hureg.pow 2)).add (hΦreg.mul ((h2reg.mul hureg).mul huDreg))
  have hu₀ := polarPoissonField_tendsto_left d κ hf.continuous hmean
  have huπ := polarPoissonField_tendsto_right d κ hf.continuous hmean
  have hLφ : Tendsto (fun θ => polarBartaFlux d c κ θ * u θ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (polarBartaFlux d c κ) (𝓝[>] 0)
        (𝓝 (polarBartaFlux d c κ 0)) :=
      (polarBartaFlux_contDiff d c κ).continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa [u] using h.mul (hu₀.pow 2)
  have hRφ : Tendsto (fun θ => polarBartaFlux d c κ θ * u θ ^ 2)
      (𝓝[<] Real.pi) (𝓝 0) := by
    have h : Tendsto (polarBartaFlux d c κ) (𝓝[<] Real.pi)
        (𝓝 (polarBartaFlux d c κ Real.pi)) :=
      (polarBartaFlux_contDiff d c κ).continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa [u] using h.mul (huπ.pow 2)
  have hBarta := polarBarta_energy_integral d 1 c κ hd hc₀ hc₁ hc huDeriv
    (hwreg.mul (hureg.pow 2)).integrable hEreg.integrable hfluxreg.integrable hLφ hRφ
  let Ψ := polarDriftFlux d κ
  let Ψ' := fun θ => deriv Ψ θ * u θ ^ 2 + Ψ θ * (2 * u θ * u' θ)
  have hΨreg : PolarRegular Ψ := PolarRegular.of_continuous (polarDriftFlux_contDiff d κ).continuous
  have hΨDreg : PolarRegular (deriv Ψ) :=
    PolarRegular.of_continuous ((polarDriftFlux_contDiff d κ).continuous_deriv (by simp))
  have hΨ'int : IntervalIntegrable Ψ' volume 0 Real.pi :=
    ((hΨDreg.mul (hureg.pow 2)).add (hΨreg.mul ((h2reg.mul hureg).mul huDreg))).integrable
  have hΨderiv : ∀ θ ∈ Ioo (0 : ℝ) Real.pi,
      HasDerivAt (fun t => Ψ t * u t ^ 2) (Ψ' θ) θ := by
    intro θ hθ
    have h₁ := (polarDriftFlux_contDiff d κ).differentiable (by simp) θ
    have h₂ := (huDeriv θ hθ).pow 2
    convert h₁.hasDerivAt.mul h₂ using 1
    unfold Ψ' Ψ
    simp only [Pi.pow_apply]
    ring
  have hLΨ : Tendsto (fun θ => Ψ θ * u θ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto Ψ (𝓝[>] 0) (𝓝 (Ψ 0)) :=
      (polarDriftFlux_contDiff d κ).continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa [u] using h.mul (hu₀.pow 2)
  have hRΨ : Tendsto (fun θ => Ψ θ * u θ ^ 2) (𝓝[<] Real.pi) (𝓝 0) := by
    have h : Tendsto Ψ (𝓝[<] Real.pi) (𝓝 (Ψ Real.pi)) :=
      (polarDriftFlux_contDiff d κ).continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa [u] using h.mul (huπ.pow 2)
  have hΨzero : (∫ θ in 0..Real.pi, Ψ' θ) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto Real.pi_pos
      hΨderiv hΨ'int hLΨ hRΨ, sub_self]
  have henergy : ∫ θ in 0..Real.pi, w θ * f θ ^ 2 =
      ∫ θ in 0..Real.pi, polarEnergy d 1 κ u u' θ := by
    calc
      _ = ∫ θ in 0..Real.pi, polarEnergy d 1 κ u u' θ + Ψ' θ := by
        apply intervalIntegral.integral_congr_Ioo_of_le Real.pi_pos.le
        intro θ hθ
        have hs := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
        change w θ * f θ ^ 2 = polarEnergy d 1 κ u u' θ +
          (deriv (polarDriftFlux d κ) θ * u θ ^ 2 +
            polarDriftFlux d κ θ * (2 * u θ * u' θ))
        rw [(hasDerivAt_polarDriftFlux d κ θ hd hs).deriv,
          polarDriftFlux_eq d κ θ hd hs]
        unfold polarEnergy u' polarPoissonDerivative w u
        ring
      _ = _ := by rw [intervalIntegral.integral_add hEreg.integrable hΨ'int, hΨzero, add_zero]
  rw [← henergy] at hBarta
  have hprimcont : Continuous (polarPrimitive d κ f) := by
    exact continuous_iff_continuousAt.mpr fun θ =>
      (hasDerivAt_polarPrimitive d κ hf.continuous θ).continuousAt
  have hprimderiv : ∀ θ ∈ uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun t => polarPrimitive d κ f t * f t)
        (w θ * f θ ^ 2 + polarPrimitive d κ f θ * deriv f θ) θ := by
    intro θ _
    convert (hasDerivAt_polarPrimitive d κ hf.continuous θ).mul
      ((hf.differentiable (by norm_num)).differentiableAt.hasDerivAt) using 1
    unfold w
    ring
  have hpfreg : PolarRegular (fun θ => polarPrimitive d κ f θ * deriv f θ) :=
    (PolarRegular.of_continuous hprimcont).mul hfDreg
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt hprimderiv
    ((hwreg.mul (hfreg.pow 2)).add hpfreg).integrable
  rw [intervalIntegral.integral_add (hwreg.mul (hfreg.pow 2)).integrable
    hpfreg.integrable, hmean, zero_mul, show polarPrimitive d κ f 0 = 0 by
      simp [polarPrimitive], zero_mul, sub_self] at hF
  have hwu : ∫ θ in 0..Real.pi, polarPrimitive d κ f θ * deriv f θ =
      ∫ θ in 0..Real.pi, w θ * u θ * deriv f θ := by
    apply intervalIntegral.integral_congr_Ioo_of_le Real.pi_pos.le
    intro θ hθ
    unfold w u polarPoissonField
    field_simp [(polarWeight_pos d κ hθ).ne']
  rw [hwu] at hF
  have hnonneg : 0 ≤ ∫ θ in 0..Real.pi,
      w θ * (deriv f θ + gap * u θ) ^ 2 := by
    apply intervalIntegral.integral_nonneg Real.pi_pos.le
    intro θ hθ
    exact mul_nonneg (mul_nonneg (pow_nonneg
      (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2) _) (Real.exp_pos _).le) (sq_nonneg _)
  have hcrossreg := (hwreg.mul hureg).mul hfDreg
  have hconst1 : PolarRegular (fun _ : ℝ => 2 * gap) := PolarRegular.of_continuous continuous_const
  have hconst2 : PolarRegular (fun _ : ℝ => gap ^ 2) := PolarRegular.of_continuous continuous_const
  have hsqeq :
      (∫ θ in 0..Real.pi,w θ * (deriv f θ + gap * u θ) ^ 2) =
        (∫ θ in 0..Real.pi,w θ * deriv f θ ^ 2) +
        2 * gap * (∫ θ in 0..Real.pi,w θ * u θ * deriv f θ) +
        gap ^ 2 * (∫ θ in 0..Real.pi,w θ * u θ ^ 2) := by
    calc
      _ = ∫ θ in 0..Real.pi,
        w θ * deriv f θ ^ 2 + (2 * gap) * (w θ * u θ * deriv f θ) +
          gap ^ 2 * (w θ * u θ ^ 2) := by
          apply intervalIntegral.integral_congr
          intro θ _
          ring
      _ = _ := by
        rw [intervalIntegral.integral_add
          ((hwreg.mul (hfDreg.pow 2)).add (hconst1.mul hcrossreg)).integrable
          (hconst2.mul (hwreg.mul (hureg.pow 2))).integrable,
          intervalIntegral.integral_add (hwreg.mul (hfDreg.pow 2)).integrable
          (hconst1.mul hcrossreg).integrable,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hsqeq] at hnonneg
  change gap * (∫ θ in 0..Real.pi, w θ * u θ ^ 2) ≤
    (∫ θ in 0..Real.pi, w θ * f θ ^ 2) at hBarta
  have hB := mul_le_mul_of_nonneg_left hBarta hgap.le
  have hF' := congrArg (fun x : ℝ => 2 * gap * x) hF
  change gap * (∫ θ in 0..Real.pi, w θ * f θ ^ 2) ≤
    ∫ θ in 0..Real.pi, w θ * deriv f θ ^ 2
  nlinarith

end
end TruthMines.Core.Probability.VonMisesFisher
