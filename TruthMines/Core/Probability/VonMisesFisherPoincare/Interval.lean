/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.VonMisesFisherPoincare.GroundState
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Polar one-dimensional energy inequalities

The integrated Barta transform uses the true endpoint flux. It allows
the locally differentiable polar functions that arise when solving the
radial Poisson equation, as well as smooth restrictions at the poles.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Core.Probability.VonMisesFisher

open Real Set Filter MeasureTheory intervalIntegral
open scoped Topology

noncomputable section

/-- The separated angular/derivative form, with angular potential
d/sin² and the possible additional cosine term. -/
def polarEnergy (d : ℕ) (p κ : ℝ) (u u' : ℝ → ℝ) (θ : ℝ) : ℝ :=
  polarWeight d κ θ *
    (u' θ ^ 2 + ((d : ℝ) / Real.sin θ ^ 2 + p * κ * Real.cos θ) * u θ ^ 2)

/-- The derivative of the weighted ground-state flux of a test
function. The actual derivative is identified on the open interval. -/
def polarFluxDerivative (d : ℕ) (c κ : ℝ) (u u' : ℝ → ℝ) (θ : ℝ) : ℝ :=
  deriv (polarBartaFlux d c κ) θ * u θ ^ 2 +
    polarBartaFlux d c κ θ * (2 * u θ * u' θ)

/-- The polar Barta comparison integrated over the whole interval. The
boundary assumptions are limits of the explicitly given flux; no
spectral assertion is a hypothesis. -/
theorem polarBarta_energy_integral (d : ℕ) (p c κ : ℝ)
    (hd : 0 < d) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hc : ((d : ℝ) + 3) * c = p + 1)
    {u u' : ℝ → ℝ}
    (hu : ∀ θ ∈ Ioo (0 : ℝ) Real.pi, HasDerivAt u (u' θ) θ)
    (hm : IntervalIntegrable (fun θ => polarWeight d κ θ * u θ ^ 2) volume 0 Real.pi)
    (he : IntervalIntegrable (polarEnergy d p κ u u') volume 0 Real.pi)
    (hflux : IntervalIntegrable (polarFluxDerivative d c κ u u') volume 0 Real.pi)
    (hleft : Tendsto (fun θ => polarBartaFlux d c κ θ * u θ ^ 2) (𝓝[>] 0) (𝓝 0))
    (hright : Tendsto (fun θ => polarBartaFlux d c κ θ * u θ ^ 2) (𝓝[<] Real.pi) (𝓝 0)) :
    ((d : ℝ) + 1) * (∫ θ in 0..Real.pi, polarWeight d κ θ * u θ ^ 2) ≤
      ∫ θ in 0..Real.pi, polarEnergy d p κ u u' θ := by
  have hderiv : ∀ θ ∈ Ioo (0 : ℝ) Real.pi,
      HasDerivAt (fun t => polarBartaFlux d c κ t * u t ^ 2)
        (polarFluxDerivative d c κ u u' θ) θ := by
    intro θ hθ
    have h₁ := (polarBartaFlux_contDiff d c κ).differentiable (by simp) θ
    have h₂ := (hu θ hθ).pow 2
    convert h₁.hasDerivAt.mul h₂ using 1
    simp [polarFluxDerivative]
    ring
  have hzero : (∫ θ in 0..Real.pi, polarFluxDerivative d c κ u u' θ) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto Real.pi_pos
      hderiv hflux hleft hright, sub_self]
  have hmass : IntervalIntegrable
      (fun θ => ((d : ℝ) + 1) * (polarWeight d κ θ * u θ ^ 2)) volume 0 Real.pi :=
    hm.const_mul _
  have hsum : IntervalIntegrable
      (fun θ => ((d : ℝ) + 1) * (polarWeight d κ θ * u θ ^ 2) +
        polarFluxDerivative d c κ u u' θ) volume 0 Real.pi :=
    hmass.add hflux
  have h := intervalIntegral.integral_mono_on_of_le_Ioo Real.pi_pos.le hsum he
    (fun θ hθ => by
      simpa only [polarEnergy, polarFluxDerivative, mul_assoc] using
        polarBarta_energy_pointwise d p c κ hd hc₀ hc₁ hc hθ)
  rwa [intervalIntegral.integral_add hmass hflux, intervalIntegral.integral_const_mul,
    hzero, add_zero] at h

/-- A bounded, continuous-on-the-interior function is integrable over
the compact polar interval. Endpoints have zero measure. -/
theorem polar_intervalIntegrable_of_bounded {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioo (0 : ℝ) Real.pi))
    (hb : ∃ C : ℝ, ∀ θ ∈ Ioo (0 : ℝ) Real.pi, |f θ| ≤ C) :
    IntervalIntegrable f volume 0 Real.pi := by
  obtain ⟨C, hC⟩ := hb
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le).2
  refine IntegrableOn.of_bound (μ := volume) (s := Ioo (0 : ℝ) Real.pi)
    (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top) 
    (hf.aestronglyMeasurable measurableSet_Ioo) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  simpa only [Real.norm_eq_abs] using hC θ hθ

end
end TruthMines.Core.Probability.VonMisesFisher
