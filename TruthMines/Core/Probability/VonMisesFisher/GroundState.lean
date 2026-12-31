/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weighted polar ground-state comparison

The positive polar density on the punctured sphere is a power of sine
times an exponential of cosine. The Barta comparison uses the
logarithmic derivative of the sine-exponential test function.
The divergence term is written via an everywhere smooth flux so that
the endpoints of the polar interval are not treated as regular points
of the logarithmic derivative.

See *The Yang–Mills Mass Gap from One Bound at One Scale*,
Appendix D.1–D.2 and Lemma A1, for the two comparisons in dimension 3.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Core.Probability.VonMisesFisher

open Real Set Filter _root_.MeasureTheory intervalIntegral
open scoped Topology

noncomputable section

/-- Unnormalized polar density (the index is the power of sine). -/
def polarWeight (d : ℕ) (κ θ : ℝ) : ℝ :=
  Real.sin θ ^ d * Real.exp (κ * Real.cos θ)

/-- Logarithmic derivative of polarWeight in the open polar interval. -/
def polarDrift (d : ℕ) (κ θ : ℝ) : ℝ :=
  (d : ℝ) * (Real.cos θ / Real.sin θ) - κ * Real.sin θ

/-- Logarithmic derivative of the positive ground-state test
sin θ * exp (-c κ cos θ). -/
def polarBartaLog (c κ θ : ℝ) : ℝ :=
  Real.cos θ / Real.sin θ + c * κ * Real.sin θ

/-- Auxiliary smooth flux formula for the polar comparison when
the sine exponent `d` is positive. For `0 < d` this extends
`polarWeight d κ * polarBartaLog c κ` from the open polar interval.
At `d = 0` the polynomial expression remains defined, but is not
asserted to be such a continuation (natural subtraction truncates). -/
def polarBartaFlux (d : ℕ) (c κ θ : ℝ) : ℝ :=
  Real.sin θ ^ (d - 1) * Real.exp (κ * Real.cos θ) *
    (Real.cos θ + c * κ * Real.sin θ ^ 2)

theorem polarWeight_contDiff (d : ℕ) (κ : ℝ) :
    ContDiff ℝ ⊤ (polarWeight d κ) := by
  unfold polarWeight
  fun_prop

theorem polarBartaFlux_contDiff (d : ℕ) (c κ : ℝ) :
    ContDiff ℝ ⊤ (polarBartaFlux d c κ) := by
  unfold polarBartaFlux
  fun_prop

theorem polarWeight_pos (d : ℕ) (κ : ℝ) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) : 0 < polarWeight d κ θ := by
  exact mul_pos (pow_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2) d) (Real.exp_pos _)

theorem hasDerivAt_polarWeight (d : ℕ) (κ θ : ℝ)
    (hd : 0 < d) (hs : Real.sin θ ≠ 0) :
    HasDerivAt (polarWeight d κ) (polarWeight d κ θ * polarDrift d κ θ) θ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Ne.symm (Nat.ne_of_lt hd))
  have h₁ := (Real.hasDerivAt_sin θ).pow (m + 1)
  have h₂ := (((Real.hasDerivAt_cos θ).const_mul κ).exp)
  have h : HasDerivAt (fun x => Real.sin x ^ (m + 1) * Real.exp (κ * Real.cos x))
      ((↑(m + 1) : ℝ) * Real.sin θ ^ (m + 1 - 1) * Real.cos θ * Real.exp (κ * Real.cos θ) +
        Real.sin θ ^ (m + 1) * (Real.exp (κ * Real.cos θ) * (κ * -Real.sin θ))) θ :=
    h₁.mul h₂
  have he :
      (↑(m + 1) : ℝ) * Real.sin θ ^ (m + 1 - 1) * Real.cos θ * Real.exp (κ * Real.cos θ) +
        Real.sin θ ^ (m + 1) * (Real.exp (κ * Real.cos θ) * (κ * -Real.sin θ)) =
        polarWeight m.succ κ θ * polarDrift m.succ κ θ := by
    simp [polarWeight, polarDrift, pow_succ]
    field_simp [hs]
    ring
  rw [← he]
  exact h

theorem hasDerivAt_polarBartaLog (c κ θ : ℝ) (hs : Real.sin θ ≠ 0) :
    HasDerivAt (polarBartaLog c κ)
      (-(1 / Real.sin θ ^ 2) + c * κ * Real.cos θ) θ := by
  have h₁ := (Real.hasDerivAt_cos θ).div (Real.hasDerivAt_sin θ) hs
  have h₂ := (Real.hasDerivAt_sin θ).const_mul (c * κ)
  have h : HasDerivAt (fun y => Real.cos y / Real.sin y + c * κ * Real.sin y)
      ((-Real.sin θ * Real.sin θ - Real.cos θ * Real.cos θ) / Real.sin θ ^ 2 +
        c * κ * Real.cos θ) θ := h₁.add h₂
  have hcalc :
      (-Real.sin θ * Real.sin θ - Real.cos θ * Real.cos θ) / Real.sin θ ^ 2 +
        c * κ * Real.cos θ = -(1 / Real.sin θ ^ 2) + c * κ * Real.cos θ := by
    have hnum : -Real.sin θ * Real.sin θ - Real.cos θ * Real.cos θ = -1 := by
      nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [hnum]
    ring
  rw [← hcalc]
  exact h

theorem polarBartaFlux_eq (d : ℕ) (c κ θ : ℝ) (hd : 0 < d)
    (hs : Real.sin θ ≠ 0) :
    polarBartaFlux d c κ θ = polarWeight d κ θ * polarBartaLog c κ θ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Ne.symm (Nat.ne_of_lt hd))
  simp only [polarBartaFlux, polarWeight, polarBartaLog, Nat.succ_sub_one, pow_succ]
  field_simp [hs]

theorem hasDerivAt_polarBartaFlux (d : ℕ) (c κ θ : ℝ) (hd : 0 < d)
    (hs : Real.sin θ ≠ 0) :
    HasDerivAt (polarBartaFlux d c κ)
      (polarWeight d κ θ *
        (polarDrift d κ θ * polarBartaLog c κ θ -
          1 / Real.sin θ ^ 2 + c * κ * Real.cos θ)) θ := by
  have h := (hasDerivAt_polarWeight d κ θ hd hs).mul
    (hasDerivAt_polarBartaLog c κ θ hs)
  have h' : HasDerivAt (fun x => polarWeight d κ x * polarBartaLog c κ x)
      (polarWeight d κ θ *
        (polarDrift d κ θ * polarBartaLog c κ θ -
          1 / Real.sin θ ^ 2 + c * κ * Real.cos θ)) θ := by
    convert h using 1; ring
  apply h'.congr_of_eventuallyEq
  filter_upwards [Real.continuous_sin.continuousAt.eventually_ne hs] with x hx
  exact polarBartaFlux_eq d c κ x hd hx

/-- The pointwise ground-state identity. The extra cosine potential
p κ cos is zero for the positive angular sector, and is κ cos in the
operator obtained by differentiating the radial equation. -/
theorem polarBartaPotential_identity (d : ℕ) (p c κ θ : ℝ)
    (hs : Real.sin θ ≠ 0) :
    (d : ℝ) / Real.sin θ ^ 2 + p * κ * Real.cos θ -
      (polarBartaLog c κ θ ^ 2 + polarDrift d κ θ * polarBartaLog c κ θ -
        1 / Real.sin θ ^ 2 + c * κ * Real.cos θ) =
    (d : ℝ) + 1 + (p + 1 - ((d : ℝ) + 3) * c) * κ * Real.cos θ +
      c * (1 - c) * κ ^ 2 * Real.sin θ ^ 2 := by
  have htrig : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  calc
    _ = ((d : ℝ) + 1) * (1 - Real.cos θ ^ 2) / Real.sin θ ^ 2 +
          (p + 1 - ((d : ℝ) + 3) * c) * κ * Real.cos θ +
          c * (1 - c) * κ ^ 2 * Real.sin θ ^ 2 := by
      unfold polarBartaLog polarDrift
      field_simp [hs]
      ring
    _ = _ := by rw [htrig]; field_simp [hs]

/-- Pointwise energy comparison with the exact divergence term.
This is the ground-state transform before integration, not an
assumed spectral estimate. -/
theorem polarBarta_energy_pointwise (d : ℕ) (p c κ : ℝ)
    (hd : 0 < d) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hc : ((d : ℝ) + 3) * c = p + 1)
    {θ u u' : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    ((d : ℝ) + 1) * polarWeight d κ θ * u ^ 2 +
        (deriv (polarBartaFlux d c κ) θ * u ^ 2 +
          polarBartaFlux d c κ θ * (2 * u * u')) ≤
      polarWeight d κ θ *
        (u' ^ 2 + ((d : ℝ) / Real.sin θ ^ 2 + p * κ * Real.cos θ) * u ^ 2) := by
  have hs := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have hw := (polarWeight_pos d κ hθ).le
  have hP := polarBartaPotential_identity d p c κ θ hs
  rw [show p + 1 - ((d : ℝ) + 3) * c = 0 by linarith,
    zero_mul, zero_mul, add_zero] at hP
  rw [(hasDerivAt_polarBartaFlux d c κ θ hd hs).deriv,
    polarBartaFlux_eq d c κ θ hd hs]
  have he₁ : 0 ≤ polarWeight d κ θ * (u' - polarBartaLog c κ θ * u) ^ 2 :=
    mul_nonneg hw (sq_nonneg _)
  have he₂ : 0 ≤ polarWeight d κ θ *
      (c * (1 - c) * κ ^ 2 * Real.sin θ ^ 2) * u ^ 2 :=
    mul_nonneg
      (mul_nonneg hw (mul_nonneg (mul_nonneg (mul_nonneg hc₀ (sub_nonneg.mpr hc₁))
        (sq_nonneg _)) (sq_nonneg _))) (sq_nonneg _)
  have he :
      polarWeight d κ θ *
          (u' ^ 2 + ((d : ℝ) / Real.sin θ ^ 2 + p * κ * Real.cos θ) * u ^ 2) -
        (((d : ℝ) + 1) * polarWeight d κ θ * u ^ 2 +
          (polarWeight d κ θ *
            (polarDrift d κ θ * polarBartaLog c κ θ -
              1 / Real.sin θ ^ 2 + c * κ * Real.cos θ) * u ^ 2 +
            polarWeight d κ θ * polarBartaLog c κ θ * (2 * u * u'))) =
        polarWeight d κ θ * (u' - polarBartaLog c κ θ * u) ^ 2 +
          polarWeight d κ θ * (c * (1 - c) * κ ^ 2 * Real.sin θ ^ 2) * u ^ 2 := by
    linear_combination (polarWeight d κ θ * u ^ 2) * hP
  linarith

end
end TruthMines.Core.Probability.VonMisesFisher
