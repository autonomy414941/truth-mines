module

public import TruthMines.Core.Analysis.BesselEnvelopes
public import TruthMines.Results.UnitDistanceDensity4D.BesselKernels

/-!
# Backwards-Compatible Re-Exports of Bessel Series, Pohlke Energy, and Hankel WKB Envelopes

The shared Taylor remainder, Wallis alternating Bessel series, Pohlke `[4, ∞)` ODE energy, and
`M = 3` Hankel WKB `[16, ∞)` bounds live in `TruthMines.Core.Analysis.BesselEnvelopes` and are re-exported
here in `TruthMines.UnitDistanceDensity4D` so existing packages and concurrent branches resolve
unchanged.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity4D

export TruthMines.Core.Analysis.BesselEnvelopes (
  taylorRem
  hasDerivAt_taylorRem
  taylorRem_zero
  abs_taylorRem_le
  sinSeq
  sinSeq_mod_four
  sinSeq_mod_four_succ
  hasDerivAt_sinSeq
  abs_sinSeq_le_one
  sin_add_nat_mul_pi_div_two
  cosPoly10
  sinPoly11
  abs_cos_sub_cosPoly10_le
  abs_sin_sub_sinPoly11_le
  cosTaylor
  abs_cos_sub_cosTaylor_le
  integral_sin_pow_two_mul
  integral_cos_pow_two_mul
  integral_cos_pow_two_mul_mul_sin_sq
  besselJ0Series
  omega4Series
  abs_besselJ_zero_sub_series_le
  abs_omega4_sub_series_le
  ratJ0Series
  ratOmega4Series
  ratJ0Series_cast
  ratOmega4Series_cast
  pohlkeEnergy
  abs_besselJ_one_le_inv_sqrt
  abs_besselJ_two_le_inv_sqrt
  abs_besselJ_three_le_inv_sqrt
  abs_omega4_le_two_div_x_sqrt
  abs_omega4Deriv2_le_decay
  abs_besselJ2Deriv2_le_decay
  hankelAmp
  hankelP1
  hankelQ1
  hankelH1
  hankelP2
  hankelQ2
  hankelH2
  abs_sqrt_mul_besselJ_one_sub_hankelH1_le
  abs_omega4_sub_two_hankelH1_div_le
  abs_sqrt_mul_besselJ_two_sub_hankelH2_le
  abs_besselJ_two_sub_hankelH2_div_le
)

/-- `M`-term alternating Taylor polynomial of `J₂(x) = Ω₄(x) - J₀(x)`. -/
noncomputable def besselJ2Series (M : ℕ) (x : ℝ) : ℝ :=
  omega4Series M x - besselJ0Series M x

theorem abs_besselJ_two_sub_series_le (M : ℕ) (x : ℝ) :
    |besselJ 2 x - besselJ2Series M x| ≤
      (x ^ 2 / 4) ^ M / ((M.factorial : ℝ) * ((M + 1).factorial : ℝ)) +
        (x ^ 2 / 4) ^ M / ((M.factorial : ℝ) ^ 2) := by
  have hj2 : besselJ 2 x = omega4 x - besselJ 0 x := by
    linarith [omega4_eq_besselJ_zero_add_two x]
  unfold besselJ2Series
  rw [hj2]
  have hsplit : (omega4 x - besselJ 0 x) - (omega4Series M x - besselJ0Series M x) =
      (omega4 x - omega4Series M x) - (besselJ 0 x - besselJ0Series M x) := by ring
  rw [hsplit]
  exact (abs_sub _ _).trans
    (add_le_add (abs_omega4_sub_series_le M x) (abs_besselJ_zero_sub_series_le M x))

end TruthMines.UnitDistanceDensity4D
