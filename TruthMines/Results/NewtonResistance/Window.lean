module

public import TruthMines.Results.NewtonResistance.RadialPrice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The angular perturbation is multiplied by a quadratic window vanishing
at both ends of the rim. Its size, slope and curvature match the
frequency bounds in the angular Taylor estimate. -/

@[expose] public noncomputable section

open scoped Classical
namespace TruthMines.Results.NewtonResistance

def window (L d : ℝ) := d * (L - d)

variable {L d : ℝ}

theorem window_bounds (hd : 0 ≤ d) (hd' : d ≤ L) :
    0 ≤ window L d ∧ window L d ≤ L ^ 2 / 4 :=
  ⟨mul_nonneg hd (sub_nonneg.mpr hd'), by unfold window; nlinarith [sq_nonneg (L - 2 * d)]⟩

theorem window_slope (hd : 0 ≤ d) (hd' : d ≤ L) : |L - 2 * d| ≤ L :=
  abs_le.mpr ⟨by linarith, by linarith⟩

/-- Error estimate for the product rule, retaining the powers of L. -/
theorem window_remainder {q a w C E b N : ℝ}
    (hL : L ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ L) (hN : 0 ≤ N) (hn : N * L ≤ 6)
    (hq : |q| ≤ w) (ha : |q - a| ≤ w ^ 2)
    (hc : |C| ≤ 1 / 1000) (he : |E| ≤ 1 / 1000)
    (hfirst : |E - C| ≤ 2 / 1000 * N * w)
    (hsecond : |E - C + b| ≤ 10 / 1000 * N ^ 2 * w ^ 2) :
    |window L (d + q) * E - window L d * C -
      ((L - 2 * d) * a * C - window L d * b)| ≤ w ^ 2 / 4 := by
  have hw := (abs_nonneg _).trans hq
  have hL0 := hd.trans hd'
  have h1 : |q ^ 2 * E| ≤ w ^ 2 / 1000 := by
    rw [abs_mul, abs_pow]
    linarith [mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hq 2) he (abs_nonneg _) (sq_nonneg w)]
  have hs := window_slope hd hd'
  have h2 : |(L - 2 * d) * (q - a) * C| ≤ w ^ 2 / 1000 := by
    rw [abs_mul, abs_mul]
    have hh := mul_le_mul (hs.trans hL) ha (abs_nonneg _) (by norm_num)
    linarith [mul_le_mul hh hc (abs_nonneg _) (by positivity)]
  have h3 : |(L - 2 * d) * q * (E - C)| ≤ 12 / 1000 * w ^ 2 := by
    rw [abs_mul, abs_mul]
    have hh := mul_le_mul hs hq (abs_nonneg _) hL0
    linarith [mul_le_mul hh hfirst (abs_nonneg _) (by positivity),
      mul_le_mul_of_nonneg_right hn (sq_nonneg w)]
  have h4 : |window L d * (E - C + b)| ≤ 90 / 1000 * w ^ 2 := by
    obtain ⟨hl, hh⟩ := window_bounds hd hd'
    rw [abs_mul, abs_of_nonneg hl]
    have hn' := pow_le_pow_left₀ (mul_nonneg hN hL0) hn 2
    linarith [mul_le_mul hh hsecond (abs_nonneg _) (by positivity),
      mul_le_mul_of_nonneg_right hn' (sq_nonneg w)]
  have hident : window L (d + q) * E - window L d * C -
      ((L - 2 * d) * a * C - window L d * b) =
      -(q ^ 2 * E) + (L - 2 * d) * (q - a) * C +
      (L - 2 * d) * q * (E - C) + window L d * (E - C + b) := by
    unfold window
    ring
  rw [hident]
  obtain ⟨h11, h12⟩ := abs_le.mp h1
  obtain ⟨h21, h22⟩ := abs_le.mp h2
  obtain ⟨h31, h32⟩ := abs_le.mp h3
  obtain ⟨h41, h42⟩ := abs_le.mp h4
  apply abs_le.mpr
  constructor <;> linarith [sq_nonneg w]

end TruthMines.Results.NewtonResistance
