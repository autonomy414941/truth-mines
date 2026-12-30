module

public import TruthMines.Results.UnitDistanceDensity10D.SphericalProfiles

/-!
# Twelve-Dimensional Spherical Bessel Profile `Ω₁₂` and Analytic Envelopes

Builds the twelve-dimensional radial Fourier profile `omega12` (`Ω₁₂(x) = 3840 J₅(x) / x⁵`) on top
of `TruthMines.UnitDistanceDensity10D.SphericalProfiles`:

1. **Smooth Entire Definition & Integral Representation**:
   `omega12 x = J₀(x) + (5 / 3) J₂(x) + (20 / 21) J₄(x) + (5 / 14) J₆(x) + (5 / 63) J₈(x) + (1 / 126) J₁₀(x)`
   `= (256 / (63π)) ∫₀^π cos(x cos θ) sin¹⁰ θ dθ`.
2. **Exact Bessel Recurrences & Scale-Derivative Rung**:
   `x² Ω₁₂(x) = 80 (Ω₁₀(x) - Ω₈(x))`, `x⁵ Ω₁₂(x) = 3840 J₅(x)`,
   `x Ω₁₂'(x) = 10 (Ω₁₀(x) - Ω₁₂(x))`,
   `x² Ω₁₂''(x) = 80 Ω₈(x) - 190 Ω₁₀(x) + 110 Ω₁₂(x)`.
3. **Alternating Power Series, Near-Origin Quadratic Bound, Quintic Tail Bound, and Taylor Envelopes**:
   `|omega12 x - omega12Series M x| ≤ 120 (x² / 4)^M / (M! (M + 5)!)`,
   `|omega12 x - 1| ≤ x² / 24`, `|omega12 x| ≤ 3840 / x⁵` (`x ≥ 4`),
   and global `(1 / 4) (y - y₀)²` plus `[16, ∞)` decaying `(1 / y_lo²) (y - y₀)²` Taylor bounds.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity12D

open TruthMines.UnitDistanceDensity10D
  (omega8 omega8_eq_sphericalOmega cube_mul_omega8_eq_48_besselJ_3 abs_omega8_le_24_div_cube
   abs_taylor_first_of_deriv2_le omega10 omega10_eq_sphericalOmega
   pow_4_mul_omega10_eq_besselJ_4 abs_omega10_le_div_pow_4)

noncomputable section

open MeasureTheory Set Filter Topology
open TruthMines.UnitDistanceDensity4D
open TruthMines.Core.Geometry.SphericalRotationalAverage

/-- Twelve-dimensional spherical radial Fourier profile
`Ω₁₂(x) = J₀(x) + (5/3) J₂(x) + (20/21) J₄(x) + (5/14) J₆(x) + (5/63) J₈(x) + (1/126) J₁₀(x)`. -/
def omega12 (x : ℝ) : ℝ :=
  besselJ 0 x + (5 / 3 : ℝ) * besselJ 2 x + (20 / 21 : ℝ) * besselJ 4 x +
    (5 / 14 : ℝ) * besselJ 6 x + (5 / 63 : ℝ) * besselJ 8 x + (1 / 126 : ℝ) * besselJ 10 x

/-- First derivative of `omega12`. -/
def omega12Deriv (x : ℝ) : ℝ :=
  -(1 / 6 : ℝ) * besselJ 1 x - (5 / 14 : ℝ) * besselJ 3 x - (25 / 84 : ℝ) * besselJ 5 x -
    (5 / 36 : ℝ) * besselJ 7 x - (1 / 28 : ℝ) * besselJ 9 x - (1 / 252 : ℝ) * besselJ 11 x

/-- Second derivative of `omega12`. -/
def omega12Deriv2 (x : ℝ) : ℝ :=
  -(1 / 12 : ℝ) * besselJ 0 x - (2 / 21 : ℝ) * besselJ 2 x + (5 / 168 : ℝ) * besselJ 4 x +
    (5 / 63 : ℝ) * besselJ 6 x + (13 / 252 : ℝ) * besselJ 8 x + (1 / 63 : ℝ) * besselJ 10 x +
    (1 / 504 : ℝ) * besselJ 12 x

@[simp] theorem omega12_zero : omega12 0 = 1 := by
  unfold omega12
  rw [besselJ_zero_at_zero, besselJ_succ_at_zero 1, besselJ_succ_at_zero 3,
      besselJ_succ_at_zero 5, besselJ_succ_at_zero 7, besselJ_succ_at_zero 9]
  ring

theorem sq_mul_omega12_eq_sub (x : ℝ) :
    x ^ 2 * omega12 x = 80 * (omega10 x - omega8 x) := by
  have r0 := mul_besselJ_add_eq 0 x
  have r2 := mul_besselJ_add_eq 2 x
  have r4 := mul_besselJ_add_eq 4 x
  have r6 := mul_besselJ_add_eq 6 x
  have r8 := mul_besselJ_add_eq 8 x
  push_cast at r0 r2 r4 r6 r8
  have rx0 : x * (x * (besselJ 0 x + besselJ 2 x)) = x * (2 * 1 * besselJ 1 x) := by rw [r0]
  have rx2 : x * (x * (besselJ 2 x + besselJ 4 x)) = x * (2 * 3 * besselJ 3 x) := by rw [r2]
  have rx4 : x * (x * (besselJ 4 x + besselJ 6 x)) = x * (2 * 5 * besselJ 5 x) := by rw [r4]
  have rx6 : x * (x * (besselJ 6 x + besselJ 8 x)) = x * (2 * 7 * besselJ 7 x) := by rw [r6]
  have rx8 : x * (x * (besselJ 8 x + besselJ 10 x)) = x * (2 * 9 * besselJ 9 x) := by rw [r8]
  have r1 := mul_besselJ_add_eq 1 x
  have r3 := mul_besselJ_add_eq 3 x
  have r5 := mul_besselJ_add_eq 5 x
  have r7 := mul_besselJ_add_eq 7 x
  push_cast at r1 r3 r5 r7
  unfold omega12 omega10 omega8
  linarith

theorem omega12_eq_sphericalOmega : omega12 = sphericalOmega 12 := by
  apply eq_sphericalOmega_add_two (by decide : 4 ≤ 10) omega12_zero
  intro x
  rw [sq_mul_omega12_eq_sub, omega10_eq_sphericalOmega, omega8_eq_sphericalOmega]
  norm_num

theorem continuous_omega12 : Continuous omega12 := by
  rw [omega12_eq_sphericalOmega]
  exact continuous_sphericalOmega 12

theorem wallisIntegral_10 : wallisIntegral 10 = 63 * Real.pi / 256 := by
  have h := integral_sin_pow_two_mul 5
  norm_num [Nat.factorial] at h
  unfold wallisIntegral
  rw [h]
  ring

/-- Exact spherical integral representation of `Ω₁₂`:
`omega12 x = (256 / (63 * π)) * ∫ θ in (0)..π, cos (x * cos θ) * (sin θ)^10`. -/
theorem omega12_eq_integral (x : ℝ) :
    omega12 x =
      (256 / (63 * Real.pi)) * ∫ θ in (0 : ℝ)..Real.pi,
        Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 10 := by
  rw [omega12_eq_sphericalOmega]
  unfold sphericalOmega
  norm_num [wallisIntegral_10]

theorem omega12_neg (x : ℝ) : omega12 (-x) = omega12 x := by
  rw [omega12_eq_sphericalOmega]
  exact sphericalOmega_neg 12 x

theorem abs_omega12_le_one (x : ℝ) : |omega12 x| ≤ 1 := by
  rw [omega12_eq_sphericalOmega]
  exact abs_sphericalOmega_le_one 12 x

theorem pow_5_mul_omega12_eq_besselJ_5 (x : ℝ) :
    x ^ 5 * omega12 x = 3840 * besselJ 5 x := by
  by_cases hx : x = 0
  · subst hx
    simp [besselJ_succ_at_zero 4]
  · apply mul_left_cancel₀ hx
    have h12 := sq_mul_omega12_eq_sub x
    have h10 := pow_4_mul_omega10_eq_besselJ_4 x
    have h8 := cube_mul_omega8_eq_48_besselJ_3 x
    have r3 := mul_besselJ_add_eq 3 x
    push_cast at r3
    calc x * (x ^ 5 * omega12 x)
      _ = x ^ 4 * (x ^ 2 * omega12 x) := by ring
      _ = x ^ 4 * (80 * (omega10 x - omega8 x)) := by rw [h12]
      _ = 80 * (x ^ 4 * omega10 x) - 80 * x * (x ^ 3 * omega8 x) := by ring
      _ = 80 * (384 * besselJ 4 x) - 80 * x * (48 * besselJ 3 x) := by rw [h10, h8]
      _ = 3840 * (2 * 4 * besselJ 4 x) - 3840 * x * besselJ 3 x := by ring
      _ = 3840 * (x * (besselJ 3 x + besselJ 5 x)) - 3840 * x * besselJ 3 x := by rw [← r3]
      _ = x * (3840 * besselJ 5 x) := by ring

theorem hasDerivAt_omega12 (x : ℝ) : HasDerivAt omega12 (omega12Deriv x) x := by
  unfold omega12 omega12Deriv
  have h0 := hasDerivAt_besselJ_zero x
  have h2 := hasDerivAt_besselJ_succ 1 x
  have h4 := hasDerivAt_besselJ_succ 3 x
  have h6 := hasDerivAt_besselJ_succ 5 x
  have h8 := hasDerivAt_besselJ_succ 7 x
  have h10 := hasDerivAt_besselJ_succ 9 x
  refine (((((h0.add (h2.const_mul (5 / 3 : ℝ))).add (h4.const_mul (20 / 21 : ℝ))).add
    (h6.const_mul (5 / 14 : ℝ))).add (h8.const_mul (5 / 63 : ℝ))).add
    (h10.const_mul (1 / 126 : ℝ))).congr_deriv ?_
  ring

theorem omega12Deriv_eq_sphericalOmegaDeriv :
    omega12Deriv = sphericalOmegaDeriv 12 := by
  funext x
  have h := hasDerivAt_omega12 x
  rw [omega12_eq_sphericalOmega] at h
  exact h.unique (hasDerivAt_sphericalOmega 12 x)

theorem mul_omega12Deriv_eq (x : ℝ) :
    x * omega12Deriv x = 10 * (omega10 x - omega12 x) := by
  rw [omega12Deriv_eq_sphericalOmegaDeriv, omega12_eq_sphericalOmega, omega10_eq_sphericalOmega]
  simpa using mul_sphericalOmegaDeriv (by decide : 4 ≤ 12) x

theorem hasDerivAt_omega12_scale (t : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (fun s : ℝ => omega12 (s * t))
      (10 * (omega10 (ρ * t) - omega12 (ρ * t)) / ρ) ρ := by
  rw [omega12_eq_sphericalOmega, omega10_eq_sphericalOmega]
  simpa using hasDerivAt_sphericalOmega_scale (by decide : 4 ≤ 12) t hρ

theorem hasDerivAt_omega12Deriv (x : ℝ) : HasDerivAt omega12Deriv (omega12Deriv2 x) x := by
  unfold omega12Deriv omega12Deriv2
  have h1 := hasDerivAt_besselJ_succ 0 x
  have h3 := hasDerivAt_besselJ_succ 2 x
  have h5 := hasDerivAt_besselJ_succ 4 x
  have h7 := hasDerivAt_besselJ_succ 6 x
  have h9 := hasDerivAt_besselJ_succ 8 x
  have h11 := hasDerivAt_besselJ_succ 10 x
  refine ((((((h1.const_mul (-(1 / 6 : ℝ))).sub (h3.const_mul (5 / 14 : ℝ))).sub
    (h5.const_mul (25 / 84 : ℝ))).sub (h7.const_mul (5 / 36 : ℝ))).sub
    (h9.const_mul (1 / 28 : ℝ))).sub (h11.const_mul (1 / 252 : ℝ))).congr_deriv ?_
  ring

theorem omega12Deriv2_eq_sphericalOmegaDeriv2 :
    omega12Deriv2 = sphericalOmegaDeriv2 12 := by
  funext x
  have h := hasDerivAt_omega12Deriv x
  rw [omega12Deriv_eq_sphericalOmegaDeriv] at h
  exact h.unique (hasDerivAt_sphericalOmegaDeriv 12 x)

theorem sq_mul_omega12Deriv2_eq (x : ℝ) :
    x ^ 2 * omega12Deriv2 x = 80 * omega8 x - 190 * omega10 x + 110 * omega12 x := by
  have h := sphericalOmega_ode (by decide : 2 ≤ 12) x
  rw [← omega12Deriv2_eq_sphericalOmegaDeriv2, ← omega12Deriv_eq_sphericalOmegaDeriv,
    ← omega12_eq_sphericalOmega] at h
  norm_num at h
  linear_combination x * h - 11 * mul_omega12Deriv_eq x - sq_mul_omega12_eq_sub x

theorem integral_cos_pow_2_mul_mul_sin_pow_10 (m : ℕ) :
    (∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ) ^ (2 * m) * (Real.sin θ) ^ 10) =
      (945 * Real.pi / 32) * ((2 * m).factorial : ℝ) /
        (4 ^ m * ((m.factorial : ℝ) * ((m + 5).factorial : ℝ))) := by
  have h := wallisCosMoment_even 5 m
  norm_num [show Nat.factorial 5 = 120 by decide, wallisIntegral_10] at h
  unfold wallisCosMoment at h
  rw [h]
  ring

/-- `M`-term alternating Taylor polynomial of `Ω₁₂(x)`:
`∑_{m < M} (-1)^m * 120 * (x² / 4)^m / (m! (m + 5)!)`. -/
def omega12Series (M : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range M, (-1 : ℝ) ^ m * 120 * (x ^ 2 / 4) ^ m /
    ((m.factorial : ℝ) * ((m + 5).factorial : ℝ))

theorem abs_omega12_sub_series_le (M : ℕ) (x : ℝ) :
    |omega12 x - omega12Series M x| ≤
      120 * (x ^ 2 / 4) ^ M / ((M.factorial : ℝ) * ((M + 5).factorial : ℝ)) := by
  rw [omega12_eq_sphericalOmega]
  simpa [omega12Series, show Nat.factorial 5 = 120 by decide] using
    abs_sphericalOmega_sub_even_series_le 5 M x

theorem abs_omega12_sub_one_le (x : ℝ) : |omega12 x - 1| ≤ x ^ 2 / 24 := by
  have h := abs_omega12_sub_series_le 1 x
  have hser : omega12Series 1 x = 1 := by unfold omega12Series; norm_num [Nat.factorial]
  have hrem : 120 * (x ^ 2 / 4) ^ 1 / (((1 : ℕ).factorial : ℝ) * ((6 : ℕ).factorial : ℝ)) =
      x ^ 2 / 24 := by norm_num [Nat.factorial]; ring
  rwa [hser, hrem] at h

/-- Pure rational quintic tail bound `|Ω₁₂(x)| ≤ 3840 / x⁵` for all `x ≥ 4`. -/
theorem abs_omega12_le_div_pow_5 {x : ℝ} (hx : 4 ≤ x) :
    |omega12 x| ≤ 3840 / x ^ 5 := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hx5_pos : 0 < x ^ 5 := pow_pos hx_pos 5
  have heq : omega12 x = 3840 * besselJ 5 x / x ^ 5 := by
    rw [eq_div_iff hx5_pos.ne', mul_comm, pow_5_mul_omega12_eq_besselJ_5]
  rw [heq, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3840), abs_of_pos hx5_pos]
  calc 3840 * |besselJ 5 x| / x ^ 5
    _ ≤ 3840 * 1 / x ^ 5 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (abs_besselJ_le_one 5 x) (by norm_num))
          hx5_pos.le
    _ = 3840 / x ^ 5 := by ring

theorem abs_omega12Deriv2_le_half (x : ℝ) : |omega12Deriv2 x| ≤ 1 / 2 := by
  rw [omega12Deriv2_eq_sphericalOmegaDeriv2]
  exact (abs_sphericalOmegaDeriv2_le (by decide : 2 ≤ 12) x).trans (by norm_num)

/-- Tighter `[16, ∞)` second-derivative decay `|Ω₁₂''(x)| ≤ 2 / x²`. -/
theorem abs_omega12Deriv2_le_decay_large {x : ℝ} (hx : 16 ≤ x) :
    |omega12Deriv2 x| ≤ 2 / x ^ 2 := by
  have hx4 : 4 ≤ x := by linarith
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx_pos
  have hom8 : |omega8 x| ≤ 3 / 512 := by
    refine (abs_omega8_le_24_div_cube hx4).trans ?_
    have : (4096 : ℝ) ≤ x ^ 3 := by nlinarith
    calc 24 / x ^ 3 ≤ 24 / 4096 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) this
      _ = 3 / 512 := by norm_num
  have hom10 : |omega10 x| ≤ 3 / 512 := by
    refine (abs_omega10_le_div_pow_4 hx4).trans ?_
    have hx2_ge : (256 : ℝ) ≤ x ^ 2 := by nlinarith
    have : (65536 : ℝ) ≤ x ^ 4 := by nlinarith
    calc 384 / x ^ 4 ≤ 384 / 65536 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) this
      _ = 3 / 512 := by norm_num
  have hom12 : |omega12 x| ≤ 15 / 4096 := by
    refine (abs_omega12_le_div_pow_5 hx4).trans ?_
    have hx2_ge : (256 : ℝ) ≤ x ^ 2 := by nlinarith
    have hx4_ge : (65536 : ℝ) ≤ x ^ 4 := by nlinarith
    have : (1048576 : ℝ) ≤ x ^ 5 := by nlinarith
    calc 3840 / x ^ 5 ≤ 3840 / 1048576 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) this
      _ = 15 / 4096 := by norm_num
  have heq : omega12Deriv2 x = (80 * omega8 x - 190 * omega10 x + 110 * omega12 x) / x ^ 2 := by
    rw [eq_div_iff hx2_pos.ne', mul_comm, sq_mul_omega12Deriv2_eq]
  rw [heq, abs_div, abs_of_pos hx2_pos]
  refine div_le_div_of_nonneg_right ?_ hx2_pos.le
  rw [abs_le] at hom8 hom10 hom12 ⊢
  constructor <;> linarith

theorem abs_omega12_taylor_first_sub_le (y₀ y : ℝ) :
    |omega12 y - (omega12 y₀ + omega12Deriv y₀ * (y - y₀))| ≤ (1 / 4 : ℝ) * (y - y₀) ^ 2 := by
  have h := abs_taylor_first_of_deriv2_le (y_lo := min y₀ y) (M := 1 / 2)
    (min_le_left _ _) (min_le_right _ _)
    (fun z _ => hasDerivAt_omega12 z)
    (fun z _ => hasDerivAt_omega12Deriv z)
    (fun z _ => abs_omega12Deriv2_le_half z)
  linarith

theorem abs_omega12_taylor_first_sub_le_decay_large {y_lo y₀ y : ℝ} (hylo : 16 ≤ y_lo)
    (hy₀ : y_lo ≤ y₀) (hy : y_lo ≤ y) :
    |omega12 y - (omega12 y₀ + omega12Deriv y₀ * (y - y₀))| ≤
      (1 / y_lo ^ 2) * (y - y₀) ^ 2 := by
  have hylo_pos : 0 < y_lo := lt_of_lt_of_le (by norm_num) hylo
  have h := abs_taylor_first_of_deriv2_le (y_lo := y_lo) (M := 2 / y_lo ^ 2)
    hy₀ hy
    (fun z _ => hasDerivAt_omega12 z)
    (fun z _ => hasDerivAt_omega12Deriv z)
    (fun z hz => (abs_omega12Deriv2_le_decay_large (hylo.trans hz)).trans
      (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hylo_pos)
        (sq_le_sq' (by linarith) hz)))
  have hrew : (2 / y_lo ^ 2) / 2 = 1 / y_lo ^ 2 := by ring
  rwa [hrew] at h

end

end TruthMines.UnitDistanceDensity12D
