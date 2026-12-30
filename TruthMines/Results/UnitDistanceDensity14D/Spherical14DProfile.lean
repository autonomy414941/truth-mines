module

public import TruthMines.Results.UnitDistanceDensity12D.Spherical12DProfile

/-!
# Fourteen-Dimensional Spherical Bessel Profile `Ω₁₄` and Analytic Envelopes

Builds the fourteen-dimensional radial Fourier profile `omega14` (`Ω₁₄(x) = 46080 J₆(x) / x⁶`) on
top of `TruthMines.UnitDistanceDensity12D.Spherical12DProfile`:

1. **Smooth Entire Definition & Integral Representation**:
   `omega14 x = J₀(x) + (12 / 7) J₂(x) + (15 / 14) J₄(x) + (10 / 21) J₆(x) + (1 / 7) J₈(x) + (2 / 77) J₁₀(x) + (1 / 462) J₁₂(x)`
   `= (1024 / (231π)) ∫₀^π cos(x cos θ) sin¹² θ dθ`.
2. **Exact Bessel Recurrences & Scale-Derivative Rung**:
   `x² Ω₁₄(x) = 120 (Ω₁₂(x) - Ω₁₀(x))`, `x⁶ Ω₁₄(x) = 46080 J₆(x)`,
   `x Ω₁₄'(x) = 12 (Ω₁₂(x) - Ω₁₄(x))`,
   `x² Ω₁₄''(x) = 120 Ω₁₀(x) - 276 Ω₁₂(x) + 156 Ω₁₄(x)`.
3. **Alternating Power Series, Near-Origin Quadratic Bound, Sextic Tail Bound, and Taylor Envelopes**:
   `|omega14 x - omega14Series M x| ≤ 720 (x² / 4)^M / (M! (M + 6)!)`,
   `|omega14 x - 1| ≤ x² / 28`, `|omega14 x| ≤ 46080 / x⁶` (`x ≥ 4`),
   and global `(1 / 4) (y - y₀)²` plus `[16, ∞)` decaying `(2 / y_lo²) (y - y₀)²` Taylor bounds.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity14D

open TruthMines.UnitDistanceDensity10D
  (abs_taylor_first_of_deriv2_le omega10 omega10_eq_sphericalOmega
   pow_4_mul_omega10_eq_besselJ_4 abs_omega10_le_div_pow_4)
open TruthMines.UnitDistanceDensity12D
  (omega12 omega12_eq_sphericalOmega pow_5_mul_omega12_eq_besselJ_5 abs_omega12_le_div_pow_5)

noncomputable section

open MeasureTheory Set Filter Topology
open TruthMines.UnitDistanceDensity4D
open TruthMines.Core.Geometry.SphericalRotationalAverage

/-- Fourteen-dimensional spherical radial Fourier profile
`Ω₁₄(x) = J₀(x) + (12/7) J₂(x) + (15/14) J₄(x) + (10/21) J₆(x) + (1/7) J₈(x) + (2/77) J₁₀(x) + (1/462) J₁₂(x)`. -/
def omega14 (x : ℝ) : ℝ :=
  besselJ 0 x + (12 / 7 : ℝ) * besselJ 2 x + (15 / 14 : ℝ) * besselJ 4 x +
    (10 / 21 : ℝ) * besselJ 6 x + (1 / 7 : ℝ) * besselJ 8 x + (2 / 77 : ℝ) * besselJ 10 x +
    (1 / 462 : ℝ) * besselJ 12 x

/-- First derivative of `omega14`. -/
def omega14Deriv (x : ℝ) : ℝ :=
  -(1 / 7 : ℝ) * besselJ 1 x - (9 / 28 : ℝ) * besselJ 3 x - (25 / 84 : ℝ) * besselJ 5 x -
    (1 / 6 : ℝ) * besselJ 7 x - (9 / 154 : ℝ) * besselJ 9 x - (1 / 84 : ℝ) * besselJ 11 x -
    (1 / 924 : ℝ) * besselJ 13 x

/-- Second derivative of `omega14`. -/
def omega14Deriv2 (x : ℝ) : ℝ :=
  -(1 / 14 : ℝ) * besselJ 0 x - (5 / 56 : ℝ) * besselJ 2 x + (1 / 84 : ℝ) * besselJ 4 x +
    (11 / 168 : ℝ) * besselJ 6 x + (25 / 462 : ℝ) * besselJ 8 x + (43 / 1848 : ℝ) * besselJ 10 x +
    (5 / 924 : ℝ) * besselJ 12 x + (1 / 1848 : ℝ) * besselJ 14 x

@[simp] theorem omega14_zero : omega14 0 = 1 := by
  unfold omega14
  rw [besselJ_zero_at_zero, besselJ_succ_at_zero 1, besselJ_succ_at_zero 3,
      besselJ_succ_at_zero 5, besselJ_succ_at_zero 7, besselJ_succ_at_zero 9,
      besselJ_succ_at_zero 11]
  ring

theorem sq_mul_omega14_eq_sub (x : ℝ) :
    x ^ 2 * omega14 x = 120 * (omega12 x - omega10 x) := by
  have r0 := mul_besselJ_add_eq 0 x
  have r2 := mul_besselJ_add_eq 2 x
  have r4 := mul_besselJ_add_eq 4 x
  have r6 := mul_besselJ_add_eq 6 x
  have r8 := mul_besselJ_add_eq 8 x
  have r10 := mul_besselJ_add_eq 10 x
  push_cast at r0 r2 r4 r6 r8 r10
  have rx0 : x * (x * (besselJ 0 x + besselJ 2 x)) = x * (2 * 1 * besselJ 1 x) := by rw [r0]
  have rx2 : x * (x * (besselJ 2 x + besselJ 4 x)) = x * (2 * 3 * besselJ 3 x) := by rw [r2]
  have rx4 : x * (x * (besselJ 4 x + besselJ 6 x)) = x * (2 * 5 * besselJ 5 x) := by rw [r4]
  have rx6 : x * (x * (besselJ 6 x + besselJ 8 x)) = x * (2 * 7 * besselJ 7 x) := by rw [r6]
  have rx8 : x * (x * (besselJ 8 x + besselJ 10 x)) = x * (2 * 9 * besselJ 9 x) := by rw [r8]
  have rx10 : x * (x * (besselJ 10 x + besselJ 12 x)) = x * (2 * 11 * besselJ 11 x) := by rw [r10]
  have r1 := mul_besselJ_add_eq 1 x
  have r3 := mul_besselJ_add_eq 3 x
  have r5 := mul_besselJ_add_eq 5 x
  have r7 := mul_besselJ_add_eq 7 x
  have r9 := mul_besselJ_add_eq 9 x
  push_cast at r1 r3 r5 r7 r9
  unfold omega14 omega12 omega10
  linarith

theorem omega14_eq_sphericalOmega : omega14 = sphericalOmega 14 := by
  apply eq_sphericalOmega_add_two (by decide : 4 ≤ 12) omega14_zero
  intro x
  rw [sq_mul_omega14_eq_sub, omega12_eq_sphericalOmega, omega10_eq_sphericalOmega]
  norm_num

theorem continuous_omega14 : Continuous omega14 := by
  rw [omega14_eq_sphericalOmega]
  exact continuous_sphericalOmega 14

theorem wallisIntegral_12 : wallisIntegral 12 = 231 * Real.pi / 1024 := by
  have h := integral_sin_pow_two_mul 6
  norm_num [Nat.factorial] at h
  unfold wallisIntegral
  rw [h]
  ring

/-- Exact spherical integral representation of `Ω₁₄`:
`omega14 x = (1024 / (231 * π)) * ∫ θ in (0)..π, cos (x * cos θ) * (sin θ)^12`. -/
theorem omega14_eq_integral (x : ℝ) :
    omega14 x =
      (1024 / (231 * Real.pi)) * ∫ θ in (0 : ℝ)..Real.pi,
        Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 12 := by
  rw [omega14_eq_sphericalOmega]
  unfold sphericalOmega
  norm_num [wallisIntegral_12]

theorem omega14_neg (x : ℝ) : omega14 (-x) = omega14 x := by
  rw [omega14_eq_sphericalOmega]
  exact sphericalOmega_neg 14 x

theorem abs_omega14_le_one (x : ℝ) : |omega14 x| ≤ 1 := by
  rw [omega14_eq_sphericalOmega]
  exact abs_sphericalOmega_le_one 14 x

theorem pow_6_mul_omega14_eq_besselJ_6 (x : ℝ) :
    x ^ 6 * omega14 x = 46080 * besselJ 6 x := by
  by_cases hx : x = 0
  · subst hx
    simp [besselJ_succ_at_zero 5]
  · apply mul_left_cancel₀ hx
    have h14 := sq_mul_omega14_eq_sub x
    have h12 := pow_5_mul_omega12_eq_besselJ_5 x
    have h10 := pow_4_mul_omega10_eq_besselJ_4 x
    have r4 := mul_besselJ_add_eq 4 x
    push_cast at r4
    calc x * (x ^ 6 * omega14 x)
      _ = x ^ 5 * (x ^ 2 * omega14 x) := by ring
      _ = x ^ 5 * (120 * (omega12 x - omega10 x)) := by rw [h14]
      _ = 120 * (x ^ 5 * omega12 x) - 120 * x * (x ^ 4 * omega10 x) := by ring
      _ = 120 * (3840 * besselJ 5 x) - 120 * x * (384 * besselJ 4 x) := by rw [h12, h10]
      _ = 46080 * (2 * 5 * besselJ 5 x) - 46080 * x * besselJ 4 x := by ring
      _ = 46080 * (x * (besselJ 4 x + besselJ 6 x)) - 46080 * x * besselJ 4 x := by rw [← r4]
      _ = x * (46080 * besselJ 6 x) := by ring

theorem hasDerivAt_omega14 (x : ℝ) : HasDerivAt omega14 (omega14Deriv x) x := by
  unfold omega14 omega14Deriv
  have h0 := hasDerivAt_besselJ_zero x
  have h2 := hasDerivAt_besselJ_succ 1 x
  have h4 := hasDerivAt_besselJ_succ 3 x
  have h6 := hasDerivAt_besselJ_succ 5 x
  have h8 := hasDerivAt_besselJ_succ 7 x
  have h10 := hasDerivAt_besselJ_succ 9 x
  have h12 := hasDerivAt_besselJ_succ 11 x
  refine ((((((h0.add (h2.const_mul (12 / 7 : ℝ))).add (h4.const_mul (15 / 14 : ℝ))).add
    (h6.const_mul (10 / 21 : ℝ))).add (h8.const_mul (1 / 7 : ℝ))).add
    (h10.const_mul (2 / 77 : ℝ))).add (h12.const_mul (1 / 462 : ℝ))).congr_deriv ?_
  ring

theorem omega14Deriv_eq_sphericalOmegaDeriv :
    omega14Deriv = sphericalOmegaDeriv 14 := by
  funext x
  have h := hasDerivAt_omega14 x
  rw [omega14_eq_sphericalOmega] at h
  exact h.unique (hasDerivAt_sphericalOmega 14 x)

theorem mul_omega14Deriv_eq (x : ℝ) :
    x * omega14Deriv x = 12 * (omega12 x - omega14 x) := by
  rw [omega14Deriv_eq_sphericalOmegaDeriv, omega14_eq_sphericalOmega, omega12_eq_sphericalOmega]
  simpa using mul_sphericalOmegaDeriv (by decide : 4 ≤ 14) x

theorem hasDerivAt_omega14_scale (t : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (fun s : ℝ => omega14 (s * t))
      (12 * (omega12 (ρ * t) - omega14 (ρ * t)) / ρ) ρ := by
  rw [omega14_eq_sphericalOmega, omega12_eq_sphericalOmega]
  simpa using hasDerivAt_sphericalOmega_scale (by decide : 4 ≤ 14) t hρ

theorem hasDerivAt_omega14Deriv (x : ℝ) : HasDerivAt omega14Deriv (omega14Deriv2 x) x := by
  unfold omega14Deriv omega14Deriv2
  have h1 := hasDerivAt_besselJ_succ 0 x
  have h3 := hasDerivAt_besselJ_succ 2 x
  have h5 := hasDerivAt_besselJ_succ 4 x
  have h7 := hasDerivAt_besselJ_succ 6 x
  have h9 := hasDerivAt_besselJ_succ 8 x
  have h11 := hasDerivAt_besselJ_succ 10 x
  have h13 := hasDerivAt_besselJ_succ 12 x
  refine (((((((h1.const_mul (-(1 / 7 : ℝ))).sub (h3.const_mul (9 / 28 : ℝ))).sub
    (h5.const_mul (25 / 84 : ℝ))).sub (h7.const_mul (1 / 6 : ℝ))).sub
    (h9.const_mul (9 / 154 : ℝ))).sub (h11.const_mul (1 / 84 : ℝ))).sub
    (h13.const_mul (1 / 924 : ℝ))).congr_deriv ?_
  ring

theorem omega14Deriv2_eq_sphericalOmegaDeriv2 :
    omega14Deriv2 = sphericalOmegaDeriv2 14 := by
  funext x
  have h := hasDerivAt_omega14Deriv x
  rw [omega14Deriv_eq_sphericalOmegaDeriv] at h
  exact h.unique (hasDerivAt_sphericalOmegaDeriv 14 x)

theorem sq_mul_omega14Deriv2_eq (x : ℝ) :
    x ^ 2 * omega14Deriv2 x = 120 * omega10 x - 276 * omega12 x + 156 * omega14 x := by
  have h := sphericalOmega_ode (by decide : 2 ≤ 14) x
  rw [← omega14Deriv2_eq_sphericalOmegaDeriv2, ← omega14Deriv_eq_sphericalOmegaDeriv,
    ← omega14_eq_sphericalOmega] at h
  norm_num at h
  linear_combination x * h - 13 * mul_omega14Deriv_eq x - sq_mul_omega14_eq_sub x

theorem integral_cos_pow_2_mul_mul_sin_pow_12 (m : ℕ) :
    (∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ) ^ (2 * m) * (Real.sin θ) ^ 12) =
      (10395 * Real.pi / 64) * ((2 * m).factorial : ℝ) /
        (4 ^ m * ((m.factorial : ℝ) * ((m + 6).factorial : ℝ))) := by
  have h := wallisCosMoment_even 6 m
  norm_num [show Nat.factorial 6 = 720 by decide, wallisIntegral_12] at h
  unfold wallisCosMoment at h
  rw [h]
  ring

/-- `M`-term alternating Taylor polynomial of `Ω₁₄(x)`:
`∑_{m < M} (-1)^m * 720 * (x² / 4)^m / (m! (m + 6)!)`. -/
def omega14Series (M : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range M, (-1 : ℝ) ^ m * 720 * (x ^ 2 / 4) ^ m /
    ((m.factorial : ℝ) * ((m + 6).factorial : ℝ))

theorem abs_omega14_sub_series_le (M : ℕ) (x : ℝ) :
    |omega14 x - omega14Series M x| ≤
      720 * (x ^ 2 / 4) ^ M / ((M.factorial : ℝ) * ((M + 6).factorial : ℝ)) := by
  rw [omega14_eq_sphericalOmega]
  simpa [omega14Series, show Nat.factorial 6 = 720 by decide] using
    abs_sphericalOmega_sub_even_series_le 6 M x

theorem abs_omega14_sub_one_le (x : ℝ) : |omega14 x - 1| ≤ x ^ 2 / 28 := by
  have h := abs_omega14_sub_series_le 1 x
  have hser : omega14Series 1 x = 1 := by unfold omega14Series; norm_num [Nat.factorial]
  have hrem : 720 * (x ^ 2 / 4) ^ 1 / (((1 : ℕ).factorial : ℝ) * ((7 : ℕ).factorial : ℝ)) =
      x ^ 2 / 28 := by norm_num [Nat.factorial]; ring
  rwa [hser, hrem] at h

/-- Pure rational sextic tail bound `|Ω₁₄(x)| ≤ 46080 / x⁶` for all `x ≥ 4`. -/
theorem abs_omega14_le_div_pow_6 {x : ℝ} (hx : 4 ≤ x) :
    |omega14 x| ≤ 46080 / x ^ 6 := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hx6_pos : 0 < x ^ 6 := pow_pos hx_pos 6
  have heq : omega14 x = 46080 * besselJ 6 x / x ^ 6 := by
    rw [eq_div_iff hx6_pos.ne', mul_comm, pow_6_mul_omega14_eq_besselJ_6]
  rw [heq, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 46080), abs_of_pos hx6_pos]
  calc 46080 * |besselJ 6 x| / x ^ 6
    _ ≤ 46080 * 1 / x ^ 6 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (abs_besselJ_le_one 6 x) (by norm_num))
          hx6_pos.le
    _ = 46080 / x ^ 6 := by ring

theorem abs_omega14Deriv2_le_half (x : ℝ) : |omega14Deriv2 x| ≤ 1 / 2 := by
  rw [omega14Deriv2_eq_sphericalOmegaDeriv2]
  exact (abs_sphericalOmegaDeriv2_le (by decide : 2 ≤ 14) x).trans (by norm_num)

/-- Decaying `[16, ∞)` second-derivative bound `|Ω₁₄''(x)| ≤ 4 / x²`. -/
theorem abs_omega14Deriv2_le_decay_large {x : ℝ} (hx : 16 ≤ x) :
    |omega14Deriv2 x| ≤ 4 / x ^ 2 := by
  have hx4 : 4 ≤ x := by linarith
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx_pos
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
  have hom14 : |omega14 x| ≤ 45 / 16384 := by
    refine (abs_omega14_le_div_pow_6 hx4).trans ?_
    have hx2_ge : (256 : ℝ) ≤ x ^ 2 := by nlinarith
    have hx4_ge : (65536 : ℝ) ≤ x ^ 4 := by nlinarith
    have : (16777216 : ℝ) ≤ x ^ 6 := by nlinarith
    calc 46080 / x ^ 6 ≤ 46080 / 16777216 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) this
      _ = 45 / 16384 := by norm_num
  have heq : omega14Deriv2 x = (120 * omega10 x - 276 * omega12 x + 156 * omega14 x) / x ^ 2 := by
    rw [eq_div_iff hx2_pos.ne', mul_comm, sq_mul_omega14Deriv2_eq]
  rw [heq, abs_div, abs_of_pos hx2_pos]
  refine div_le_div_of_nonneg_right ?_ hx2_pos.le
  rw [abs_le] at hom10 hom12 hom14 ⊢
  constructor <;> linarith

theorem abs_omega14_taylor_first_sub_le (y₀ y : ℝ) :
    |omega14 y - (omega14 y₀ + omega14Deriv y₀ * (y - y₀))| ≤ (1 / 4 : ℝ) * (y - y₀) ^ 2 := by
  have h := abs_taylor_first_of_deriv2_le (y_lo := min y₀ y) (M := 1 / 2)
    (min_le_left _ _) (min_le_right _ _)
    (fun z _ => hasDerivAt_omega14 z)
    (fun z _ => hasDerivAt_omega14Deriv z)
    (fun z _ => abs_omega14Deriv2_le_half z)
  linarith

theorem abs_omega14_taylor_first_sub_le_decay_large {y_lo y₀ y : ℝ} (hylo : 16 ≤ y_lo)
    (hy₀ : y_lo ≤ y₀) (hy : y_lo ≤ y) :
    |omega14 y - (omega14 y₀ + omega14Deriv y₀ * (y - y₀))| ≤
      (2 / y_lo ^ 2) * (y - y₀) ^ 2 := by
  have hylo_pos : 0 < y_lo := lt_of_lt_of_le (by norm_num) hylo
  have h := abs_taylor_first_of_deriv2_le (y_lo := y_lo) (M := 4 / y_lo ^ 2)
    hy₀ hy
    (fun z _ => hasDerivAt_omega14 z)
    (fun z _ => hasDerivAt_omega14Deriv z)
    (fun z hz => (abs_omega14Deriv2_le_decay_large (hylo.trans hz)).trans
      (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hylo_pos)
        (sq_le_sq' (by linarith) hz)))
  have hrew : (4 / y_lo ^ 2) / 2 = 2 / y_lo ^ 2 := by ring
  rwa [hrew] at h

end

end TruthMines.UnitDistanceDensity14D
