module

public import TruthMines.Results.UnitDistanceDensity18D.Spherical18DProfile

/-!
# Twenty-Dimensional Spherical Bessel Profile `Ω₂₀` and Analytic Envelopes

Builds the twenty-dimensional radial Fourier profile `omega20` (`Ω₂₀(x) = 185794560 J₉(x) / x⁹`)
on top of `TruthMines.UnitDistanceDensity18D.Spherical18DProfile`:

1. **Smooth Entire Definition & Integral Representation**:
   `omega20 x = J₀(x) + (9/5) J₂(x) + (72/55) J₄(x) + (42/55) J₆(x) + (252/715) J₈(x) + (18/143) J₁₀(x) + (24/715) J₁₂(x) + (9/1430) J₁₄(x) + (9/12155) J₁₆(x) + (1/24310) J₁₈(x)`
   `= (65536 / (12155π)) ∫₀^π cos(x cos θ) sin¹⁸ θ dθ`.
2. **Exact Bessel Recurrences & Scale-Derivative Rung**:
   `x² Ω₂₀(x) = 288 (Ω₁₈(x) - Ω₁₆(x))`, `x⁹ Ω₂₀(x) = 185794560 J₉(x)`,
   `x Ω₂₀'(x) = 18 (Ω₁₈(x) - Ω₂₀(x))`,
   `x² Ω₂₀''(x) = 288 Ω₁₆(x) - 630 Ω₁₈(x) + 342 Ω₂₀(x)`.
3. **Alternating Power Series, Near-Origin Quadratic Bound, Nonic Tail Bound, and Taylor Envelopes**:
   `|omega20 x - omega20Series M x| ≤ 362880 (x² / 4)^M / (M! (M + 9)!)`,
   `|omega20 x - 1| ≤ x² / 40`, `|omega20 x| ≤ 185794560 / x⁹` (`x ≥ 4`),
   and global `(1 / 4) (y - y₀)²` plus `[16, ∞)` decaying `(2 / y_lo²) (y - y₀)²` Taylor bounds.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity20D

open TruthMines.UnitDistanceDensity10D (abs_taylor_first_of_deriv2_le)
open TruthMines.UnitDistanceDensity16D
  (omega16 omega16_eq_sphericalOmega pow_7_mul_omega16_eq_besselJ_7 abs_omega16_le_div_pow_7)
open TruthMines.UnitDistanceDensity18D
  (omega18 omega18_eq_sphericalOmega pow_8_mul_omega18_eq_besselJ_8 abs_omega18_le_div_pow_8)

noncomputable section

open MeasureTheory Set Filter Topology
open TruthMines.UnitDistanceDensity4D
open TruthMines.Core.Geometry.SphericalRotationalAverage

/-- Twenty-dimensional spherical radial Fourier profile
`Ω₂₀(x) = J₀(x) + (9/5) J₂(x) + (72/55) J₄(x) + (42/55) J₆(x) + (252/715) J₈(x) + (18/143) J₁₀(x) + (24/715) J₁₂(x) + (9/1430) J₁₄(x) + (9/12155) J₁₆(x) + (1/24310) J₁₈(x)`. -/
def omega20 (x : ℝ) : ℝ :=
  besselJ 0 x + (9 / 5 : ℝ) * besselJ 2 x + (72 / 55 : ℝ) * besselJ 4 x +
    (42 / 55 : ℝ) * besselJ 6 x + (252 / 715 : ℝ) * besselJ 8 x + (18 / 143 : ℝ) * besselJ 10 x +
    (24 / 715 : ℝ) * besselJ 12 x + (9 / 1430 : ℝ) * besselJ 14 x +
    (9 / 12155 : ℝ) * besselJ 16 x + (1 / 24310 : ℝ) * besselJ 18 x

/-- First derivative of `omega20`. -/
def omega20Deriv (x : ℝ) : ℝ :=
  -(1 / 10 : ℝ) * besselJ 1 x - (27 / 110 : ℝ) * besselJ 3 x - (3 / 11 : ℝ) * besselJ 5 x -
    (147 / 715 : ℝ) * besselJ 7 x - (81 / 715 : ℝ) * besselJ 9 x - (3 / 65 : ℝ) * besselJ 11 x -
    (3 / 220 : ℝ) * besselJ 13 x - (27 / 9724 : ℝ) * besselJ 15 x -
    (1 / 2860 : ℝ) * besselJ 17 x - (1 / 48620 : ℝ) * besselJ 19 x

/-- Second derivative of `omega20`. -/
def omega20Deriv2 (x : ℝ) : ℝ :=
  -(1 / 20 : ℝ) * besselJ 0 x - (4 / 55 : ℝ) * besselJ 2 x - (3 / 220 : ℝ) * besselJ 4 x +
    (24 / 715 : ℝ) * besselJ 6 x + (3 / 65 : ℝ) * besselJ 8 x +
    (24 / 715 : ℝ) * besselJ 10 x + (93 / 5720 : ℝ) * besselJ 12 x +
    (6 / 1105 : ℝ) * besselJ 14 x + (59 / 48620 : ℝ) * besselJ 16 x +
    (2 / 12155 : ℝ) * besselJ 18 x + (1 / 97240 : ℝ) * besselJ 20 x

@[simp] theorem omega20_zero : omega20 0 = 1 := by
  unfold omega20
  rw [besselJ_zero_at_zero, besselJ_succ_at_zero 1, besselJ_succ_at_zero 3,
      besselJ_succ_at_zero 5, besselJ_succ_at_zero 7, besselJ_succ_at_zero 9,
      besselJ_succ_at_zero 11, besselJ_succ_at_zero 13, besselJ_succ_at_zero 15,
      besselJ_succ_at_zero 17]
  ring

theorem sq_mul_omega20_eq_sub (x : ℝ) :
    x ^ 2 * omega20 x = 288 * (omega18 x - omega16 x) := by
  have r0 := mul_besselJ_add_eq 0 x
  have r2 := mul_besselJ_add_eq 2 x
  have r4 := mul_besselJ_add_eq 4 x
  have r6 := mul_besselJ_add_eq 6 x
  have r8 := mul_besselJ_add_eq 8 x
  have r10 := mul_besselJ_add_eq 10 x
  have r12 := mul_besselJ_add_eq 12 x
  have r14 := mul_besselJ_add_eq 14 x
  have r16 := mul_besselJ_add_eq 16 x
  push_cast at r0 r2 r4 r6 r8 r10 r12 r14 r16
  have rx0 : x * (x * (besselJ 0 x + besselJ 2 x)) = x * (2 * 1 * besselJ 1 x) := by rw [r0]
  have rx2 : x * (x * (besselJ 2 x + besselJ 4 x)) = x * (2 * 3 * besselJ 3 x) := by rw [r2]
  have rx4 : x * (x * (besselJ 4 x + besselJ 6 x)) = x * (2 * 5 * besselJ 5 x) := by rw [r4]
  have rx6 : x * (x * (besselJ 6 x + besselJ 8 x)) = x * (2 * 7 * besselJ 7 x) := by rw [r6]
  have rx8 : x * (x * (besselJ 8 x + besselJ 10 x)) = x * (2 * 9 * besselJ 9 x) := by rw [r8]
  have rx10 : x * (x * (besselJ 10 x + besselJ 12 x)) = x * (2 * 11 * besselJ 11 x) := by rw [r10]
  have rx12 : x * (x * (besselJ 12 x + besselJ 14 x)) = x * (2 * 13 * besselJ 13 x) := by rw [r12]
  have rx14 : x * (x * (besselJ 14 x + besselJ 16 x)) = x * (2 * 15 * besselJ 15 x) := by rw [r14]
  have rx16 : x * (x * (besselJ 16 x + besselJ 18 x)) = x * (2 * 17 * besselJ 17 x) := by rw [r16]
  have r1 := mul_besselJ_add_eq 1 x
  have r3 := mul_besselJ_add_eq 3 x
  have r5 := mul_besselJ_add_eq 5 x
  have r7 := mul_besselJ_add_eq 7 x
  have r9 := mul_besselJ_add_eq 9 x
  have r11 := mul_besselJ_add_eq 11 x
  have r13 := mul_besselJ_add_eq 13 x
  have r15 := mul_besselJ_add_eq 15 x
  push_cast at r1 r3 r5 r7 r9 r11 r13 r15
  unfold omega20 omega18 omega16
  linarith

theorem omega20_eq_sphericalOmega : omega20 = sphericalOmega 20 := by
  apply eq_sphericalOmega_add_two (by decide : 4 ≤ 18) omega20_zero
  intro x
  rw [sq_mul_omega20_eq_sub, omega18_eq_sphericalOmega, omega16_eq_sphericalOmega]
  norm_num

theorem continuous_omega20 : Continuous omega20 := by
  rw [omega20_eq_sphericalOmega]
  exact continuous_sphericalOmega 20

theorem wallisIntegral_18 : wallisIntegral 18 = 12155 * Real.pi / 65536 := by
  have h := integral_sin_pow_two_mul 9
  norm_num [Nat.factorial] at h
  unfold wallisIntegral
  rw [h]
  ring

/-- Exact spherical integral representation of `Ω₂₀`:
`omega20 x = (65536 / (12155 * π)) * ∫ θ in (0)..π, cos (x * cos θ) * (sin θ)^18`. -/
theorem omega20_eq_integral (x : ℝ) :
    omega20 x =
      (65536 / (12155 * Real.pi)) * ∫ θ in (0 : ℝ)..Real.pi,
        Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 18 := by
  rw [omega20_eq_sphericalOmega]
  unfold sphericalOmega
  norm_num [wallisIntegral_18]

theorem omega20_neg (x : ℝ) : omega20 (-x) = omega20 x := by
  rw [omega20_eq_sphericalOmega]
  exact sphericalOmega_neg 20 x

theorem abs_omega20_le_one (x : ℝ) : |omega20 x| ≤ 1 := by
  rw [omega20_eq_sphericalOmega]
  exact abs_sphericalOmega_le_one 20 x

theorem pow_9_mul_omega20_eq_besselJ_9 (x : ℝ) :
    x ^ 9 * omega20 x = 185794560 * besselJ 9 x := by
  by_cases hx : x = 0
  · subst hx
    simp [besselJ_succ_at_zero 8]
  · apply mul_left_cancel₀ hx
    have h20 := sq_mul_omega20_eq_sub x
    have h18 := pow_8_mul_omega18_eq_besselJ_8 x
    have h16 := pow_7_mul_omega16_eq_besselJ_7 x
    have r7 := mul_besselJ_add_eq 7 x
    push_cast at r7
    calc x * (x ^ 9 * omega20 x)
      _ = x ^ 8 * (x ^ 2 * omega20 x) := by ring
      _ = x ^ 8 * (288 * (omega18 x - omega16 x)) := by rw [h20]
      _ = 288 * (x ^ 8 * omega18 x) - 288 * x * (x ^ 7 * omega16 x) := by ring
      _ = 288 * (10321920 * besselJ 8 x) - 288 * x * (645120 * besselJ 7 x) := by rw [h18, h16]
      _ = 185794560 * (2 * 8 * besselJ 8 x) - 185794560 * x * besselJ 7 x := by ring
      _ = 185794560 * (x * (besselJ 7 x + besselJ 9 x)) - 185794560 * x * besselJ 7 x := by rw [← r7]
      _ = x * (185794560 * besselJ 9 x) := by ring

theorem hasDerivAt_omega20 (x : ℝ) : HasDerivAt omega20 (omega20Deriv x) x := by
  unfold omega20 omega20Deriv
  have h0 := hasDerivAt_besselJ_zero x
  have h2 := hasDerivAt_besselJ_succ 1 x
  have h4 := hasDerivAt_besselJ_succ 3 x
  have h6 := hasDerivAt_besselJ_succ 5 x
  have h8 := hasDerivAt_besselJ_succ 7 x
  have h10 := hasDerivAt_besselJ_succ 9 x
  have h12 := hasDerivAt_besselJ_succ 11 x
  have h14 := hasDerivAt_besselJ_succ 13 x
  have h16 := hasDerivAt_besselJ_succ 15 x
  have h18 := hasDerivAt_besselJ_succ 17 x
  refine (((((((((h0.add (h2.const_mul (9 / 5 : ℝ))).add (h4.const_mul (72 / 55 : ℝ))).add
    (h6.const_mul (42 / 55 : ℝ))).add (h8.const_mul (252 / 715 : ℝ))).add
    (h10.const_mul (18 / 143 : ℝ))).add (h12.const_mul (24 / 715 : ℝ))).add
    (h14.const_mul (9 / 1430 : ℝ))).add (h16.const_mul (9 / 12155 : ℝ))).add
    (h18.const_mul (1 / 24310 : ℝ))).congr_deriv ?_
  ring

theorem omega20Deriv_eq_sphericalOmegaDeriv :
    omega20Deriv = sphericalOmegaDeriv 20 := by
  funext x
  have h := hasDerivAt_omega20 x
  rw [omega20_eq_sphericalOmega] at h
  exact h.unique (hasDerivAt_sphericalOmega 20 x)

theorem mul_omega20Deriv_eq (x : ℝ) :
    x * omega20Deriv x = 18 * (omega18 x - omega20 x) := by
  rw [omega20Deriv_eq_sphericalOmegaDeriv, omega20_eq_sphericalOmega, omega18_eq_sphericalOmega]
  simpa using mul_sphericalOmegaDeriv (by decide : 4 ≤ 20) x

theorem hasDerivAt_omega20_scale (t : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (fun s : ℝ => omega20 (s * t))
      (18 * (omega18 (ρ * t) - omega20 (ρ * t)) / ρ) ρ := by
  rw [omega20_eq_sphericalOmega, omega18_eq_sphericalOmega]
  simpa using hasDerivAt_sphericalOmega_scale (by decide : 4 ≤ 20) t hρ

theorem hasDerivAt_omega20Deriv (x : ℝ) : HasDerivAt omega20Deriv (omega20Deriv2 x) x := by
  unfold omega20Deriv omega20Deriv2
  have h1 := hasDerivAt_besselJ_succ 0 x
  have h3 := hasDerivAt_besselJ_succ 2 x
  have h5 := hasDerivAt_besselJ_succ 4 x
  have h7 := hasDerivAt_besselJ_succ 6 x
  have h9 := hasDerivAt_besselJ_succ 8 x
  have h11 := hasDerivAt_besselJ_succ 10 x
  have h13 := hasDerivAt_besselJ_succ 12 x
  have h15 := hasDerivAt_besselJ_succ 14 x
  have h17 := hasDerivAt_besselJ_succ 16 x
  have h19 := hasDerivAt_besselJ_succ 18 x
  refine ((((((((((h1.const_mul (-(1 / 10 : ℝ))).sub (h3.const_mul (27 / 110 : ℝ))).sub
    (h5.const_mul (3 / 11 : ℝ))).sub (h7.const_mul (147 / 715 : ℝ))).sub
    (h9.const_mul (81 / 715 : ℝ))).sub (h11.const_mul (3 / 65 : ℝ))).sub
    (h13.const_mul (3 / 220 : ℝ))).sub (h15.const_mul (27 / 9724 : ℝ))).sub
    (h17.const_mul (1 / 2860 : ℝ))).sub (h19.const_mul (1 / 48620 : ℝ))).congr_deriv ?_
  ring

theorem omega20Deriv2_eq_sphericalOmegaDeriv2 :
    omega20Deriv2 = sphericalOmegaDeriv2 20 := by
  funext x
  have h := hasDerivAt_omega20Deriv x
  rw [omega20Deriv_eq_sphericalOmegaDeriv] at h
  exact h.unique (hasDerivAt_sphericalOmegaDeriv 20 x)

theorem sq_mul_omega20Deriv2_eq (x : ℝ) :
    x ^ 2 * omega20Deriv2 x = 288 * omega16 x - 630 * omega18 x + 342 * omega20 x := by
  have h := sphericalOmega_ode (by decide : 2 ≤ 20) x
  rw [← omega20Deriv2_eq_sphericalOmegaDeriv2, ← omega20Deriv_eq_sphericalOmegaDeriv,
    ← omega20_eq_sphericalOmega] at h
  norm_num at h
  linear_combination x * h - 19 * mul_omega20Deriv_eq x - sq_mul_omega20_eq_sub x

theorem integral_cos_pow_2_mul_mul_sin_pow_18 (m : ℕ) :
    (∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ) ^ (2 * m) * (Real.sin θ) ^ 18) =
      (34459425 * Real.pi / 512) * ((2 * m).factorial : ℝ) /
        (4 ^ m * ((m.factorial : ℝ) * ((m + 9).factorial : ℝ))) := by
  have h := wallisCosMoment_even 9 m
  norm_num [show Nat.factorial 9 = 362880 by decide, wallisIntegral_18] at h
  unfold wallisCosMoment at h
  rw [h]
  ring

/-- `M`-term alternating Taylor polynomial of `Ω₂₀(x)`:
`∑_{m < M} (-1)^m * 362880 * (x² / 4)^m / (m! (m + 9)!)`. -/
def omega20Series (M : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range M, (-1 : ℝ) ^ m * 362880 * (x ^ 2 / 4) ^ m /
    ((m.factorial : ℝ) * ((m + 9).factorial : ℝ))

theorem abs_omega20_sub_series_le (M : ℕ) (x : ℝ) :
    |omega20 x - omega20Series M x| ≤
      362880 * (x ^ 2 / 4) ^ M / ((M.factorial : ℝ) * ((M + 9).factorial : ℝ)) := by
  rw [omega20_eq_sphericalOmega]
  simpa [omega20Series, show Nat.factorial 9 = 362880 by decide] using
    abs_sphericalOmega_sub_even_series_le 9 M x

theorem abs_omega20_sub_one_le (x : ℝ) : |omega20 x - 1| ≤ x ^ 2 / 40 := by
  have h := abs_omega20_sub_series_le 1 x
  have hser : omega20Series 1 x = 1 := by unfold omega20Series; norm_num [Nat.factorial]
  have hrem : 362880 * (x ^ 2 / 4) ^ 1 / (((1 : ℕ).factorial : ℝ) * ((10 : ℕ).factorial : ℝ)) =
      x ^ 2 / 40 := by norm_num [Nat.factorial]; ring
  rwa [hser, hrem] at h

/-- Pure rational nonic tail bound `|Ω₂₀(x)| ≤ 185794560 / x⁹` for all `x ≥ 4`. -/
theorem abs_omega20_le_div_pow_9 {x : ℝ} (hx : 4 ≤ x) :
    |omega20 x| ≤ 185794560 / x ^ 9 := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hx9_pos : 0 < x ^ 9 := pow_pos hx_pos 9
  have heq : omega20 x = 185794560 * besselJ 9 x / x ^ 9 := by
    rw [eq_div_iff hx9_pos.ne', mul_comm, pow_9_mul_omega20_eq_besselJ_9]
  rw [heq, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 185794560), abs_of_pos hx9_pos]
  calc 185794560 * |besselJ 9 x| / x ^ 9
    _ ≤ 185794560 * 1 / x ^ 9 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (abs_besselJ_le_one 9 x) (by norm_num))
          hx9_pos.le
    _ = 185794560 / x ^ 9 := by ring

theorem abs_omega20Deriv2_le_half (x : ℝ) : |omega20Deriv2 x| ≤ 1 / 2 := by
  rw [omega20Deriv2_eq_sphericalOmegaDeriv2]
  exact (abs_sphericalOmegaDeriv2_le (by decide : 2 ≤ 20) x).trans (by norm_num)

/-- Decaying `[16, ∞)` second-derivative bound `|Ω₂₀''(x)| ≤ 4 / x²`. -/
theorem abs_omega20Deriv2_le_decay_large {x : ℝ} (hx : 16 ≤ x) :
    |omega20Deriv2 x| ≤ 4 / x ^ 2 := by
  have hx4 : 4 ≤ x := by linarith
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx_pos
  have hom16 : |omega16 x| ≤ 315 / 131072 := by
    refine (abs_omega16_le_div_pow_7 hx4).trans ?_
    have : (268435456 : ℝ) ≤ x ^ 7 := by
      calc (268435456 : ℝ) = 16 ^ 7 := by norm_num
        _ ≤ x ^ 7 := pow_le_pow_left₀ (by norm_num) hx 7
    calc 645120 / x ^ 7 ≤ 645120 / 268435456 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) this
      _ = 315 / 131072 := by norm_num
  have hom18 : |omega18 x| ≤ 315 / 131072 := by
    refine (abs_omega18_le_div_pow_8 hx4).trans ?_
    have : (4294967296 : ℝ) ≤ x ^ 8 := by
      calc (4294967296 : ℝ) = 16 ^ 8 := by norm_num
        _ ≤ x ^ 8 := pow_le_pow_left₀ (by norm_num) hx 8
    calc 10321920 / x ^ 8 ≤ 10321920 / 4294967296 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) this
      _ = 315 / 131072 := by norm_num
  have hom20 : |omega20 x| ≤ 2835 / 1048576 := by
    refine (abs_omega20_le_div_pow_9 hx4).trans ?_
    have : (68719476736 : ℝ) ≤ x ^ 9 := by
      calc (68719476736 : ℝ) = 16 ^ 9 := by norm_num
        _ ≤ x ^ 9 := pow_le_pow_left₀ (by norm_num) hx 9
    calc 185794560 / x ^ 9 ≤ 185794560 / 68719476736 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) this
      _ = 2835 / 1048576 := by norm_num
  have heq : omega20Deriv2 x = (288 * omega16 x - 630 * omega18 x + 342 * omega20 x) / x ^ 2 := by
    rw [eq_div_iff hx2_pos.ne', mul_comm, sq_mul_omega20Deriv2_eq]
  rw [heq, abs_div, abs_of_pos hx2_pos]
  refine div_le_div_of_nonneg_right ?_ hx2_pos.le
  rw [abs_le] at hom16 hom18 hom20 ⊢
  constructor <;> linarith

theorem abs_omega20_taylor_first_sub_le (y₀ y : ℝ) :
    |omega20 y - (omega20 y₀ + omega20Deriv y₀ * (y - y₀))| ≤ (1 / 4 : ℝ) * (y - y₀) ^ 2 := by
  have h := abs_taylor_first_of_deriv2_le (y_lo := min y₀ y) (M := 1 / 2)
    (min_le_left _ _) (min_le_right _ _)
    (fun z _ => hasDerivAt_omega20 z)
    (fun z _ => hasDerivAt_omega20Deriv z)
    (fun z _ => abs_omega20Deriv2_le_half z)
  linarith

theorem abs_omega20_taylor_first_sub_le_decay_large {y_lo y₀ y : ℝ} (hylo : 16 ≤ y_lo)
    (hy₀ : y_lo ≤ y₀) (hy : y_lo ≤ y) :
    |omega20 y - (omega20 y₀ + omega20Deriv y₀ * (y - y₀))| ≤
      (2 / y_lo ^ 2) * (y - y₀) ^ 2 := by
  have hylo_pos : 0 < y_lo := lt_of_lt_of_le (by norm_num) hylo
  have h := abs_taylor_first_of_deriv2_le (y_lo := y_lo) (M := 4 / y_lo ^ 2)
    hy₀ hy
    (fun z _ => hasDerivAt_omega20 z)
    (fun z _ => hasDerivAt_omega20Deriv z)
    (fun z hz => (abs_omega20Deriv2_le_decay_large (hylo.trans hz)).trans
      (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hylo_pos)
        (sq_le_sq' (by linarith) hz)))
  have hrew : (4 / y_lo ^ 2) / 2 = 2 / y_lo ^ 2 := by ring
  rwa [hrew] at h

end

end TruthMines.UnitDistanceDensity20D
