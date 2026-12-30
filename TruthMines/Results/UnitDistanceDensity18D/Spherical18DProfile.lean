module

public import TruthMines.Results.UnitDistanceDensity16D.Spherical16DProfile

/-!
# Eighteen-Dimensional Spherical Bessel Profile `Ω₁₈` and Analytic Envelopes

Builds the eighteen-dimensional radial Fourier profile `omega18` (`Ω₁₈(x) = 10321920 J₈(x) / x⁸`)
on top of `TruthMines.UnitDistanceDensity16D.Spherical16DProfile`:

1. **Smooth Entire Definition & Integral Representation**:
   `omega18 x = J₀(x) + (16 / 9) J₂(x) + (56 / 45) J₄(x) + (112 / 165) J₆(x) + (28 / 99) J₈(x) + (112 / 1287) J₁₀(x) + (8 / 429) J₁₂(x) + (16 / 6435) J₁₄(x) + (1 / 6435) J₁₆(x)`
   `= (32768 / (6435π)) ∫₀^π cos(x cos θ) sin¹⁶ θ dθ`.
2. **Exact Bessel Recurrences & Scale-Derivative Rung**:
   `x² Ω₁₈(x) = 224 (Ω₁₆(x) - Ω₁₄(x))`, `x⁸ Ω₁₈(x) = 10321920 J₈(x)`,
   `x Ω₁₈'(x) = 16 (Ω₁₆(x) - Ω₁₈(x))`,
   `x² Ω₁₈''(x) = 224 Ω₁₄(x) - 496 Ω₁₆(x) + 272 Ω₁₈(x)`.
3. **Alternating Power Series, Near-Origin Quadratic Bound, Octic Tail Bound, and Taylor Envelopes**:
   `|omega18 x - omega18Series M x| ≤ 40320 (x² / 4)^M / (M! (M + 8)!)`,
   `|omega18 x - 1| ≤ x² / 36`, `|omega18 x| ≤ 10321920 / x⁸` (`x ≥ 4`),
   and global `(1 / 4) (y - y₀)²` plus `[16, ∞)` decaying `(2 / y_lo²) (y - y₀)²` Taylor bounds.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity18D

open TruthMines.UnitDistanceDensity10D (abs_taylor_first_of_deriv2_le)
open TruthMines.UnitDistanceDensity14D
  (omega14 omega14_eq_sphericalOmega pow_6_mul_omega14_eq_besselJ_6 abs_omega14_le_div_pow_6)
open TruthMines.UnitDistanceDensity16D
  (omega16 omega16_eq_sphericalOmega pow_7_mul_omega16_eq_besselJ_7 abs_omega16_le_div_pow_7)

noncomputable section

open MeasureTheory Set Filter Topology
open TruthMines.UnitDistanceDensity4D
open TruthMines.Core.Geometry.SphericalRotationalAverage

/-- Eighteen-dimensional spherical radial Fourier profile
`Ω₁₈(x) = J₀(x) + (16/9) J₂(x) + (56/45) J₄(x) + (112/165) J₆(x) + (28/99) J₈(x) + (112/1287) J₁₀(x) + (8/429) J₁₂(x) + (16/6435) J₁₄(x) + (1/6435) J₁₆(x)`. -/
def omega18 (x : ℝ) : ℝ :=
  besselJ 0 x + (16 / 9 : ℝ) * besselJ 2 x + (56 / 45 : ℝ) * besselJ 4 x +
    (112 / 165 : ℝ) * besselJ 6 x + (28 / 99 : ℝ) * besselJ 8 x + (112 / 1287 : ℝ) * besselJ 10 x +
    (8 / 429 : ℝ) * besselJ 12 x + (16 / 6435 : ℝ) * besselJ 14 x + (1 / 6435 : ℝ) * besselJ 16 x

/-- First derivative of `omega18`. -/
def omega18Deriv (x : ℝ) : ℝ :=
  -(1 / 9 : ℝ) * besselJ 1 x - (4 / 15 : ℝ) * besselJ 3 x - (28 / 99 : ℝ) * besselJ 5 x -
    (98 / 495 : ℝ) * besselJ 7 x - (14 / 143 : ℝ) * besselJ 9 x - (4 / 117 : ℝ) * besselJ 11 x -
    (4 / 495 : ℝ) * besselJ 13 x - (1 / 858 : ℝ) * besselJ 15 x - (1 / 12870 : ℝ) * besselJ 17 x

/-- Second derivative of `omega18`. -/
def omega18Deriv2 (x : ℝ) : ℝ :=
  -(1 / 18 : ℝ) * besselJ 0 x - (7 / 90 : ℝ) * besselJ 2 x - (4 / 495 : ℝ) * besselJ 4 x +
    (7 / 165 : ℝ) * besselJ 6 x + (322 / 6435 : ℝ) * besselJ 8 x +
    (41 / 1287 : ℝ) * besselJ 10 x + (28 / 2145 : ℝ) * besselJ 12 x +
    (89 / 25740 : ℝ) * besselJ 14 x + (7 / 12870 : ℝ) * besselJ 16 x +
    (1 / 25740 : ℝ) * besselJ 18 x

@[simp] theorem omega18_zero : omega18 0 = 1 := by
  unfold omega18
  rw [besselJ_zero_at_zero, besselJ_succ_at_zero 1, besselJ_succ_at_zero 3,
      besselJ_succ_at_zero 5, besselJ_succ_at_zero 7, besselJ_succ_at_zero 9,
      besselJ_succ_at_zero 11, besselJ_succ_at_zero 13, besselJ_succ_at_zero 15]
  ring

theorem sq_mul_omega18_eq_sub (x : ℝ) :
    x ^ 2 * omega18 x = 224 * (omega16 x - omega14 x) := by
  have r0 := mul_besselJ_add_eq 0 x
  have r2 := mul_besselJ_add_eq 2 x
  have r4 := mul_besselJ_add_eq 4 x
  have r6 := mul_besselJ_add_eq 6 x
  have r8 := mul_besselJ_add_eq 8 x
  have r10 := mul_besselJ_add_eq 10 x
  have r12 := mul_besselJ_add_eq 12 x
  have r14 := mul_besselJ_add_eq 14 x
  push_cast at r0 r2 r4 r6 r8 r10 r12 r14
  have rx0 : x * (x * (besselJ 0 x + besselJ 2 x)) = x * (2 * 1 * besselJ 1 x) := by rw [r0]
  have rx2 : x * (x * (besselJ 2 x + besselJ 4 x)) = x * (2 * 3 * besselJ 3 x) := by rw [r2]
  have rx4 : x * (x * (besselJ 4 x + besselJ 6 x)) = x * (2 * 5 * besselJ 5 x) := by rw [r4]
  have rx6 : x * (x * (besselJ 6 x + besselJ 8 x)) = x * (2 * 7 * besselJ 7 x) := by rw [r6]
  have rx8 : x * (x * (besselJ 8 x + besselJ 10 x)) = x * (2 * 9 * besselJ 9 x) := by rw [r8]
  have rx10 : x * (x * (besselJ 10 x + besselJ 12 x)) = x * (2 * 11 * besselJ 11 x) := by rw [r10]
  have rx12 : x * (x * (besselJ 12 x + besselJ 14 x)) = x * (2 * 13 * besselJ 13 x) := by rw [r12]
  have rx14 : x * (x * (besselJ 14 x + besselJ 16 x)) = x * (2 * 15 * besselJ 15 x) := by rw [r14]
  have r1 := mul_besselJ_add_eq 1 x
  have r3 := mul_besselJ_add_eq 3 x
  have r5 := mul_besselJ_add_eq 5 x
  have r7 := mul_besselJ_add_eq 7 x
  have r9 := mul_besselJ_add_eq 9 x
  have r11 := mul_besselJ_add_eq 11 x
  have r13 := mul_besselJ_add_eq 13 x
  push_cast at r1 r3 r5 r7 r9 r11 r13
  unfold omega18 omega16 omega14
  linarith

theorem omega18_eq_sphericalOmega : omega18 = sphericalOmega 18 := by
  apply eq_sphericalOmega_add_two (by decide : 4 ≤ 16) omega18_zero
  intro x
  rw [sq_mul_omega18_eq_sub, omega16_eq_sphericalOmega, omega14_eq_sphericalOmega]
  norm_num

theorem continuous_omega18 : Continuous omega18 := by
  rw [omega18_eq_sphericalOmega]
  exact continuous_sphericalOmega 18

theorem wallisIntegral_16 : wallisIntegral 16 = 6435 * Real.pi / 32768 := by
  have h := integral_sin_pow_two_mul 8
  norm_num [Nat.factorial] at h
  unfold wallisIntegral
  rw [h]
  ring

/-- Exact spherical integral representation of `Ω₁₈`:
`omega18 x = (32768 / (6435 * π)) * ∫ θ in (0)..π, cos (x * cos θ) * (sin θ)^16`. -/
theorem omega18_eq_integral (x : ℝ) :
    omega18 x =
      (32768 / (6435 * Real.pi)) * ∫ θ in (0 : ℝ)..Real.pi,
        Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 16 := by
  rw [omega18_eq_sphericalOmega]
  unfold sphericalOmega
  norm_num [wallisIntegral_16]

theorem omega18_neg (x : ℝ) : omega18 (-x) = omega18 x := by
  rw [omega18_eq_sphericalOmega]
  exact sphericalOmega_neg 18 x

theorem abs_omega18_le_one (x : ℝ) : |omega18 x| ≤ 1 := by
  rw [omega18_eq_sphericalOmega]
  exact abs_sphericalOmega_le_one 18 x

theorem pow_8_mul_omega18_eq_besselJ_8 (x : ℝ) :
    x ^ 8 * omega18 x = 10321920 * besselJ 8 x := by
  by_cases hx : x = 0
  · subst hx
    simp [besselJ_succ_at_zero 7]
  · apply mul_left_cancel₀ hx
    have h18 := sq_mul_omega18_eq_sub x
    have h16 := pow_7_mul_omega16_eq_besselJ_7 x
    have h14 := pow_6_mul_omega14_eq_besselJ_6 x
    have r6 := mul_besselJ_add_eq 6 x
    push_cast at r6
    calc x * (x ^ 8 * omega18 x)
      _ = x ^ 7 * (x ^ 2 * omega18 x) := by ring
      _ = x ^ 7 * (224 * (omega16 x - omega14 x)) := by rw [h18]
      _ = 224 * (x ^ 7 * omega16 x) - 224 * x * (x ^ 6 * omega14 x) := by ring
      _ = 224 * (645120 * besselJ 7 x) - 224 * x * (46080 * besselJ 6 x) := by rw [h16, h14]
      _ = 10321920 * (2 * 7 * besselJ 7 x) - 10321920 * x * besselJ 6 x := by ring
      _ = 10321920 * (x * (besselJ 6 x + besselJ 8 x)) - 10321920 * x * besselJ 6 x := by rw [← r6]
      _ = x * (10321920 * besselJ 8 x) := by ring

theorem hasDerivAt_omega18 (x : ℝ) : HasDerivAt omega18 (omega18Deriv x) x := by
  unfold omega18 omega18Deriv
  have h0 := hasDerivAt_besselJ_zero x
  have h2 := hasDerivAt_besselJ_succ 1 x
  have h4 := hasDerivAt_besselJ_succ 3 x
  have h6 := hasDerivAt_besselJ_succ 5 x
  have h8 := hasDerivAt_besselJ_succ 7 x
  have h10 := hasDerivAt_besselJ_succ 9 x
  have h12 := hasDerivAt_besselJ_succ 11 x
  have h14 := hasDerivAt_besselJ_succ 13 x
  have h16 := hasDerivAt_besselJ_succ 15 x
  refine ((((((((h0.add (h2.const_mul (16 / 9 : ℝ))).add (h4.const_mul (56 / 45 : ℝ))).add
    (h6.const_mul (112 / 165 : ℝ))).add (h8.const_mul (28 / 99 : ℝ))).add
    (h10.const_mul (112 / 1287 : ℝ))).add (h12.const_mul (8 / 429 : ℝ))).add
    (h14.const_mul (16 / 6435 : ℝ))).add (h16.const_mul (1 / 6435 : ℝ))).congr_deriv ?_
  ring

theorem omega18Deriv_eq_sphericalOmegaDeriv :
    omega18Deriv = sphericalOmegaDeriv 18 := by
  funext x
  have h := hasDerivAt_omega18 x
  rw [omega18_eq_sphericalOmega] at h
  exact h.unique (hasDerivAt_sphericalOmega 18 x)

theorem mul_omega18Deriv_eq (x : ℝ) :
    x * omega18Deriv x = 16 * (omega16 x - omega18 x) := by
  rw [omega18Deriv_eq_sphericalOmegaDeriv, omega18_eq_sphericalOmega, omega16_eq_sphericalOmega]
  simpa using mul_sphericalOmegaDeriv (by decide : 4 ≤ 18) x

theorem hasDerivAt_omega18_scale (t : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (fun s : ℝ => omega18 (s * t))
      (16 * (omega16 (ρ * t) - omega18 (ρ * t)) / ρ) ρ := by
  rw [omega18_eq_sphericalOmega, omega16_eq_sphericalOmega]
  simpa using hasDerivAt_sphericalOmega_scale (by decide : 4 ≤ 18) t hρ

theorem hasDerivAt_omega18Deriv (x : ℝ) : HasDerivAt omega18Deriv (omega18Deriv2 x) x := by
  unfold omega18Deriv omega18Deriv2
  have h1 := hasDerivAt_besselJ_succ 0 x
  have h3 := hasDerivAt_besselJ_succ 2 x
  have h5 := hasDerivAt_besselJ_succ 4 x
  have h7 := hasDerivAt_besselJ_succ 6 x
  have h9 := hasDerivAt_besselJ_succ 8 x
  have h11 := hasDerivAt_besselJ_succ 10 x
  have h13 := hasDerivAt_besselJ_succ 12 x
  have h15 := hasDerivAt_besselJ_succ 14 x
  have h17 := hasDerivAt_besselJ_succ 16 x
  refine (((((((((h1.const_mul (-(1 / 9 : ℝ))).sub (h3.const_mul (4 / 15 : ℝ))).sub
    (h5.const_mul (28 / 99 : ℝ))).sub (h7.const_mul (98 / 495 : ℝ))).sub
    (h9.const_mul (14 / 143 : ℝ))).sub (h11.const_mul (4 / 117 : ℝ))).sub
    (h13.const_mul (4 / 495 : ℝ))).sub (h15.const_mul (1 / 858 : ℝ))).sub
    (h17.const_mul (1 / 12870 : ℝ))).congr_deriv ?_
  ring

theorem omega18Deriv2_eq_sphericalOmegaDeriv2 :
    omega18Deriv2 = sphericalOmegaDeriv2 18 := by
  funext x
  have h := hasDerivAt_omega18Deriv x
  rw [omega18Deriv_eq_sphericalOmegaDeriv] at h
  exact h.unique (hasDerivAt_sphericalOmegaDeriv 18 x)

theorem sq_mul_omega18Deriv2_eq (x : ℝ) :
    x ^ 2 * omega18Deriv2 x = 224 * omega14 x - 496 * omega16 x + 272 * omega18 x := by
  have h := sphericalOmega_ode (by decide : 2 ≤ 18) x
  rw [← omega18Deriv2_eq_sphericalOmegaDeriv2, ← omega18Deriv_eq_sphericalOmegaDeriv,
    ← omega18_eq_sphericalOmega] at h
  norm_num at h
  linear_combination x * h - 17 * mul_omega18Deriv_eq x - sq_mul_omega18_eq_sub x

theorem integral_cos_pow_2_mul_mul_sin_pow_16 (m : ℕ) :
    (∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ) ^ (2 * m) * (Real.sin θ) ^ 16) =
      (2027025 * Real.pi / 256) * ((2 * m).factorial : ℝ) /
        (4 ^ m * ((m.factorial : ℝ) * ((m + 8).factorial : ℝ))) := by
  have h := wallisCosMoment_even 8 m
  norm_num [show Nat.factorial 8 = 40320 by decide, wallisIntegral_16] at h
  unfold wallisCosMoment at h
  rw [h]
  ring

/-- `M`-term alternating Taylor polynomial of `Ω₁₈(x)`:
`∑_{m < M} (-1)^m * 40320 * (x² / 4)^m / (m! (m + 8)!)`. -/
def omega18Series (M : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range M, (-1 : ℝ) ^ m * 40320 * (x ^ 2 / 4) ^ m /
    ((m.factorial : ℝ) * ((m + 8).factorial : ℝ))

theorem abs_omega18_sub_series_le (M : ℕ) (x : ℝ) :
    |omega18 x - omega18Series M x| ≤
      40320 * (x ^ 2 / 4) ^ M / ((M.factorial : ℝ) * ((M + 8).factorial : ℝ)) := by
  rw [omega18_eq_sphericalOmega]
  simpa [omega18Series, show Nat.factorial 8 = 40320 by decide] using
    abs_sphericalOmega_sub_even_series_le 8 M x

theorem abs_omega18_sub_one_le (x : ℝ) : |omega18 x - 1| ≤ x ^ 2 / 36 := by
  have h := abs_omega18_sub_series_le 1 x
  have hser : omega18Series 1 x = 1 := by unfold omega18Series; norm_num [Nat.factorial]
  have hrem : 40320 * (x ^ 2 / 4) ^ 1 / (((1 : ℕ).factorial : ℝ) * ((9 : ℕ).factorial : ℝ)) =
      x ^ 2 / 36 := by norm_num [Nat.factorial]; ring
  rwa [hser, hrem] at h

/-- Pure rational octic tail bound `|Ω₁₈(x)| ≤ 10321920 / x⁸` for all `x ≥ 4`. -/
theorem abs_omega18_le_div_pow_8 {x : ℝ} (hx : 4 ≤ x) :
    |omega18 x| ≤ 10321920 / x ^ 8 := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hx8_pos : 0 < x ^ 8 := pow_pos hx_pos 8
  have heq : omega18 x = 10321920 * besselJ 8 x / x ^ 8 := by
    rw [eq_div_iff hx8_pos.ne', mul_comm, pow_8_mul_omega18_eq_besselJ_8]
  rw [heq, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10321920), abs_of_pos hx8_pos]
  calc 10321920 * |besselJ 8 x| / x ^ 8
    _ ≤ 10321920 * 1 / x ^ 8 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (abs_besselJ_le_one 8 x) (by norm_num))
          hx8_pos.le
    _ = 10321920 / x ^ 8 := by ring

theorem abs_omega18Deriv2_le_half (x : ℝ) : |omega18Deriv2 x| ≤ 1 / 2 := by
  rw [omega18Deriv2_eq_sphericalOmegaDeriv2]
  exact (abs_sphericalOmegaDeriv2_le (by decide : 2 ≤ 18) x).trans (by norm_num)

/-- Decaying `[16, ∞)` second-derivative bound `|Ω₁₈''(x)| ≤ 4 / x²`. -/
theorem abs_omega18Deriv2_le_decay_large {x : ℝ} (hx : 16 ≤ x) :
    |omega18Deriv2 x| ≤ 4 / x ^ 2 := by
  have hx4 : 4 ≤ x := by linarith
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx_pos
  have hom14 : |omega14 x| ≤ 45 / 16384 := by
    refine (abs_omega14_le_div_pow_6 hx4).trans ?_
    have : (16777216 : ℝ) ≤ x ^ 6 := by
      calc (16777216 : ℝ) = 16 ^ 6 := by norm_num
        _ ≤ x ^ 6 := pow_le_pow_left₀ (by norm_num) hx 6
    calc 46080 / x ^ 6 ≤ 46080 / 16777216 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) this
      _ = 45 / 16384 := by norm_num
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
  have heq : omega18Deriv2 x = (224 * omega14 x - 496 * omega16 x + 272 * omega18 x) / x ^ 2 := by
    rw [eq_div_iff hx2_pos.ne', mul_comm, sq_mul_omega18Deriv2_eq]
  rw [heq, abs_div, abs_of_pos hx2_pos]
  refine div_le_div_of_nonneg_right ?_ hx2_pos.le
  rw [abs_le] at hom14 hom16 hom18 ⊢
  constructor <;> linarith

theorem abs_omega18_taylor_first_sub_le (y₀ y : ℝ) :
    |omega18 y - (omega18 y₀ + omega18Deriv y₀ * (y - y₀))| ≤ (1 / 4 : ℝ) * (y - y₀) ^ 2 := by
  have h := abs_taylor_first_of_deriv2_le (y_lo := min y₀ y) (M := 1 / 2)
    (min_le_left _ _) (min_le_right _ _)
    (fun z _ => hasDerivAt_omega18 z)
    (fun z _ => hasDerivAt_omega18Deriv z)
    (fun z _ => abs_omega18Deriv2_le_half z)
  linarith

theorem abs_omega18_taylor_first_sub_le_decay_large {y_lo y₀ y : ℝ} (hylo : 16 ≤ y_lo)
    (hy₀ : y_lo ≤ y₀) (hy : y_lo ≤ y) :
    |omega18 y - (omega18 y₀ + omega18Deriv y₀ * (y - y₀))| ≤
      (2 / y_lo ^ 2) * (y - y₀) ^ 2 := by
  have hylo_pos : 0 < y_lo := lt_of_lt_of_le (by norm_num) hylo
  have h := abs_taylor_first_of_deriv2_le (y_lo := y_lo) (M := 4 / y_lo ^ 2)
    hy₀ hy
    (fun z _ => hasDerivAt_omega18 z)
    (fun z _ => hasDerivAt_omega18Deriv z)
    (fun z hz => (abs_omega18Deriv2_le_decay_large (hylo.trans hz)).trans
      (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hylo_pos)
        (sq_le_sq' (by linarith) hz)))
  have hrew : (4 / y_lo ^ 2) / 2 = 2 / y_lo ^ 2 := by ring
  rwa [hrew] at h

end

end TruthMines.UnitDistanceDensity18D
