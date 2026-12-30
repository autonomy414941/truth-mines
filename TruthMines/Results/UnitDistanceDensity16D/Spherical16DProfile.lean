module

public import TruthMines.Results.UnitDistanceDensity14D.Spherical14DProfile

/-!
# Sixteen-Dimensional Spherical Bessel Profile `Ω₁₆` and Analytic Envelopes

Builds the sixteen-dimensional radial Fourier profile `omega16` (`Ω₁₆(x) = 645120 J₇(x) / x⁷`) on
top of `TruthMines.UnitDistanceDensity14D.Spherical14DProfile`:

1. **Smooth Entire Definition & Integral Representation**:
   `omega16 x = J₀(x) + (7 / 4) J₂(x) + (7 / 6) J₄(x) + (7 / 12) J₆(x) + (7 / 33) J₈(x) + (7 / 132) J₁₀(x) + (7 / 858) J₁₂(x) + (1 / 1716) J₁₄(x)`
   `= (2048 / (429π)) ∫₀^π cos(x cos θ) sin¹⁴ θ dθ`.
2. **Exact Bessel Recurrences & Scale-Derivative Rung**:
   `x² Ω₁₆(x) = 168 (Ω₁₄(x) - Ω₁₂(x))`, `x⁷ Ω₁₆(x) = 645120 J₇(x)`,
   `x Ω₁₆'(x) = 14 (Ω₁₄(x) - Ω₁₆(x))`,
   `x² Ω₁₆''(x) = 168 Ω₁₂(x) - 378 Ω₁₄(x) + 210 Ω₁₆(x)`.
3. **Alternating Power Series, Near-Origin Quadratic Bound, Septic Tail Bound, and Taylor Envelopes**:
   `|omega16 x - omega16Series M x| ≤ 5040 (x² / 4)^M / (M! (M + 7)!)`,
   `|omega16 x - 1| ≤ x² / 32`, `|omega16 x| ≤ 645120 / x⁷` (`x ≥ 4`),
   and global `(1 / 4) (y - y₀)²` plus `[16, ∞)` decaying `(2 / y_lo²) (y - y₀)²` Taylor bounds.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity16D

open TruthMines.UnitDistanceDensity10D (abs_taylor_first_of_deriv2_le)
open TruthMines.UnitDistanceDensity12D
  (omega12 omega12_eq_sphericalOmega pow_5_mul_omega12_eq_besselJ_5 abs_omega12_le_div_pow_5)
open TruthMines.UnitDistanceDensity14D
  (omega14 omega14_eq_sphericalOmega pow_6_mul_omega14_eq_besselJ_6 abs_omega14_le_div_pow_6)

noncomputable section

open MeasureTheory Set Filter Topology
open TruthMines.UnitDistanceDensity4D
open TruthMines.Core.Geometry.SphericalRotationalAverage

/-- Sixteen-dimensional spherical radial Fourier profile
`Ω₁₆(x) = J₀(x) + (7/4) J₂(x) + (7/6) J₄(x) + (7/12) J₆(x) + (7/33) J₈(x) + (7/132) J₁₀(x) + (7/858) J₁₂(x) + (1/1716) J₁₄(x)`. -/
def omega16 (x : ℝ) : ℝ :=
  besselJ 0 x + (7 / 4 : ℝ) * besselJ 2 x + (7 / 6 : ℝ) * besselJ 4 x +
    (7 / 12 : ℝ) * besselJ 6 x + (7 / 33 : ℝ) * besselJ 8 x + (7 / 132 : ℝ) * besselJ 10 x +
    (7 / 858 : ℝ) * besselJ 12 x + (1 / 1716 : ℝ) * besselJ 14 x

/-- First derivative of `omega16`. -/
def omega16Deriv (x : ℝ) : ℝ :=
  -(1 / 8 : ℝ) * besselJ 1 x - (7 / 24 : ℝ) * besselJ 3 x - (7 / 24 : ℝ) * besselJ 5 x -
    (49 / 264 : ℝ) * besselJ 7 x - (7 / 88 : ℝ) * besselJ 9 x - (7 / 312 : ℝ) * besselJ 11 x -
    (1 / 264 : ℝ) * besselJ 13 x - (1 / 3432 : ℝ) * besselJ 15 x

/-- Second derivative of `omega16` (note the `J₄` term cancels identically). -/
def omega16Deriv2 (x : ℝ) : ℝ :=
  -(1 / 16 : ℝ) * besselJ 0 x - (1 / 12 : ℝ) * besselJ 2 x +
    (7 / 132 : ℝ) * besselJ 6 x + (7 / 132 : ℝ) * besselJ 8 x +
    (49 / 1716 : ℝ) * besselJ 10 x + (4 / 429 : ℝ) * besselJ 12 x +
    (1 / 572 : ℝ) * besselJ 14 x + (1 / 6864 : ℝ) * besselJ 16 x

@[simp] theorem omega16_zero : omega16 0 = 1 := by
  unfold omega16
  rw [besselJ_zero_at_zero, besselJ_succ_at_zero 1, besselJ_succ_at_zero 3,
      besselJ_succ_at_zero 5, besselJ_succ_at_zero 7, besselJ_succ_at_zero 9,
      besselJ_succ_at_zero 11, besselJ_succ_at_zero 13]
  ring

theorem sq_mul_omega16_eq_sub (x : ℝ) :
    x ^ 2 * omega16 x = 168 * (omega14 x - omega12 x) := by
  have r0 := mul_besselJ_add_eq 0 x
  have r2 := mul_besselJ_add_eq 2 x
  have r4 := mul_besselJ_add_eq 4 x
  have r6 := mul_besselJ_add_eq 6 x
  have r8 := mul_besselJ_add_eq 8 x
  have r10 := mul_besselJ_add_eq 10 x
  have r12 := mul_besselJ_add_eq 12 x
  push_cast at r0 r2 r4 r6 r8 r10 r12
  have rx0 : x * (x * (besselJ 0 x + besselJ 2 x)) = x * (2 * 1 * besselJ 1 x) := by rw [r0]
  have rx2 : x * (x * (besselJ 2 x + besselJ 4 x)) = x * (2 * 3 * besselJ 3 x) := by rw [r2]
  have rx4 : x * (x * (besselJ 4 x + besselJ 6 x)) = x * (2 * 5 * besselJ 5 x) := by rw [r4]
  have rx6 : x * (x * (besselJ 6 x + besselJ 8 x)) = x * (2 * 7 * besselJ 7 x) := by rw [r6]
  have rx8 : x * (x * (besselJ 8 x + besselJ 10 x)) = x * (2 * 9 * besselJ 9 x) := by rw [r8]
  have rx10 : x * (x * (besselJ 10 x + besselJ 12 x)) = x * (2 * 11 * besselJ 11 x) := by rw [r10]
  have rx12 : x * (x * (besselJ 12 x + besselJ 14 x)) = x * (2 * 13 * besselJ 13 x) := by rw [r12]
  have r1 := mul_besselJ_add_eq 1 x
  have r3 := mul_besselJ_add_eq 3 x
  have r5 := mul_besselJ_add_eq 5 x
  have r7 := mul_besselJ_add_eq 7 x
  have r9 := mul_besselJ_add_eq 9 x
  have r11 := mul_besselJ_add_eq 11 x
  push_cast at r1 r3 r5 r7 r9 r11
  unfold omega16 omega14 omega12
  linarith

theorem omega16_eq_sphericalOmega : omega16 = sphericalOmega 16 := by
  apply eq_sphericalOmega_add_two (by decide : 4 ≤ 14) omega16_zero
  intro x
  rw [sq_mul_omega16_eq_sub, omega14_eq_sphericalOmega, omega12_eq_sphericalOmega]
  norm_num

theorem continuous_omega16 : Continuous omega16 := by
  rw [omega16_eq_sphericalOmega]
  exact continuous_sphericalOmega 16

theorem wallisIntegral_14 : wallisIntegral 14 = 429 * Real.pi / 2048 := by
  have h := integral_sin_pow_two_mul 7
  norm_num [Nat.factorial] at h
  unfold wallisIntegral
  rw [h]
  ring

/-- Exact spherical integral representation of `Ω₁₆`:
`omega16 x = (2048 / (429 * π)) * ∫ θ in (0)..π, cos (x * cos θ) * (sin θ)^14`. -/
theorem omega16_eq_integral (x : ℝ) :
    omega16 x =
      (2048 / (429 * Real.pi)) * ∫ θ in (0 : ℝ)..Real.pi,
        Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 14 := by
  rw [omega16_eq_sphericalOmega]
  unfold sphericalOmega
  norm_num [wallisIntegral_14]

theorem omega16_neg (x : ℝ) : omega16 (-x) = omega16 x := by
  rw [omega16_eq_sphericalOmega]
  exact sphericalOmega_neg 16 x

theorem abs_omega16_le_one (x : ℝ) : |omega16 x| ≤ 1 := by
  rw [omega16_eq_sphericalOmega]
  exact abs_sphericalOmega_le_one 16 x

theorem pow_7_mul_omega16_eq_besselJ_7 (x : ℝ) :
    x ^ 7 * omega16 x = 645120 * besselJ 7 x := by
  by_cases hx : x = 0
  · subst hx
    simp [besselJ_succ_at_zero 6]
  · apply mul_left_cancel₀ hx
    have h16 := sq_mul_omega16_eq_sub x
    have h14 := pow_6_mul_omega14_eq_besselJ_6 x
    have h12 := pow_5_mul_omega12_eq_besselJ_5 x
    have r5 := mul_besselJ_add_eq 5 x
    push_cast at r5
    calc x * (x ^ 7 * omega16 x)
      _ = x ^ 6 * (x ^ 2 * omega16 x) := by ring
      _ = x ^ 6 * (168 * (omega14 x - omega12 x)) := by rw [h16]
      _ = 168 * (x ^ 6 * omega14 x) - 168 * x * (x ^ 5 * omega12 x) := by ring
      _ = 168 * (46080 * besselJ 6 x) - 168 * x * (3840 * besselJ 5 x) := by rw [h14, h12]
      _ = 645120 * (2 * 6 * besselJ 6 x) - 645120 * x * besselJ 5 x := by ring
      _ = 645120 * (x * (besselJ 5 x + besselJ 7 x)) - 645120 * x * besselJ 5 x := by rw [← r5]
      _ = x * (645120 * besselJ 7 x) := by ring

theorem hasDerivAt_omega16 (x : ℝ) : HasDerivAt omega16 (omega16Deriv x) x := by
  unfold omega16 omega16Deriv
  have h0 := hasDerivAt_besselJ_zero x
  have h2 := hasDerivAt_besselJ_succ 1 x
  have h4 := hasDerivAt_besselJ_succ 3 x
  have h6 := hasDerivAt_besselJ_succ 5 x
  have h8 := hasDerivAt_besselJ_succ 7 x
  have h10 := hasDerivAt_besselJ_succ 9 x
  have h12 := hasDerivAt_besselJ_succ 11 x
  have h14 := hasDerivAt_besselJ_succ 13 x
  refine (((((((h0.add (h2.const_mul (7 / 4 : ℝ))).add (h4.const_mul (7 / 6 : ℝ))).add
    (h6.const_mul (7 / 12 : ℝ))).add (h8.const_mul (7 / 33 : ℝ))).add
    (h10.const_mul (7 / 132 : ℝ))).add (h12.const_mul (7 / 858 : ℝ))).add
    (h14.const_mul (1 / 1716 : ℝ))).congr_deriv ?_
  ring

theorem omega16Deriv_eq_sphericalOmegaDeriv :
    omega16Deriv = sphericalOmegaDeriv 16 := by
  funext x
  have h := hasDerivAt_omega16 x
  rw [omega16_eq_sphericalOmega] at h
  exact h.unique (hasDerivAt_sphericalOmega 16 x)

theorem mul_omega16Deriv_eq (x : ℝ) :
    x * omega16Deriv x = 14 * (omega14 x - omega16 x) := by
  rw [omega16Deriv_eq_sphericalOmegaDeriv, omega16_eq_sphericalOmega, omega14_eq_sphericalOmega]
  simpa using mul_sphericalOmegaDeriv (by decide : 4 ≤ 16) x

theorem hasDerivAt_omega16_scale (t : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (fun s : ℝ => omega16 (s * t))
      (14 * (omega14 (ρ * t) - omega16 (ρ * t)) / ρ) ρ := by
  rw [omega16_eq_sphericalOmega, omega14_eq_sphericalOmega]
  simpa using hasDerivAt_sphericalOmega_scale (by decide : 4 ≤ 16) t hρ

theorem hasDerivAt_omega16Deriv (x : ℝ) : HasDerivAt omega16Deriv (omega16Deriv2 x) x := by
  unfold omega16Deriv omega16Deriv2
  have h1 := hasDerivAt_besselJ_succ 0 x
  have h3 := hasDerivAt_besselJ_succ 2 x
  have h5 := hasDerivAt_besselJ_succ 4 x
  have h7 := hasDerivAt_besselJ_succ 6 x
  have h9 := hasDerivAt_besselJ_succ 8 x
  have h11 := hasDerivAt_besselJ_succ 10 x
  have h13 := hasDerivAt_besselJ_succ 12 x
  have h15 := hasDerivAt_besselJ_succ 14 x
  refine ((((((((h1.const_mul (-(1 / 8 : ℝ))).sub (h3.const_mul (7 / 24 : ℝ))).sub
    (h5.const_mul (7 / 24 : ℝ))).sub (h7.const_mul (49 / 264 : ℝ))).sub
    (h9.const_mul (7 / 88 : ℝ))).sub (h11.const_mul (7 / 312 : ℝ))).sub
    (h13.const_mul (1 / 264 : ℝ))).sub (h15.const_mul (1 / 3432 : ℝ))).congr_deriv ?_
  ring

theorem omega16Deriv2_eq_sphericalOmegaDeriv2 :
    omega16Deriv2 = sphericalOmegaDeriv2 16 := by
  funext x
  have h := hasDerivAt_omega16Deriv x
  rw [omega16Deriv_eq_sphericalOmegaDeriv] at h
  exact h.unique (hasDerivAt_sphericalOmegaDeriv 16 x)

theorem sq_mul_omega16Deriv2_eq (x : ℝ) :
    x ^ 2 * omega16Deriv2 x = 168 * omega12 x - 378 * omega14 x + 210 * omega16 x := by
  have h := sphericalOmega_ode (by decide : 2 ≤ 16) x
  rw [← omega16Deriv2_eq_sphericalOmegaDeriv2, ← omega16Deriv_eq_sphericalOmegaDeriv,
    ← omega16_eq_sphericalOmega] at h
  norm_num at h
  linear_combination x * h - 15 * mul_omega16Deriv_eq x - sq_mul_omega16_eq_sub x

theorem integral_cos_pow_2_mul_mul_sin_pow_14 (m : ℕ) :
    (∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ) ^ (2 * m) * (Real.sin θ) ^ 14) =
      (135135 * Real.pi / 128) * ((2 * m).factorial : ℝ) /
        (4 ^ m * ((m.factorial : ℝ) * ((m + 7).factorial : ℝ))) := by
  have h := wallisCosMoment_even 7 m
  norm_num [show Nat.factorial 7 = 5040 by decide, wallisIntegral_14] at h
  unfold wallisCosMoment at h
  rw [h]
  ring

/-- `M`-term alternating Taylor polynomial of `Ω₁₆(x)`:
`∑_{m < M} (-1)^m * 5040 * (x² / 4)^m / (m! (m + 7)!)`. -/
def omega16Series (M : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range M, (-1 : ℝ) ^ m * 5040 * (x ^ 2 / 4) ^ m /
    ((m.factorial : ℝ) * ((m + 7).factorial : ℝ))

theorem abs_omega16_sub_series_le (M : ℕ) (x : ℝ) :
    |omega16 x - omega16Series M x| ≤
      5040 * (x ^ 2 / 4) ^ M / ((M.factorial : ℝ) * ((M + 7).factorial : ℝ)) := by
  rw [omega16_eq_sphericalOmega]
  simpa [omega16Series, show Nat.factorial 7 = 5040 by decide] using
    abs_sphericalOmega_sub_even_series_le 7 M x

theorem abs_omega16_sub_one_le (x : ℝ) : |omega16 x - 1| ≤ x ^ 2 / 32 := by
  have h := abs_omega16_sub_series_le 1 x
  have hser : omega16Series 1 x = 1 := by unfold omega16Series; norm_num [Nat.factorial]
  have hrem : 5040 * (x ^ 2 / 4) ^ 1 / (((1 : ℕ).factorial : ℝ) * ((8 : ℕ).factorial : ℝ)) =
      x ^ 2 / 32 := by norm_num [Nat.factorial]; ring
  rwa [hser, hrem] at h

/-- Pure rational septic tail bound `|Ω₁₆(x)| ≤ 645120 / x⁷` for all `x ≥ 4`. -/
theorem abs_omega16_le_div_pow_7 {x : ℝ} (hx : 4 ≤ x) :
    |omega16 x| ≤ 645120 / x ^ 7 := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hx7_pos : 0 < x ^ 7 := pow_pos hx_pos 7
  have heq : omega16 x = 645120 * besselJ 7 x / x ^ 7 := by
    rw [eq_div_iff hx7_pos.ne', mul_comm, pow_7_mul_omega16_eq_besselJ_7]
  rw [heq, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 645120), abs_of_pos hx7_pos]
  calc 645120 * |besselJ 7 x| / x ^ 7
    _ ≤ 645120 * 1 / x ^ 7 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (abs_besselJ_le_one 7 x) (by norm_num))
          hx7_pos.le
    _ = 645120 / x ^ 7 := by ring

theorem abs_omega16Deriv2_le_half (x : ℝ) : |omega16Deriv2 x| ≤ 1 / 2 := by
  rw [omega16Deriv2_eq_sphericalOmegaDeriv2]
  exact (abs_sphericalOmegaDeriv2_le (by decide : 2 ≤ 16) x).trans (by norm_num)

/-- Decaying `[16, ∞)` second-derivative bound `|Ω₁₆''(x)| ≤ 4 / x²`. -/
theorem abs_omega16Deriv2_le_decay_large {x : ℝ} (hx : 16 ≤ x) :
    |omega16Deriv2 x| ≤ 4 / x ^ 2 := by
  have hx4 : 4 ≤ x := by linarith
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx_pos
  have hom12 : |omega12 x| ≤ 15 / 4096 := by
    refine (abs_omega12_le_div_pow_5 hx4).trans ?_
    have : (1048576 : ℝ) ≤ x ^ 5 := by
      calc (1048576 : ℝ) = 16 ^ 5 := by norm_num
        _ ≤ x ^ 5 := pow_le_pow_left₀ (by norm_num) hx 5
    calc 3840 / x ^ 5 ≤ 3840 / 1048576 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) this
      _ = 15 / 4096 := by norm_num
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
  have heq : omega16Deriv2 x = (168 * omega12 x - 378 * omega14 x + 210 * omega16 x) / x ^ 2 := by
    rw [eq_div_iff hx2_pos.ne', mul_comm, sq_mul_omega16Deriv2_eq]
  rw [heq, abs_div, abs_of_pos hx2_pos]
  refine div_le_div_of_nonneg_right ?_ hx2_pos.le
  rw [abs_le] at hom12 hom14 hom16 ⊢
  constructor <;> linarith

theorem abs_omega16_taylor_first_sub_le (y₀ y : ℝ) :
    |omega16 y - (omega16 y₀ + omega16Deriv y₀ * (y - y₀))| ≤ (1 / 4 : ℝ) * (y - y₀) ^ 2 := by
  have h := abs_taylor_first_of_deriv2_le (y_lo := min y₀ y) (M := 1 / 2)
    (min_le_left _ _) (min_le_right _ _)
    (fun z _ => hasDerivAt_omega16 z)
    (fun z _ => hasDerivAt_omega16Deriv z)
    (fun z _ => abs_omega16Deriv2_le_half z)
  linarith

theorem abs_omega16_taylor_first_sub_le_decay_large {y_lo y₀ y : ℝ} (hylo : 16 ≤ y_lo)
    (hy₀ : y_lo ≤ y₀) (hy : y_lo ≤ y) :
    |omega16 y - (omega16 y₀ + omega16Deriv y₀ * (y - y₀))| ≤
      (2 / y_lo ^ 2) * (y - y₀) ^ 2 := by
  have hylo_pos : 0 < y_lo := lt_of_lt_of_le (by norm_num) hylo
  have h := abs_taylor_first_of_deriv2_le (y_lo := y_lo) (M := 4 / y_lo ^ 2)
    hy₀ hy
    (fun z _ => hasDerivAt_omega16 z)
    (fun z _ => hasDerivAt_omega16Deriv z)
    (fun z hz => (abs_omega16Deriv2_le_decay_large (hylo.trans hz)).trans
      (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hylo_pos)
        (sq_le_sq' (by linarith) hz)))
  have hrew : (4 / y_lo ^ 2) / 2 = 2 / y_lo ^ 2 := by ring
  rwa [hrew] at h

end

end TruthMines.UnitDistanceDensity16D
