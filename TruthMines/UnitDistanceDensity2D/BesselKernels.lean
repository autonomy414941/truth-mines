import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TruthMines.UnitDistanceDensity2D.Defs

/-!
# Bessel Function `J₀`, the Planar Orthogonal Group `O(2)`, and `S¹` Rotational Averaging

This module defines:
1. Integer-order Bessel functions of the first kind via Hansen–Bessel's integral
   `besselJ n x = (1 / π) * ∫ θ in (0)..π, cos (x * sin θ - n * θ)`.
2. The planar orthogonal group `O(2)` action `orthoMap (σ : Bool) (θ : ℝ) : Space2 → Space2`
   (`R_θ ∘ diag(1, (-1)^σ)`), proving exact group composition
   `orthoMap τ φ (orthoMap σ θ v) = orthoMap (xor τ σ) (φ + signOfBool τ * θ) v`,
   norm preservation `‖orthoMap σ θ v‖ = ‖v‖`, and linearity.
3. Exact `S¹` rotational averaging for every `ξ, h ∈ ℝ²` and `σ : Bool`:
   `(1 / (2 * π)) * ∫ θ in (0)..(2 * π), cos ⟨ξ, orthoMap σ θ h⟩ = besselJ 0 (‖ξ‖ * ‖h‖)`.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity2D

noncomputable section

open MeasureTheory Set Filter Topology

/-- Integer-order Bessel function of the first kind `J_n(x)` defined by Bessel's integral. -/
def besselJ (n : ℕ) (x : ℝ) : ℝ :=
  (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ - (n : ℝ) * θ)

theorem besselJ_zero_eq (x : ℝ) :
    besselJ 0 x = (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) := by
  unfold besselJ
  simp

theorem besselJ_zero_at_zero : besselJ 0 0 = 1 := by
  rw [besselJ_zero_eq]
  simp [Real.pi_ne_zero]

theorem abs_besselJ_le_one (n : ℕ) (x : ℝ) : |besselJ n x| ≤ 1 := by
  unfold besselJ
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hpi), ← Real.norm_eq_abs]
  have hint : ‖∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ - (n : ℝ) * θ)‖ ≤
      1 * |Real.pi - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
    rw [Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  rw [sub_zero, abs_of_pos hpi, one_mul] at hint
  calc (1 / Real.pi) * ‖∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ - (n : ℝ) * θ)‖
    _ ≤ (1 / Real.pi) * Real.pi := mul_le_mul_of_nonneg_left hint (one_div_nonneg.mpr hpi.le)
    _ = 1 := one_div_mul_cancel hpi.ne'

/-- Sign `(-1)^σ ∈ {1, -1}` associated with a reflection flag `σ : Bool`. -/
def signOfBool (σ : Bool) : ℝ :=
  if σ then -1 else 1

@[simp]
theorem signOfBool_false : signOfBool false = 1 := rfl

@[simp]
theorem signOfBool_true : signOfBool true = -1 := rfl

theorem signOfBool_sq (σ : Bool) : signOfBool σ ^ 2 = 1 := by
  cases σ <;> norm_num [signOfBool]

theorem signOfBool_mul_self (σ : Bool) : signOfBool σ * signOfBool σ = 1 := by
  cases σ <;> norm_num [signOfBool]

/-- Planar `O(2)` orthogonal transformation `R_θ ∘ diag(1, (-1)^σ)` on `Space2 = ℝ²`. -/
def orthoMap (σ : Bool) (θ : ℝ) (v : Space2) : Space2 :=
  let vy := signOfBool σ * v 1
  mk2 (v 0 * Real.cos θ - vy * Real.sin θ) (v 0 * Real.sin θ + vy * Real.cos θ)

@[simp]
theorem orthoMap_zero (σ : Bool) (θ : ℝ) : orthoMap σ θ 0 = 0 := by
  ext i
  fin_cases i <;> simp [orthoMap, mk2]

theorem orthoMap_add (σ : Bool) (θ : ℝ) (u v : Space2) :
    orthoMap σ θ (u + v) = orthoMap σ θ u + orthoMap σ θ v := by
  ext i
  fin_cases i <;> simp [orthoMap, mk2] <;> ring

theorem orthoMap_sub (σ : Bool) (θ : ℝ) (u v : Space2) :
    orthoMap σ θ (u - v) = orthoMap σ θ u - orthoMap σ θ v := by
  ext i
  fin_cases i <;> simp [orthoMap, mk2] <;> ring

theorem orthoMap_smul (σ : Bool) (θ c : ℝ) (v : Space2) :
    orthoMap σ θ (c • v) = c • orthoMap σ θ v := by
  ext i
  fin_cases i <;> simp [orthoMap, mk2] <;> ring

theorem orthoMap_periodic (σ : Bool) (v : Space2) :
    Function.Periodic (fun θ : ℝ => orthoMap σ θ v) (2 * Real.pi) := by
  intro θ
  ext i
  fin_cases i <;> simp [orthoMap, mk2, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem norm_sq_orthoMap (σ : Bool) (θ : ℝ) (v : Space2) :
    ‖orthoMap σ θ v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [norm_sq_eq_two, norm_sq_eq_two]
  dsimp only [orthoMap]
  simp only [mk2_apply_zero, mk2_apply_one]
  have hcs := Real.sin_sq_add_cos_sq θ
  have hs2 := signOfBool_sq σ
  calc (v 0 * Real.cos θ - signOfBool σ * v 1 * Real.sin θ) ^ 2 +
        (v 0 * Real.sin θ + signOfBool σ * v 1 * Real.cos θ) ^ 2
    _ = (v 0 ^ 2 + signOfBool σ ^ 2 * v 1 ^ 2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    _ = v 0 ^ 2 + v 1 ^ 2 := by rw [hcs, hs2]; ring

@[simp]
theorem norm_orthoMap (σ : Bool) (θ : ℝ) (v : Space2) :
    ‖orthoMap σ θ v‖ = ‖v‖ := by
  have hsq := norm_sq_orthoMap σ θ v
  have h1 : 0 ≤ ‖orthoMap σ θ v‖ := norm_nonneg _
  have h2 : 0 ≤ ‖v‖ := norm_nonneg _
  nlinarith

/-- **Group Composition Law for `O(2)` (`R_φ J^τ ∘ R_θ J^σ = R_{φ + (-1)^τ θ} J^{τ ⊕ σ}`)**:
Notice the angle `φ + signOfBool τ * θ` always has coefficient `+1` on `φ`, so left multiplication
by `(τ, φ)` translates `φ` without orientation reversal even when `τ = true`. -/
theorem orthoMap_comp (τ : Bool) (φ : ℝ) (σ : Bool) (θ : ℝ) (v : Space2) :
    orthoMap τ φ (orthoMap σ θ v) = orthoMap (xor τ σ) (φ + signOfBool τ * θ) v := by
  cases τ <;> cases σ <;> {
    ext i
    fin_cases i <;> {
      simp [orthoMap, signOfBool, mk2, Real.cos_add, Real.sin_add]
      ring
    }
  }

/-- Integrating `cos (R * sin θ)` over `[0, 2π]` equals `2 * π * besselJ 0 R`. -/
theorem integral_zero_two_pi_cos_mul_sin (R : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (R * Real.sin θ)) =
      2 * Real.pi * besselJ 0 R := by
  let g : ℝ → ℝ := fun θ => Real.cos (R * Real.sin θ)
  have hg_cont : Continuous g := by fun_prop
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (μ := volume) 0 Real.pi)
    (hg_cont.intervalIntegrable (μ := volume) Real.pi (2 * Real.pi))
  have hshift := intervalIntegral.integral_comp_add_right g Real.pi (a := 0) (b := Real.pi)
  have htwo : Real.pi + Real.pi = 2 * Real.pi := by ring
  rw [zero_add, htwo] at hshift
  have heq_second : (∫ θ in Real.pi..(2 * Real.pi), g θ) = ∫ θ in (0 : ℝ)..Real.pi, g θ := by
    rw [← hshift]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    dsimp only [g]
    rw [Real.sin_add_pi, mul_neg, Real.cos_neg]
  change (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ) = 2 * Real.pi * besselJ 0 R
  rw [← hsplit, heq_second, besselJ_zero_eq]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  dsimp only [g]
  field_simp [hpi]
  ring

/-- **Planar `S¹` Rotational Average Identity**:
For every frequency vector `ξ ∈ ℝ²`, displacement `h ∈ ℝ²`, and reflection flag `σ : Bool`,
averaging `cos ⟨ξ, orthoMap σ θ h⟩` uniformly over `θ ∈ [0, 2π]` yields `J₀(‖ξ‖ * ‖h‖)`. -/
theorem rotational_average_cos_inner_eq_besselJ_zero (ξ h : Space2) (σ : Bool) :
    (1 / (2 * Real.pi)) *
        (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (inner ℝ ξ (orthoMap σ θ h))) =
      besselJ 0 (‖ξ‖ * ‖h‖) := by
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  let u0 : ℝ := h 0
  let u1 : ℝ := signOfBool σ * h 1
  let A : ℝ := ξ 0 * u0 + ξ 1 * u1
  let B : ℝ := ξ 1 * u0 - ξ 0 * u1
  let R : ℝ := ‖ξ‖ * ‖h‖
  have hinner : ∀ θ : ℝ,
      inner ℝ ξ (orthoMap σ θ h) = A * Real.cos θ + B * Real.sin θ := by
    intro θ
    rw [inner_eq_two]
    dsimp only [orthoMap, A, B, u0, u1]
    simp only [mk2_apply_zero, mk2_apply_one]
    ring
  have hAB_sq : A ^ 2 + B ^ 2 = R ^ 2 := by
    dsimp only [A, B, R, u0, u1]
    rw [mul_pow, norm_sq_eq_two ξ, norm_sq_eq_two h]
    have hs2 := signOfBool_sq σ
    calc (ξ 0 * h 0 + ξ 1 * (signOfBool σ * h 1)) ^ 2 +
          (ξ 1 * h 0 - ξ 0 * (signOfBool σ * h 1)) ^ 2
      _ = (ξ 0 ^ 2 + ξ 1 ^ 2) * (h 0 ^ 2 + signOfBool σ ^ 2 * h 1 ^ 2) := by ring
      _ = (ξ 0 ^ 2 + ξ 1 ^ 2) * (h 0 ^ 2 + h 1 ^ 2) := by rw [hs2, one_mul]
  have hR_nn : 0 ≤ R := mul_nonneg (norm_nonneg ξ) (norm_nonneg h)
  rcases eq_or_lt_of_le hR_nn with hR0 | hR_pos
  · have hA0 : A = 0 := by nlinarith [sq_nonneg A, sq_nonneg B, hAB_sq, hR0]
    have hB0 : B = 0 := by nlinarith [sq_nonneg A, sq_nonneg B, hAB_sq, hR0]
    have hconst : ∀ θ : ℝ, Real.cos (inner ℝ ξ (orthoMap σ θ h)) = 1 := by
      intro θ
      rw [hinner θ, hA0, hB0]
      simp
    simp_rw [hconst]
    change (1 / (2 * Real.pi)) * (∫ _θ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ)) = besselJ 0 R
    rw [← hR0, besselJ_zero_at_zero]
    simp
    field_simp [hpi_ne]
  · let z : ℂ := ⟨B, A⟩
    have hz_norm_sq : ‖z‖ ^ 2 = R ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_mk]
      linarith [hAB_sq]
    have hz_norm : ‖z‖ = R := by
      nlinarith [norm_nonneg z, hR_pos, hz_norm_sq]
    have hz_ne : z ≠ 0 := by
      intro hz0
      rw [hz0, norm_zero] at hz_norm
      linarith
    let α : ℝ := Complex.arg z
    have hB_eq : B = R * Real.cos α := by
      have hc := Complex.cos_arg hz_ne
      dsimp only [α, z] at hc ⊢
      rw [hz_norm] at hc
      field_simp [hR_pos.ne'] at hc
      linarith
    have hA_eq : A = R * Real.sin α := by
      have hs := Complex.sin_arg z
      dsimp only [α, z] at hs ⊢
      rw [hz_norm] at hs
      field_simp [hR_pos.ne'] at hs
      linarith
    have hlin_sin : ∀ θ : ℝ,
        Real.cos (inner ℝ ξ (orthoMap σ θ h)) = Real.cos (R * Real.sin (θ + α)) := by
      intro θ
      rw [hinner θ, hA_eq, hB_eq, Real.sin_add]
      congr 1
      ring
    simp_rw [hlin_sin]
    let g : ℝ → ℝ := fun t => Real.cos (R * Real.sin t)
    have hg_per : Function.Periodic g (2 * Real.pi) := by
      intro t
      dsimp only [g]
      rw [Real.sin_add_two_pi]
    have hshift1 := intervalIntegral.integral_comp_add_right g α (a := 0) (b := 2 * Real.pi)
    rw [zero_add] at hshift1
    change (1 / (2 * Real.pi)) * (∫ θ in (0 : ℝ)..(2 * Real.pi), g (θ + α)) = besselJ 0 R
    rw [hshift1, add_comm (2 * Real.pi) α, hg_per.intervalIntegral_add_eq α 0, zero_add]
    dsimp only [g]
    rw [integral_zero_two_pi_cos_mul_sin R]
    field_simp [hpi_ne]

end

end TruthMines.UnitDistanceDensity2D
