module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.InfinityCoordinates
public import TruthMines.Core.NumberTheory.EllipticArithmetic.ShortAffineCoordinates
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact Vieta addition at infinity on a short Weierstrass model

The algebraic secant/tangent calculation already proved in
MultiplicativeBsdRegulator, now shared without importing its global
open-image argument. The coordinates are the native projective
coordinates of the general Weierstrass chart.
-/

@[expose] public section

noncomputable section

open Polynomial WeierstrassCurve
open TruthMines.Core.NumberTheory.EllipticArithmetic

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

variable {K : Type*} [Field K]

private theorem shortWeierstrass_zw_equation {A B x y : K}
    (heq : (shortWeierstrassCurve A B).toAffine.Equation x y) (hy : y ≠ 0) :
    (-1 / y) = (-x / y) ^ 3 + A * (-x / y) * (-1 / y) ^ 2 + B * (-1 / y) ^ 3 := by
  have hw : (-1 / y : K) ≠ 0 := div_ne_zero (by simp) hy
  have hcoords := infinity_coords_recover (x := x) hy
  have ht : (-x / y) / (-1 / y) = x := by
    simpa [neg_div,one_div] using hcoords.1
  have hy' : -((-1 / y)⁻¹) = y := by
    simp [neg_div,one_div]
  have hW := (nativeEquation_chart_iff (shortWeierstrassCurve A B)
    (t := -x / y) (w := -1 / y) hw).mp (by rwa [ht,hy'])
  simpa [fw,fwLin,fwQuad,shortWeierstrassCurve] using hW.symm

private theorem vieta_sub_zw_identity {A B z₁ w₁ z₂ w₂ : K}
    (h₁ : w₁ = z₁ ^ 3 + A * z₁ * w₁ ^ 2 + B * w₁ ^ 3)
    (h₂ : w₂ = z₂ ^ 3 + A * z₂ * w₂ ^ 2 + B * w₂ ^ 3) :
    (w₂ - w₁) * (1 - A * z₁ * (w₂ + w₁) - B * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2)) =
      (z₂ - z₁) * (z₂ ^ 2 + z₂ * z₁ + z₁ ^ 2 + A * w₂ ^ 2) := by
  have h₁' : fw (shortWeierstrassCurve A B) z₁ w₁ = w₁ := by
    simpa [fw, fwLin, fwQuad, shortWeierstrassCurve] using h₁.symm
  have h₂' : fw (shortWeierstrassCurve A B) z₂ w₂ = w₂ := by
    simpa [fw, fwLin, fwQuad, shortWeierstrassCurve] using h₂.symm
  have h := fwDifference_eq (shortWeierstrassCurve A B) h₂' h₁'
  simp only [fwDifferenceDenom, fwDifferenceNumer, fwLin, fwQuad, shortWeierstrassCurve,
    zero_mul, zero_add, add_zero] at h
  linear_combination h

/-- Unified secant/tangent `(z, w)`-slope
`λ = (z₂² + z₂ z₁ + z₁² + A w₂²) / (1 - A z₁ (w₂ + w₁) - B (w₂² + w₂ w₁ + w₁²))`. -/
def vietaSlope (A B z₁ w₁ z₂ w₂ : K) : K :=
  (z₂ ^ 2 + z₂ * z₁ + z₁ ^ 2 + A * w₂ ^ 2) /
    (1 - A * z₁ * (w₂ + w₁) - B * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2))

/-- Unified `(z, w)`-intercept `ν = w₁ - λ z₁`. -/
def vietaIntercept (A B z₁ w₁ z₂ w₂ : K) : K :=
  w₁ - vietaSlope A B z₁ w₁ z₂ w₂ * z₁

/-- Cubic Vieta polynomial
`(1 + A λ² + B λ³) Z³ + (2 A λ ν + 3 B λ² ν) Z² + (A ν² + 3 B λ ν² - λ) Z + (B ν³ - ν)`
cutting out `w = λ z + ν` against `w = z³ + A z w² + B w³`. -/
private def vietaCubic (A B lam nu : K) : K[X] :=
  C (1 + A * lam ^ 2 + B * lam ^ 3) * X ^ 3 +
    C (2 * A * lam * nu + 3 * B * lam ^ 2 * nu) * X ^ 2 +
    C (A * nu ^ 2 + 3 * B * lam * nu ^ 2 - lam) * X +
    C (B * nu ^ 3 - nu)

private theorem vietaCubic_eval (A B lam nu z : K) :
    (vietaCubic A B lam nu).eval z =
      z ^ 3 + A * z * (lam * z + nu) ^ 2 + B * (lam * z + nu) ^ 3 - (lam * z + nu) := by
  unfold vietaCubic
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
  ring

private theorem vietaCubic_derivative_eval (A B lam nu z : K) :
    (vietaCubic A B lam nu).derivative.eval z =
      3 * z ^ 2 + A * (lam * z + nu) ^ 2 +
        (2 * A * z * (lam * z + nu) + 3 * B * (lam * z + nu) ^ 2 - 1) * lam := by
  unfold vietaCubic
  simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
    derivative_X_pow, derivative_X, mul_one, eval_add, eval_mul, eval_pow, eval_C, eval_X,
    add_zero, Nat.cast_ofNat]
  ring

private theorem cubic_factor_of_dvd_quad {c₃ c₂ c₁ c₀ z₁ z₂ : K} (hc₃ : c₃ ≠ 0) {L : K[X]}
    (hL : C c₃ * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀ = (X - C z₁) * (X - C z₂) * L) :
    C c₃ * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀ =
      C c₃ * (X - C z₁) * (X - C z₂) * (X - C (-(z₁ + z₂) - c₂ / c₃)) := by
  have hL_deg : L.natDegree ≤ 1 := by
    have hdeg_le : (C c₃ * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀).natDegree ≤ 3 :=
      Polynomial.natDegree_cubic_le
    have hq_ne : (X - C z₁) * (X - C z₂) ≠ 0 :=
      mul_ne_zero (X_sub_C_ne_zero z₁) (X_sub_C_ne_zero z₂)
    by_cases hL0 : L = 0
    · simp [hL0]
    · have hmul_deg := natDegree_mul hq_ne hL0
      have hq_deg : ((X - C z₁) * (X - C z₂)).natDegree = 2 := by compute_degree!
      rw [← hL, hq_deg] at hmul_deg
      omega
  have hL_eq : L = C (L.coeff 0) + C (L.coeff 1) * X := by
    simpa [add_comm] using Polynomial.eq_X_add_C_of_natDegree_le_one hL_deg
  have hrhs_expand : (X - C z₁) * (X - C z₂) * (C (L.coeff 0) + C (L.coeff 1) * X) =
      C (L.coeff 1) * X ^ 3 + C (L.coeff 0 - (z₁ + z₂) * L.coeff 1) * X ^ 2 +
        C (z₁ * z₂ * L.coeff 1 - (z₁ + z₂) * L.coeff 0) * X +
        C (z₁ * z₂ * L.coeff 0) := by
    simp only [map_sub, map_add, map_mul]
    ring
  have hpoly_coeff3 : ∀ a₃ a₂ a₁ a₀ : K,
      (C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀).coeff 3 = a₃ := by
    intro a₃ a₂ a₁ a₀
    simp [coeff_X_pow]
  have hpoly_coeff2 : ∀ a₃ a₂ a₁ a₀ : K,
      (C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀).coeff 2 = a₂ := by
    intro a₃ a₂ a₁ a₀
    simp [coeff_X_pow]
  have hc3_match : L.coeff 1 = c₃ := by
    have h3 := congrArg (fun p : K[X] ↦ p.coeff 3) (hL.trans (by rw [hL_eq, hrhs_expand]))
    rw [hpoly_coeff3, hpoly_coeff3] at h3
    exact h3.symm
  have hc2_match : L.coeff 0 = -c₃ * (-(z₁ + z₂) - c₂ / c₃) := by
    have h2 := congrArg (fun p : K[X] ↦ p.coeff 2) (hL.trans (by rw [hL_eq, hrhs_expand]))
    rw [hpoly_coeff2, hpoly_coeff2, hc3_match] at h2
    have hmul : -c₃ * (-(z₁ + z₂) - c₂ / c₃) = c₂ + (z₁ + z₂) * c₃ := by
      field_simp [hc₃]; ring
    rw [hmul, h2]
    ring
  rw [hL, hL_eq, hc3_match, hc2_match]
  simp only [map_neg, map_sub, map_add, map_mul]
  ring

private theorem homog_cubic_eq_vietaCubic {A B lam nu : K} (hnu : nu ≠ 0) :
    let m := lam / nu
    let b := -1 / nu
    let Wpoly : K[X] := C lam * X + C nu
    X ^ 3 + C (-m ^ 2) * X ^ 2 * Wpoly + C (A - 2 * m * b) * X * Wpoly ^ 2 +
      C (B - b ^ 2) * Wpoly ^ 3 = vietaCubic A B lam nu := by
  dsimp only [vietaCubic]
  have hs3 : 1 + (-(lam / nu) ^ 2) * lam + (A - 2 * (lam / nu) * (-1 / nu)) * lam ^ 2 +
      (B - (-1 / nu) ^ 2) * lam ^ 3 = 1 + A * lam ^ 2 + B * lam ^ 3 := by
    field_simp [hnu]; ring
  have hs2 : (-(lam / nu) ^ 2) * nu + (A - 2 * (lam / nu) * (-1 / nu)) * (2 * lam * nu) +
      (B - (-1 / nu) ^ 2) * (3 * lam ^ 2 * nu) = 2 * A * lam * nu + 3 * B * lam ^ 2 * nu := by
    field_simp [hnu]; ring
  have hs1 : (A - 2 * (lam / nu) * (-1 / nu)) * nu ^ 2 +
      (B - (-1 / nu) ^ 2) * (3 * lam * nu ^ 2) = A * nu ^ 2 + 3 * B * lam * nu ^ 2 - lam := by
    field_simp [hnu]; ring
  have hs0 : (B - (-1 / nu) ^ 2) * nu ^ 3 = B * nu ^ 3 - nu := by
    field_simp [hnu]
  rw [← hs3, ← hs2, ← hs1, ← hs0]
  simp only [C_add, C_sub, C_mul, C_neg, C_pow, C_1, C_ofNat]
  ring

private theorem quad_lead_eq_zero_of_homog_zero {a₂ a₁ a₀ lam nu : K} (hnu : nu ≠ 0)
    (hq : C a₂ * X ^ 2 + C a₁ * X * (C lam * X + C nu) + C a₀ * (C lam * X + C nu) ^ 2 = 0) :
    a₂ = 0 := by
  by_cases hlam : lam = 0
  · rw [hlam, map_zero, zero_mul, zero_add] at hq
    have hrew1 : C a₁ * X * C nu = C (a₁ * nu) * X := by
      rw [mul_right_comm, ← C_mul]
    have hrew2 : C a₀ * C nu ^ 2 = C (a₀ * nu ^ 2) := by
      rw [← C_pow, ← C_mul]
    rw [hrew1, hrew2] at hq
    have hc2 := congrArg (fun p : K[X] ↦ p.coeff 2) hq
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc2
    norm_num at hc2
    exact hc2
  · set z₀ := -nu / lam
    have hz0_ne : z₀ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hnu) hlam
    have hW0 : lam * z₀ + nu = 0 := by dsimp [z₀]; field_simp [hlam]; ring
    have hev := congrArg (fun p : K[X] ↦ p.eval z₀) hq
    simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_zero, hW0, mul_zero,
      zero_pow (by omega : 2 ≠ 0), add_zero] at hev
    exact (mul_eq_zero.mp hev).resolve_right (pow_ne_zero 2 hz0_ne)

/-- Exact algebraic Vieta addition law at infinity on `y² = x³ + A x + B`:
for any two affine points `P₁ = (x₁, y₁)` and `P₂ = (x₂, y₂)` with `x₁ ≠ 0`, `x₂ ≠ 0`,
`y₁ ≠ 0`, `y₂ ≠ 0`,
`1 - A z₁ (w₂ + w₁) - B (w₂² + w₂ w₁ + w₁²) ≠ 0`, `1 + A λ² + B λ³ ≠ 0`, and `1 - B ν² ≠ 0`
(where `(zᵢ, wᵢ) = (-xᵢ/yᵢ, -1/yᵢ)`, `λ = vietaSlope`, `ν = vietaIntercept`), we have:
1. `nativeZ _ (P₁ + P₂) - (z₁ + z₂) = (2 A λ ν + 3 B λ² ν) / (1 + A λ² + B λ³)`,
2. `nativeW _ (P₁ + P₂) = λ * nativeZ _ (P₁ + P₂) - ν`,
3. `P₁ + P₂ ≠ 0 → nativeZ _ (P₁ + P₂) ≠ 0 ∧ nativeW _ (P₁ + P₂) ≠ 0`. -/
theorem shortPointZW_add_vieta [DecidableEq K] [CharZero K] {A B x₁ y₁ x₂ y₂ : K}
    (h₁ : (shortWeierstrassCurve A B).toAffine.Nonsingular x₁ y₁)
    (h₂ : (shortWeierstrassCurve A B).toAffine.Nonsingular x₂ y₂)
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0)
    (hden_lam : 1 - A * (-x₁ / y₁) * ((-1 / y₂) + (-1 / y₁)) -
      B * ((-1 / y₂) ^ 2 + (-1 / y₂) * (-1 / y₁) + (-1 / y₁) ^ 2) ≠ 0)
    (hc3 : 1 + A * (vietaSlope A B (-x₁ / y₁) (-1 / y₁) (-x₂ / y₂) (-1 / y₂)) ^ 2 +
      B * (vietaSlope A B (-x₁ / y₁) (-1 / y₁) (-x₂ / y₂) (-1 / y₂)) ^ 3 ≠ 0)
    (hnu_unit : 1 - B * (vietaIntercept A B (-x₁ / y₁) (-1 / y₁) (-x₂ / y₂) (-1 / y₂)) ^ 2 ≠ 0) :
    let z₁ := -x₁ / y₁
    let w₁ := -1 / y₁
    let z₂ := -x₂ / y₂
    let w₂ := -1 / y₂
    let lam := vietaSlope A B z₁ w₁ z₂ w₂
    let nu := vietaIntercept A B z₁ w₁ z₂ w₂
    let P₃ := Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂
    nativeZ _ P₃ - (z₁ + z₂) =
        (2 * A * lam * nu + 3 * B * lam ^ 2 * nu) / (1 + A * lam ^ 2 + B * lam ^ 3) ∧
      nativeW _ P₃ = lam * nativeZ _ P₃ - nu ∧
      (P₃ ≠ 0 → nativeZ _ P₃ ≠ 0 ∧ nativeW _ P₃ ≠ 0) := by
  dsimp only
  set z₁ := -x₁ / y₁
  set w₁ := -1 / y₁
  set z₂ := -x₂ / y₂
  set w₂ := -1 / y₂
  set lam := vietaSlope A B z₁ w₁ z₂ w₂
  set nu := vietaIntercept A B z₁ w₁ z₂ w₂
  have hz₁_ne : z₁ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hx₁) hy₁
  have hz₂_ne : z₂ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hx₂) hy₂
  have hw₁_ne : w₁ ≠ 0 := div_ne_zero (by norm_num) hy₁
  have hw₂_ne : w₂ ≠ 0 := div_ne_zero (by norm_num) hy₂
  have hx₁_zw : x₁ = z₁ / w₁ := by dsimp [z₁, w₁]; field_simp [hy₁]
  have hy₁_zw : y₁ = -1 / w₁ := by dsimp [w₁]; field_simp [hy₁]
  have hx₂_zw : x₂ = z₂ / w₂ := by dsimp [z₂, w₂]; field_simp [hy₂]
  have hy₂_zw : y₂ = -1 / w₂ := by dsimp [w₂]; field_simp [hy₂]
  have hzw₁ : w₁ = z₁ ^ 3 + A * z₁ * w₁ ^ 2 + B * w₁ ^ 3 :=
    shortWeierstrass_zw_equation h₁.1 hy₁
  have hzw₂ : w₂ = z₂ ^ 3 + A * z₂ * w₂ ^ 2 + B * w₂ ^ 3 :=
    shortWeierstrass_zw_equation h₂.1 hy₂
  have hcurve₁ : y₁ ^ 2 = x₁ ^ 3 + A * x₁ + B :=
    shortCurve_eq_of_affine h₁.1
  have hline₁ : lam * z₁ + nu = w₁ := by
    change lam * z₁ + (w₁ - lam * z₁) = w₁
    ring
  have hsub_zw : (w₂ - w₁) * (1 - A * z₁ * (w₂ + w₁) - B * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2)) =
      (z₂ - z₁) * (z₂ ^ 2 + z₂ * z₁ + z₁ ^ 2 + A * w₂ ^ 2) :=
    vieta_sub_zw_identity hzw₁ hzw₂
  have hline₂ : lam * z₂ + nu = w₂ := by
    have hmul : lam * (z₂ - z₁) = w₂ - w₁ := by
      change ((z₂ ^ 2 + z₂ * z₁ + z₁ ^ 2 + A * w₂ ^ 2) /
        (1 - A * z₁ * (w₂ + w₁) - B * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2))) * (z₂ - z₁) = w₂ - w₁
      rw [div_mul_eq_mul_div, div_eq_iff hden_lam, mul_comm _ (z₂ - z₁)]
      exact hsub_zw.symm
    change lam * z₂ + (w₁ - lam * z₁) = w₂
    linear_combination hmul
  have heval₁ : (vietaCubic A B lam nu).eval z₁ = 0 := by
    rw [vietaCubic_eval, hline₁]
    exact sub_eq_zero.mpr hzw₁.symm
  have heval₂ : (vietaCubic A B lam nu).eval z₂ = 0 := by
    rw [vietaCubic_eval, hline₂]
    exact sub_eq_zero.mpr hzw₂.symm
  set c₃ := 1 + A * lam ^ 2 + B * lam ^ 3
  set c₂ := 2 * A * lam * nu + 3 * B * lam ^ 2 * nu
  set z₃' := -(z₁ + z₂) - c₂ / c₃
  have hquad_dvd : (X - C z₁) * (X - C z₂) ∣ vietaCubic A B lam nu := by
    by_cases hz12 : z₁ = z₂
    · have hw12 : w₁ = w₂ := by
        have h0 := hsub_zw
        have hdiff0 : z₂ - z₁ = 0 := sub_eq_zero.mpr hz12.symm
        rw [hdiff0, zero_mul] at h0
        exact (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hden_lam)).symm
      have hderiv₁ : (vietaCubic A B lam nu).derivative.eval z₁ = 0 := by
        rw [vietaCubic_derivative_eval, hline₁]
        have hlam_eq : lam * (1 - A * z₁ * (w₁ + w₁) - B * (w₁ ^ 2 + w₁ * w₁ + w₁ ^ 2)) =
            z₁ ^ 2 + z₁ * z₁ + z₁ ^ 2 + A * w₁ ^ 2 := by
          have hd : 1 - A * z₁ * (w₁ + w₁) - B * (w₁ ^ 2 + w₁ * w₁ + w₁ ^ 2) ≠ 0 := by
            have hd0 : 1 - A * z₁ * (w₂ + w₁) - B * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2) ≠ 0 := hden_lam
            rwa [← hw12] at hd0
          have hl : lam = (z₁ ^ 2 + z₁ * z₁ + z₁ ^ 2 + A * w₁ ^ 2) /
              (1 - A * z₁ * (w₁ + w₁) - B * (w₁ ^ 2 + w₁ * w₁ + w₁ ^ 2)) := by
            change (z₂ ^ 2 + z₂ * z₁ + z₁ ^ 2 + A * w₂ ^ 2) /
              (1 - A * z₁ * (w₂ + w₁) - B * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2)) = _
            rw [← hz12, ← hw12]
          rw [hl, div_mul_cancel₀ _ hd]
        have hlin : ∀ l u v a b : K,
            l * (1 - a * v * (u + u) - b * (u ^ 2 + u * u + u ^ 2)) =
              v ^ 2 + v * v + v ^ 2 + a * u ^ 2 →
            3 * v ^ 2 + a * u ^ 2 + (2 * a * v * u + 3 * b * u ^ 2 - 1) * l = 0 := by
          intro l u v a b h; linear_combination -h
        exact hlin lam w₁ z₁ A B hlam_eq
      obtain ⟨Q₁, hQ₁⟩ := dvd_iff_isRoot.mpr heval₁
      have hderiv_Q : Q₁.eval z₁ = 0 := by
        have hd := congrArg (fun p : K[X] ↦ p.derivative.eval z₁) hQ₁
        simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
          eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at hd
        exact hd.symm.trans hderiv₁
      obtain ⟨Q₂, hQ₂⟩ := dvd_iff_isRoot.mpr hderiv_Q
      exact ⟨Q₂, by rw [← hz12, hQ₁, hQ₂]; ring⟩
    · obtain ⟨Q₁, hQ₁⟩ := dvd_iff_isRoot.mpr heval₁
      have hQ₁_root : Q₁.eval z₂ = 0 := by
        have he := congrArg (fun p : K[X] ↦ p.eval z₂) hQ₁
        simp only [eval_mul, eval_sub, eval_X, eval_C] at he
        have h2 : (z₂ - z₁) * Q₁.eval z₂ = 0 := he.symm.trans heval₂
        exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr (Ne.symm hz12))
      obtain ⟨Q₂, hQ₂⟩ := dvd_iff_isRoot.mpr hQ₁_root
      exact ⟨Q₂, by rw [hQ₁, hQ₂]; ring⟩
  obtain ⟨L, hL⟩ := hquad_dvd
  have hfactor : vietaCubic A B lam nu = C c₃ * (X - C z₁) * (X - C z₂) * (X - C z₃') :=
    cubic_factor_of_dvd_quad hc3 hL
  have hconst_rel : c₃ * z₁ * z₂ * z₃' = nu * (1 - B * nu ^ 2) := by
    have h0 := congrArg (fun p : K[X] ↦ p.eval 0) hfactor
    rw [vietaCubic_eval] at h0
    simp only [mul_zero, zero_mul, zero_add, zero_pow three_ne_zero,
      eval_mul, eval_sub, eval_C, eval_X, zero_sub] at h0
    have hlin : ∀ b u c a₁ a₂ a₃ : K,
        b * u ^ 3 - u = c * -a₁ * -a₂ * -a₃ → c * a₁ * a₂ * a₃ = u * (1 - b * u ^ 2) := by
      intro b u c a₁ a₂ a₃ h; linear_combination h
    exact hlin B nu c₃ z₁ z₂ z₃' h0
  have hnegY_short : ∀ x y : K, (shortWeierstrassCurve A B).toAffine.negY x y = -y := by
    intro x y; simp [Affine.negY, shortWeierstrassCurve]
  by_cases hsum0 : x₁ = x₂ ∧ y₁ = (shortWeierstrassCurve A B).toAffine.negY x₂ y₂
  · rw [Affine.Point.add_of_Y_eq hsum0.1 hsum0.2, nativeZ_zero, nativeW_zero, zero_sub]
    have hy12 : y₁ = -y₂ := by rw [hnegY_short] at hsum0; exact hsum0.2
    have hz2_eq : z₂ = -z₁ := by
      dsimp only [z₁, z₂]; rw [hsum0.1, hy12]; field_simp [hy₂]
    have hw2_eq : w₂ = -w₁ := by
      dsimp only [w₁, w₂]; rw [hy12]; field_simp [hy₂]
    have hden0 : 1 - B * w₁ ^ 2 ≠ 0 := by
      have hd : 1 - A * z₁ * (w₂ + w₁) - B * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2) ≠ 0 := hden_lam
      rw [hw2_eq] at hd
      have hrew : 1 - A * z₁ * (-w₁ + w₁) - B * ((-w₁) ^ 2 + (-w₁) * w₁ + w₁ ^ 2) =
          1 - B * w₁ ^ 2 := by ring
      rwa [hrew] at hd
    have hnu0 : nu = 0 := by
      have hlam_opp : lam = (z₁ ^ 2 + A * w₁ ^ 2) / (1 - B * w₁ ^ 2) := by
        change (z₂ ^ 2 + z₂ * z₁ + z₁ ^ 2 + A * w₂ ^ 2) /
          (1 - A * z₁ * (w₂ + w₁) - B * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2)) = _
        rw [hz2_eq, hw2_eq]
        congr 1 <;> ring
      change w₁ - lam * z₁ = 0
      rw [hlam_opp]
      have hlin : ∀ u v a b : K, 1 - b * u ^ 2 ≠ 0 → u = v ^ 3 + a * v * u ^ 2 + b * u ^ 3 →
          u - (v ^ 2 + a * u ^ 2) / (1 - b * u ^ 2) * v = 0 := by
        intro u v a b hd h
        rw [div_mul_eq_mul_div, sub_eq_zero, eq_comm, div_eq_iff hd]
        linear_combination -h
      exact hlin w₁ z₁ A B hden0 hzw₁
    have hc2_0 : c₂ = 0 := by dsimp only [c₂]; rw [hnu0]; ring
    refine ⟨?_, ?_, fun hne ↦ (hne rfl).elim⟩
    · change -(z₁ + z₂) = c₂ / c₃
      rw [hz2_eq, hc2_0]
      simp
    · rw [hnu0]
      simp
  · have hnu_ne : nu ≠ 0 := by
      intro hnu0
      have hc2_0 : c₂ = 0 := by dsimp only [c₂]; rw [hnu0]; ring
      have hz3_0 : z₃' = 0 := by
        have hcr := hconst_rel
        rw [hnu0, zero_mul] at hcr
        have h12 : c₃ * z₁ * z₂ ≠ 0 := mul_ne_zero (mul_ne_zero hc3 hz₁_ne) hz₂_ne
        exact (mul_eq_zero.mp hcr).resolve_left h12
      have hz12 : z₁ + z₂ = 0 := by
        dsimp only [z₃'] at hz3_0
        rw [hc2_0, zero_div, sub_zero, neg_eq_zero] at hz3_0
        exact hz3_0
      have hw12 : w₁ + w₂ = 0 := by
        have hl1 := hline₁
        have hl2 := hline₂
        rw [hnu0, add_zero] at hl1 hl2
        rw [← hl1, ← hl2, ← mul_add, hz12, mul_zero]
      have hy_opp : y₁ = -y₂ := by
        rw [hy₁_zw, hy₂_zw]
        have hw2_neg : w₂ = -w₁ := eq_neg_of_add_eq_zero_right hw12
        rw [hw2_neg]
        field_simp [hw₁_ne]
      have hx_eq : x₁ = x₂ := by
        rw [hx₁_zw, hx₂_zw]
        have hz2_neg : z₂ = -z₁ := eq_neg_of_add_eq_zero_right hz12
        have hw2_neg : w₂ = -w₁ := eq_neg_of_add_eq_zero_right hw12
        rw [hz2_neg, hw2_neg]
        field_simp [hw₁_ne]
      exact hsum0 ⟨hx_eq, by rw [hnegY_short]; exact hy_opp⟩
    have hz3_ne : z₃' ≠ 0 := by
      intro hz0
      have hcr := hconst_rel
      rw [hz0, mul_zero] at hcr
      exact mul_ne_zero hnu_ne hnu_unit hcr.symm
    set w₃' := lam * z₃' + nu
    have heval₃ : (vietaCubic A B lam nu).eval z₃' = 0 := by
      rw [hfactor]
      simp
    have hzw₃ : w₃' = z₃' ^ 3 + A * z₃' * w₃' ^ 2 + B * w₃' ^ 3 := by
      have hv : z₃' ^ 3 + A * z₃' * w₃' ^ 2 + B * w₃' ^ 3 - w₃' = 0 :=
        (vietaCubic_eval A B lam nu z₃').symm.trans heval₃
      exact (sub_eq_zero.mp hv).symm
    have hw₃_ne : w₃' ≠ 0 := by
      intro hw0
      have h0 := hzw₃
      rw [hw0] at h0
      simp only [zero_pow (by omega : 2 ≠ 0), zero_pow (by omega : 3 ≠ 0), mul_zero,
        add_zero] at h0
      exact pow_ne_zero 3 hz3_ne h0.symm
    set x₃' := z₃' / w₃'
    set y₃' := -1 / w₃'
    set m := lam / nu
    set b := -1 / nu
    have hm_line : ∀ {z w : K}, w ≠ 0 → lam * z + nu = w → (-1 / w) = m * (z / w) + b := by
      intro z w hw hlw
      dsimp only [m, b]
      field_simp [hw, hnu_ne]
      linear_combination -hlw
    have hy1_line : y₁ = m * x₁ + b := by
      rw [hx₁_zw, hy₁_zw]; exact hm_line hw₁_ne hline₁
    have hy2_line : y₂ = m * x₂ + b := by
      rw [hx₂_zw, hy₂_zw]; exact hm_line hw₂_ne hline₂
    have hy3_line : y₃' = m * x₃' + b := hm_line hw₃_ne rfl
    have hm_eq_slope : m = (shortWeierstrassCurve A B).toAffine.slope x₁ x₂ y₁ y₂ := by
      by_cases hx12 : x₁ = x₂
      · subst hx12
        have hy_ne : y₁ ≠ (shortWeierstrassCurve A B).toAffine.negY x₁ y₂ := fun hy ↦
          hsum0 ⟨rfl, hy⟩
        have hy_eq : y₁ = y₂ :=
          (shortWeierstrassCurve A B).toAffine.Y_eq_of_Y_ne h₁.1 h₂.1 rfl hy_ne
        subst hy_eq
        rw [Affine.slope_of_Y_ne rfl hy_ne]
        have hsl_simp : (shortWeierstrassCurve A B).toAffine.slope x₁ x₁ y₁ y₁ =
            (3 * x₁ ^ 2 + A) / (2 * y₁) := by
          rw [Affine.slope_of_Y_ne rfl hy_ne]
          dsimp [shortWeierstrassCurve, Affine.negY]
          congr 1 <;> ring
        rw [← Affine.slope_of_Y_ne rfl hy_ne, hsl_simp]
        have hden1 : 1 - 2 * A * z₁ * w₁ - 3 * B * w₁ ^ 2 ≠ 0 := by
          have hd : 1 - A * z₁ * (w₂ + w₁) - B * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2) ≠ 0 := hden_lam
          have hrew : 1 - A * z₁ * (w₁ + w₁) - B * (w₁ ^ 2 + w₁ * w₁ + w₁ ^ 2) =
              1 - 2 * A * z₁ * w₁ - 3 * B * w₁ ^ 2 := by ring
          exact fun h0 ↦ hd (by change 1 - A * z₁ * (w₁ + w₁) - B * (w₁ ^ 2 + w₁ * w₁ + w₁ ^ 2) = 0; rwa [hrew])
        have hlam1 : lam = (3 * z₁ ^ 2 + A * w₁ ^ 2) / (1 - 2 * A * z₁ * w₁ - 3 * B * w₁ ^ 2) := by
          change (z₁ ^ 2 + z₁ * z₁ + z₁ ^ 2 + A * w₁ ^ 2) /
            (1 - A * z₁ * (w₁ + w₁) - B * (w₁ ^ 2 + w₁ * w₁ + w₁ ^ 2)) = _
          congr 1 <;> ring
        change lam / nu = (3 * x₁ ^ 2 + A) / (2 * y₁)
        rw [div_eq_div_iff hnu_ne (mul_ne_zero two_ne_zero hy₁)]
        change lam * (2 * y₁) = (3 * x₁ ^ 2 + A) * (w₁ - lam * z₁)
        have hrearr : lam * (2 * y₁ + (3 * x₁ ^ 2 + A) * z₁) = (3 * x₁ ^ 2 + A) * w₁ := by
          rw [hlam1, div_mul_eq_mul_div, div_eq_iff hden1]
          dsimp only [z₁, w₁]
          field_simp [hy₁]
          linear_combination 3 * (3 * x₁ ^ 2 + A) * hcurve₁
        linear_combination hrearr
      · rw [Affine.slope_of_X_ne hx12]
        have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx12
        rw [hy1_line, hy2_line]
        field_simp [hsub]
        ring
    let Wpoly : K[X] := C lam * X + C nu
    have hW_ne : Wpoly ≠ 0 := by
      intro h0
      have hc0 := congrArg (fun p : K[X] ↦ p.coeff 0) h0
      simp [Wpoly] at hc0
      exact hnu_ne hc0
    have hhomog1 : X ^ 3 + C (-m ^ 2) * X ^ 2 * Wpoly + C (A - 2 * m * b) * X * Wpoly ^ 2 +
        C (B - b ^ 2) * Wpoly ^ 3 = vietaCubic A B lam nu :=
      homog_cubic_eq_vietaCubic hnu_ne
    have hlin_factor : ∀ {z w x : K}, w ≠ 0 → x = z / w → lam * z + nu = w →
        X - C x * Wpoly = C (nu / w) * (X - C z) := by
      intro z w x hw hxz hlw
      have hs1 : 1 - x * lam = nu / w := by
        rw [hxz]; field_simp [hw]; linear_combination -hlw
      have hs0 : -(x * nu) = -(nu / w * z) := by
        rw [hxz]; field_simp [hw]
      calc X - C x * (C lam * X + C nu)
          = C (1 - x * lam) * X + C (-(x * nu)) := by
            simp only [C_sub, C_mul, C_neg, C_1]; ring
        _ = C (nu / w) * (X - C z) := by
            rw [hs1, hs0]; simp only [C_mul, C_neg]; ring
    have hhomog2 : X ^ 3 + C (-(x₁ + x₂ + x₃')) * X ^ 2 * Wpoly +
        C (x₁ * x₂ + x₁ * x₃' + x₂ * x₃') * X * Wpoly ^ 2 +
        C (-(x₁ * x₂ * x₃')) * Wpoly ^ 3 =
        C (nu ^ 3 / (w₁ * w₂ * w₃')) * (X - C z₁) * (X - C z₂) * (X - C z₃') := by
      have hprod : X ^ 3 + C (-(x₁ + x₂ + x₃')) * X ^ 2 * Wpoly +
          C (x₁ * x₂ + x₁ * x₃' + x₂ * x₃') * X * Wpoly ^ 2 +
          C (-(x₁ * x₂ * x₃')) * Wpoly ^ 3 =
          (X - C x₁ * Wpoly) * (X - C x₂ * Wpoly) * (X - C x₃' * Wpoly) := by
        simp only [map_neg, map_add, map_mul]
        ring
      rw [hprod, hlin_factor hw₁_ne hx₁_zw hline₁, hlin_factor hw₂_ne hx₂_zw hline₂,
        hlin_factor hw₃_ne rfl rfl]
      have hscalar : C (nu ^ 3 / (w₁ * w₂ * w₃')) =
          C (nu / w₁) * C (nu / w₂) * C (nu / w₃') := by
        rw [← map_mul, ← map_mul]
        congr 1
        field_simp [hw₁_ne, hw₂_ne, hw₃_ne]
      rw [hscalar]
      ring
    have hc3_scalar : c₃ = nu ^ 3 / (w₁ * w₂ * w₃') := by
      by_cases hlam0 : lam = 0
      · have hw1_0 : w₁ = nu := by rw [← hline₁, hlam0, zero_mul, zero_add]
        have hw2_0 : w₂ = nu := by rw [← hline₂, hlam0, zero_mul, zero_add]
        have hw3_0 : w₃' = nu := by dsimp only [w₃']; rw [hlam0, zero_mul, zero_add]
        dsimp only [c₃]
        rw [hlam0, hw1_0, hw2_0, hw3_0]
        field_simp [hnu_ne]
        ring
      · set z₀ := -nu / lam
        have hW0 : Wpoly.eval z₀ = 0 := by
          simp [Wpoly, z₀]; field_simp [hlam0]; ring
        have hev1 := congrArg (fun p : K[X] ↦ p.eval z₀) (hhomog1.trans hfactor)
        have hev2 := congrArg (fun p : K[X] ↦ p.eval z₀) hhomog2
        simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_C, eval_X, hW0, mul_zero,
          zero_pow (by omega : 2 ≠ 0), zero_pow (by omega : 3 ≠ 0), add_zero] at hev1 hev2
        have heq_ev : c₃ * ((z₀ - z₁) * (z₀ - z₂) * (z₀ - z₃')) =
            (nu ^ 3 / (w₁ * w₂ * w₃')) * ((z₀ - z₁) * (z₀ - z₂) * (z₀ - z₃')) := by
          calc c₃ * ((z₀ - z₁) * (z₀ - z₂) * (z₀ - z₃'))
              = c₃ * (z₀ - z₁) * (z₀ - z₂) * (z₀ - z₃') := by ring
            _ = z₀ ^ 3 := hev1.symm
            _ = (nu ^ 3 / (w₁ * w₂ * w₃')) * (z₀ - z₁) * (z₀ - z₂) * (z₀ - z₃') := hev2
            _ = (nu ^ 3 / (w₁ * w₂ * w₃')) * ((z₀ - z₁) * (z₀ - z₂) * (z₀ - z₃')) := by ring
        have hprod_ne : (z₀ - z₁) * (z₀ - z₂) * (z₀ - z₃') ≠ 0 := by
          have hz0_ne : z₀ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hnu_ne) hlam0
          have hev_ne : z₀ ^ 3 ≠ 0 := pow_ne_zero 3 hz0_ne
          intro hp0
          apply hev_ne
          rw [hev1]
          linear_combination c₃ * hp0
        exact mul_right_cancel₀ hprod_ne heq_ev
    have hx3_addX : x₃' = m ^ 2 - x₁ - x₂ := by
      have hdiff_poly : (C (-m ^ 2 - -(x₁ + x₂ + x₃')) * X ^ 2 +
          C ((A - 2 * m * b) - (x₁ * x₂ + x₁ * x₃' + x₂ * x₃')) * X * Wpoly +
          C ((B - b ^ 2) - -(x₁ * x₂ * x₃')) * Wpoly ^ 2) * Wpoly = 0 := by
        have hsame : X ^ 3 + C (-m ^ 2) * X ^ 2 * Wpoly + C (A - 2 * m * b) * X * Wpoly ^ 2 +
            C (B - b ^ 2) * Wpoly ^ 3 =
            X ^ 3 + C (-(x₁ + x₂ + x₃')) * X ^ 2 * Wpoly +
              C (x₁ * x₂ + x₁ * x₃' + x₂ * x₃') * X * Wpoly ^ 2 +
              C (-(x₁ * x₂ * x₃')) * Wpoly ^ 3 := by
          rw [hhomog1, hfactor, hhomog2, hc3_scalar]
        have hsub0 := sub_eq_zero.mpr hsame
        calc (C (-m ^ 2 - -(x₁ + x₂ + x₃')) * X ^ 2 +
              C ((A - 2 * m * b) - (x₁ * x₂ + x₁ * x₃' + x₂ * x₃')) * X * Wpoly +
              C ((B - b ^ 2) - -(x₁ * x₂ * x₃')) * Wpoly ^ 2) * Wpoly
            = (X ^ 3 + C (-m ^ 2) * X ^ 2 * Wpoly + C (A - 2 * m * b) * X * Wpoly ^ 2 +
                C (B - b ^ 2) * Wpoly ^ 3) -
              (X ^ 3 + C (-(x₁ + x₂ + x₃')) * X ^ 2 * Wpoly +
                C (x₁ * x₂ + x₁ * x₃' + x₂ * x₃') * X * Wpoly ^ 2 +
                C (-(x₁ * x₂ * x₃')) * Wpoly ^ 3) := by
              simp only [map_sub, map_neg]; ring
          _ = 0 := hsub0
      have hquad0 := (mul_eq_zero.mp hdiff_poly).resolve_right hW_ne
      have hlead0 : -m ^ 2 - -(x₁ + x₂ + x₃') = 0 :=
        quad_lead_eq_zero_of_homog_zero hnu_ne hquad0
      have hlin : ∀ u v₁ v₂ v₃ : K, -u - -(v₁ + v₂ + v₃) = 0 → v₃ = u - v₁ - v₂ := by
        intro u v₁ v₂ v₃ h; linear_combination h
      exact hlin (m ^ 2) x₁ x₂ x₃' hlead0
    have hy3_addY : -y₃' = m * (x₁ - x₃') - y₁ := by
      rw [hy3_line, hy1_line]; ring
    have hz_pt : nativeZ _ (Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂) = -z₃' := by
      have h1 : nativeZ _ (Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂) =
          -(m ^ 2 - x₁ - x₂) / (m * (x₁ - (m ^ 2 - x₁ - x₂)) - y₁) := by
        rw [Affine.Point.add_some hsum0]
        simp only [nativeZ_some]
        rw [← hm_eq_slope]
        dsimp [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY, shortWeierstrassCurve]
        congr 1 <;> ring
      rw [h1, ← hx3_addX, ← hy3_addY]
      dsimp only [x₃', y₃']
      field_simp [hw₃_ne]
    have hw_pt : nativeW _ (Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂) = -w₃' := by
      have h1 : nativeW _ (Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂) =
          -1 / (m * (x₁ - (m ^ 2 - x₁ - x₂)) - y₁) := by
        rw [Affine.Point.add_some hsum0]
        simp only [nativeW_some]
        rw [← hm_eq_slope]
        dsimp [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY, shortWeierstrassCurve]
        congr 1; ring
      rw [h1, ← hx3_addX, ← hy3_addY]
      dsimp only [y₃']
      field_simp [hw₃_ne]
    refine ⟨?_, ?_, fun _ ↦ ⟨?_, ?_⟩⟩
    · rw [hz_pt]
      dsimp only [z₃', c₂, c₃]
      ring
    · rw [hw_pt, hz_pt]
      dsimp only [w₃']
      ring
    · rw [hz_pt]
      exact neg_ne_zero.mpr hz3_ne
    · rw [hw_pt]
      exact neg_ne_zero.mpr hw₃_ne

end TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

end
