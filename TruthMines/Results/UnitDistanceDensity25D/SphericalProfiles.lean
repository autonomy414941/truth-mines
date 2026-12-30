module

public import TruthMines.Core.Geometry.SphericalRotationalAverage
public import TruthMines.Core.Verification.BesselIntervalSoundness
public import TruthMines.Core.Verification.SphericalBesselHorner
public import TruthMines.Results.UnitDistanceDensity23D.SphericalProfiles

/-!
# Twenty-Five-Dimensional Spherical Bessel Profile `Ω₂₅` and 70-Term Horner Truncation

Extends `TruthMines.UnitDistanceDensity23D.SphericalProfiles` and
`TruthMines.Core.Verification.SphericalBesselHorner` to dimension `d = 25`:

1. Exact closed-form `(sin x, cos x)` representation `sphericalOmega_25_eq` (`x ≠ 0`) derived from
   `sq_mul_sphericalOmega_add_two` at `d = 23`.
2. Monotone degree-11 polynomial tail bound `abs_sphericalOmega_25_poly_le` (`x > 0`) and recursive
   curvature envelope `abs_sphericalOmega_27_le` (`|Ω₂₇(x)| ≤ 575 (|Ω₂₅(x)| + |Ω₂₃(x)|) / x²`).
3. 70-term (`N = 34`) even/odd positive Horner truncation bound `≤ 1 / 2⁴²` across `0 ≤ y ≤ 40` for
   all `d ≥ 3`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity25D

noncomputable section

open TruthMines.Core.Geometry.SphericalRotationalAverage
open TruthMines.Core.Verification.BesselIntervalSoundness
open TruthMines.Core.Verification.SphericalBesselChecker (omEvenDensFrom omOddDensFrom)
open TruthMines.Core.Verification.SphericalBesselHorner
open TruthMines.UnitDistanceDensity23D
  (sphericalOmega_21_eq sphericalOmega_23_eq)

theorem sphericalOmega_25_eq {x : ℝ} (hx : x ≠ 0) :
    sphericalOmega 25 x =
      316234143225 *
        ((13749310575 - 6547290750 * x ^ 2 + 413513100 * x ^ 4 - 7567560 * x ^ 6 +
            45045 * x ^ 8 - 66 * x ^ 10) * Real.sin x -
          x * (13749310575 - 1964187225 * x ^ 2 + 64324260 * x ^ 4 - 675675 * x ^ 6 +
            2145 * x ^ 8 - x ^ 10) * Real.cos x) /
        x ^ 23 := by
  have hrec := sq_mul_sphericalOmega_add_two (d := 23) (by omega) x
  rw [sphericalOmega_23_eq hx, sphericalOmega_21_eq hx] at hrec
  apply mul_left_cancel₀ (pow_ne_zero 2 hx)
  rw [hrec]
  norm_num
  field_simp [hx]
  ring

private theorem abs_lin_sin_cos_le {A B x : ℝ} :
    |A * Real.sin x - B * Real.cos x| ≤ |A| + |B| := by
  calc |A * Real.sin x - B * Real.cos x|
    _ ≤ |A * Real.sin x| + |B * Real.cos x| := abs_sub _ _
    _ = |A| * |Real.sin x| + |B| * |Real.cos x| := by rw [abs_mul, abs_mul]
    _ ≤ |A| * 1 + |B| * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one x) (abs_nonneg A))
          (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one x) (abs_nonneg B))
    _ = |A| + |B| := by ring

private theorem abs_sub_le_add_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a - b| ≤ a + b := by
  rw [abs_le]; constructor <;> linarith

theorem abs_sphericalOmega_25_poly_le {x : ℝ} (hx : 0 < x) :
    |sphericalOmega 25 x| ≤
      316234143225 *
        (x ^ 11 + 66 * x ^ 10 + 2145 * x ^ 9 + 45045 * x ^ 8 + 675675 * x ^ 7 +
          7567560 * x ^ 6 + 64324260 * x ^ 5 + 413513100 * x ^ 4 + 1964187225 * x ^ 3 +
          6547290750 * x ^ 2 + 13749310575 * x + 13749310575) /
        x ^ 23 := by
  rw [sphericalOmega_25_eq hx.ne', abs_div, abs_of_pos (pow_pos hx 23), abs_mul,
    show |(316234143225 : ℝ)| = 316234143225 by norm_num]
  gcongr
  have h1 := abs_lin_sin_cos_le
    (A := 13749310575 - 6547290750 * x ^ 2 + 413513100 * x ^ 4 - 7567560 * x ^ 6 +
      45045 * x ^ 8 - 66 * x ^ 10)
    (B := x * (13749310575 - 1964187225 * x ^ 2 + 64324260 * x ^ 4 - 675675 * x ^ 6 +
      2145 * x ^ 8 - x ^ 10)) (x := x)
  have h2 :
      |13749310575 - 6547290750 * x ^ 2 + 413513100 * x ^ 4 - 7567560 * x ^ 6 +
        45045 * x ^ 8 - 66 * x ^ 10| ≤
      13749310575 + 6547290750 * x ^ 2 + 413513100 * x ^ 4 + 7567560 * x ^ 6 +
        45045 * x ^ 8 + 66 * x ^ 10 := by
    have heq :
        13749310575 - 6547290750 * x ^ 2 + 413513100 * x ^ 4 - 7567560 * x ^ 6 +
          45045 * x ^ 8 - 66 * x ^ 10 =
        (13749310575 + 413513100 * x ^ 4 + 45045 * x ^ 8) -
          (6547290750 * x ^ 2 + 7567560 * x ^ 6 + 66 * x ^ 10) := by ring
    rw [heq]
    linarith [abs_sub_le_add_of_nonneg
      (a := 13749310575 + 413513100 * x ^ 4 + 45045 * x ^ 8)
      (b := 6547290750 * x ^ 2 + 7567560 * x ^ 6 + 66 * x ^ 10)
      (by positivity) (by positivity)]
  have h3 :
      |x * (13749310575 - 1964187225 * x ^ 2 + 64324260 * x ^ 4 - 675675 * x ^ 6 +
        2145 * x ^ 8 - x ^ 10)| ≤
      13749310575 * x + 1964187225 * x ^ 3 + 64324260 * x ^ 5 + 675675 * x ^ 7 +
        2145 * x ^ 9 + x ^ 11 := by
    rw [abs_mul, abs_of_pos hx]
    have heq :
        13749310575 - 1964187225 * x ^ 2 + 64324260 * x ^ 4 - 675675 * x ^ 6 +
          2145 * x ^ 8 - x ^ 10 =
        (13749310575 + 64324260 * x ^ 4 + 2145 * x ^ 8) -
          (1964187225 * x ^ 2 + 675675 * x ^ 6 + x ^ 10) := by ring
    rw [heq]
    have h4 := abs_sub_le_add_of_nonneg
      (a := 13749310575 + 64324260 * x ^ 4 + 2145 * x ^ 8)
      (b := 1964187225 * x ^ 2 + 675675 * x ^ 6 + x ^ 10)
      (by positivity) (by positivity)
    nlinarith
  linarith

theorem abs_sphericalOmega_27_le {x : ℝ} (hx : 0 < x) :
    |sphericalOmega 27 x| ≤
      575 * (|sphericalOmega 25 x| + |sphericalOmega 23 x|) / x ^ 2 := by
  have hrec := sq_mul_sphericalOmega_add_two (d := 25) (by omega) x
  norm_num at hrec
  have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx
  have heq : sphericalOmega 27 x =
      575 * (sphericalOmega 25 x - sphericalOmega 23 x) / x ^ 2 := by
    rw [eq_div_iff hx2.ne']
    linarith
  rw [heq, abs_div, abs_of_pos hx2, abs_mul, show |(575 : ℝ)| = 575 by norm_num]
  gcongr
  exact abs_sub _ _

theorem abs_sphericalOmega_sub_horner70_le {d : Nat} (hd : 3 ≤ d) {y : ℝ}
    (hy0 : 0 ≤ y) (hy40 : y ≤ 40) :
    |sphericalOmega d y -
      (realPosHorner ((y ^ 2 / 2) ^ 2) (omEvenDensFrom d 0 34) -
        ((y ^ 2 / 2) / (d : ℝ)) * realPosHorner ((y ^ 2 / 2) ^ 2) (omOddDensFrom d 0 34))| ≤
      1 / 2 ^ 42 := by
  rw [evenOddHorner_eq_sphericalOmegaSeries d 34 (by omega) y]
  have hrem := abs_sphericalOmega_sub_series_le (d := d) (by omega) 70 y
  have hcoeff := sphericalOmegaCoeff_anti (d1 := 3) (d2 := d) (by omega) hd 70
  have hpow : y ^ 140 ≤ 40 ^ 140 := pow_le_pow_left₀ hy0 hy40 140
  have hc3 : sphericalOmegaCoeff 3 70 * 40 ^ 140 ≤ 1 / 2 ^ 42 := by
    rw [sphericalOmegaCoeff_3_eq 70]
    have hnat : Nat.ble (40 ^ 140 * 2 ^ 42) ((141).factorial) = true := by decide +kernel
    have hle_nat := Nat.ble_eq.mp hnat
    have hle_real : ((40 : ℝ) ^ 140) * ((2 : ℝ) ^ 42) ≤ (((141).factorial : Nat) : ℝ) := by
      exact_mod_cast hle_nat
    have hf_pos : (0 : ℝ) < (((141).factorial : Nat) : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos 141)
    have h2_pos : (0 : ℝ) < (2 : ℝ) ^ 42 := by positivity
    rw [show 2 * 70 + 1 = 141 by omega, one_div_mul_eq_div, div_le_div_iff₀ hf_pos h2_pos, one_mul]
    exact hle_real
  calc |sphericalOmega d y - sphericalOmegaSeries d 70 y|
    _ ≤ sphericalOmegaCoeff d 70 * y ^ 140 := hrem
    _ ≤ sphericalOmegaCoeff 3 70 * 40 ^ 140 :=
        mul_le_mul hcoeff hpow (pow_nonneg hy0 140) (sphericalOmegaCoeff_nonneg 3 70)
    _ ≤ 1 / 2 ^ 42 := hc3

end

end TruthMines.UnitDistanceDensity25D
