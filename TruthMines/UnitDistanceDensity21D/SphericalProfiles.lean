import TruthMines.Core.BesselIntervalSoundness
import TruthMines.UnitDistanceDensity21D.SpectralDual
import TruthMines.UnitDistanceDensity21D.IntervalChecker

/-!
# Odd-Dimensional Spherical Bessel Profiles `Ω₃, …, Ω₂₁`, Polynomial Numerator, and Series Remainders

Analytic identities and quantitative bounds for the 21D 11-rung Bessel ladder:

1. Exact closed-form `(sin x, cos x)` representations for `sphericalOmega d x` (`x ≠ 0`,
   `d ∈ {3, 5, 7, 9, 11, 13, 15, 17, 19, 21}`) and the exact polynomial-trigonometric numerator
   identity `W_DEN * t¹⁹ * dualProfile21D … t = evalTrigPoly (mkP0 p) (mkA0 p) (mkB0 p) t`.
2. Three-term Maclaurin deviation bounds `|Ω_d(x) - (1 - x²/(2d) + x⁴/(8d(d+2)))| ≤ x⁶/(48d(d+2)(d+4))`
   (`d ≥ 2`) and `|cos x - (1 - x²/2 + x⁴/24)| ≤ x⁶ / 720` for cubic Bernstein certification on `[0, 2]`.
3. Exact nested-ratio Horner decomposition `evenOddHorner_eq_sphericalOmegaSeries` for all `d ≥ 1`
   and 110-term truncation bounds `≤ 1 / 2¹⁰⁰` (`cos`) and `≤ 1 / 2¹⁰²` (`sin`) on `[0, 60]`.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity21D

noncomputable section

open TruthMines.KernelFixedPoint
open TruthMines.Core.SphericalRotationalAverage
open TruthMines.Core.BesselIntervalSoundness

/-! ## Section 1: Closed-Form Trigonometric Identities (`d = 5, 7, 9, 11, 13, 15, 17, 19, 21`) -/

theorem sphericalOmega_5_eq {x : ℝ} (hx : x ≠ 0) :
    sphericalOmega 5 x = 3 * (Real.sin x - x * Real.cos x) / x ^ 3 := by
  have h1 := mul_sphericalOmega_add_two (d := 3) (by omega) x
  have h2 := mul_sphericalOmegaDeriv_3 x
  have hsq : x ^ 2 * sphericalOmega 5 x = 3 * (sphericalOmega 3 x - Real.cos x) := by
    calc x ^ 2 * sphericalOmega 5 x
      _ = x * (x * sphericalOmega 5 x) := by ring
      _ = x * (-(3 : ℝ) * sphericalOmegaDeriv 3 x) := by rw [h1]; norm_num
      _ = -(3 : ℝ) * (x * sphericalOmegaDeriv 3 x) := by ring
      _ = 3 * (sphericalOmega 3 x - Real.cos x) := by rw [h2]; ring
  rw [sphericalOmega_3_eq hx] at hsq
  apply mul_left_cancel₀ (pow_ne_zero 2 hx)
  rw [hsq]
  field_simp [hx]

theorem sphericalOmega_7_eq {x : ℝ} (hx : x ≠ 0) :
    sphericalOmega 7 x =
      15 * ((3 - x ^ 2) * Real.sin x - 3 * x * Real.cos x) / x ^ 5 := by
  have hrec := sq_mul_sphericalOmega_add_two (d := 5) (by omega) x
  rw [sphericalOmega_5_eq hx, sphericalOmega_3_eq hx] at hrec
  apply mul_left_cancel₀ (pow_ne_zero 2 hx)
  rw [hrec]; norm_num; field_simp [hx]; ring

theorem sphericalOmega_9_eq {x : ℝ} (hx : x ≠ 0) :
    sphericalOmega 9 x =
      105 * ((15 - 6 * x ^ 2) * Real.sin x - x * (15 - x ^ 2) * Real.cos x) / x ^ 7 := by
  have hrec := sq_mul_sphericalOmega_add_two (d := 7) (by omega) x
  rw [sphericalOmega_7_eq hx, sphericalOmega_5_eq hx] at hrec
  apply mul_left_cancel₀ (pow_ne_zero 2 hx)
  rw [hrec]; norm_num; field_simp [hx]; ring

theorem sphericalOmega_11_eq {x : ℝ} (hx : x ≠ 0) :
    sphericalOmega 11 x =
      945 * ((105 - 45 * x ^ 2 + x ^ 4) * Real.sin x -
        x * (105 - 10 * x ^ 2) * Real.cos x) / x ^ 9 := by
  have hrec := sq_mul_sphericalOmega_add_two (d := 9) (by omega) x
  rw [sphericalOmega_9_eq hx, sphericalOmega_7_eq hx] at hrec
  apply mul_left_cancel₀ (pow_ne_zero 2 hx)
  rw [hrec]; norm_num; field_simp [hx]; ring

theorem sphericalOmega_13_eq {x : ℝ} (hx : x ≠ 0) :
    sphericalOmega 13 x =
      10395 * ((945 - 420 * x ^ 2 + 15 * x ^ 4) * Real.sin x -
        x * (945 - 105 * x ^ 2 + x ^ 4) * Real.cos x) / x ^ 11 := by
  have hrec := sq_mul_sphericalOmega_add_two (d := 11) (by omega) x
  rw [sphericalOmega_11_eq hx, sphericalOmega_9_eq hx] at hrec
  apply mul_left_cancel₀ (pow_ne_zero 2 hx)
  rw [hrec]; norm_num; field_simp [hx]; ring

theorem sphericalOmega_15_eq {x : ℝ} (hx : x ≠ 0) :
    sphericalOmega 15 x =
      135135 * ((10395 - 4725 * x ^ 2 + 210 * x ^ 4 - x ^ 6) * Real.sin x -
        x * (10395 - 1260 * x ^ 2 + 21 * x ^ 4) * Real.cos x) / x ^ 13 := by
  have hrec := sq_mul_sphericalOmega_add_two (d := 13) (by omega) x
  rw [sphericalOmega_13_eq hx, sphericalOmega_11_eq hx] at hrec
  apply mul_left_cancel₀ (pow_ne_zero 2 hx)
  rw [hrec]; norm_num; field_simp [hx]; ring

theorem sphericalOmega_17_eq {x : ℝ} (hx : x ≠ 0) :
    sphericalOmega 17 x =
      ((-56756700 * x ^ 6 + 6385128750 * x ^ 4 - 126425549250 * x ^ 2 + 273922023375) *
          Real.sin x +
        (2027025 * x ^ 7 - 766215450 * x ^ 5 + 35118208125 * x ^ 3 - 273922023375 * x) *
          Real.cos x) / x ^ 15 := by
  have hrec := sq_mul_sphericalOmega_add_two (d := 15) (by omega) x
  rw [sphericalOmega_15_eq hx, sphericalOmega_13_eq hx] at hrec
  apply mul_left_cancel₀ (pow_ne_zero 2 hx)
  rw [hrec]; norm_num; field_simp [hx]; ring

theorem sphericalOmega_19_eq {x : ℝ} (hx : x ≠ 0) :
    sphericalOmega 19 x =
      ((34459425 * x ^ 8 - 21709437750 * x ^ 6 + 1791028614375 * x ^ 4 -
          32596720781625 * x ^ 2 + 69850115960625) * Real.sin x +
        (1240539300 * x ^ 7 - 238803815250 * x ^ 5 + 9313348794750 * x ^ 3 -
          69850115960625 * x) * Real.cos x) / x ^ 17 := by
  have hrec := sq_mul_sphericalOmega_add_two (d := 17) (by omega) x
  rw [sphericalOmega_17_eq hx, sphericalOmega_15_eq hx] at hrec
  apply mul_left_cancel₀ (pow_ne_zero 2 hx)
  rw [hrec]; norm_num; field_simp [hx]; ring

theorem sphericalOmega_21_eq {x : ℝ} (hx : x ≠ 0) :
    sphericalOmega 21 x =
      ((29462808375 * x ^ 8 - 9074544979500 * x ^ 6 + 619337694850875 * x ^ 4 -
          10617217626015000 * x ^ 2 + 22561587455281875) * Real.sin x +
        (-654729075 * x ^ 9 + 648181784250 * x ^ 7 - 88476813550125 * x ^ 5 +
          3096688474254375 * x ^ 3 - 22561587455281875 * x) * Real.cos x) / x ^ 19 := by
  have hrec := sq_mul_sphericalOmega_add_two (d := 19) (by omega) x
  rw [sphericalOmega_19_eq hx, sphericalOmega_17_eq hx] at hrec
  apply mul_left_cancel₀ (pow_ne_zero 2 hx)
  rw [hrec]; norm_num; field_simp [hx]; ring

/-! ## Section 2: Real Semantics of `CertParams21D` and Smooth Numerator `evalTrigPoly` -/

/-- Real dual profile associated to `p : CertParams21D`. -/
def certDualProfile21D (p : CertParams21D) (t : ℝ) : ℝ :=
  dualProfile21D
    ((p.bBoundNum : ℝ) / (W_DEN : ℝ))
    (p.c21.toReal / (W_DEN : ℝ))
    (p.c19.toReal / (W_DEN : ℝ))
    (p.c17.toReal / (W_DEN : ℝ))
    (p.c15.toReal / (W_DEN : ℝ))
    (p.c13.toReal / (W_DEN : ℝ))
    (p.c11.toReal / (W_DEN : ℝ))
    (p.c9.toReal / (W_DEN : ℝ))
    (p.c7.toReal / (W_DEN : ℝ))
    (p.c5.toReal / (W_DEN : ℝ))
    (p.c3.toReal / (W_DEN : ℝ))
    (p.cCos.toReal / (W_DEN : ℝ)) t

/-- Real polynomial evaluation `∑_j c_j t^j` of an ascending-degree `SInt` coefficient list. -/
def evalPolyReal : List SInt → ℝ → ℝ
  | [], _ => 0
  | c :: cs, t => c.toReal + t * evalPolyReal cs t

@[simp] theorem evalPolyReal_nil (t : ℝ) : evalPolyReal [] t = 0 := rfl

@[simp] theorem evalPolyReal_cons (c : SInt) (cs : List SInt) (t : ℝ) :
    evalPolyReal (c :: cs) t = c.toReal + t * evalPolyReal cs t := rfl

/-- Real polynomial-trigonometric combination `P(t) + A(t) sin t + B(t) cos t`. -/
def evalTrigPoly (P A B : List SInt) (t : ℝ) : ℝ :=
  evalPolyReal P t + evalPolyReal A t * Real.sin t + evalPolyReal B t * Real.cos t

theorem mul_pow19_certDualProfile21D_eq {p : CertParams21D} {t : ℝ} (ht : t ≠ 0) :
    (W_DEN : ℝ) * t ^ 19 * certDualProfile21D p t =
      evalTrigPoly (mkP0 p) (mkA0 p) (mkB0 p) t := by
  have hw : (W_DEN : ℝ) ≠ 0 := by unfold W_DEN; norm_num
  unfold certDualProfile21D dualProfile21D evalTrigPoly mkP0 mkA0 mkB0 smulK
  rw [sphericalOmega_3_eq ht, sphericalOmega_5_eq ht, sphericalOmega_7_eq ht,
    sphericalOmega_9_eq ht, sphericalOmega_11_eq ht, sphericalOmega_13_eq ht,
    sphericalOmega_15_eq ht, sphericalOmega_17_eq ht, sphericalOmega_19_eq ht,
    sphericalOmega_21_eq ht]
  simp only [evalPolyReal_cons, evalPolyReal_nil, sZero_toReal, sOfNat_toReal,
    sAdd_toReal, sSub_toReal, sNeg_toReal, sMulNat_toReal]
  field_simp [ht, hw]
  ring

/-! ## Section 3: Three-Term Maclaurin Deviation Bounds for `[0, 2]` -/

theorem abs_sphericalOmega_sub_series3_le {d : ℕ} (hd : 2 ≤ d) (x : ℝ) :
    |sphericalOmega d x -
      (1 - x ^ 2 / (2 * (d : ℝ)) + x ^ 4 / (8 * (d : ℝ) * ((d : ℝ) + 2)))| ≤
      x ^ 6 / (48 * (d : ℝ) * ((d : ℝ) + 2) * ((d : ℝ) + 4)) := by
  have h := abs_sphericalOmega_sub_series_le hd 3 x
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
  have hd4 : (d : ℝ) + 4 ≠ 0 := by positivity
  have hs : sphericalOmegaSeries d 3 x =
      1 - x ^ 2 / (2 * (d : ℝ)) + x ^ 4 / (8 * (d : ℝ) * ((d : ℝ) + 2)) := by
    unfold sphericalOmegaSeries
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      sphericalOmegaCoeff]
    push_cast
    field_simp [hd0, hd2]
    ring
  have hc : sphericalOmegaCoeff d 3 * x ^ (2 * 3) =
      x ^ 6 / (48 * (d : ℝ) * ((d : ℝ) + 2) * ((d : ℝ) + 4)) := by
    simp only [sphericalOmegaCoeff]
    push_cast
    field_simp [hd0, hd2, hd4]
    ring
  rwa [hs, hc] at h

theorem abs_cos_sub_series3_le (x : ℝ) :
    |Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24)| ≤ x ^ 6 / 720 := by
  have h := abs_taylorRem_le 6 (f := fun k => sinSeq (k + 1))
    (fun k y => hasDerivAt_sinSeq (k + 1) y) (x₀ := 0) (v := x) (M := 1)
    zero_le_one (fun y _ => abs_sinSeq_le_one 7 y)
  have habs6 : |x| ^ 6 = x ^ 6 := by
    have : |x| ^ 6 = (|x| ^ 2) ^ 3 := by ring
    rw [this, sq_abs]; ring
  rw [habs6, one_mul] at h
  unfold taylorRem at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    sinSeq, Nat.reduceMod, Real.cos_zero, Real.sin_zero, pow_zero, pow_one,
    Nat.factorial, Nat.cast_one, Nat.cast_mul] at h
  convert h using 2 <;> ring

/-! ## Section 4: Nested-Ratio Horner Decomposition and 110-Term Truncation on `[0, 60]` -/

private theorem sphericalOmegaCoeff_step_even (d m : Nat) (hd : 1 ≤ d) (y : ℝ) :
    sphericalOmegaCoeff d (2 * m) * y ^ (4 * m) *
      (((y ^ 2 / 2) ^ 2) /
        (((2 * m + 1) * (2 * m + 2) * (4 * m + d) * (4 * m + 2 + d) : Nat) : ℝ)) =
    sphericalOmegaCoeff d (2 * (m + 1)) * y ^ (4 * (m + 1)) := by
  have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
  conv_rhs => rw [h1, sphericalOmegaCoeff, sphericalOmegaCoeff]
  have hden1 : ((2 * (2 * m + 1) + 2 : Nat) : ℝ) ≠ 0 := by positivity
  have hden2 : ((2 * (2 * m + 1) + d : Nat) : ℝ) ≠ 0 := by
    have : 1 ≤ 2 * (2 * m + 1) + d := by omega
    positivity
  have hden3 : ((2 * (2 * m) + 2 : Nat) : ℝ) ≠ 0 := by positivity
  have hden4 : ((2 * (2 * m) + d : Nat) : ℝ) ≠ 0 := by
    have : 1 ≤ 2 * (2 * m) + d := by omega
    positivity
  have hden_big : (((2 * m + 1) * (2 * m + 2) * (4 * m + d) * (4 * m + 2 + d) : Nat) : ℝ) ≠ 0 := by
    have hp : 0 < (2 * m + 1) * (2 * m + 2) * (4 * m + d) * (4 * m + 2 + d) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
    exact Nat.cast_ne_zero.mpr hp.ne'
  have hpow : y ^ (4 * (m + 1)) = y ^ (4 * m) * y ^ 4 := by ring
  rw [hpow]
  field_simp [hden1, hden2, hden3, hden4, hden_big]
  push_cast
  ring

private theorem sphericalOmegaCoeff_step_odd (d m : Nat) (hd : 1 ≤ d) (y : ℝ) :
    sphericalOmegaCoeff d (2 * m + 1) * y ^ (4 * m + 2) *
      (((y ^ 2 / 2) ^ 2) /
        (((2 * m + 2) * (2 * m + 3) * (4 * m + 2 + d) * (4 * m + 4 + d) : Nat) : ℝ)) =
    sphericalOmegaCoeff d (2 * (m + 1) + 1) * y ^ (4 * (m + 1) + 2) := by
  have h1 : 2 * (m + 1) + 1 = (2 * m + 2) + 1 := by omega
  have h2 : 2 * m + 2 = (2 * m + 1) + 1 := by omega
  conv_rhs => rw [h1, sphericalOmegaCoeff, h2, sphericalOmegaCoeff]
  have hden1 : ((2 * (2 * m + 1 + 1) + 2 : Nat) : ℝ) ≠ 0 := by positivity
  have hden2 : ((2 * (2 * m + 1 + 1) + d : Nat) : ℝ) ≠ 0 := by
    have : 1 ≤ 2 * (2 * m + 1 + 1) + d := by omega
    positivity
  have hden3 : ((2 * (2 * m + 1) + 2 : Nat) : ℝ) ≠ 0 := by positivity
  have hden4 : ((2 * (2 * m + 1) + d : Nat) : ℝ) ≠ 0 := by
    have : 1 ≤ 2 * (2 * m + 1) + d := by omega
    positivity
  have hden_big : (((2 * m + 2) * (2 * m + 3) * (4 * m + 2 + d) * (4 * m + 4 + d) : Nat) : ℝ) ≠ 0 := by
    have hp : 0 < (2 * m + 2) * (2 * m + 3) * (4 * m + 2 + d) * (4 * m + 4 + d) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
    exact Nat.cast_ne_zero.mpr hp.ne'
  have hpow : y ^ (4 * (m + 1) + 2) = y ^ (4 * m + 2) * y ^ 4 := by ring
  rw [hpow]
  field_simp [hden1, hden2, hden3, hden4, hden_big]
  push_cast
  ring

private theorem evenOddHornerFrom_eq_sum (d : Nat) (hd : 1 ≤ d) (y : ℝ) :
    ∀ (N m : Nat),
      sphericalOmegaCoeff d (2 * m) * y ^ (4 * m) *
          realPosHorner ((y ^ 2 / 2) ^ 2) (omEvenDensFrom d m N) -
        sphericalOmegaCoeff d (2 * m + 1) * y ^ (4 * m + 2) *
          realPosHorner ((y ^ 2 / 2) ^ 2) (omOddDensFrom d m N) =
      ∑ j ∈ Finset.range (2 * N + 2),
        (-1 : ℝ) ^ (2 * m + j) * sphericalOmegaCoeff d (2 * m + j) * y ^ (2 * (2 * m + j))
  | 0, m => by
    simp only [omEvenDensFrom, omOddDensFrom, realPosHorner, mul_one,
      Nat.mul_zero, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      add_zero, zero_add]
    have hneg_ev : (-1 : ℝ) ^ (2 * m) = 1 := Even.neg_one_pow ⟨m, by omega⟩
    have hneg_od : (-1 : ℝ) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
    have hp0 : 2 * (2 * m) = 4 * m := by omega
    have hp1 : 2 * (2 * m + 1) = 4 * m + 2 := by omega
    rw [hneg_ev, hneg_od, hp0, hp1]; ring
  | N + 1, m => by
    simp only [omEvenDensFrom, omOddDensFrom, realPosHorner, nat_mul_def, nat_add_def]
    have hstepE := sphericalOmegaCoeff_step_even d m hd y
    have hstepO := sphericalOmegaCoeff_step_odd d m hd y
    have ih := evenOddHornerFrom_eq_sum d hd y N (m + 1)
    have hexp :
        sphericalOmegaCoeff d (2 * m) * y ^ (4 * m) *
          (1 + ((y ^ 2 / 2) ^ 2 /
            (((2 * m + 1) * (2 * m + 2) * (4 * m + d) * (4 * m + 2 + d) : Nat) : ℝ)) *
            realPosHorner ((y ^ 2 / 2) ^ 2) (omEvenDensFrom d (m + 1) N)) -
        sphericalOmegaCoeff d (2 * m + 1) * y ^ (4 * m + 2) *
          (1 + ((y ^ 2 / 2) ^ 2 /
            (((2 * m + 2) * (2 * m + 3) * (4 * m + 2 + d) * (4 * m + 4 + d) : Nat) : ℝ)) *
            realPosHorner ((y ^ 2 / 2) ^ 2) (omOddDensFrom d (m + 1) N)) =
        (sphericalOmegaCoeff d (2 * m) * y ^ (4 * m) -
          sphericalOmegaCoeff d (2 * m + 1) * y ^ (4 * m + 2)) +
        (sphericalOmegaCoeff d (2 * (m + 1)) * y ^ (4 * (m + 1)) *
          realPosHorner ((y ^ 2 / 2) ^ 2) (omEvenDensFrom d (m + 1) N) -
        sphericalOmegaCoeff d (2 * (m + 1) + 1) * y ^ (4 * (m + 1) + 2) *
          realPosHorner ((y ^ 2 / 2) ^ 2) (omOddDensFrom d (m + 1) N)) := by
      calc _
        _ = (sphericalOmegaCoeff d (2 * m) * y ^ (4 * m) -
              sphericalOmegaCoeff d (2 * m + 1) * y ^ (4 * m + 2)) +
            ((sphericalOmegaCoeff d (2 * m) * y ^ (4 * m) *
                (((y ^ 2 / 2) ^ 2) /
                  (((2 * m + 1) * (2 * m + 2) * (4 * m + d) * (4 * m + 2 + d) : Nat) : ℝ))) *
              realPosHorner ((y ^ 2 / 2) ^ 2) (omEvenDensFrom d (m + 1) N) -
             (sphericalOmegaCoeff d (2 * m + 1) * y ^ (4 * m + 2) *
                (((y ^ 2 / 2) ^ 2) /
                  (((2 * m + 2) * (2 * m + 3) * (4 * m + 2 + d) * (4 * m + 4 + d) : Nat) : ℝ))) *
              realPosHorner ((y ^ 2 / 2) ^ 2) (omOddDensFrom d (m + 1) N)) := by ring
        _ = _ := by rw [hstepE, hstepO]
    rw [hexp, ih]
    have hrng : 2 * (N + 1) + 2 = 2 + (2 * N + 2) := by omega
    conv_rhs => rw [hrng, Finset.sum_range_add]
    congr 1
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, add_zero]
      have hneg_ev : (-1 : ℝ) ^ (2 * m) = 1 := Even.neg_one_pow ⟨m, by omega⟩
      have hneg_od : (-1 : ℝ) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
      have hp0 : 2 * (2 * m) = 4 * m := by omega
      have hp1 : 2 * (2 * m + 1) = 4 * m + 2 := by omega
      rw [hneg_ev, hneg_od, hp0, hp1]; ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hidx : 2 * (m + 1) + j = 2 * m + (2 + j) := by omega
      rw [hidx]

theorem evenOddHorner_eq_sphericalOmegaSeries (d N : Nat) (hd : 1 ≤ d) (y : ℝ) :
    realPosHorner ((y ^ 2 / 2) ^ 2) (omEvenDensFrom d 0 N) -
      ((y ^ 2 / 2) / (d : ℝ)) * realPosHorner ((y ^ 2 / 2) ^ 2) (omOddDensFrom d 0 N) =
    sphericalOmegaSeries d (2 * N + 2) y := by
  have h := evenOddHornerFrom_eq_sum d hd y N 0
  simp only [Nat.mul_zero, pow_zero, sphericalOmegaCoeff, one_mul, Nat.zero_add] at h
  unfold sphericalOmegaSeries
  rw [← h]
  push_cast
  ring

theorem sphericalOmegaCoeff_1_eq : ∀ k : Nat,
    sphericalOmegaCoeff 1 k = 1 / (((2 * k).factorial : Nat) : ℝ)
  | 0 => by simp [sphericalOmegaCoeff]
  | k + 1 => by
    rw [sphericalOmegaCoeff, sphericalOmegaCoeff_1_eq k]
    have hfac : (2 * (k + 1)).factorial = (2 * k + 2) * ((2 * k + 1) * (2 * k).factorial) := by
      have : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [this, Nat.factorial_succ, Nat.factorial_succ]
    rw [hfac, Nat.cast_mul, Nat.cast_mul]
    field_simp

theorem sphericalOmegaCoeff_3_eq : ∀ k : Nat,
    sphericalOmegaCoeff 3 k = 1 / (((2 * k + 1).factorial : Nat) : ℝ)
  | 0 => by simp [sphericalOmegaCoeff]
  | k + 1 => by
    rw [sphericalOmegaCoeff, sphericalOmegaCoeff_3_eq k]
    have hfac : (2 * (k + 1) + 1).factorial =
        (2 * k + 3) * ((2 * k + 2) * (2 * k + 1).factorial) := by
      have : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
      rw [this, Nat.factorial_succ, Nat.factorial_succ]
    rw [hfac, Nat.cast_mul, Nat.cast_mul]
    have h23 : ((2 * k + 2 : Nat) : ℝ) * ((2 * k + 3 : Nat) : ℝ) =
        ((2 * k + 3 : Nat) : ℝ) * ((2 * k + 2 : Nat) : ℝ) := by ring
    rw [h23]
    field_simp

private theorem sinSeq_odd_zero (m : Nat) : sinSeq (2 * m + 1) 0 = (-1 : ℝ) ^ m := by
  rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
  · have hm : (2 * (2 * q) + 1) % 4 = 1 := by omega
    unfold sinSeq; rw [hm]; simp [Even.neg_one_pow ⟨q, Nat.two_mul q⟩]
  · have hm : (2 * (2 * q + 1) + 1) % 4 = 3 := by omega
    unfold sinSeq; rw [hm]; simp [Odd.neg_one_pow ⟨q, rfl⟩]

private theorem sinSeq_even_succ_zero (m : Nat) : sinSeq (2 * m + 2) 0 = 0 := by
  rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
  · have hm : (2 * (2 * q) + 2) % 4 = 2 := by omega
    unfold sinSeq; rw [hm]; simp
  · have hm : (2 * (2 * q + 1) + 2) % 4 = 0 := by omega
    unfold sinSeq; rw [hm]; simp

private theorem cos_taylorSum_eq_sphericalOmegaSeries : ∀ (M : Nat) (y : ℝ),
    (∑ m ∈ Finset.range (2 * M), sinSeq (m + 1) 0 * y ^ m / (m.factorial : ℝ)) =
      sphericalOmegaSeries 1 M y
  | 0, _ => by simp [sphericalOmegaSeries]
  | M + 1, y => by
    have hrng : 2 * (M + 1) = (2 * M + 1) + 1 := by omega
    rw [hrng, Finset.sum_range_succ, Finset.sum_range_succ,
      cos_taylorSum_eq_sphericalOmegaSeries M y, sinSeq_odd_zero M, sinSeq_even_succ_zero M]
    unfold sphericalOmegaSeries
    rw [Finset.sum_range_succ, sphericalOmegaCoeff_1_eq M]
    ring

theorem abs_cos_sub_horner110_le {y : ℝ} (hy0 : 0 ≤ y) (hy60 : y ≤ 60) :
    |Real.cos y -
      (realPosHorner ((y ^ 2 / 2) ^ 2) (omEvenDensFrom 1 0 54) -
        (y ^ 2 / 2) * realPosHorner ((y ^ 2 / 2) ^ 2) (omOddDensFrom 1 0 54))| ≤
      1 / 2 ^ 100 := by
  have heq := evenOddHorner_eq_sphericalOmegaSeries 1 54 (by omega) y
  simp only [Nat.cast_one, div_one] at heq
  rw [heq]
  have hrem := abs_taylorRem_le 220 (f := fun k => sinSeq (k + 1))
    (fun k x => hasDerivAt_sinSeq (k + 1) x) (x₀ := 0) (v := y) (M := 1)
    zero_le_one (fun x _ => abs_sinSeq_le_one 221 x)
  unfold taylorRem at hrem
  dsimp only at hrem
  have h0 : sinSeq 1 (0 + y) = Real.cos y := by simp [sinSeq]
  have hsum : (∑ m ∈ Finset.range 220, sinSeq (m + 1) 0 * y ^ m / (m.factorial : ℝ)) =
      sphericalOmegaSeries 1 110 y := cos_taylorSum_eq_sphericalOmegaSeries 110 y
  rw [h0, hsum, abs_of_nonneg hy0, one_mul] at hrem
  have hpow : y ^ 220 ≤ 60 ^ 220 := pow_le_pow_left₀ hy0 hy60 220
  have hfac_nat : 60 ^ 220 * 2 ^ 100 ≤ (220).factorial := by decide +kernel
  have hfac_real : (60 : ℝ) ^ 220 / ((220).factorial : ℝ) ≤ 1 / 2 ^ 100 := by
    have hfpos : (0 : ℝ) < ((220).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos 220)
    rw [div_le_div_iff₀ hfpos (by positivity)]
    have hcast : (60 : ℝ) ^ 220 * (2 : ℝ) ^ 100 ≤ ((220).factorial : ℝ) := by
      exact_mod_cast hfac_nat
    linarith
  calc |Real.cos y - sphericalOmegaSeries 1 110 y|
    _ ≤ y ^ 220 / ((220).factorial : ℝ) := hrem
    _ ≤ 60 ^ 220 / ((220).factorial : ℝ) :=
        div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _)
    _ ≤ 1 / 2 ^ 100 := hfac_real

theorem sin_eq_mul_sphericalOmega_3 (y : ℝ) : Real.sin y = y * sphericalOmega 3 y := by
  by_cases hy : y = 0
  · subst hy; simp
  · rw [sphericalOmega_3_eq hy]; field_simp [hy]

theorem abs_sin_sub_horner110_le {y : ℝ} (hy0 : 0 ≤ y) (hy60 : y ≤ 60) :
    |Real.sin y -
      y * (realPosHorner ((y ^ 2 / 2) ^ 2) (omEvenDensFrom 3 0 54) -
        ((y ^ 2 / 2) / 3) * realPosHorner ((y ^ 2 / 2) ^ 2) (omOddDensFrom 3 0 54))| ≤
      1 / 2 ^ 102 := by
  have heq := evenOddHorner_eq_sphericalOmegaSeries 3 54 (by omega) y
  simp only [Nat.cast_ofNat] at heq
  rw [heq, sin_eq_mul_sphericalOmega_3 y, ← mul_sub, abs_mul, abs_of_nonneg hy0]
  have hrem := abs_sphericalOmega_sub_series_le (d := 3) (by omega) 110 y
  rw [sphericalOmegaCoeff_3_eq 110] at hrem
  have hpow : y ^ 220 ≤ 60 ^ 220 := pow_le_pow_left₀ hy0 hy60 220
  have hfac_nat : 60 ^ 221 * 2 ^ 102 ≤ (221).factorial := by decide +kernel
  have hfac_real : (60 : ℝ) * ((1 / ((221).factorial : ℝ)) * (60 : ℝ) ^ 220) ≤ 1 / 2 ^ 102 := by
    have hfpos : (0 : ℝ) < ((221).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos 221)
    have hrew : (60 : ℝ) * ((1 / ((221).factorial : ℝ)) * (60 : ℝ) ^ 220) =
        (60 : ℝ) ^ 221 / ((221).factorial : ℝ) := by ring
    rw [hrew, div_le_div_iff₀ hfpos (by positivity)]
    have hcast : (60 : ℝ) ^ 221 * (2 : ℝ) ^ 102 ≤ ((221).factorial : ℝ) := by
      exact_mod_cast hfac_nat
    linarith
  calc y * |sphericalOmega 3 y - sphericalOmegaSeries 3 110 y|
    _ ≤ 60 * ((1 / ((221).factorial : ℝ)) * y ^ 220) :=
        mul_le_mul hy60 hrem (abs_nonneg _) (by positivity)
    _ ≤ 60 * ((1 / ((221).factorial : ℝ)) * 60 ^ 220) := by gcongr
    _ ≤ 1 / 2 ^ 102 := hfac_real

end

end TruthMines.UnitDistanceDensity21D
