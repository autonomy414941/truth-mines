module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Legendre Polynomials, Differential Equation, and Multipole Quadrature Identities

Defines the standard Legendre polynomials `legendrePoly : ℕ → Polynomial ℝ` via Bonnet's
three-term recurrence and proves the algebraic and differential identities required by the
multipole Weyl–Ernst potentials and marked non-isometry obstruction:
1. First-derivative recurrences (`legendrePoly_deriv_pair`) and the Legendre differential
   equation `(1 - X²) P_n'' - 2 X P_n' + n(n + 1) P_n = 0` (`legendrePoly_ode`).
2. Endpoint evaluations `P_n(1) = 1`, `P_n(-1) = (-1)^n`, and `P_n'(1) = n(n + 1) / 2`.
3. Termwise bilinear Weyl-quadrature identity (`legendreP_weyl_quadrature_y`) for finite
   multipole sums.
-/

@[expose] public section

noncomputable section

open Polynomial Set
open scoped ContDiff

namespace TruthMines.BlackHoleUniqueness

/-- Standard Legendre polynomial `P_n(X) ∈ ℝ[X]` defined by Bonnet's three-term recurrence:
`P₀ = 1`, `P₁ = X`, `(n + 2) P_{n+2} = (2n + 3) X P_{n+1} - (n + 1) P_n`. -/
def legendrePoly : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => X
  | n + 2 =>
      C ((2 * (n : ℝ) + 3) / ((n : ℝ) + 2)) * X * legendrePoly (n + 1) -
      C (((n : ℝ) + 1) / ((n : ℝ) + 2)) * legendrePoly n

/-- Real function evaluation `P_n(y)` of the `n`-th Legendre polynomial. -/
def legendreP (n : ℕ) (y : ℝ) : ℝ :=
  (legendrePoly n).eval y

lemma legendrePoly_bonnet (n : ℕ) :
    C ((n : ℝ) + 2) * legendrePoly (n + 2) =
      C (2 * (n : ℝ) + 3) * X * legendrePoly (n + 1) - C ((n : ℝ) + 1) * legendrePoly n := by
  have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
  simp only [legendrePoly, mul_sub, ← mul_assoc, ← C_mul]
  rw [mul_div_cancel₀ _ hn2, mul_div_cancel₀ _ hn2]

/-- Simultaneous first-derivative recurrences for `legendrePoly`:
* `P_{n+1}' = X P_n' + (n + 1) P_n`
* `P_n' = X P_{n+1}' - (n + 1) P_{n+1}` -/
theorem legendrePoly_deriv_pair (n : ℕ) :
    (legendrePoly (n + 1)).derivative =
      X * (legendrePoly n).derivative + C ((n : ℝ) + 1) * legendrePoly n ∧
    (legendrePoly n).derivative =
      X * (legendrePoly (n + 1)).derivative - C ((n : ℝ) + 1) * legendrePoly (n + 1) := by
  induction n with
  | zero =>
      simp [legendrePoly]
  | succ m ih =>
      rcases ih with ⟨hA, hB⟩
      have hm2 : ((m : ℝ) + 2) ≠ 0 := by positivity
      have hbon := congr_arg Polynomial.derivative (legendrePoly_bonnet m)
      simp only [derivative_mul, derivative_sub, derivative_C, derivative_X, zero_mul, zero_add,
        mul_one] at hbon
      have hA_next_scaled :
          C ((m : ℝ) + 2) * (legendrePoly (m + 2)).derivative =
            C ((m : ℝ) + 2) *
              (X * (legendrePoly (m + 1)).derivative + C ((m : ℝ) + 2) * legendrePoly (m + 1)) := by
        rw [hbon, hB]
        simp only [map_add, map_mul, map_natCast, map_one, map_ofNat]
        ring
      have hA_next :
          (legendrePoly (m + 2)).derivative =
            X * (legendrePoly (m + 1)).derivative + C ((m : ℝ) + 2) * legendrePoly (m + 1) := by
        have hmul := congr_arg (C (((m : ℝ) + 2)⁻¹) * ·) hA_next_scaled
        simp only [← mul_assoc, ← C_mul, inv_mul_cancel₀ hm2, C_1, one_mul] at hmul
        exact hmul
      have hI2 : (1 - X ^ 2) * (legendrePoly (m + 1)).derivative =
          C ((m : ℝ) + 1) * (legendrePoly m - X * legendrePoly (m + 1)) := by
        linear_combination hA + X * hB
      have hB_next_scaled :
          C ((m : ℝ) + 2) * (legendrePoly (m + 1)).derivative =
            C ((m : ℝ) + 2) *
              (X * (legendrePoly (m + 2)).derivative - C ((m : ℝ) + 2) * legendrePoly (m + 2)) := by
        have hbon2 := legendrePoly_bonnet m
        rw [hA_next]
        simp only [map_add, map_mul, map_natCast, map_one, map_ofNat] at hI2 hbon2 ⊢
        linear_combination ((m : Polynomial ℝ) + 2) * hI2 + ((m : Polynomial ℝ) + 2) * hbon2
      have hB_next :
          (legendrePoly (m + 1)).derivative =
            X * (legendrePoly (m + 2)).derivative - C ((m : ℝ) + 2) * legendrePoly (m + 2) := by
        have hmul := congr_arg (C (((m : ℝ) + 2)⁻¹) * ·) hB_next_scaled
        simp only [← mul_assoc, ← C_mul, inv_mul_cancel₀ hm2, C_1, one_mul] at hmul
        exact hmul
      have hc2 : C (((m + 1 : ℕ) : ℝ) + 1) = C ((m : ℝ) + 2) := by
        congr 1; push_cast; ring
      rw [hc2]
      exact ⟨hA_next, hB_next⟩

lemma legendrePoly_deriv_succ (n : ℕ) :
    (legendrePoly (n + 1)).derivative =
      X * (legendrePoly n).derivative + C ((n : ℝ) + 1) * legendrePoly n :=
  (legendrePoly_deriv_pair n).1

lemma legendrePoly_deriv_eq_X_mul_succ (n : ℕ) :
    (legendrePoly n).derivative =
      X * (legendrePoly (n + 1)).derivative - C ((n : ℝ) + 1) * legendrePoly (n + 1) :=
  (legendrePoly_deriv_pair n).2

lemma one_sub_X_sq_mul_legendrePoly_deriv_succ (n : ℕ) :
    (1 - X ^ 2) * (legendrePoly (n + 1)).derivative =
      C ((n : ℝ) + 1) * (legendrePoly n - X * legendrePoly (n + 1)) := by
  have hA := legendrePoly_deriv_succ n
  have hB := legendrePoly_deriv_eq_X_mul_succ n
  linear_combination hA + X * hB

/-- Exact algebraic Legendre differential equation in `ℝ[X]`:
`(1 - X²) P_n'' - 2 X P_n' + n(n + 1) P_n = 0`. -/
theorem legendrePoly_ode (n : ℕ) :
    (1 - X ^ 2) * (legendrePoly n).derivative.derivative -
      C 2 * X * (legendrePoly n).derivative +
      C ((n : ℝ) * ((n : ℝ) + 1)) * legendrePoly n = 0 := by
  cases n with
  | zero => simp [legendrePoly]
  | succ m =>
      have hd := congr_arg Polynomial.derivative (one_sub_X_sq_mul_legendrePoly_deriv_succ m)
      simp only [derivative_mul, derivative_sub, derivative_one, derivative_X_pow, Nat.cast_ofNat,
        zero_sub, derivative_C, derivative_X, zero_mul, zero_add, one_mul,
        show (2 : ℕ) - 1 = 1 from rfl, pow_one] at hd
      have hB := legendrePoly_deriv_eq_X_mul_succ m
      push_cast
      simp only [map_add, map_mul, map_natCast, map_one, map_ofNat] at hd hB ⊢
      linear_combination hd + ((m : Polynomial ℝ) + 1) * hB

/-! ### Real evaluation, derivatives, and endpoint values at `y = ±1` -/

lemma contDiff_eval_poly {k : WithTop ℕ∞} (p : Polynomial ℝ) :
    ContDiff ℝ k (fun y : ℝ => p.eval y) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simpa only [eval_add] using hp.add hq
  | monomial n a =>
      have hid : ContDiff ℝ k (fun y : ℝ => y ^ n) :=
        (contDiff_id : ContDiff ℝ k (fun y : ℝ => y)).pow n
      have hmul : ContDiff ℝ k (fun y : ℝ => a * y ^ n) := contDiff_const.mul hid
      simpa only [eval_monomial] using hmul

lemma contDiff_legendreP {k : WithTop ℕ∞} (n : ℕ) :
    ContDiff ℝ k (legendreP n) :=
  contDiff_eval_poly (legendrePoly n)

lemma hasDerivAt_legendreP (n : ℕ) (y : ℝ) :
    HasDerivAt (legendreP n) ((legendrePoly n).derivative.eval y) y :=
  (legendrePoly n).hasDerivAt y

lemma deriv_legendreP (n : ℕ) (y : ℝ) :
    deriv (legendreP n) y = (legendrePoly n).derivative.eval y :=
  (hasDerivAt_legendreP n y).deriv

lemma deriv2_legendreP (n : ℕ) (y : ℝ) :
    deriv (deriv (legendreP n)) y = (legendrePoly n).derivative.derivative.eval y := by
  have hfn : deriv (legendreP n) = fun t => (legendrePoly n).derivative.eval t :=
    funext (deriv_legendreP n)
  rw [hfn]
  exact ((legendrePoly n).derivative.hasDerivAt y).deriv

lemma legendreP_eval_one (n : ℕ) : legendreP n 1 = 1 := by
  induction n using Nat.strong_induction_on with
  | h k ih =>
      match k with
      | 0 => simp [legendreP, legendrePoly]
      | 1 => simp [legendreP, legendrePoly]
      | m + 2 =>
          have h0 : legendreP m 1 = 1 := ih m (by omega)
          have h1 : legendreP (m + 1) 1 = 1 := ih (m + 1) (by omega)
          have hm2 : ((m : ℝ) + 2) ≠ 0 := by positivity
          have hbon := congr_arg (Polynomial.eval 1) (legendrePoly_bonnet m)
          simp only [eval_mul, eval_sub, eval_C, eval_X] at hbon
          change ((m : ℝ) + 2) * legendreP (m + 2) 1 =
            (2 * (m : ℝ) + 3) * 1 * legendreP (m + 1) 1 - ((m : ℝ) + 1) * legendreP m 1 at hbon
          rw [h0, h1] at hbon
          apply mul_left_cancel₀ hm2
          linarith

lemma legendreP_eval_neg_one (n : ℕ) : legendreP n (-1) = (-1 : ℝ) ^ n := by
  induction n using Nat.strong_induction_on with
  | h k ih =>
      match k with
      | 0 => simp [legendreP, legendrePoly]
      | 1 => simp [legendreP, legendrePoly]
      | m + 2 =>
          have h0 : legendreP m (-1) = (-1 : ℝ) ^ m := ih m (by omega)
          have h1 : legendreP (m + 1) (-1) = (-1 : ℝ) ^ (m + 1) := ih (m + 1) (by omega)
          have hm2 : ((m : ℝ) + 2) ≠ 0 := by positivity
          have hbon := congr_arg (Polynomial.eval (-1)) (legendrePoly_bonnet m)
          simp only [eval_mul, eval_sub, eval_C, eval_X] at hbon
          change ((m : ℝ) + 2) * legendreP (m + 2) (-1) =
            (2 * (m : ℝ) + 3) * (-1) * legendreP (m + 1) (-1) -
              ((m : ℝ) + 1) * legendreP m (-1) at hbon
          rw [h0, h1] at hbon
          apply mul_left_cancel₀ hm2
          rw [hbon, pow_succ, pow_succ]
          ring

lemma deriv_legendreP_one (n : ℕ) :
    deriv (legendreP n) 1 = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  rw [deriv_legendreP]
  have hode := congr_arg (Polynomial.eval 1) (legendrePoly_ode n)
  simp only [eval_add, eval_sub, eval_mul, eval_one, eval_pow, eval_X, eval_C, eval_zero,
    one_pow, sub_self, zero_mul] at hode
  have hp1 : (legendrePoly n).eval 1 = 1 := legendreP_eval_one n
  rw [hp1] at hode
  linarith

/-! ### Pointwise Legendre identities for multipole Weyl–Ernst potentials -/

lemma legendreP_ode_eval (n : ℕ) (y : ℝ) :
    (1 - y ^ 2) * deriv (deriv (legendreP n)) y - 2 * y * deriv (legendreP n) y +
      (n : ℝ) * ((n : ℝ) + 1) * legendreP n y = 0 := by
  rw [deriv_legendreP, deriv2_legendreP]
  have h := congr_arg (Polynomial.eval y) (legendrePoly_ode n)
  simpa [legendreP, mul_assoc] using h

lemma one_sub_sq_mul_deriv_legendreP_succ (m : ℕ) (y : ℝ) :
    (1 - y ^ 2) * deriv (legendreP (m + 1)) y =
      ((m : ℝ) + 1) * (legendreP m y - y * legendreP (m + 1) y) := by
  rw [deriv_legendreP]
  have h := congr_arg (Polynomial.eval y) (one_sub_X_sq_mul_legendrePoly_deriv_succ m)
  simpa [legendreP] using h

lemma deriv_legendreP_eq_y_mul_succ (m : ℕ) (y : ℝ) :
    deriv (legendreP m) y =
      y * deriv (legendreP (m + 1)) y - ((m : ℝ) + 1) * legendreP (m + 1) y := by
  rw [deriv_legendreP, deriv_legendreP]
  have h := congr_arg (Polynomial.eval y) (legendrePoly_deriv_eq_X_mul_succ m)
  simpa [legendreP] using h

/-- Termwise bilinear Weyl-quadrature identity in `y` for any pair of multipole degrees
`n = a + 1 ≥ 1`, `k = b + 1 ≥ 1`. -/
lemma legendreP_weyl_quadrature_y (a b : ℕ) (y : ℝ) :
    let n : ℝ := (a : ℝ) + 1
    let k : ℝ := (b : ℝ) + 1
    (n * k / (n + k)) *
      (deriv (legendreP (a + 1)) y * legendreP (b + 1) y +
       legendreP (a + 1) y * deriv (legendreP (b + 1)) y -
       deriv (legendreP a) y * legendreP b y -
       legendreP a y * deriv (legendreP b) y) =
    y * (n * legendreP (a + 1) y) * (k * legendreP (b + 1) y) +
      (1 - y ^ 2) *
        (n * legendreP (a + 1) y * deriv (legendreP (b + 1)) y +
         k * legendreP (b + 1) y * deriv (legendreP (a + 1)) y) -
      y * (1 - y ^ 2) * deriv (legendreP (a + 1)) y * deriv (legendreP (b + 1)) y := by
  intro n k
  have hn : n ≠ 0 := by positivity
  have hk : k ≠ 0 := by positivity
  have hnk : n + k ≠ 0 := by positivity
  have hPa : legendreP a y =
      y * legendreP (a + 1) y + (1 - y ^ 2) * deriv (legendreP (a + 1)) y / n := by
    have h := one_sub_sq_mul_deriv_legendreP_succ a y
    change (1 - y ^ 2) * deriv (legendreP (a + 1)) y =
      n * (legendreP a y - y * legendreP (a + 1) y) at h
    field_simp [hn]
    linarith
  have hPb : legendreP b y =
      y * legendreP (b + 1) y + (1 - y ^ 2) * deriv (legendreP (b + 1)) y / k := by
    have h := one_sub_sq_mul_deriv_legendreP_succ b y
    change (1 - y ^ 2) * deriv (legendreP (b + 1)) y =
      k * (legendreP b y - y * legendreP (b + 1) y) at h
    field_simp [hk]
    linarith
  have hdPa : deriv (legendreP a) y = y * deriv (legendreP (a + 1)) y - n * legendreP (a + 1) y :=
    deriv_legendreP_eq_y_mul_succ a y
  have hdPb : deriv (legendreP b) y = y * deriv (legendreP (b + 1)) y - k * legendreP (b + 1) y :=
    deriv_legendreP_eq_y_mul_succ b y
  rw [hdPa, hdPb, hPa, hPb]
  field_simp [hn, hk, hnk]
  ring

end TruthMines.BlackHoleUniqueness
