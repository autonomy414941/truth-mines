/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.GoldbachConjecture.QuarterSpectrumMidpointCancellation
public import TruthMines.GoldbachConjecture.LogarithmicDerivativeAndExplicitFormula

/-!
# Cesàro Full-$\Lambda$ Bridge, Powers-of-$2$ & Mod-$q$ Ramification Removal, and Monotone Unsmoothing of `nonExceptionalOddAPDiscrepancy`

This eighteenth module of the `GoldbachConjecture` flagship campaign bridges the full von Mangoldt
Mellin representation (`neg_logDeriv_LFunction_eq_mul_mellin_twistedPsi` in
`LogarithmicDerivativeAndExplicitFormula.lean`) directly to the non-exceptional odd-prime AP
discrepancy (`nonExceptionalOddAPDiscrepancy` in `ExceptionalCharacterMajorArcFormula.lean`),
eliminating the gap between full-$\Lambda$ Cesàro character sums and `oddVonMangoldt` AP errors
without requiring any bound on the retained exceptional real-zero term
$Y^{\beta + 1} / (\beta (\beta + 1) \varphi(q))$:

1. **Powers-of-$2$ Removal Between Full `Λ` and `oddVonMangoldt` Character & Cesàro Sums**:
   - `twistedOddPsi_eq_twistedFullPsi_of_even` &
     `cesaroTwistedOddPsi_eq_cesaroTwistedFullPsi_of_even`:
     whenever `Even q`, every even `n` is non-coprime to `q` so `χ(n) = 0`, making the `oddVonMangoldt`
     and full `vonMangoldt` character sums **identically equal**.
   - `norm_twistedOddPsi_sub_twistedFullPsi_le` &
     `norm_cesaroTwistedOddPsi_sub_cesaroTwistedFullPsi_le`:
     for **every** modulus `q ≥ 1` (odd or even), reuses `sum_even_vonMangoldt_eq_natLog_mul_log_two`
     and `oddVonMangoldt_eq_ite_even` to bound the difference unconditionally by
     `⌊log₂ t⌋ log 2` (pointwise) and `Y ⌊log₂(Y - 1)⌋ log 2` (Cesàro).
2. **Mod-$q$ Ramification Removal & Principal ($q = 1$) Chebyshev / Cesàro Bridge**:
   - `abs_coprimeOddSum_sub_self_le_of_psi`, `abs_cesaroOddPrimeCountAP_one_sub_fullPsi_le`, &
     `abs_cesaroCoprimeOddSum_sub_quad_le_of_cesaroFullPsi`:
     separates the principal ($q = 1$) Chebyshev / Cesàro prime-number-theorem error
     `|cesaroFullPsi Y - (Y - 1) Y / 2|` (governed by `-ζ'(s)/ζ(s)`, where no real zero exists)
     cleanly from `⌊log₂ ·⌋ log 2` and `ω_odd(q) log ·` (`oddNonCoprimeSum_le_oddPrimeFactors_mul_log`).
3. **Cesàro Non-Exceptional Character Decomposition & Monotone Finite-Difference Unsmoothing**:
   - `cesaroNonExceptionalOddAPDiscrepancy` &
     `cesaroNonExceptionalOddAPDiscrepancy_eq_erased_charSum`:
     lifts `nonExceptionalOddAPDiscrepancy` to linear Cesàro weights `(Y - n)`, isolating strictly
     the erased character sum over `χ ∉ {1, changeLevel hdvd χ_exc}` (completely free of both the
     principal `Y(Y - 1)/(2 φ(q))` term and the exceptional real-zero `Y^{β + 1}` term).
   - `abs_nonExceptionalOddAPDiscrepancy_le_of_cesaro` &
     `abs_nonExceptionalOddAPDiscrepancy_le_of_cesaroFullPsi`:
     exploits the simultaneous monotonicity of `oddPrimeCountAP u q b` and of the nonnegative
     exceptional-model increment `(1 + χ_q(b⁻¹) χ_q(n)) Λ_odd(n) ∈ [0, 2 Λ_odd(n)]` to unsmooth
     `cesaroNonExceptionalOddAPDiscrepancy` into a pointwise bound on
     `|nonExceptionalOddAPDiscrepancy t q b χ_exc|` using only `|oddPrimeCountAP u 1 0 - u| ≤ E₁`
     and full-`Λ` Cesàro sums `‖cesaroTwistedFullPsi Y χ‖` over `χ ∉ {1, changeLevel hdvd χ_exc}`.
-/

@[expose] public noncomputable section

namespace TruthMines.GoldbachConjecture

open Finset
open scoped Classical BigOperators ArithmeticFunction.vonMangoldt

/-! ## 1. Powers-of-$2$ Removal Between Full `Λ` and `oddVonMangoldt` Character Sums -/

/-- Full von Mangoldt character sum `ψ(t, χ) = ∑_{1 ≤ n ≤ t} Λ(n) χ(n)`. -/
def twistedFullPsi (t : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Icc 1 t, (Λ n : ℂ) * χ (n : ZMod q)

/-- Odd-restricted von Mangoldt character sum `ψ_odd(t, χ) = ∑_{1 ≤ n ≤ t} Λ_odd(n) χ(n)`. -/
def twistedOddPsi (t : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Icc 1 t, (oddVonMangoldt n : ℂ) * χ (n : ZMod q)

/-- Full von Mangoldt linear Cesàro sum `ψ₁(Y) = ∑_{1 ≤ n ≤ Y - 1} (Y - n) Λ(n)`. -/
def cesaroFullPsi (Y : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 (Y - 1), ((Y - n : ℕ) : ℝ) * Λ n

/-- Full von Mangoldt twisted linear Cesàro sum `ψ₁(Y, χ) = ∑_{1 ≤ n ≤ Y - 1} (Y - n) Λ(n) χ(n)`. -/
def cesaroTwistedFullPsi (Y : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Icc 1 (Y - 1), (((Y - n : ℕ) : ℝ) : ℂ) * (Λ n : ℂ) * χ (n : ZMod q)

/-- Odd-restricted von Mangoldt twisted linear Cesàro sum
`ψ_{1, odd}(Y, χ) = ∑_{1 ≤ n ≤ Y - 1} (Y - n) Λ_odd(n) χ(n)`. -/
def cesaroTwistedOddPsi (Y : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Icc 1 (Y - 1), (((Y - n : ℕ) : ℝ) : ℂ) * (oddVonMangoldt n : ℂ) * χ (n : ZMod q)

/-- For every even modulus `q`, any Dirichlet character `χ` mod `q` vanishes on even integers, so
`twistedOddPsi t χ = twistedFullPsi t χ` identically. -/
theorem twistedOddPsi_eq_twistedFullPsi_of_even {q : ℕ} [NeZero q] (hq : Even q)
    (χ : DirichletCharacter ℂ q) (t : ℕ) :
    twistedOddPsi t χ = twistedFullPsi t χ := by
  unfold twistedOddPsi twistedFullPsi
  refine sum_congr rfl fun n _ => ?_
  rw [oddVonMangoldt_eq_ite_even]
  by_cases hev : Even n
  · simp only [eq_true hev, ↓reduceIte, Complex.ofReal_zero, zero_mul]
    have h2q : 2 ∣ q := even_iff_two_dvd.mp hq
    have h2n : 2 ∣ n := even_iff_two_dvd.mp hev
    have hnc : ¬ q.Coprime n := fun hc =>
      Nat.prime_two.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd h2q h2n)
    have hnu : ¬ IsUnit (n : ZMod q) :=
      fun hu => hnc ((ZMod.isUnit_iff_coprime n q).mp hu).symm
    rw [MulChar.map_nonunit χ hnu, mul_zero]
  · simp only [eq_false hev, ↓reduceIte]

/-- For every even modulus `q`, `cesaroTwistedOddPsi Y χ = cesaroTwistedFullPsi Y χ` identically. -/
theorem cesaroTwistedOddPsi_eq_cesaroTwistedFullPsi_of_even {q : ℕ} [NeZero q] (hq : Even q)
    (χ : DirichletCharacter ℂ q) (Y : ℕ) :
    cesaroTwistedOddPsi Y χ = cesaroTwistedFullPsi Y χ := by
  unfold cesaroTwistedOddPsi cesaroTwistedFullPsi
  refine sum_congr rfl fun n _ => ?_
  rw [oddVonMangoldt_eq_ite_even]
  by_cases hev : Even n
  · simp only [eq_true hev, ↓reduceIte, Complex.ofReal_zero, mul_zero, zero_mul]
    have hnc : ¬ q.Coprime n := fun hc =>
      Nat.prime_two.not_dvd_one
        (hc.gcd_eq_one ▸ Nat.dvd_gcd (even_iff_two_dvd.mp hq) (even_iff_two_dvd.mp hev))
    have hnu : ¬ IsUnit (n : ZMod q) :=
      fun hu => hnc ((ZMod.isUnit_iff_coprime n q).mp hu).symm
    rw [MulChar.map_nonunit χ hnu, mul_zero]
  · simp only [eq_false hev, ↓reduceIte]

/-- Unconditional powers-of-$2$ removal bound for **every** modulus `q ≥ 1` (odd or even):
`‖twistedOddPsi t χ - twistedFullPsi t χ‖ ≤ ⌊log₂ t⌋ log 2`. -/
theorem norm_twistedOddPsi_sub_twistedFullPsi_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (t : ℕ) :
    ‖twistedOddPsi t χ - twistedFullPsi t χ‖ ≤ (Nat.log 2 t : ℝ) * Real.log 2 := by
  have hdiff :
      twistedOddPsi t χ - twistedFullPsi t χ =
        -(∑ n ∈ (Icc 1 t).filter Even, (Λ n : ℂ) * χ (n : ZMod q)) := by
    unfold twistedOddPsi twistedFullPsi
    rw [sum_filter, ← neg_sub, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun n _ => ?_
    rw [oddVonMangoldt_eq_ite_even]
    by_cases hev : Even n
    · simp only [eq_true hev, ↓reduceIte, Complex.ofReal_zero, zero_mul, sub_zero]
    · simp only [eq_false hev, ↓reduceIte, sub_self]
  rw [hdiff, norm_neg, ← sum_even_vonMangoldt_eq_natLog_mul_log_two t]
  calc
    ‖∑ n ∈ (Icc 1 t).filter Even, (Λ n : ℂ) * χ (n : ZMod q)‖
        ≤ ∑ n ∈ (Icc 1 t).filter Even, ‖(Λ n : ℂ) * χ (n : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ (Icc 1 t).filter Even, Λ n := by
      refine sum_le_sum fun n _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        norm_dirichletCharacter_natCast]
      split_ifs
      · linarith
      · simp [ArithmeticFunction.vonMangoldt_nonneg]

/-- Unconditional Cesàro powers-of-$2$ removal bound for **every** modulus `q ≥ 1`:
`‖cesaroTwistedOddPsi Y χ - cesaroTwistedFullPsi Y χ‖ ≤ Y * ⌊log₂(Y - 1)⌋ * log 2`. -/
theorem norm_cesaroTwistedOddPsi_sub_cesaroTwistedFullPsi_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (Y : ℕ) :
    ‖cesaroTwistedOddPsi Y χ - cesaroTwistedFullPsi Y χ‖ ≤
      (Y : ℝ) * (Nat.log 2 (Y - 1) : ℝ) * Real.log 2 := by
  have hdiff :
      cesaroTwistedOddPsi Y χ - cesaroTwistedFullPsi Y χ =
        -(∑ n ∈ (Icc 1 (Y - 1)).filter Even,
            (((Y - n : ℕ) : ℝ) : ℂ) * (Λ n : ℂ) * χ (n : ZMod q)) := by
    unfold cesaroTwistedOddPsi cesaroTwistedFullPsi
    rw [sum_filter, ← neg_sub, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun n _ => ?_
    rw [oddVonMangoldt_eq_ite_even]
    by_cases hev : Even n
    · simp only [eq_true hev, ↓reduceIte, Complex.ofReal_zero, mul_zero, zero_mul, sub_zero]
    · simp only [eq_false hev, ↓reduceIte, sub_self]
  rw [hdiff, norm_neg, mul_assoc, ← sum_even_vonMangoldt_eq_natLog_mul_log_two (Y - 1), mul_sum]
  calc
    ‖∑ n ∈ (Icc 1 (Y - 1)).filter Even,
        (((Y - n : ℕ) : ℝ) : ℂ) * (Λ n : ℂ) * χ (n : ZMod q)‖
        ≤ ∑ n ∈ (Icc 1 (Y - 1)).filter Even,
            ‖(((Y - n : ℕ) : ℝ) : ℂ) * (Λ n : ℂ) * χ (n : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ (Icc 1 (Y - 1)).filter Even, (Y : ℝ) * Λ n := by
      refine sum_le_sum fun n _ => ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Nat.cast_nonneg (Y - n)),
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        norm_dirichletCharacter_natCast]
      have hYn : ((Y - n : ℕ) : ℝ) ≤ (Y : ℝ) := Nat.cast_le.mpr (Nat.sub_le Y n)
      have hΛ : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
      split_ifs
      · nlinarith
      · simp only [mul_zero]; positivity

/-! ## 2. Mod-$q$ Ramification Removal & Principal ($q = 1$) Chebyshev / Cesàro Bridge -/

/-- Pointwise bridge from the coprime odd prime sum `∑_{1 ≤ n ≤ t, gcd(q, n) = 1} Λ_odd(n)` to `t`
via Chebyshev `ψ(t) - t`, powers of `2`, and odd prime factors of `q`. -/
theorem abs_coprimeOddSum_sub_self_le_of_psi {q : ℕ} (hq : q ≠ 0) (t : ℕ) :
    |(∑ n ∈ (Icc 1 t).filter q.Coprime, oddVonMangoldt n) - (t : ℝ)| ≤
      |Chebyshev.psi (t : ℝ) - (t : ℝ)| +
        (Nat.log 2 t : ℝ) * Real.log 2 +
        ((q.primeFactors.erase 2).card : ℝ) * Real.log (t : ℝ) := by
  have hpart :
      ∑ n ∈ Icc 1 t, oddVonMangoldt n =
        (∑ n ∈ (Icc 1 t).filter q.Coprime, oddVonMangoldt n) +
          ∑ n ∈ (Icc 1 t).filter (fun n => ¬ q.Coprime n), oddVonMangoldt n :=
    (sum_filter_add_sum_filter_not (Icc 1 t) q.Coprime oddVonMangoldt).symm
  have hram_nn : 0 ≤ ∑ n ∈ (Icc 1 t).filter (fun n => ¬ q.Coprime n), oddVonMangoldt n := by
    refine sum_nonneg fun n _ => ?_
    unfold oddVonMangoldt coprimeVonMangoldt
    split_ifs <;> [exact ArithmeticFunction.vonMangoldt_nonneg; exact le_rfl]
  have hram_le :
      ∑ n ∈ (Icc 1 t).filter (fun n => ¬ q.Coprime n), oddVonMangoldt n ≤
        ((q.primeFactors.erase 2).card : ℝ) * Real.log (t : ℝ) := by
    simpa using oddNonCoprimeSum_le_oddPrimeFactors_mul_log hq (t + 1)
  have hlog2_nn : 0 ≤ (Nat.log 2 t : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  have hpsi_eq := sum_Icc_oddVonMangoldt_eq_psi_sub t
  have hid :
      (∑ n ∈ (Icc 1 t).filter q.Coprime, oddVonMangoldt n) - (t : ℝ) =
        (Chebyshev.psi (t : ℝ) - (t : ℝ)) -
          (Nat.log 2 t : ℝ) * Real.log 2 -
          ∑ n ∈ (Icc 1 t).filter (fun n => ¬ q.Coprime n), oddVonMangoldt n := by
    linarith
  rw [hid]
  have h1 := abs_sub ((Chebyshev.psi (t : ℝ) - (t : ℝ)) - (Nat.log 2 t : ℝ) * Real.log 2)
    (∑ n ∈ (Icc 1 t).filter (fun n => ¬ q.Coprime n), oddVonMangoldt n)
  have h2 := abs_sub (Chebyshev.psi (t : ℝ) - (t : ℝ)) ((Nat.log 2 t : ℝ) * Real.log 2)
  rw [abs_of_nonneg hram_nn] at h1
  rw [abs_of_nonneg hlog2_nn] at h2
  linarith

/-- Exact bridge at `q = 1` between `cesaroOddPrimeCountAP Y 1 0` and full-`Λ` `cesaroFullPsi Y`:
`|cesaroOddPrimeCountAP Y 1 0 - (Y - 1) Y / 2| ≤
  |cesaroFullPsi Y - (Y - 1) Y / 2| + Y * ⌊log₂(Y - 1)⌋ * log 2`. -/
theorem abs_cesaroOddPrimeCountAP_one_sub_fullPsi_le (Y : ℕ) :
    |cesaroOddPrimeCountAP Y 1 0 - ((Y - 1 : ℕ) : ℝ) * (Y : ℝ) / 2| ≤
      |cesaroFullPsi Y - ((Y - 1 : ℕ) : ℝ) * (Y : ℝ) / 2| +
        (Y : ℝ) * (Nat.log 2 (Y - 1) : ℝ) * Real.log 2 := by
  rw [cesaroOddPrimeCountAP_eq_weighted_sum]
  have hfilt : (Icc 1 (Y - 1)).filter (fun n => n % 1 = 0) = Icc 1 (Y - 1) := by
    ext n; simp [Nat.mod_one]
  rw [hfilt]
  have hsplit :
      cesaroFullPsi Y - ∑ n ∈ Icc 1 (Y - 1), ((Y - n : ℕ) : ℝ) * oddVonMangoldt n =
        ∑ n ∈ (Icc 1 (Y - 1)).filter Even, ((Y - n : ℕ) : ℝ) * Λ n := by
    unfold cesaroFullPsi
    rw [sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun n _ => ?_
    rw [oddVonMangoldt_eq_ite_even]
    split_ifs <;> ring
  have hev_nn : 0 ≤ ∑ n ∈ (Icc 1 (Y - 1)).filter Even, ((Y - n : ℕ) : ℝ) * Λ n :=
    sum_nonneg fun n _ => mul_nonneg (Nat.cast_nonneg _) ArithmeticFunction.vonMangoldt_nonneg
  have hev_le :
      ∑ n ∈ (Icc 1 (Y - 1)).filter Even, ((Y - n : ℕ) : ℝ) * Λ n ≤
        (Y : ℝ) * (Nat.log 2 (Y - 1) : ℝ) * Real.log 2 := by
    rw [mul_assoc, ← sum_even_vonMangoldt_eq_natLog_mul_log_two (Y - 1), mul_sum]
    refine sum_le_sum fun n _ => ?_
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le Y n))
      ArithmeticFunction.vonMangoldt_nonneg
  have hid :
      (∑ n ∈ Icc 1 (Y - 1), ((Y - n : ℕ) : ℝ) * oddVonMangoldt n) -
          ((Y - 1 : ℕ) : ℝ) * (Y : ℝ) / 2 =
        (cesaroFullPsi Y - ((Y - 1 : ℕ) : ℝ) * (Y : ℝ) / 2) -
          ∑ n ∈ (Icc 1 (Y - 1)).filter Even, ((Y - n : ℕ) : ℝ) * Λ n := by
    linarith
  rw [hid]
  have h1 := abs_sub (cesaroFullPsi Y - ((Y - 1 : ℕ) : ℝ) * (Y : ℝ) / 2)
    (∑ n ∈ (Icc 1 (Y - 1)).filter Even, ((Y - n : ℕ) : ℝ) * Λ n)
  rw [abs_of_nonneg hev_nn] at h1
  linarith

/-- Cesàro bridge from the coprime odd Cesàro sum `∑_{1 ≤ n ≤ Y - 1, gcd(q, n) = 1} (Y - n) Λ_odd(n)`
to `(Y - 1) Y / 2` via `cesaroFullPsi Y` ($q = 1$), powers of `2`, and odd prime factors of `q`. -/
theorem abs_cesaroCoprimeOddSum_sub_quad_le_of_cesaroFullPsi {q : ℕ} (hq : q ≠ 0) (Y : ℕ) :
    |(∑ n ∈ (Icc 1 (Y - 1)).filter q.Coprime, ((Y - n : ℕ) : ℝ) * oddVonMangoldt n) -
        ((Y - 1 : ℕ) : ℝ) * (Y : ℝ) / 2| ≤
      |cesaroFullPsi Y - ((Y - 1 : ℕ) : ℝ) * (Y : ℝ) / 2| +
        (Y : ℝ) * (Nat.log 2 (Y - 1) : ℝ) * Real.log 2 +
        (Y : ℝ) * ((q.primeFactors.erase 2).card : ℝ) * Real.log ((Y - 1 : ℕ) : ℝ) := by
  have hpart :
      ∑ n ∈ Icc 1 (Y - 1), ((Y - n : ℕ) : ℝ) * oddVonMangoldt n =
        (∑ n ∈ (Icc 1 (Y - 1)).filter q.Coprime, ((Y - n : ℕ) : ℝ) * oddVonMangoldt n) +
          ∑ n ∈ (Icc 1 (Y - 1)).filter (fun n => ¬ q.Coprime n),
            ((Y - n : ℕ) : ℝ) * oddVonMangoldt n :=
    (sum_filter_add_sum_filter_not (Icc 1 (Y - 1)) q.Coprime
      (fun n => ((Y - n : ℕ) : ℝ) * oddVonMangoldt n)).symm
  have hΛ_nn : ∀ n : ℕ, 0 ≤ oddVonMangoldt n := fun n => by
    unfold oddVonMangoldt coprimeVonMangoldt
    split_ifs <;> [exact ArithmeticFunction.vonMangoldt_nonneg; exact le_rfl]
  have hram_nn :
      0 ≤ ∑ n ∈ (Icc 1 (Y - 1)).filter (fun n => ¬ q.Coprime n),
        ((Y - n : ℕ) : ℝ) * oddVonMangoldt n :=
    sum_nonneg fun n _ => mul_nonneg (Nat.cast_nonneg _) (hΛ_nn n)
  have hram_le :
      ∑ n ∈ (Icc 1 (Y - 1)).filter (fun n => ¬ q.Coprime n),
        ((Y - n : ℕ) : ℝ) * oddVonMangoldt n ≤
      (Y : ℝ) * ((q.primeFactors.erase 2).card : ℝ) * Real.log ((Y - 1 : ℕ) : ℝ) := by
    calc
      ∑ n ∈ (Icc 1 (Y - 1)).filter (fun n => ¬ q.Coprime n),
          ((Y - n : ℕ) : ℝ) * oddVonMangoldt n
          ≤ ∑ n ∈ (Icc 1 (Y - 1)).filter (fun n => ¬ q.Coprime n),
              (Y : ℝ) * oddVonMangoldt n :=
            sum_le_sum fun n _ =>
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le Y n)) (hΛ_nn n)
      _ = (Y : ℝ) * ∑ n ∈ (Icc 1 (Y - 1)).filter (fun n => ¬ q.Coprime n), oddVonMangoldt n :=
            (mul_sum _ _ _).symm
      _ ≤ (Y : ℝ) * (((q.primeFactors.erase 2).card : ℝ) * Real.log ((Y - 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (oddNonCoprimeSum_le_oddPrimeFactors_mul_log hq Y)
              (Nat.cast_nonneg Y)
      _ = (Y : ℝ) * ((q.primeFactors.erase 2).card : ℝ) * Real.log ((Y - 1 : ℕ) : ℝ) := by ring
  have hone_le := abs_cesaroOddPrimeCountAP_one_sub_fullPsi_le Y
  rw [cesaroOddPrimeCountAP_eq_weighted_sum] at hone_le
  have hfilt : (Icc 1 (Y - 1)).filter (fun n => n % 1 = 0) = Icc 1 (Y - 1) := by
    ext n; simp [Nat.mod_one]
  rw [hfilt] at hone_le
  have hid :
      (∑ n ∈ (Icc 1 (Y - 1)).filter q.Coprime, ((Y - n : ℕ) : ℝ) * oddVonMangoldt n) -
          ((Y - 1 : ℕ) : ℝ) * (Y : ℝ) / 2 =
        ((∑ n ∈ Icc 1 (Y - 1), ((Y - n : ℕ) : ℝ) * oddVonMangoldt n) -
          ((Y - 1 : ℕ) : ℝ) * (Y : ℝ) / 2) -
          ∑ n ∈ (Icc 1 (Y - 1)).filter (fun n => ¬ q.Coprime n),
            ((Y - n : ℕ) : ℝ) * oddVonMangoldt n := by
    linarith
  rw [hid]
  have h1 := abs_sub
    ((∑ n ∈ Icc 1 (Y - 1), ((Y - n : ℕ) : ℝ) * oddVonMangoldt n) -
      ((Y - 1 : ℕ) : ℝ) * (Y : ℝ) / 2)
    (∑ n ∈ (Icc 1 (Y - 1)).filter (fun n => ¬ q.Coprime n),
      ((Y - n : ℕ) : ℝ) * oddVonMangoldt n)
  rw [abs_of_nonneg hram_nn] at h1
  linarith

/-! ## 3. Cesàro Non-Exceptional Character Decomposition & Monotone Finite-Difference Unsmoothing -/

/-- Cesàro-smoothed non-exceptional odd-prime AP discrepancy
`∑_{1 ≤ t ≤ Y - 1} nonExceptionalOddAPDiscrepancy t q b χ_exc`. -/
def cesaroNonExceptionalOddAPDiscrepancy (Y q b : ℕ) {r : ℕ}
    (χ_exc : DirichletCharacter ℂ r) : ℝ :=
  ∑ t ∈ Icc 1 (Y - 1), nonExceptionalOddAPDiscrepancy t q b χ_exc

private lemma sum_Icc_sum_Icc_eq_cesaro_complex (Y : ℕ) (g : ℕ → ℂ) :
    ∑ t ∈ Icc 1 (Y - 1), ∑ n ∈ Icc 1 t, g n =
      ∑ n ∈ Icc 1 (Y - 1), (((Y - n : ℕ) : ℝ) : ℂ) * g n := by
  have h1 :
      ∑ t ∈ Icc 1 (Y - 1), ∑ n ∈ Icc 1 t, g n =
        ∑ t ∈ Icc 1 (Y - 1), ∑ n ∈ Icc 1 (Y - 1), (if n ≤ t then g n else 0) := by
    refine sum_congr rfl fun t ht => ?_
    rw [← sum_filter]
    congr 1
    ext n
    simp only [mem_Icc, mem_filter]
    have htY := (mem_Icc.mp ht).2
    omega
  rw [h1, sum_comm]
  refine sum_congr rfl fun n hn => ?_
  rw [← sum_filter]
  have hfilt : (Icc 1 (Y - 1)).filter (fun t => n ≤ t) = Icc n (Y - 1) := by
    ext t
    simp only [mem_filter, mem_Icc]
    have hn1 := (mem_Icc.mp hn).1
    omega
  have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
  have hnY : n ≤ Y - 1 := (mem_Icc.mp hn).2
  have hcard : (Icc n (Y - 1)).card = Y - n := by
    rw [Nat.card_Icc]; omega
  rw [hfilt, sum_const, hcard, nsmul_eq_mul]
  push_cast
  rfl

/-- **Exact Erased-Character Formula for `cesaroNonExceptionalOddAPDiscrepancy`**:
isolates strictly the linear Cesàro character sums `cesaroTwistedOddPsi Y χ` over
`χ ∉ {1, changeLevel hdvd χ_exc}` (containing **neither** the principal `Y(Y - 1)/(2 φ(q))` term
**nor** the retained exceptional real-zero `Y^{β + 1}` term). -/
theorem cesaroNonExceptionalOddAPDiscrepancy_eq_erased_charSum {q b r : ℕ}
    [NeZero q] [NeZero r] (hb_lt : b < q) (hcop_b : q.Coprime b)
    {χ_exc : DirichletCharacter ℂ r} (hχ_ne : χ_exc ≠ 1) (hquad : χ_exc ^ 2 = 1) (Y : ℕ) :
    cesaroNonExceptionalOddAPDiscrepancy Y q b χ_exc =
      ((1 / (q.totient : ℂ)) *
        ∑ χ ∈ (Finset.univ.erase (1 : DirichletCharacter ℂ q)).erase
            (if hdvd : r ∣ q then DirichletCharacter.changeLevel hdvd χ_exc else 1),
          χ ((b : ZMod q)⁻¹) * cesaroTwistedOddPsi Y χ).re := by
  unfold cesaroNonExceptionalOddAPDiscrepancy
  have hpt : ∀ t ∈ Icc 1 (Y - 1),
      nonExceptionalOddAPDiscrepancy t q b χ_exc =
        ((1 / (q.totient : ℂ)) *
          ∑ χ ∈ (Finset.univ.erase (1 : DirichletCharacter ℂ q)).erase
              (if hdvd : r ∣ q then DirichletCharacter.changeLevel hdvd χ_exc else 1),
            χ ((b : ZMod q)⁻¹) *
              ∑ n ∈ Icc 1 t, (oddVonMangoldt n : ℂ) * χ (n : ZMod q)).re :=
    fun t _ => nonExceptionalOddAPDiscrepancy_eq_erased_charSum hb_lt hcop_b hχ_ne hquad t
  rw [sum_congr rfl hpt, ← Complex.re_sum, ← mul_sum, sum_comm]
  congr 2
  refine sum_congr rfl fun χ _ => ?_
  rw [← mul_sum, sum_Icc_sum_Icc_eq_cesaro_complex]
  unfold cesaroTwistedOddPsi
  congr 1
  refine sum_congr rfl fun n _ => by ring

/-- **Direct Reduction of `cesaroNonExceptionalOddAPDiscrepancy` to Full-`Λ` Mellin Partners
`cesaroTwistedFullPsi Y χ` over Non-Exceptional Characters**:
`|cesaroNonExceptionalOddAPDiscrepancy Y q b χ_exc| ≤
  (1 / φ(q)) ∑_{χ ∉ {1, changeLevel hdvd χ_exc}} ‖cesaroTwistedFullPsi Y χ‖ +
    Y * ⌊log₂(Y - 1)⌋ * log 2`. -/
theorem abs_cesaroNonExceptionalOddAPDiscrepancy_le_fullPsi {q b r : ℕ}
    [NeZero q] [NeZero r] (hb_lt : b < q) (hcop_b : q.Coprime b)
    {χ_exc : DirichletCharacter ℂ r} (hχ_ne : χ_exc ≠ 1) (hquad : χ_exc ^ 2 = 1) (Y : ℕ) :
    |cesaroNonExceptionalOddAPDiscrepancy Y q b χ_exc| ≤
      (1 / (q.totient : ℝ)) *
        (∑ χ ∈ (Finset.univ.erase (1 : DirichletCharacter ℂ q)).erase
            (if hdvd : r ∣ q then DirichletCharacter.changeLevel hdvd χ_exc else 1),
          ‖cesaroTwistedFullPsi Y χ‖) +
      (Y : ℝ) * (Nat.log 2 (Y - 1) : ℝ) * Real.log 2 := by
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have htot_pos : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq_pos)
  let S_ne := (Finset.univ.erase (1 : DirichletCharacter ℂ q)).erase
    (if hdvd : r ∣ q then DirichletCharacter.changeLevel hdvd χ_exc else 1)
  have hcard_le : (S_ne.card : ℝ) ≤ (q.totient : ℝ) := by
    have hc1 : S_ne.card ≤ (Finset.univ : Finset (DirichletCharacter ℂ q)).card :=
      card_le_card (subset_univ S_ne)
    have huniv : (Finset.univ : Finset (DirichletCharacter ℂ q)).card = q.totient := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]
    exact_mod_cast (hc1.trans_eq huniv)
  rw [cesaroNonExceptionalOddAPDiscrepancy_eq_erased_charSum hb_lt hcop_b hχ_ne hquad Y]
  calc
    |((1 / (q.totient : ℂ)) *
        ∑ χ ∈ S_ne, χ ((b : ZMod q)⁻¹) * cesaroTwistedOddPsi Y χ).re|
        ≤ ‖(1 / (q.totient : ℂ)) *
            ∑ χ ∈ S_ne, χ ((b : ZMod q)⁻¹) * cesaroTwistedOddPsi Y χ‖ :=
          Complex.abs_re_le_norm _
    _ = (1 / (q.totient : ℝ)) *
          ‖∑ χ ∈ S_ne, χ ((b : ZMod q)⁻¹) * cesaroTwistedOddPsi Y χ‖ := by
          rw [norm_mul, one_div, one_div, norm_inv, Complex.norm_natCast]
    _ ≤ (1 / (q.totient : ℝ)) *
          ∑ χ ∈ S_ne, ‖cesaroTwistedOddPsi Y χ‖ := by
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun χ _ => ?_))
            (by positivity)
          rw [norm_mul]
          by_cases hu : IsUnit ((b : ZMod q)⁻¹)
          · rcases hu with ⟨u, hubeq⟩
            rw [← hubeq]
            have hpow : (χ (u : ZMod q)) ^ Fintype.card (ZMod q)ˣ = 1 := by
              rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
            rw [Complex.norm_eq_one_of_pow_eq_one hpow Fintype.card_ne_zero, one_mul]
          · rw [MulChar.map_nonunit χ hu, norm_zero, zero_mul]
            exact norm_nonneg _
    _ ≤ (1 / (q.totient : ℝ)) *
          ∑ χ ∈ S_ne,
            (‖cesaroTwistedFullPsi Y χ‖ + (Y : ℝ) * (Nat.log 2 (Y - 1) : ℝ) * Real.log 2) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun χ _ => ?_) (by positivity)
          have hsub := norm_cesaroTwistedOddPsi_sub_cesaroTwistedFullPsi_le χ Y
          have htri := norm_add_le (cesaroTwistedFullPsi Y χ)
            (cesaroTwistedOddPsi Y χ - cesaroTwistedFullPsi Y χ)
          rw [add_sub_cancel] at htri
          linarith
    _ = (1 / (q.totient : ℝ)) * (∑ χ ∈ S_ne, ‖cesaroTwistedFullPsi Y χ‖) +
          ((S_ne.card : ℝ) / (q.totient : ℝ)) *
            ((Y : ℝ) * (Nat.log 2 (Y - 1) : ℝ) * Real.log 2) := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul]
          ring
    _ ≤ (1 / (q.totient : ℝ)) * (∑ χ ∈ S_ne, ‖cesaroTwistedFullPsi Y χ‖) +
          (Y : ℝ) * (Nat.log 2 (Y - 1) : ℝ) * Real.log 2 := by
          have hrat : (S_ne.card : ℝ) / (q.totient : ℝ) ≤ 1 :=
            (div_le_one htot_pos).mpr hcard_le
          have hnn : 0 ≤ (Y : ℝ) * (Nat.log 2 (Y - 1) : ℝ) * Real.log 2 :=
            mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
              (Real.log_nonneg (by norm_num))
          nlinarith

/-- **Monotone Finite-Difference Unsmoothing of `cesaroNonExceptionalOddAPDiscrepancy`**:
for any `1 ≤ q`, `b : ℕ`, `1 ≤ H`, quadratic `χ_exc` (`χ_exc ^ 2 = 1`),
if `|oddPrimeCountAP u 1 0 - u| ≤ E₁` (`0 ≤ E₁`) across `u ∈ Icc 1 (X + H)` and
`|cesaroNonExceptionalOddAPDiscrepancy Y q b χ_exc| ≤ E_ces_ne` (`0 ≤ E_ces_ne`) across
`Y ∈ Icc 1 (X + H)`, then for every `t ∈ Icc 1 (X - 1)`,
`|nonExceptionalOddAPDiscrepancy t q b χ_exc| ≤
  2 * E_ces_ne / H + 2 * (H + 2 * E₁) / φ(q)`. -/
theorem abs_nonExceptionalOddAPDiscrepancy_le_of_cesaro {X H q b r : ℕ}
    (hq : 1 ≤ q) (hH : 1 ≤ H)
    {χ_exc : DirichletCharacter ℂ r} (hquad : χ_exc ^ 2 = 1)
    {E₁ E_ces_ne : ℝ} (hE₁ : 0 ≤ E₁) (hE_ces : 0 ≤ E_ces_ne)
    (hPNT₁ : ∀ u ∈ Icc 1 (X + H), |oddPrimeCountAP u 1 0 - (u : ℝ)| ≤ E₁)
    (hces_ne : ∀ Y ∈ Icc 1 (X + H),
      |cesaroNonExceptionalOddAPDiscrepancy Y q b χ_exc| ≤ E_ces_ne) :
    ∀ t ∈ Icc 1 (X - 1),
      |nonExceptionalOddAPDiscrepancy t q b χ_exc| ≤
        2 * E_ces_ne / (H : ℝ) + 2 * ((H : ℝ) + 2 * E₁) / (q.totient : ℝ) := by
  have : NeZero q := ⟨(lt_of_lt_of_le zero_lt_one hq).ne'⟩
  have htot_pos : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hHR_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hΛ_nn : ∀ n : ℕ, 0 ≤ oddVonMangoldt n := fun n => by
    unfold oddVonMangoldt coprimeVonMangoldt
    split_ifs <;> [exact ArithmeticFunction.vonMangoldt_nonneg; exact le_rfl]
  -- Extend `hPNT₁` to `0 ≤ u ≤ X + H`.
  have hPNT₀ : ∀ u ≤ X + H, |oddPrimeCountAP u 1 0 - (u : ℝ)| ≤ E₁ := by
    intro u hu
    by_cases hu0 : u = 0
    · subst hu0
      unfold oddPrimeCountAP
      simp [hE₁]
    · exact hPNT₁ u (mem_Icc.mpr ⟨by omega, hu⟩)
  -- Express `nonExceptionalOddAPDiscrepancy u q b χ_exc = oddPrimeCountAP u q b - G u`
  -- with step weight `0 ≤ w_mod n ≤ (2 / φ(q)) * oddVonMangoldt n`.
  let w_mod : ℕ → ℝ := fun n =>
    (1 / (q.totient : ℝ)) *
      ((if q.Coprime n then oddVonMangoldt n else 0) +
        (if hdvd : r ∣ q then
          (DirichletCharacter.changeLevel hdvd χ_exc ((b : ZMod q)⁻¹)).re *
            (oddVonMangoldt n * (DirichletCharacter.changeLevel hdvd χ_exc (n : ZMod q)).re)
        else 0))
  let G : ℕ → ℝ := fun u => ∑ n ∈ Icc 1 u, w_mod n
  have hD_eq : ∀ u : ℕ,
      nonExceptionalOddAPDiscrepancy u q b χ_exc = oddPrimeCountAP u q b - G u := by
    intro u
    unfold nonExceptionalOddAPDiscrepancy
    dsimp only [G, w_mod]
    rw [← mul_sum, sum_add_distrib, sum_filter]
    by_cases hdvd : r ∣ q
    · simp only [hdvd, ↓reduceDIte, ← mul_sum]
      ring
    · simp only [hdvd, ↓reduceDIte, sum_const_zero, add_zero]
      ring
  have hw_bounds : ∀ n : ℕ, 0 ≤ w_mod n ∧ w_mod n ≤ (2 / (q.totient : ℝ)) * oddVonMangoldt n := by
    intro n
    dsimp only [w_mod]
    by_cases hdvd : r ∣ q
    · simp only [hdvd, ↓reduceDIte]
      let χ_q : DirichletCharacter ℂ q := DirichletCharacter.changeLevel hdvd χ_exc
      have hχq_quad : χ_q ^ 2 = 1 := by
        dsimp [χ_q]; rw [← map_pow, hquad, map_one]
      by_cases hcn : q.Coprime n
      · simp only [eq_true hcn, ↓reduceIte]
        have hb1 : |(χ_q ((b : ZMod q)⁻¹)).re| ≤ 1 :=
          (ofReal_re_apply_of_quadratic hχq_quad ((b : ZMod q)⁻¹)).2
        have hn1 : |(χ_q (n : ZMod q)).re| ≤ 1 :=
          (ofReal_re_apply_of_quadratic hχq_quad (n : ZMod q)).2
        have hprod1 : |(χ_q ((b : ZMod q)⁻¹)).re * (χ_q (n : ZMod q)).re| ≤ 1 := by
          rw [abs_mul]
          calc
            |(χ_q ((b : ZMod q)⁻¹)).re| * |(χ_q (n : ZMod q)).re|
                ≤ 1 * 1 := mul_le_mul hb1 hn1 (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        rcases abs_le.mp hprod1 with ⟨hlo, hhi⟩
        have hcomb :
            oddVonMangoldt n +
                (χ_q ((b : ZMod q)⁻¹)).re * (oddVonMangoldt n * (χ_q (n : ZMod q)).re) =
              (1 + (χ_q ((b : ZMod q)⁻¹)).re * (χ_q (n : ZMod q)).re) * oddVonMangoldt n := by
          ring
        change 0 ≤ (1 / (q.totient : ℝ)) *
            (oddVonMangoldt n +
              (χ_q ((b : ZMod q)⁻¹)).re * (oddVonMangoldt n * (χ_q (n : ZMod q)).re)) ∧
          (1 / (q.totient : ℝ)) *
            (oddVonMangoldt n +
              (χ_q ((b : ZMod q)⁻¹)).re * (oddVonMangoldt n * (χ_q (n : ZMod q)).re)) ≤
            (2 / (q.totient : ℝ)) * oddVonMangoldt n
        rw [hcomb]
        refine ⟨mul_nonneg (by positivity) (mul_nonneg (by linarith) (hΛ_nn n)), ?_⟩
        have h2 : (2 / (q.totient : ℝ)) * oddVonMangoldt n =
            (1 / (q.totient : ℝ)) * (2 * oddVonMangoldt n) := by ring
        rw [h2]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (by linarith) (hΛ_nn n)) (by positivity)
      · simp only [eq_false hcn, ↓reduceIte, zero_add]
        have hnu : ¬ IsUnit (n : ZMod q) :=
          fun hu => hcn ((ZMod.isUnit_iff_coprime n q).mp hu).symm
        have h0 : (DirichletCharacter.changeLevel hdvd χ_exc (n : ZMod q)).re = 0 := by
          rw [MulChar.map_nonunit _ hnu, Complex.zero_re]
        rw [h0, mul_zero, mul_zero, mul_zero]
        exact ⟨le_rfl, mul_nonneg (by positivity) (hΛ_nn n)⟩
    · simp only [hdvd, ↓reduceDIte, add_zero]
      by_cases hcn : q.Coprime n
      · simp only [eq_true hcn, ↓reduceIte]
        refine ⟨mul_nonneg (by positivity) (hΛ_nn n), ?_⟩
        have h12 : (1 / (q.totient : ℝ)) ≤ 2 / (q.totient : ℝ) :=
          div_le_div_of_nonneg_right (by norm_num) htot_pos.le
        exact mul_le_mul_of_nonneg_right h12 (hΛ_nn n)
      · simp only [eq_false hcn, ↓reduceIte, mul_zero]
        exact ⟨le_rfl, mul_nonneg (by positivity) (hΛ_nn n)⟩
  -- Monotonicity and increment bound on `G`.
  have hG_mono : ∀ {u₁ u₂ : ℕ}, u₁ ≤ u₂ → G u₁ ≤ G u₂ := fun hle =>
    sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hle) fun n _ _ => (hw_bounds n).1
  have hG_inc : ∀ {u₁ u₂ : ℕ}, u₁ ≤ u₂ → u₂ ≤ X + H →
      G u₂ - G u₁ ≤ 2 * (((u₂ - u₁ : ℕ) : ℝ) + 2 * E₁) / (q.totient : ℝ) := by
    intro u₁ u₂ h12 hu₂
    have hpart : Icc 1 u₂ = Icc 1 u₁ ∪ Icc (u₁ + 1) u₂ := by
      ext n; simp only [mem_Icc, mem_union]; omega
    have hdisj : Disjoint (Icc 1 u₁) (Icc (u₁ + 1) u₂) := by
      rw [disjoint_left]; intro n hn1 hn2; simp only [mem_Icc] at hn1 hn2; omega
    have hG_diff : G u₂ - G u₁ = ∑ n ∈ Icc (u₁ + 1) u₂, w_mod n := by
      dsimp only [G]; rw [hpart, sum_union hdisj]; ring
    have hAP_diff :
        oddPrimeCountAP u₂ 1 0 - oddPrimeCountAP u₁ 1 0 =
          ∑ n ∈ Icc (u₁ + 1) u₂, oddVonMangoldt n := by
      unfold oddPrimeCountAP
      have hf1 : (Icc 1 u₂).filter (fun n => n % 1 = 0) = Icc 1 u₂ := by
        ext n; simp [Nat.mod_one]
      have hf2 : (Icc 1 u₁).filter (fun n => n % 1 = 0) = Icc 1 u₁ := by
        ext n; simp [Nat.mod_one]
      rw [hf1, hf2, hpart, sum_union hdisj]; ring
    have hsum_le :
        ∑ n ∈ Icc (u₁ + 1) u₂, w_mod n ≤
          (2 / (q.totient : ℝ)) * (oddPrimeCountAP u₂ 1 0 - oddPrimeCountAP u₁ 1 0) := by
      rw [hAP_diff, mul_sum]
      exact sum_le_sum fun n _ => (hw_bounds n).2
    have he₂ := (abs_le.mp (hPNT₀ u₂ hu₂)).2
    have he₁ := (abs_le.mp (hPNT₀ u₁ (h12.trans hu₂))).1
    have hsub_cast : ((u₂ - u₁ : ℕ) : ℝ) = (u₂ : ℝ) - (u₁ : ℝ) := Nat.cast_sub h12
    have hap_inc : oddPrimeCountAP u₂ 1 0 - oddPrimeCountAP u₁ 1 0 ≤
        ((u₂ - u₁ : ℕ) : ℝ) + 2 * E₁ := by
      rw [hsub_cast]; linarith
    calc
      G u₂ - G u₁ = ∑ n ∈ Icc (u₁ + 1) u₂, w_mod n := hG_diff
      _ ≤ (2 / (q.totient : ℝ)) * (oddPrimeCountAP u₂ 1 0 - oddPrimeCountAP u₁ 1 0) := hsum_le
      _ ≤ (2 / (q.totient : ℝ)) * (((u₂ - u₁ : ℕ) : ℝ) + 2 * E₁) :=
            mul_le_mul_of_nonneg_left hap_inc (by positivity)
      _ = 2 * (((u₂ - u₁ : ℕ) : ℝ) + 2 * E₁) / (q.totient : ℝ) := by ring
  have hAP_mono : ∀ {u₁ u₂ : ℕ}, u₁ ≤ u₂ → oddPrimeCountAP u₁ q b ≤ oddPrimeCountAP u₂ q b := by
    intro u₁ u₂ hle
    unfold oddPrimeCountAP
    exact sum_le_sum_of_subset_of_nonneg
      (filter_subset_filter _ (Icc_subset_Icc_right hle)) fun n _ _ => hΛ_nn n
  intro t ht
  rcases mem_Icc.mp ht with ⟨ht1, htX1⟩
  -- 1. Upper bound via `Y₂ = t + H + 1` and `Y₁ = t + 1`.
  have hup : nonExceptionalOddAPDiscrepancy t q b χ_exc ≤
      2 * E_ces_ne / (H : ℝ) + 2 * ((H : ℝ) + 2 * E₁) / (q.totient : ℝ) := by
    have hces_diff :
        cesaroNonExceptionalOddAPDiscrepancy (t + H + 1) q b χ_exc -
          cesaroNonExceptionalOddAPDiscrepancy (t + 1) q b χ_exc =
          ∑ u ∈ Icc (t + 1) (t + H), nonExceptionalOddAPDiscrepancy u q b χ_exc := by
      unfold cesaroNonExceptionalOddAPDiscrepancy
      have hs1 : t + H + 1 - 1 = t + H := by omega
      have hs2 : t + 1 - 1 = t := by omega
      rw [hs1, hs2]
      have hpart : Icc 1 (t + H) = Icc 1 t ∪ Icc (t + 1) (t + H) := by
        ext u; simp only [mem_Icc, mem_union]; omega
      have hdisj : Disjoint (Icc 1 t) (Icc (t + 1) (t + H)) := by
        rw [disjoint_left]; intro u hu1 hu2; simp only [mem_Icc] at hu1 hu2; omega
      rw [hpart, sum_union hdisj]; ring
    have hY2_hi := (abs_le.mp (hces_ne (t + H + 1) (mem_Icc.mpr ⟨by omega, by omega⟩))).2
    have hY1_lo := (abs_le.mp (hces_ne (t + 1) (mem_Icc.mpr ⟨by omega, by omega⟩))).1
    have hG_step := hG_inc (by omega : t ≤ t + H) (by omega : t + H ≤ X + H)
    have htsub : t + H - t = H := by omega
    rw [htsub] at hG_step
    have hpt_u : ∀ u ∈ Icc (t + 1) (t + H),
        nonExceptionalOddAPDiscrepancy t q b χ_exc -
            2 * ((H : ℝ) + 2 * E₁) / (q.totient : ℝ) ≤
          nonExceptionalOddAPDiscrepancy u q b χ_exc := by
      intro u hu
      rcases mem_Icc.mp hu with ⟨hut1, hutH⟩
      rw [hD_eq t, hD_eq u]
      have hap := hAP_mono (by omega : t ≤ u)
      have hgm := hG_mono hutH
      linarith
    have hcard : (Icc (t + 1) (t + H)).card = H := by rw [Nat.card_Icc]; omega
    have hsum_ge :
        (H : ℝ) *
            (nonExceptionalOddAPDiscrepancy t q b χ_exc -
              2 * ((H : ℝ) + 2 * E₁) / (q.totient : ℝ)) ≤
          ∑ u ∈ Icc (t + 1) (t + H), nonExceptionalOddAPDiscrepancy u q b χ_exc := by
      calc
        (H : ℝ) *
            (nonExceptionalOddAPDiscrepancy t q b χ_exc -
              2 * ((H : ℝ) + 2 * E₁) / (q.totient : ℝ))
            = ∑ _u ∈ Icc (t + 1) (t + H),
                (nonExceptionalOddAPDiscrepancy t q b χ_exc -
                  2 * ((H : ℝ) + 2 * E₁) / (q.totient : ℝ)) := by
              rw [sum_const, hcard, nsmul_eq_mul]
        _ ≤ ∑ u ∈ Icc (t + 1) (t + H), nonExceptionalOddAPDiscrepancy u q b χ_exc :=
              sum_le_sum hpt_u
    have hmul_le :
        (nonExceptionalOddAPDiscrepancy t q b χ_exc -
            2 * ((H : ℝ) + 2 * E₁) / (q.totient : ℝ)) * (H : ℝ) ≤
          2 * E_ces_ne := by
      linarith
    have hdiv := (le_div_iff₀ hHR_pos).mpr hmul_le
    linarith
  -- 2. Lower bound: split on `t < H` vs `H ≤ t`.
  have hlo :
      -(2 * E_ces_ne / (H : ℝ) + 2 * ((H : ℝ) + 2 * E₁) / (q.totient : ℝ)) ≤
        nonExceptionalOddAPDiscrepancy t q b χ_exc := by
    by_cases htH : t < H
    · rw [hD_eq t]
      have hap_nn : 0 ≤ oddPrimeCountAP t q b := by
        unfold oddPrimeCountAP; exact sum_nonneg fun n _ => hΛ_nn n
      have hG0 : G 0 = 0 := by dsimp [G]; simp
      have hGt := hG_inc (Nat.zero_le t) (by omega : t ≤ X + H)
      rw [hG0, sub_zero, Nat.sub_zero] at hGt
      have ht_le_H : 2 * ((t : ℝ) + 2 * E₁) / (q.totient : ℝ) ≤
          2 * ((H : ℝ) + 2 * E₁) / (q.totient : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ htot_pos.le
        have : (t : ℝ) ≤ (H : ℝ) := Nat.cast_le.mpr htH.le
        linarith
      have h2E_nn : 0 ≤ 2 * E_ces_ne / (H : ℝ) := div_nonneg (by linarith) hHR_pos.le
      linarith
    · push Not at htH
      have hces_diff :
          cesaroNonExceptionalOddAPDiscrepancy (t + 1) q b χ_exc -
            cesaroNonExceptionalOddAPDiscrepancy (t + 1 - H) q b χ_exc =
            ∑ u ∈ Icc (t + 1 - H) t, nonExceptionalOddAPDiscrepancy u q b χ_exc := by
        unfold cesaroNonExceptionalOddAPDiscrepancy
        have hs1 : t + 1 - 1 = t := by omega
        have hs0 : t + 1 - H - 1 = t - H := by omega
        rw [hs1, hs0]
        have hpart : Icc 1 t = Icc 1 (t - H) ∪ Icc (t + 1 - H) t := by
          ext u; simp only [mem_Icc, mem_union]; omega
        have hdisj : Disjoint (Icc 1 (t - H)) (Icc (t + 1 - H) t) := by
          rw [disjoint_left]; intro u hu1 hu2; simp only [mem_Icc] at hu1 hu2; omega
        rw [hpart, sum_union hdisj]; ring
      have hY1_lo := (abs_le.mp (hces_ne (t + 1) (mem_Icc.mpr ⟨by omega, by omega⟩))).1
      have hY0_hi := (abs_le.mp (hces_ne (t + 1 - H) (mem_Icc.mpr ⟨by omega, by omega⟩))).2
      have hG_step := hG_inc (by omega : t - H ≤ t) (by omega : t ≤ X + H)
      have htsub : t - (t - H) = H := by omega
      rw [htsub] at hG_step
      have hpt_u : ∀ u ∈ Icc (t + 1 - H) t,
          nonExceptionalOddAPDiscrepancy u q b χ_exc ≤
            nonExceptionalOddAPDiscrepancy t q b χ_exc +
              2 * ((H : ℝ) + 2 * E₁) / (q.totient : ℝ) := by
        intro u hu
        rcases mem_Icc.mp hu with ⟨hu0, hut⟩
        rw [hD_eq u, hD_eq t]
        have hap := hAP_mono hut
        have hgm := hG_mono (by omega : t - H ≤ u)
        linarith
      have hcard : (Icc (t + 1 - H) t).card = H := by rw [Nat.card_Icc]; omega
      have hsum_le :
          ∑ u ∈ Icc (t + 1 - H) t, nonExceptionalOddAPDiscrepancy u q b χ_exc ≤
            (H : ℝ) *
              (nonExceptionalOddAPDiscrepancy t q b χ_exc +
                2 * ((H : ℝ) + 2 * E₁) / (q.totient : ℝ)) := by
        calc
          ∑ u ∈ Icc (t + 1 - H) t, nonExceptionalOddAPDiscrepancy u q b χ_exc
              ≤ ∑ _u ∈ Icc (t + 1 - H) t,
                  (nonExceptionalOddAPDiscrepancy t q b χ_exc +
                    2 * ((H : ℝ) + 2 * E₁) / (q.totient : ℝ)) :=
                sum_le_sum hpt_u
          _ = (H : ℝ) *
                (nonExceptionalOddAPDiscrepancy t q b χ_exc +
                  2 * ((H : ℝ) + 2 * E₁) / (q.totient : ℝ)) := by
                rw [sum_const, hcard, nsmul_eq_mul]
      have hmul_ge :
          -(2 * E_ces_ne) ≤
            (nonExceptionalOddAPDiscrepancy t q b χ_exc +
              2 * ((H : ℝ) + 2 * E₁) / (q.totient : ℝ)) * (H : ℝ) := by
        linarith
      have hdiv := (div_le_iff₀ hHR_pos).mpr hmul_ge
      have hneg_div : (-(2 * E_ces_ne)) / (H : ℝ) = -(2 * E_ces_ne / (H : ℝ)) :=
        neg_div _ _
      linarith
  exact abs_le.mpr ⟨hlo, hup⟩

/-- **End-to-End Full-`Λ` Mellin-to-Pointwise Non-Exceptional Odd-AP Bridge**:
reduces `|nonExceptionalOddAPDiscrepancy t q b χ_exc|` across `t ∈ Icc 1 (X - 1)` directly to:
1. the principal ($q = 1$) full-`Λ` Cesàro error `|cesaroFullPsi Y - (Y - 1) Y / 2| ≤ E_ces₁` across
   `Y ∈ Icc 1 (X + 2 * H + 1)` (governed by `-ζ'(s)/ζ(s)`, with no real quadratic zero), and
2. the non-exceptional full-`Λ` Cesàro character sums
   `(1 / φ(q)) ∑_{χ ∉ {1, changeLevel hdvd χ_exc}} ‖cesaroTwistedFullPsi Y χ‖ ≤ E_ces_char`
   across `Y ∈ Icc 1 (X + H)` (governed by `-L'(s, χ)/L(s, χ)` outside the retained character
   `χ_exc`). -/
theorem abs_nonExceptionalOddAPDiscrepancy_le_of_cesaroFullPsi {X H q b r : ℕ}
    [NeZero q] [NeZero r] (hb_lt : b < q) (hcop_b : q.Coprime b) (hH : 1 ≤ H)
    {χ_exc : DirichletCharacter ℂ r} (hχ_ne : χ_exc ≠ 1) (hquad : χ_exc ^ 2 = 1)
    {E_ces₁ E_ces_char : ℝ} (hE₁_nn : 0 ≤ E_ces₁) (hE_ch_nn : 0 ≤ E_ces_char)
    (hces₁ : ∀ Y ∈ Icc 1 (X + 2 * H + 1),
      |cesaroFullPsi Y - ((Y - 1 : ℕ) : ℝ) * (Y : ℝ) / 2| ≤ E_ces₁)
    (hces_char : ∀ Y ∈ Icc 1 (X + H),
      (1 / (q.totient : ℝ)) *
        (∑ χ ∈ (Finset.univ.erase (1 : DirichletCharacter ℂ q)).erase
            (if hdvd : r ∣ q then DirichletCharacter.changeLevel hdvd χ_exc else 1),
          ‖cesaroTwistedFullPsi Y χ‖) ≤ E_ces_char) :
    let R₂ : ℝ := ((X + 2 * H + 1 : ℕ) : ℝ) * (Nat.log 2 (X + 2 * H + 1) : ℝ) * Real.log 2
    let E₁ : ℝ := 2 * (E_ces₁ + R₂) / (H : ℝ) + (H : ℝ)
    let E_ces_ne : ℝ := E_ces_char + R₂
    ∀ t ∈ Icc 1 (X - 1),
      |nonExceptionalOddAPDiscrepancy t q b χ_exc| ≤
        2 * E_ces_ne / (H : ℝ) + 2 * ((H : ℝ) + 2 * E₁) / (q.totient : ℝ) := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  intro R₂ E₁ E_ces_ne
  have hHR_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hR₂_nn : 0 ≤ R₂ :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Real.log_nonneg (by norm_num))
  have hY_log_le : ∀ Y ≤ X + 2 * H + 1,
      (Y : ℝ) * (Nat.log 2 (Y - 1) : ℝ) * Real.log 2 ≤ R₂ := by
    intro Y hY
    dsimp only [R₂]
    have h1 : (Y : ℝ) ≤ ((X + 2 * H + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hY
    have h2 : (Nat.log 2 (Y - 1) : ℝ) ≤ (Nat.log 2 (X + 2 * H + 1) : ℝ) :=
      Nat.cast_le.mpr (Nat.log_mono_right ((Nat.sub_le Y 1).trans hY))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul h1 h2 (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Real.log_nonneg (by norm_num))
  have hPNT₁_all : ∀ u ∈ Icc 1 (X + H), |oddPrimeCountAP u 1 0 - (u : ℝ)| ≤ E₁ := by
    have hces_one : ∀ Y ∈ Icc 1 ((X + H + 1) + H),
        |cesaroOddPrimeCountAP Y 1 0 -
          ((Y - 1 : ℕ) : ℝ) * (Y : ℝ) / (2 * ((1 : ℕ).totient : ℝ))| ≤ E_ces₁ + R₂ := by
      intro Y hY
      have hY_le : Y ≤ X + 2 * H + 1 := by
        have := (mem_Icc.mp hY).2; omega
      have hY_I : Y ∈ Icc 1 (X + 2 * H + 1) := mem_Icc.mpr ⟨(mem_Icc.mp hY).1, hY_le⟩
      have htot1 : ((1 : ℕ).totient : ℝ) = 1 := by simp
      rw [htot1, mul_one]
      exact (abs_cesaroOddPrimeCountAP_one_sub_fullPsi_le Y).trans
        (add_le_add (hces₁ Y hY_I) (hY_log_le Y hY_le))
    have hraw := abs_oddPrimeCountAP_sub_div_le_of_cesaro
      (X := X + H + 1) (H := H) (q := 1) (b := 0)
      le_rfl hH (add_nonneg hE₁_nn hR₂_nn) hces_one
    intro u hu
    have hu' : u ∈ Icc 1 (X + H + 1 - 1) := by simpa using hu
    have htot1 : ((1 : ℕ).totient : ℝ) = 1 := by simp
    simpa [htot1, E₁] using hraw u hu'
  have hces_ne_all : ∀ Y ∈ Icc 1 (X + H),
      |cesaroNonExceptionalOddAPDiscrepancy Y q b χ_exc| ≤ E_ces_ne := by
    intro Y hY
    have hY_le : Y ≤ X + 2 * H + 1 := by
      have := (mem_Icc.mp hY).2; omega
    exact (abs_cesaroNonExceptionalOddAPDiscrepancy_le_fullPsi hb_lt hcop_b hχ_ne hquad Y).trans
      (add_le_add (hces_char Y hY) (hY_log_le Y hY_le))
  exact abs_nonExceptionalOddAPDiscrepancy_le_of_cesaro hq hH hquad
    (by dsimp [E₁]; positivity) (add_nonneg hE_ch_nn hR₂_nn) hPNT₁_all hces_ne_all

end TruthMines.GoldbachConjecture

end
