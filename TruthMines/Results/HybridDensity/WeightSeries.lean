module

public import TruthMines.Results.HybridDensity.Weight
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.Ring.GeomSum

/-!
# The weighted Dirichlet series

The convolution identity retains all ramified primes of the given
character, including primes deleted by an imprimitive presentation.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity.LogFree

open Complex ArithmeticFunction Finset DirichletCharacter
open scoped LSeries.notation

def weightFn (h : ℝ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else (weight h n : ℂ), by simp⟩

def shiftFn (h : ℝ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else (n : ℂ) ^ (-(h:ℂ)), by simp⟩

theorem weightFn_apply (h : ℝ) {n : ℕ} (hn : n ≠ 0) :
    weightFn h n = weight h n := by simp [weightFn,hn]

theorem shiftFn_apply (h : ℝ) {n : ℕ} (hn : n ≠ 0) :
    shiftFn h n = (n : ℂ) ^ (-(h:ℂ)) := by simp [shiftFn,hn]

theorem weightFn_mult (h : ℝ) : (weightFn h).IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [weightFn],fun {m n} hm hn hc => ?_⟩
  rw [weightFn_apply _ (mul_ne_zero hm hn), weightFn_apply _ hm, weightFn_apply _ hn,
    weight_mul h hc,ofReal_mul]

theorem shiftFn_mult (h : ℝ) : (shiftFn h).IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [shiftFn], fun {m n} hm hn _ => ?_⟩
  rw [shiftFn_apply _ (mul_ne_zero hm hn), shiftFn_apply _ hm, shiftFn_apply _ hn,
    Nat.cast_mul, natCast_mul_natCast_cpow]

theorem shiftFn_prime_pow (h : ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    shiftFn h (p ^ k) = ((p:ℂ)^(-(h:ℂ))) ^ k := by
  rw [shiftFn_apply _ (pow_ne_zero _ hp.ne_zero), Nat.cast_pow,
    ← natCast_cpow_natCast_mul, cpow_nat_mul]

theorem weightFn_prime_pow (h : ℝ) {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    weightFn h (p ^ k) = 1 - (p:ℂ)^(-(h:ℂ)) := by
  have he : (p:ℂ)^(-(h:ℂ)) = (Real.exp (-(h * Real.log p)) : ℂ) := by
    rw [← ofReal_neg, ← ofReal_natCast, ← ofReal_cpow (Nat.cast_nonneg _),
      Real.rpow_def_of_pos (by exact_mod_cast hp.pos), mul_neg, mul_comm (Real.log _)]
  rw [weightFn_apply _ (pow_ne_zero _ hp.ne_zero),weight_prime_pow h hp hk,
    localWeight,ofReal_sub,ofReal_one,he]

theorem shift_weight (h : ℝ) :
    shiftFn h * weightFn h = (ArithmeticFunction.zeta : ArithmeticFunction ℂ) := by
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _ ((shiftFn_mult h).mul (weightFn_mult h))
    _ isMultiplicative_zeta.natCast).mpr
  intro p k hp
  rw [mul_apply,Nat.sum_divisorsAntidiagonal (fun m n => shiftFn h m * weightFn h n),
    Nat.sum_divisors_prime_pow hp, sum_range_succ, Nat.div_self (pow_pos hp.pos _),
    shiftFn_prime_pow h hp,(weightFn_mult h).1,mul_one]
  let a := (p:ℂ)^(-(h:ℂ))
  have he : (∑ i ∈ range k, shiftFn h (p ^ i) * weightFn h (p ^ k / p ^ i)) =
      (∑ i ∈ range k, a ^ i) * (1 - a) := by
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [Nat.pow_div hi'.le hp.pos, shiftFn_prime_pow h hp,
      weightFn_prime_pow h hp (show k-i ≠ 0 by omega)]
  rw [he, geom_sum_mul_neg]
  simp [a, hp.ne_zero]

variable {q : ℕ}

def rows (χ : DirichletCharacter ℂ q) (h : ℝ) : ℕ → ℂ :=
  (fun n : ℕ => χ n) * ⇑(weightFn h)

theorem rows_apply (χ : DirichletCharacter ℂ q) (h : ℝ) {n : ℕ} (hn : n ≠ 0) :
    rows χ h n = χ n * weight h n := by rw [rows, Pi.mul_apply, weightFn_apply h hn]

theorem rows_zero (χ : DirichletCharacter ℂ q) (h : ℝ) : rows χ h 0 = 0 := by
  simp [rows]

theorem rows_series [NeZero q] (χ : DirichletCharacter ℂ q) {h : ℝ} (hh : 0 < h)
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (rows χ h) s (LFunction χ s / LFunction χ (s + h)) := by
  have hw : 1 < (s + h).re := by simp only [add_re, ofReal_re]; linarith
  have hn : s + h ≠ 1 := by intro he; rw [he,one_re] at hw; linarith
  have hne := LFunction_ne_zero_of_one_le_re χ (Or.inr hn) hw.le
  have hrow : LSeriesSummable (rows χ h) s := by
    refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n hn => ?_) hs
    rw [rows_apply _ _ hn, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (weight_pos hh n)]
    exact (mul_le_of_le_one_right (norm_nonneg _) (weight_le_one hh n)).trans (χ.norm_le_one _)
  let f : ℕ → ℂ := (fun n : ℕ => χ n) * ⇑(shiftFn h)
  have hshift : LSeriesHasSum f s (LFunction χ (s+h)) := by
    have ht (n : ℕ) : LSeries.term f s n = LSeries.term (fun n : ℕ => χ n) (s+h) n := by
      rcases eq_or_ne n 0 with rfl | hz
      · simp
      rw [LSeries.term_of_ne_zero hz, LSeries.term_of_ne_zero hz, cpow_add _ _ (by exact_mod_cast hz)]
      simp only [f, Pi.mul_apply, shiftFn_apply h hz, cpow_neg, div_eq_mul_inv, mul_inv_rev]
      ring
    change HasSum (LSeries.term f s) _
    rw [funext ht,LFunction_eq_LSeries χ hw]
    exact (χ.LSeriesSummable_of_one_lt_re hw).LSeriesHasSum
  have he := (hshift.convolution hrow.LSeriesHasSum).LSeries_eq
  have hm : LSeriesHasSum (f ⍟ rows χ h) s (LFunction χ s) := by
    rw [show f = (fun n : ℕ => χ n) * ⇑(shiftFn h) from rfl, rows, mul_convolution_distrib,
      ArithmeticFunction.coe_mul, shift_weight,
      LSeriesHasSum_congr (g := fun n : ℕ => χ n) s _ (fun {n} hn => by simp [hn]),
      LFunction_eq_LSeries χ hs]
    exact (χ.LSeriesSummable_of_one_lt_re hs).LSeriesHasSum
  have hprod := he.symm.trans hm.LSeries_eq
  have hdiv : LSeries (rows χ h) s = LFunction χ s / LFunction χ (s+h) :=
    (eq_div_iff hne).mpr ((mul_comm _ _).trans hprod)
  rw [← hdiv]
  exact hrow.LSeriesHasSum

end TruthMines.Results.HybridDensity.LogFree
