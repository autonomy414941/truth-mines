module

public import TruthMines.Results.GaussianPeriods.Statement
public import TruthMines.Results.DeligneEulerSums.Distribution
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Real coordinates in depth one

Splitting the summation at i into even and odd arguments gives an
alternating sum and the Dirichlet beta series. The even zeta and odd
beta terms are rational multiples of powers of π.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.GaussianPeriods

open TruthMines.Results.DeligneEulerSums
open Filter Topology Finset

/-- The Dirichlet series of the real primitive character modulo four. -/


theorem beta_series {k : ℕ} (hk : 2 ≤ k) :
    HasSum (fun n : ℕ => (-1 : ℝ)^n / (2*n+1)^k) (beta k) := by
  apply Summable.hasSum
  apply Summable.of_norm
  have h := (Real.summable_one_div_nat_pow.mpr (show 1 < k from hk)).comp_injective
    (i := fun n : ℕ => 2*n+1) (by intro i j e; dsimp at e; omega)
  have pos (j : ℕ) : |2 * (j:ℝ) + 1| = 2 * (j:ℝ) + 1 := abs_of_nonneg (by positivity)
  simpa [Function.comp_def, norm_div, norm_pow, pos] using h

theorem partial_pair (k N : ℕ) :
    partialLi Complex.I [k] (2*N) =
      partialLi (-1) [k] N / 2^k + Complex.I * ∑ n ∈ range N, (-1:ℂ)^n / (2*n+1)^k := by
  induction N with
  | zero => simp [partialLi]
  | succ N ih =>
    rw [Nat.mul_succ]
    have pair : partialLi Complex.I [k] (2*N+2) =
        partialLi Complex.I [k] (2*N) + Complex.I^(2*N+1) / ((2*N:ℂ)+1)^k +
        Complex.I^(2*N+2) / ((2*N:ℂ)+2)^k := by
      rw [partialLi, partialLi, sum_range_succ, sum_range_succ]
      simp only [harmonic, mul_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      congr 3
      ring
    have last : partialLi (-1) [k] (N+1) =
        partialLi (-1) [k] N + (-1:ℂ)^(N+1) / ((N:ℂ)+1)^k := by
      rw [partialLi, partialLi, sum_range_succ, harmonic, mul_one]
    rw [pair, last, ih, sum_range_succ, pow_add Complex.I _ 2, pow_succ Complex.I,
      pow_mul, Complex.I_sq, show (2*N:ℂ)+2 = 2 * (N+1:ℂ) by ring, mul_pow, pow_succ]
    ring

theorem single_at_i {k : ℕ} (hk : 2 ≤ k) :
    multipleLi Complex.I [k] = euler [k] / 2^k + Complex.I * (beta k:ℂ) := by
  have hp : Positive [k] := by simp [Positive]; omega
  have hm : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id
  have hne : Complex.I ≠ 1 := by
    intro h
    have := Complex.I_sq
    rw [h] at this
    norm_num at this
  have h := (tendsto_multipleLi hp (by simp) hne).comp hm
  have hb := Complex.hasSum_ofReal.mpr (beta_series hk)
  simp only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_ofNat, Complex.ofReal_natCast] at hb
  exact tendsto_nhds_unique_of_eventuallyEq h
    (((tendsto_euler hp).div_const _).add (hb.tendsto_sum_nat.const_mul _))
    (Eventually.of_forall (partial_pair k))

theorem beta_odd {m : ℕ} (hm : m ≠ 0) :
    beta (2*m+1) =
      (-1:ℝ)^(m+1) * (2 * Real.pi)^(2*m+1) / 2 / (2*m+1).factorial *
      ((Polynomial.bernoulli (2*m+1)).eval (1/4) : ℚ) := by
  let f (n : ℕ) := (1:ℝ) / (n:ℝ)^(2*m+1) * Real.sin (2 * Real.pi * n * (1/4))
  have even : HasSum (fun j => f (2*j)) 0 := by
    have he (j : ℕ) : f (2*j) = 0 := by
      simp only [f, Nat.cast_mul, Nat.cast_ofNat]
      rw [show (2 * Real.pi * (2 * j) * (1/4)) = j * Real.pi by ring,
        Real.sin_nat_mul_pi, mul_zero]
    simp_rw [he]
    exact hasSum_zero
  have odd : HasSum (fun j => f (2*j+1)) (beta (2*m+1)) := by
    have ho (j : ℕ) : f (2*j+1) = (-1:ℝ)^j / (2*j+1)^(2*m+1) := by
      simp only [f, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
      rw [show (2 * Real.pi * (2 * j + 1) * (1/4)) = Real.pi/2 + j * Real.pi by ring,
        Real.sin_add_nat_mul_pi, Real.sin_pi_div_two]
      ring
    simp_rw [ho]
    exact beta_series (by omega)
  have h := HasSum.even_add_odd (f := f) even odd
  rw [zero_add] at h
  have e := h.unique (hasSum_one_div_nat_pow_mul_sin hm
    (show (1/4:ℝ) ∈ Set.Icc (0:ℝ) 1 by constructor <;> norm_num))
  rw [show (1/4:ℝ) = (algebraMap ℚ ℝ) (1/4:ℚ) by simp, Polynomial.eval_map,
    Polynomial.eval₂_at_apply] at e
  exact e

end TruthMines.Results.GaussianPeriods
