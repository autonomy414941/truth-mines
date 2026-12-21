module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Tactic.LinearCombination
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public noncomputable section

namespace TruthMines.PolynomialPegs
open Polynomial
open scoped ComplexConjugate
variable {d : ℕ}

/-- Real leading coefficient, then the lower coefficients in increasing order. -/
abbrev Frame (d : ℕ) := ℝ × (Fin d → ℂ)

def sample (z : ℂ) : Frame d →ₗ[ℝ] ℂ where
  toFun u := u.1 + ∑ j : Fin d, u.2 j * (conj z)^(d-j.val)
  map_add' u v := by
    simp [add_mul, Finset.sum_add_distrib, add_add_add_comm]
  map_smul' a u := by
    simp [Complex.real_smul, Finset.mul_sum, mul_assoc]

def radial (z : ℂ) : Frame d →ₗ[ℝ] ℝ :=
  (2 : ℝ) • (Complex.reLm.comp (sample z))

theorem radial_eq (u : Frame d) (z : ℂ) : radial z u = 2 * (sample z u).re := rfl

def low (u : Frame d) : ℂ[X] :=
  C (u.1 : ℂ) * X^d + ∑ j : Fin d, C (u.2 j) * X^j.val

def high (u : Frame d) : ℂ[X] :=
  C (u.1 : ℂ) + ∑ j : Fin d, C (conj (u.2 j)) * X^(d-j.val)

def clearPol (u : Frame d) : ℂ[X] := low u + X^d * high u

theorem low_bound (u : Frame d) : (low u).natDegree ≤ d := by
  apply natDegree_add_le_of_degree_le
  · exact (natDegree_C_mul_le _ _).trans (by simp)
  · apply natDegree_sum_le_of_forall_le
    exact fun j _ => (natDegree_C_mul_le _ _).trans (by simp)

theorem high_bound (u : Frame d) : (high u).natDegree ≤ d := by
  apply natDegree_add_le_of_degree_le
  · simp
  · apply natDegree_sum_le_of_forall_le
    exact fun j _ => (natDegree_C_mul_le _ _).trans (by simp)

theorem clear_bound (u : Frame d) : (clearPol u).natDegree ≤ 2*d := by
  apply natDegree_add_le_of_degree_le
  · exact (low_bound _).trans (by omega)
  · exact natDegree_mul_le.trans (by rw [natDegree_X_pow]; have := high_bound u; omega)

theorem low_top (u : Frame d) : (low u).coeff d = (u.1 : ℂ) := by
  simp [low, finsetSum_coeff, fun j : Fin d => j.isLt.ne']

theorem clear_inj (u : Frame d) (he : clearPol u = 0) : u = 0 := by
  have huv (j : Fin d) : u.2 j = 0 := by
    have hh := congrArg (fun P : ℂ[X] => P.coeff j.val) he
    simpa [clearPol, low, coeff_X_pow_mul', coeff_C_mul_X_pow,
      finsetSum_coeff, j.isLt.ne, not_le.mpr j.isLt, Fin.val_inj] using hh
  have ht := congrArg (fun P : ℂ[X] => P.coeff d) he
  simp [clearPol, low_top, high, huv] at ht
  exact Prod.ext (by simpa using ht) (funext huv)

theorem low_eval (u : Frame d) {z : ℂ} (hz : ‖z‖ = 1) :
    (low u).eval z = z^d * sample z u := by
  have hpow (j : Fin d) : z^d * conj z ^ (d-j.val) = z^j.val := by
    have he : z * conj z = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]; norm_num
    calc
      _ = (z^j.val * z^(d-j.val)) * conj z ^ (d-j.val) := by rw [pow_mul_pow_sub z j.isLt.le]
      _ = z^j.val := by rw [mul_assoc, ← mul_pow, he, one_pow, mul_one]
  change _ = z^d * ((u.1 : ℂ) + ∑ j : Fin d, u.2 j * (conj z)^(d-j.val))
  simp only [low, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_finsetSum,
    mul_add, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun j _ => by rw [mul_left_comm (z^d), hpow]

theorem high_eval (u : Frame d) (z : ℂ) : (high u).eval z = conj (sample z u) := by
  change _ = conj ((u.1 : ℂ) + ∑ j : Fin d, u.2 j * (conj z)^(d-j.val))
  simp [high, eval_finsetSum]

theorem clear_eval (u : Frame d) {z : ℂ} (hz : ‖z‖ = 1) :
    (clearPol u).eval z = z^d * (radial z u : ℂ) := by
  rw [clearPol, eval_add, low_eval u hz, eval_mul, eval_pow, eval_X, high_eval,
    ← mul_add, Complex.add_conj, radial_eq]

end TruthMines.PolynomialPegs
