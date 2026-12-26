module

public import TruthMines.Results.SphericalPoints.Slice

/-!
# Chain rule for the binary change of coordinates
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace SphericalPoints

variable {R : Type*} [CommRing R]

private lemma line_pow_deriv (x y : R) (n : ℕ) :
    line x y * derivative (line x y^n) = (n : R[X])*C y*line x y^n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_pow, derivative_line, map_natCast, Nat.add_sub_cancel, pow_succ]
    ring

private lemma det_line (u v : R × R) :
    C (det u v) = line u.1 v.1*C v.2-line u.2 v.2*C v.1 := by
  simp only [det, line, map_sub, map_mul]
  ring

private lemma factor_deriv (c : R) (i j : ℕ) (u v : R × R) :
    line u.1 v.1 * derivative (C c * line u.1 v.1^i * line u.2 v.2^(j+1)) =
    (i+j+1 : R[X])*C v.1*(C c * line u.1 v.1^i * line u.2 v.2^(j+1)) +
    C (det u v) * (C (c*(j+1 : R)) * line u.1 v.1^i * line u.2 v.2^j) := by
  rw [derivative_mul, derivative_C_mul, derivative_pow _ (j+1), derivative_line,
    det_line, Nat.add_sub_cancel, pow_succ, map_mul, map_add, map_one, map_natCast,
    map_natCast, Nat.cast_add, Nat.cast_one]
  linear_combination C c * (line u.2 v.2^j * line u.2 v.2) * line_pow_deriv u.1 v.1 i

theorem chain (n : ℕ) (f : R[X]) (u v : R × R) :
    line u.1 v.1 * derivative (slice (n+1) f u v) =
    (↑(n+1) : R[X])*C v.1*slice (n+1) f u v +
    C (det u v)*slice n (derivative f) u v := by
  rw [slice, sum_range_succ', slice, map_add, map_sum, mul_add, mul_add, add_right_comm,
    mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [Nat.add_sub_add_right, coeff_derivative, factor_deriv,
      ← Nat.cast_add, Nat.sub_add_cancel hi', Nat.cast_succ]
  · rw [pow_zero, mul_one, derivative_C_mul, Nat.sub_zero]
    linear_combination C (f.coeff 0) * line_pow_deriv u.1 v.1 (n+1)

theorem chain_first {n : ℕ} (hn : 1 ≤ n) (f : R[X]) (u v : R × R)
    (h : det u v = 1) :
    line u.1 v.1 * derivative (slice n f u v) =
    (n : R[X])*C v.1*slice n f u v + slice (n-1) (derivative f) u v := by
  cases n with
  | zero => omega
  | succ n => rw [chain, h, map_one, one_mul, Nat.add_sub_cancel]

theorem chain_second {n : ℕ} (hn : 2 ≤ n) (f : R[X]) (u v : R × R)
    (h : det u v = 1) :
    line u.1 v.1 ^ 2 * derivative (derivative (slice n f u v)) =
    (n : R[X])*(n-1 : R[X])*C v.1^2 * slice n f u v +
    2*(n-1 : R[X])*C v.1*slice (n-1) (derivative f) u v +
    slice (n-2) (derivative (derivative f)) u v := by
  have he := chain_first (by omega : 1 ≤ n) f u v h
  have hk := chain_first (by omega : 1 ≤ n-1) (derivative f) u v h
  have hd := congrArg (derivative (R := R)) he
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, Nat.sub_sub] at hk
  rw [derivative_mul, derivative_line, map_add, derivative_mul, derivative_mul, derivative_C,
    derivative_natCast] at hd
  linear_combination line u.1 v.1 * hd + ((n : R[X])-1)*C v.1*he + hk

end SphericalPoints
