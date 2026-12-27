import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.LocalEulerMass
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

noncomputable section
namespace Projection.Polar
variable {K : Type*} [Field K]

/-- Expectation after clipping an infinite geometric variable at level j. -/
def clipped (x : K) (a : ℕ → K) (j : ℕ) :=
  (1-x) * (∑ n ∈ Finset.range j, x^n*a n) + x^j*a j

/-- Extending the finite sum does not change any test which only sees this clip. -/
theorem stable (x : K) (a : ℕ → K) {j : ℕ} (h : ∀ n ≥ j, a n = a j)
    (k : ℕ) : clipped x a (j+k) = clipped x a j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← ih, ← Nat.add_assoc]
    unfold clipped
    rw [Finset.sum_range_succ, h _ (by omega : j ≤ j+k+1),
      h _ (by omega : j ≤ j+k), pow_succ]
    ring

def scalar (k m : ℕ) : K := (-1:K)^(k-1)*k*(m.choose k:K)

def omitDenom (k m : ℕ) : K :=
  ∏ i ∈ Finset.range m, if i = k then (1:K) else (i:K)-k

theorem factorialProd (n : ℕ) :
    ∏ i ∈ Finset.range n, ((i:K)+1) = (n.factorial:K) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ]; push_cast; ring

theorem omitDenom_eval (k n : ℕ) :
    omitDenom k (k+1+n) = (-1:K)^k*k.factorial*n.factorial := by
  unfold omitDenom
  rw [Finset.prod_range_add, Finset.prod_range_succ, ite_eq_left rfl, mul_one]
  have h₁ : (∏ i ∈ Finset.range k, if i = k then (1:K) else (i:K)-k) =
      (-1:K)^k * k.factorial := by
    rw [← factorialProd, ← Finset.prod_range_reflect (fun i ↦ (i:K)+1) k]
    have hh : (-1:K)^k = ∏ _i ∈ Finset.range k, (-1:K) := by simp
    rw [hh, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have h := Finset.mem_range.mp hi
    rw [ite_eq_right h.ne, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [h₁, ← factorialProd (K := K) n]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [ite_eq_right (by omega)]
  push_cast
  ring

theorem residue (k n : ℕ) :
    scalar (k+1) (k+1+n) * (omitDenom k (k+1+n):K) =
      ∏ i ∈ Finset.range (k+1+n), ((i:K)+1) := by
  rw [omitDenom_eval, factorialProd]
  have h := Nat.choose_mul_factorial_mul_factorial (by omega : k+1 ≤ k+1+n)
  rw [Nat.add_sub_cancel_left, Nat.factorial_succ k] at h
  unfold scalar
  rw [Nat.add_sub_cancel, ← h]
  push_cast
  have hp : (-1:K)^k * (-1)^k = 1 := by rw [← mul_pow]; simp
  linear_combination (↑((k+1+n).choose (k+1)) * (k+1:K) * k.factorial * n.factorial) * hp

end Projection.Polar
