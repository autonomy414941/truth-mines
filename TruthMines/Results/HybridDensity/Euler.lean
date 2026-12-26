module

public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.Divisors

/-!
# Coefficient majorants without Ramanujan

If the reciprocal local factor has degree at most d, its coefficients
are dominated by the d-fold Dirichlet convolution of the absolute original
coefficients. This argument only uses the reciprocal identity and the
support condition, even at the ramified primes.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity

open Finset ArithmeticFunction

def absolute (a : ArithmeticFunction ℂ) : ArithmeticFunction ℝ :=
  ⟨fun n => ‖a n‖, by simp⟩

@[simp] theorem absolute_apply (a : ArithmeticFunction ℂ) (n : ℕ) :
    absolute a n = ‖a n‖ := rfl

theorem mult_absolute {a : ArithmeticFunction ℂ} (ha : a.IsMultiplicative) :
    (absolute a).IsMultiplicative := by
  refine ⟨by simp [ha.1], fun {m n} h => ?_⟩
  simp only [absolute_apply, ha.2 h, norm_mul]

theorem absolute_pow_nonneg (a : ArithmeticFunction ℂ) (d n : ℕ) :
    0 ≤ (absolute a ^ d) n := by
  induction d generalizing n with
  | zero =>
    rw [pow_zero, one_apply]
    split <;> simp
  | succ d ih =>
    rw [pow_succ, mul_apply]
    exact sum_nonneg fun x _ => mul_nonneg (ih _) (by rw [absolute_apply]; positivity)

private theorem norm_inverse_prime_pow {a b : ArithmeticFunction ℂ}
    (ha : a.IsMultiplicative) (hb : b.IsMultiplicative) (hab : a * b = 1)
    {p : ℕ} (hp : p.Prime) (d : ℕ) :
    ∀ k : ℕ, k ≤ d → ‖b (p ^ k)‖ ≤ (absolute a ^ d) (p ^ k) := by
  induction d with
  | zero =>
    intro k hk
    have : k = 0 := by omega
    simp [this, hb.1]
  | succ d ih =>
    intro k hk
    rcases eq_or_ne k 0 with h | h
    · rw [h, pow_zero, hb.1, norm_one, ((mult_absolute ha).pow).1]
    have hne : p ^ k ≠ 0 := pow_ne_zero _ hp.ne_zero
    have hne1 : p ^ k ≠ 1 := (one_lt_pow₀ hp.one_lt h).ne'
    have he := congrArg (fun f : ArithmeticFunction ℂ => f (p ^ k)) hab
    change (a * b) (p ^ k) = (1 : ArithmeticFunction ℂ) (p ^ k) at he
    rw [one_apply_ne hne1, mul_apply,
      Nat.sum_divisorsAntidiagonal' (fun u v => a u * b v),
      ← Nat.cons_self_properDivisors hne, sum_cons, Nat.div_self (Nat.pos_of_ne_zero hne),
      ha.1, one_mul, add_eq_zero_iff_eq_neg] at he
    rw [he, norm_neg, pow_succ', mul_apply,
      Nat.sum_divisorsAntidiagonal' (fun u v => absolute a u * (absolute a ^ d) v),
      ← Nat.cons_self_properDivisors hne, sum_cons]
    refine (norm_sum_le _ _).trans (le_add_of_nonneg_of_le
      (mul_nonneg (by rw [absolute_apply]; positivity) (absolute_pow_nonneg _ _ _)) ?_)
    refine sum_le_sum fun m hm => ?_
    obtain ⟨j, hj, rfl⟩ := (Nat.mem_properDivisors_prime_pow hp k).mp hm
    rw [norm_mul, absolute_apply]
    exact mul_le_mul_of_nonneg_left (ih j (by omega)) (norm_nonneg _)

/-- No bound on the sizes of individual Satake parameters is used. -/
theorem norm_inverse_le {a b : ArithmeticFunction ℂ}
    (ha : a.IsMultiplicative) (hb : b.IsMultiplicative) (hab : a * b = 1)
    {d : ℕ} (hd : ∀ p : ℕ, p.Prime → ∀ k : ℕ, d < k → b (p ^ k) = 0) (n : ℕ) :
    ‖b n‖ ≤ (absolute a ^ d) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [hb.multiplicative_factorization _ hn,
    ((mult_absolute ha).pow).multiplicative_factorization _ hn, Finsupp.prod, Finsupp.prod, norm_prod]
  refine prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun p hp => ?_)
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp)
  rcases le_or_gt (n.factorization p) d with h | h
  · exact norm_inverse_prime_pow ha hb hab hpp d _ h
  · rw [hd p hpp _ h, norm_zero]
    exact absolute_pow_nonneg _ _ _

def trunc (b : ArithmeticFunction ℂ) (X : ℝ) : ArithmeticFunction ℂ :=
  ⟨fun n => if (n : ℝ) ≤ X then b n else 0, by simp⟩

theorem norm_trunc_le (b : ArithmeticFunction ℂ) (X : ℝ) (n : ℕ) :
    ‖trunc b X n‖ ≤ ‖b n‖ := by
  change ‖if (n : ℝ) ≤ X then b n else 0‖ ≤ _
  split <;> simp

theorem norm_product_trunc {a b : ArithmeticFunction ℂ}
    (ha : a.IsMultiplicative) (hb : b.IsMultiplicative) (hab : a * b = 1)
    {d : ℕ} (hd : ∀ p : ℕ, p.Prime → ∀ k : ℕ, d < k → b (p ^ k) = 0) (X : ℝ) (n : ℕ) :
    ‖(a * trunc b X) n‖ ≤ (absolute a ^ (d + 1)) n := by
  rw [pow_succ', mul_apply, mul_apply]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_mul, absolute_apply]
  exact mul_le_mul_of_nonneg_left
    ((norm_trunc_le b X _).trans (norm_inverse_le ha hb hab hd _)) (norm_nonneg _)

end TruthMines.Results.HybridDensity

