module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

/-!
# Short periodic traces and positive transfer vectors

The reduction uses squared Frobenius norms over the natural numbers.
-/

@[expose] public section

namespace TruthMines.HardCoreEntropy

open Finset Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def energy (A : Matrix ι ι ℕ) := ∑ i, ∑ j, (A i j)^2

omit [DecidableEq ι] in
theorem energy_mul (A B : Matrix ι ι ℕ) :
    energy (A * B) ≤ energy A * energy B := by
  unfold energy
  calc
    _ ≤ ∑ i, ∑ j, (∑ k, (A i k)^2) * (∑ k, (B k j)^2) := by
      exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
        sum_mul_sq_le_sq_mul_sq univ (A i) (fun k => B k j)
    _ = _ := by
      simp_rw [← mul_sum, ← sum_mul]
      rw [sum_comm (f := fun j k => (B k j)^2)]

theorem energy_pow (A : Matrix ι ι ℕ) (n : ℕ) :
    energy (A ^ (n + 1)) ≤ (energy A) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ A (n+1), pow_succ (energy A) (n+1)]
    exact (energy_mul _ _).trans (Nat.mul_le_mul_right _ ih)

theorem trace_even (A : Matrix ι ι ℕ) (h : Aᵀ = A) (n : ℕ) :
    trace (A ^ (2*n)) = energy (A ^ n) := by
  have t : (A ^ n)ᵀ = A ^ n := by rw [transpose_pow, h]
  rw [two_mul, pow_add, trace]
  unfold energy
  refine sum_congr rfl fun i _ => ?_
  rw [diag_apply, mul_apply]
  refine sum_congr rfl fun j _ => ?_
  have e : (A ^ n) j i = (A ^ n) i j := congrArg (fun M => M i j) t
  rw [e, sq]

/-- Shorten one periodic direction to four without decreasing the per-site bound. -/
theorem short_trace (A : Matrix ι ι ℕ) (h : Aᵀ = A) (n : ℕ) :
    trace (A ^ (4*(n+1))) ≤ trace (A ^ 4) ^ (n+1) := by
  rw [show 4*(n+1) = 2*(2*(n+1)) by ring, trace_even A h, pow_mul,
    show 4 = 2*2 by decide, trace_even A h]
  exact energy_pow _ _

/-- A positive vector giving an entrywise upper bound on the transfer. -/
def Majorant (A : Matrix ι ι ℕ) (b : ℕ) : Prop :=
  ∃ v : ι → ℕ, (∀ i, 0 < v i) ∧ ∀ i, ∑ j, A i j * v j ≤ b * v i

theorem Majorant.trace_le {A : Matrix ι ι ℕ} {b : ℕ} (h : Majorant A b) (n : ℕ) :
    trace (A^n) ≤ Fintype.card ι * b^n := by
  obtain ⟨v, hv, hw⟩ := h
  have all (m : ℕ) (i : ι) : ∑ j, (A^m) i j * v j ≤ b^m * v i := by
    induction m generalizing i with
    | zero => simp [Matrix.one_apply]
    | succ m ih =>
      rw [pow_succ', pow_succ]
      simp_rw [mul_apply, sum_mul]
      rw [sum_comm]
      calc
        _ = ∑ k, A i k * (∑ j, (A^m) k j * v j) := by simp_rw [mul_sum, mul_assoc]
        _ ≤ ∑ k, A i k * (b^m * v k) :=
          sum_le_sum fun k _ => Nat.mul_le_mul_left _ (ih k)
        _ = b^m * ∑ k, A i k * v k := by simp_rw [mul_sum, mul_left_comm (A i _) (b^m)]
        _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (hw i)
  rw [trace, ← card_univ, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun i _ => Nat.le_of_mul_le_mul_right ?_ (hv i)
  exact (single_le_sum (f := fun j => (A^n) i j * v j) (fun j _ => Nat.zero_le _)
    (mem_univ i)).trans (all n i)

end TruthMines.HardCoreEntropy
