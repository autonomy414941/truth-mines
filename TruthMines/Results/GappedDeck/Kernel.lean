module

public import TruthMines.Results.GappedDeck.Boundary
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Algebra.Polynomial.Div

/-!
# A Chebyshev divided difference with a large endpoint value
-/

@[expose] public section

namespace TruthMines.Results.GappedDeck

noncomputable section

open Finset Polynomial

variable {i j k l m n N a b t r : ℕ} {x y : ℕ → Bool} {d : ℕ → ℝ}

open Chebyshev

lemma energy (m : ℕ) (z : ℝ) :
    ((U ℝ (m:ℤ)).eval z)^2 + ((U ℝ ((m:ℤ)-1)).eval z)^2 -
      2*z*(U ℝ (m:ℤ)).eval z*(U ℝ ((m:ℤ)-1)).eval z = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ,add_sub_cancel_right,U_add_one,eval_sub,eval_mul,eval_mul,eval_X]
    norm_num
    linarith only [ih]


lemma first_bound (m : ℕ) {z : ℝ} (hl : -1 ≤ z) (hu : z ≤ 1) :
    |(T ℝ (m:ℤ)).eval z| ≤ 1 := by
  rw [T_eq_U_sub_X_mul_U,eval_sub,eval_mul,eval_X]
  have h : 0 ≤ (1-z^2)*((U ℝ ((m:ℤ)-1)).eval z)^2 :=
    mul_nonneg (by nlinarith) (sq_nonneg _)
  rw [abs_le]
  constructor <;> nlinarith [energy m z]

lemma quotient_exists (m : ℕ) :
    ∃ Q : ℝ[X], T ℝ ((m:ℤ)+1) - 1 = (X-1)*Q := by
  change X-1 ∣ T ℝ ((m:ℤ)+1) - 1
  rw [← C_1,dvd_iff_isRoot,IsRoot.def,eval_sub,T_eval_one,eval_C,sub_self]

def kernel (m : ℕ) : ℝ[X] := (quotient_exists m).choose

lemma kernel_eq (m : ℕ) : T ℝ ((m:ℤ)+1) - 1 = (X-1)*kernel m :=
  (quotient_exists m).choose_spec

lemma kernel_value (m : ℕ) : (kernel m).eval 1 = ((m:ℝ)+1)^2 := by
  have hh := congrArg (fun P : ℝ[X] => (derivative P).eval 1) (kernel_eq m)
  simpa [derivative_mul,derivative_T_eval_one] using hh.symm

lemma kernel_degree (m : ℕ) : (kernel m).natDegree ≤ m := by
  have hn : kernel m ≠ 0 := by
    intro he
    have := kernel_value m
    rw [he,eval_zero] at this
    exact (by positivity : 0 < ((m:ℝ)+1)^2).ne this
  have hd := natDegree_sub_le (T ℝ ((m:ℤ)+1)) (1:ℝ[X])
  rw [kernel_eq,natDegree_mul (by simpa using X_sub_C_ne_zero (1:ℝ)) hn,natDegree_T,
    natDegree_one,← C_1,natDegree_X_sub_C] at hd
  omega

lemma kernel_bound (m : ℕ) {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) :
    |(kernel m).eval (1 - 2*u)| ≤ 1/u := by
  have hb := first_bound (m+1) (z := 1-2*u) (by linarith) (by linarith)
  rw [Nat.cast_succ] at hb
  have he := congrArg (fun P : ℝ[X] => P.eval (1-2*u)) (kernel_eq m)
  simp only [eval_sub,eval_one,eval_mul,eval_X] at he
  rw [abs_le,← neg_div]
  constructor
  · rw [div_le_iff₀ hu]
    linarith [(abs_le.mp hb).2]
  rw [le_div_iff₀ hu]
  linarith [(abs_le.mp hb).1]

end

end TruthMines.Results.GappedDeck
