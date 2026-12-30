module

public import TruthMines.Results.JacobianConsecutive.Numerator


/-!
# Differentiating the numerator before specialization to any direction
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianConsecutive

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn

noncomputable section

variable {K : Type*} [Field K]

variable {P Q : LaurentPolyY K} {c : K}

theorem dy_dx (F : LaurentPolyY K) :
    pderivY (pderivX F) = pderivX (pderivY F) := by
  induction F using induction_linear with
  | h0 => simp
  | hadd F G hf hg => simp only [map_add,hf,hg]
  | hmonom i j b =>
    rw [pderivX_monom,pderivY_monom,pderivY_monom]
    split
    · simp
    rw [pderivX_monom,mul_left_comm (j:K)]

theorem dy_jac (F G : LaurentPolyY K) :
    pderivY (laurentBracket F G) =
      laurentBracket (pderivY F) G + laurentBracket F (pderivY G) := by
  simp only [laurentBracket,map_sub,pderivY_mul,dy_dx]
  ring

/-- Differentiation along P with the denominator T^i cleared. -/
def delta (P T : LaurentPolyY K) (i : ℕ) (F : LaurentPolyY K) :=
  T*laurentBracket P F - C (i:K)*F*laurentBracket P T

theorem ratio_eq (h : laurentBracket P Q = C c) :
    delta P (pderivY P) 1 (pderivY Q) = -(C c * pderivY (pderivY P)) := by
  have ht := dy_jac P Q
  rw [h,pderivY_C] at ht
  rw [delta,Nat.cast_one,C_one,one_mul,← h]
  unfold laurentBracket at *
  linear_combination -pderivY P * ht

theorem delta_add (P T F G : LaurentPolyY K) (i : ℕ) :
    delta P T i (F+G) = delta P T i F + delta P T i G := by
  unfold delta
  rw [laurentBracket_add_right]
  ring

theorem delta_sub (P T F G : LaurentPolyY K) (i : ℕ) :
    delta P T i (F-G) = delta P T i F - delta P T i G := by
  unfold delta
  rw [laurentBracket_sub_right]
  ring

theorem delta_mul (P T F G : LaurentPolyY K) (i j : ℕ) :
    delta P T (i+j) (F*G) = delta P T i F * G + F*delta P T j G := by
  unfold delta
  rw [laurentBracket_mul_right,Nat.cast_add,C_add]
  ring

theorem delta_base (P T F : LaurentPolyY K) (i : ℕ) :
    delta P T i (F*T^i) = laurentBracket P F * T^(i+1) := by
  cases i with
  | zero => simp [delta,C_zero,mul_comm]
  | succ i =>
    rw [delta,laurentBracket_mul_right,laurentBracket_pow_right,Nat.add_sub_cancel]
    simp only [pow_succ]
    ring

theorem delta_ratio (P T V : LaurentPolyY K) (m : ℕ) :
    delta P T (m+1) (P*V*T^m) = P*delta P T 1 V*T^m := by
  rw [mul_comm (P*V),delta_mul]
  have h₀ : delta P T m (T^m) = 0 := by
    simpa only [one_mul,laurentBracket_one_right,zero_mul] using delta_base P T 1 m
  rw [h₀,zero_mul,zero_add,delta,delta,laurentBracket_mul_right,laurentBracket_self]
  ring

theorem delta_full (P T F : LaurentPolyY K) (n : ℕ) :
    T^(n+1)*laurentBracket P F - F*laurentBracket P (T^(n+1)) =
      T^n * delta P T (n+1) F := by
  rw [delta,laurentBracket_pow_right,Nat.add_sub_cancel,pow_succ]
  ring

end
end TruthMines.JacobianConsecutive
