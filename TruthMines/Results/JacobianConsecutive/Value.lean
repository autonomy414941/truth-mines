module

public import TruthMines.Results.JacobianConsecutive.Tools


/-!
# One coefficient list evaluated in all charts
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianConsecutive

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn

noncomputable section

variable {K : Type*} [Field K]

variable {r s d : ℤ} {n : ℕ} {Z : LaurentPolyY K}

/-- Evaluation up to degree n, including the constant coefficient. -/
def val (n : ℕ) (a : ℕ → K) (Z : LaurentPolyY K) : LaurentPolyY K :=
  ∑ i ∈ Finset.range (n+1), C (a i) * Z^i

/-- Coefficients of the formal derivative. -/
def grad (a : ℕ → K) (i : ℕ) := ((i:K)+1) * a (i+1)

theorem val_deriv (P Z : LaurentPolyY K) (n : ℕ) (a : ℕ → K) :
    laurentBracket P (val (n+1) a Z) =
      val n (grad a) Z * laurentBracket P Z := by
  rw [val,laurentBracket_sum_right,Finset.sum_range_succ',val,Finset.sum_mul]
  simp only [pow_zero,mul_one,laurentBracket_C_right,add_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [laurentBracket_C_mul_right,laurentBracket_pow_right,Nat.add_sub_cancel,grad,C_mul,
    Nat.cast_succ]
  ring

theorem val_dy (Z : LaurentPolyY K) (n : ℕ) (a : ℕ → K) :
    pderivY (val (n+1) a Z) = val n (grad a) Z * pderivY Z := by
  simpa only [bracket_X] using val_deriv X Z n a

theorem val_hom (f : LaurentPolyY K →+* LaurentPolyY K)
    (hf : ∀ x, f (C x) = C x) (n : ℕ) (a : ℕ → K) (Z : LaurentPolyY K) :
    f (val n a Z) = val n a (f Z) := by simp only [val,map_sum,map_mul,map_pow,hf]

theorem val_bound (h : Bound r s d Z) (hd : 0 ≤ d) (n : ℕ) (a : ℕ → K) :
    Bound r s (n*d) (val n a Z) := by
  apply limit_sum
  intro i hi
  exact ((h.pow i).scale (a i)).weaken
    (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (Nat.le_of_lt_succ
      (Finset.mem_range.mp hi))) hd)

theorem val_top (h : Bound r s d Z) (hd : 0 < d) (n : ℕ) (a : ℕ → K) :
    face r s (n*d) (val n a Z) = Polynomial.C (a n) * face r s d Z ^ n := by
  rw [val,Finset.sum_range_succ,face_add,(h.pow n).face_scale,h.face_pow]
  suffices he : Bound r s (n*d-1) (∑ i ∈ Finset.range n, C (a i)*Z^i) by
    rw [he.face_zero (by omega),zero_add]
  apply limit_sum
  intro i hi
  apply ((h.pow i).scale (a i)).weaken
  have := mul_lt_mul_of_pos_right (Int.ofNat_lt.mpr (Finset.mem_range.mp hi)) hd
  omega

theorem val_step (Z : LaurentPolyY K) (n : ℕ) (a : ℕ → K) :
    val (n+1) a Z = C (a 0)+Z*val n (fun i => a (i+1)) Z := by
  rw [val,Finset.sum_range_succ',val,Finset.mul_sum,pow_zero,mul_one,add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

theorem grad_step (Z : LaurentPolyY K) (n : ℕ) (a : ℕ → K) :
    val (n+1) (grad a) Z = val (n+1) (fun i => a (i+1)) Z +
      Z*val n (grad (fun i => a (i+1))) Z := by
  rw [val_step,val_step Z n (fun i => a (i+1)),add_assoc,← mul_add]
  simp only [grad,Nat.cast_zero,zero_add,one_mul,Nat.cast_succ]
  congr 2
  rw [val,val,val,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [grad,C_mul,C_add,C_one]
  ring

theorem val_diff {L : LaurentPolyY K} (hz : Bound r s d Z) (hl : Bound r s d L)
    (hd : 0 ≤ d) (n : ℕ) (a : ℕ → K) :
    ∃ J, val n a L - val n a Z = (L-Z)*J ∧ Bound r s (((n:ℤ)-1)*d) J := by
  induction n generalizing a with
  | zero => exact ⟨0,by simp [val],bound_zero _ _ _⟩
  | succ n ih =>
    obtain ⟨J,hj,bj⟩ := ih fun i => a (i+1)
    refine ⟨val n (fun i => a (i+1)) Z+L*J,?_,?_⟩
    · rw [val_step,val_step Z]
      linear_combination L*hj
    push_cast
    rw [add_sub_cancel_right]
    exact (val_bound hz hd _ _).add ((hl.mul bj).weaken (by linarith))

theorem val_shift {L : LaurentPolyY K} {e : ℤ}
    (hz : Bound r s d Z) (hl : Bound r s e L) (he : e ≤ d)
    (hd : 0 ≤ d) (n : ℕ) (a : ℕ → K) :
    Bound r s (((n:ℤ)-1)*d+e) (val n a (Z+L)-val n a Z) := by
  obtain ⟨J,hj,bj⟩ := val_diff (L := Z+L) hz (hz.add (hl.weaken he)) hd n a
  rw [hj,add_sub_cancel_left,mul_comm L J]
  exact bj.mul hl

end
end TruthMines.JacobianConsecutive
