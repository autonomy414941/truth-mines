module

public import TruthMines.Results.JacobianConsecutive.Taylor


/-!
# The common polynomial and its two errors
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianConsecutive

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn

noncomputable section

variable {K : Type*} [Field K]

variable {r s d : ℤ}

/-- The discrepancy in the first component. -/
def err (m : ℕ) (a : ℕ → K) (P Z : LaurentPolyY K) := P - val m (grad a) Z

/-- The expression to bound at every stop. -/
def work (m : ℕ) (a : ℕ → K) (P Q Z : LaurentPolyY K) :=
  Q - P*Z + val (m+1) a Z

/-- The defect of a polynomial approximation to the derivative ratio. -/
def defect (P Q Z : LaurentPolyY K) := pderivY Q - Z*pderivY P

/-- The numerator at the derivative ratio, with no division required. -/
def num (m : ℕ) (a : ℕ → K) (P Q : LaurentPolyY K) :=
  Q*(pderivY P)^(m+1) - P*pderivY Q*(pderivY P)^m +
    bin (m+1) a (pderivY P) (pderivY Q)

variable (m : ℕ) (a : ℕ → K) (P Q Z : LaurentPolyY K)

theorem work_map (f : LaurentPolyY K →+* LaurentPolyY K)
    (hf : ∀ t, f (C t) = C t) :
    f (work m a P Q Z) = work m a (f P) (f Q) (f Z) := by
  rw [work,map_add,map_sub,map_mul,val_hom f hf,work]

theorem defect_eq :
    defect P Q Z = err m a P Z * pderivY Z + pderivY (work m a P Q Z) := by
  rw [defect,err,work,map_add,map_sub,pderivY_mul,val_dy]
  ring

theorem work_bracket :
    laurentBracket P Q = laurentBracket P (work m a P Q Z) +
      err m a P Z * laurentBracket (err m a P Z) Z := by
  have h : laurentBracket (val m (grad a) Z) Z = 0 := by
    rw [laurentBracket_skew]
    unfold val
    rw [laurentBracket_sum_right]
    simp only [laurentBracket_C_mul_right,laurentBracket_pow_right,laurentBracket_self,
      mul_zero,Finset.sum_const_zero,neg_zero]
  rw [work,laurentBracket_add_right,laurentBracket_sub_right,laurentBracket_mul_right,
    laurentBracket_self,val_deriv,err,laurentBracket_sub_left,h]
  ring

theorem num_expand :
    num m a P Q =
      (pderivY P)^(m+1) * work m a P Q Z -
      (pderivY P)^m * err m a P Z * defect P Q Z +
      rem2 m a (pderivY P) (pderivY Q) Z * (defect P Q Z)^2 := by
  rw [num,bin_expand m a _ _ Z,work,err,defect,pow_succ]
  ring

variable {m P Q Z a}

theorem work_transfer (hp : Bound r s (m*d) P) (hz : Bound r s d Z)
    (hd : 0 ≤ d) (hs : Bound r s 0 (work m a P Q Z))
    {H : LaurentPolyY K} (hh : Bound r s (-(m*d)) (H-Z)) :
    Bound r s 0 (work m a P Q H) := by
  have he : -(m*d) ≤ d := by have := mul_nonneg (Int.natCast_nonneg m) hd; omega
  have hx := val_shift hz hh he hd (m+1) a
  rw [add_sub_cancel] at hx
  rw [show work m a P Q H = work m a P Q Z - P*(H-Z) +
      (val (m+1) a H - val (m+1) a Z) by unfold work; ring]
  exact (hs.sub ((hp.mul hh).weaken (by omega))).add
    (hx.weaken (by push_cast; linarith))

end
end TruthMines.JacobianConsecutive
