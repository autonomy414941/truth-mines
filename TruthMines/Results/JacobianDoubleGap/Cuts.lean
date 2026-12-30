module

public import TruthMines.Results.JacobianDoubleGap.Compare

/-!
# The cuts for the two derivative quotients
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDoubleGap

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive

noncomputable section

variable {K : Type*} [Field K]

variable {m : ℕ} {r s u v d D L a b k w o : ℤ}
variable {P Q F G Z H S R A B E : LaurentPolyY K} {I J : Polynomial K}
variable {t z i j l n e f : ℤ} {T Y U V : LaurentPolyY K} {x y : RatY K}

/-- The allowable weight of a numerator with denominator of weight a.
The first quotient just uses a, the second saves one third of the
positive part of the weight of the area form. -/
def thirdLimit (r s a : ℤ) := (3*a-max (r+s) 0)/3

theorem thirdLimit_le (r s a : ℤ) : thirdLimit r s a ≤ a := by unfold thirdLimit;omega

theorem Terminal.width (h : Terminal m r s u v d D L) :
    r*D ≤ 3*(r*v-u*s) := by
  rw [← h.slope]
  have hm : (0:ℤ)<m := by have := h.hm;omega
  apply le_of_mul_le_mul_left _ hm
  have hx := mul_le_mul_of_nonneg_left h.room h.hr.le
  linarith only [hx,h.scale,mul_pos h.hr h.hD,mul_pos h.hr h.pos]

theorem Terminal.cuts_first (h : Terminal m r s u v d D L)
    (ht : Pivot r s u v a b l T) : Cuts r s u v a b l 0 b := by
  constructor
  · intro p hp
    have hh : 0<weight u v p := by
      apply lt_of_mul_lt_mul_left _ h.hr.le
      linarith only [weights r s u v p,mul_pos h.hu hp,
        mul_nonneg (sub_pos.mpr h.hs).le (Int.natCast_nonneg p.2)]
    omega
  intro p hp hj
  apply lt_of_mul_lt_mul_left _ h.hu.le
  linarith only [mul_lt_mul_of_pos_left hp h.hr,
    mul_lt_mul_of_pos_left hj (sub_pos.mpr h.hs),ht.eq,weights r s u v p]

theorem Terminal.cuts_second (h : Terminal m r s u v d D L)
    (ht : Pivot r s u v a b l T) :
    Cuts r s u v a b l (-(m*d)) (thirdLimit u v b) := by
  have h₁ := h.pos
  have h₂ := h.hD
  unfold thirdLimit
  rw [h.incoming,max_eq_left (by omega)]
  constructor
  · intro p hp
    have hh : -L<weight u v p := by
      apply lt_of_mul_lt_mul_left _ h.hr.le
      linarith only [weights r s u v p,mul_lt_mul_of_pos_left hp h.hu,h.scale,
        mul_nonneg (sub_pos.mpr h.hs).le (Int.natCast_nonneg p.2)]
    omega
  intro p hp hj
  have hi : 3*b-(D+3*L) < 3*weight u v p := by omega
  have hj' : (p.2:ℤ) ≤ l-1 := by omega
  apply lt_of_mul_lt_mul_left _ h.hu.le
  linarith only [mul_lt_mul_of_pos_left hi h.hr,ht.eq,weights r s u v p,
    mul_le_mul_of_nonneg_left hj' (sub_pos.mpr h.hs).le,h.scale,h.width]

theorem Terminal.delta_limit (h : Terminal m r s u v d D L) :
    L-(m*D-D)+b ≤ thirdLimit u v b := by
  unfold thirdLimit
  have := h.incoming
  have := h.extra_space
  have := h.pos
  have := h.hD
  omega

end
end TruthMines.JacobianDoubleGap
