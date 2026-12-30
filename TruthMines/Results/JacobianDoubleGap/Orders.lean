module

public import TruthMines.Results.JacobianDoubleGap.Strict
public import TruthMines.Results.JacobianDoubleGap.Estimates

/-!
# Exact orders of the two slopes on strict faces
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDoubleGap

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive

noncomputable section

variable {K : Type*} [Field K]

variable {m b k n : ℕ} {r s u v d D i w j : ℤ}
variable {P Q H V F G R T Y Z : LaurentPolyY K}
variable {B I J : Polynomial K} {z : K} {x y : RatY K}

variable [CharZero K]

omit [CharZero K] in
theorem Strict.md (h : Strict m b r s d P Q B) : 0<(m:ℤ)*d :=
  mul_pos (by have := h.hm;omega) h.hd

theorem Strict.first_den (h : Strict m b r s d P Q B) :
    Sharp r s (m*d-s) (pderivY P) := by
  refine ⟨dy_limit h.hp,?_⟩
  rw [face_dy h.hp,Polynomial.derivative_ne_zero,h.dp]
  exact (Nat.mul_pos (by have := h.hm;omega) h.pos).ne'

theorem Strict.second_num (h : Strict m b r s d P Q B) :
    Sharp r s (2*(m*d)+d-s) (pderivY Q) := by
  have hd := h.fq.degree
  rw [show (↑(2*m+1:ℕ):ℤ)*d=2*(m*d)+d by push_cast;ring,h.deg] at hd
  refine ⟨dy_limit h.hq,?_⟩
  rw [face_dy h.hq,Polynomial.derivative_ne_zero,hd]
  exact (Nat.mul_pos (by omega) h.pos).ne'

theorem Strict.weights_slope (h : Strict m b r s d P Q B) :
    OrderAt r s d (second P Q) ∧ OrderAt r s (d-s) (ham X (second P Q)) := by
  obtain ⟨c,_,hc⟩ := h.pair.unit
  exact second_order h.hr.ne' h.hd h.md h.margin.le ⟨h.hp,h.fp.ne h.hb⟩
    h.hq h.first_den h.second_num hc

theorem Strict.first_small (h : Strict m b r s d P Q B) :
    Small r s (m*d+d) (first P Q) :=
  small_first h.first_den (h.hq.weaken (by omega))

theorem Strict.hfirst (h : Strict m b r s d P Q B) :
    Small r s (-(m*d)) (ham P (first P Q)) := by
  obtain ⟨c,_,hc⟩ := h.pair.unit
  exact small_ham_first h.hr.ne' h.first_den hc

theorem Strict.hsecond (h : Strict m b r s d P Q B) :
    Small r s (-(2*(m*d))) (ham P (second P Q)) := by
  obtain ⟨c,_,hc⟩ := h.pair.unit
  exact small_ham_second h.hr.ne' h.first_den hc

theorem Strict.deviation (h : Strict m b r s d P Q B)
    (hl : Small r s j (lowForm I (inc P) (first P Q) (second P Q))) :
    Small r s (j-d) (residual I (inc P) (second P Q)) := by
  have hd := hl.dy h.hr.ne'
  rw [low_dy _ _ _ h.first_den.ne,← zero_sub] at hd
  have hx := (small_zero _ _ (j-s)).sub hd
  rw [sub_sub_cancel,mul_comm] at hx
  exact (hx.weaken (by omega : j-s≤d-s+(j-d))).cancel h.hr.ne' h.weights_slope.2

end
end TruthMines.JacobianDoubleGap
