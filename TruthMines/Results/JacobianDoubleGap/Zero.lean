module

public import TruthMines.Results.JacobianDoubleGap.Induction

/-!
# Simultaneous division at basic weight zero
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDoubleGap

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive

noncomputable section

variable {K : Type*} [Field K]

variable {m b k n : ℕ} {r s u v d D i w j : ℤ}
variable {P Q H V F G R T Y Z : LaurentPolyY K}
variable {B I J : Polynomial K} {z : K}

variable [CharZero K]

theorem zero_second (hr : 0<r) (he : r+s≤0)
    (hp : Bound r s 0 P) (hq : Bound r s 0 Q)
    (hm : 0<m*b) (dp : (face r s 0 P).natDegree=m*b)
    (hl : Short r s (2*cut₂ m r s 0) (3*(m*b-1)) (remainder₂ P Q H)) :
    Bound r s (cut₂ m r s 0) (remainder₂ P Q H) ∧ Bound r s 0 H := by
  have ht : Sharp r s (0-s) (pderivY P) :=
    ⟨dy_limit hp,by rw [face_dy hp,Polynomial.derivative_ne_zero,dp];exact hm.ne'⟩
  have hw : cut₂ m r s 0=↑(3:ℕ)*(0-s) := by
    rw [cut₂,thirdLimit,max_eq_right he,mul_zero,Nat.cast_ofNat];omega
  have hb : Bound r s (↑(3:ℕ)*(0-s)) (cross P Q) :=
    (cross_bound (b:=0) hp (hq.weaken (by omega))).weaken (by norm_num)
  have hc : (3:ℤ)*(m*b-1) ≤ ((face r s (↑(3:ℕ)*(0-s)) (pderivY P^3)).natDegree:ℤ) := by
    rw [ht.lim.face_pow,Polynomial.natDegree_pow,face_dy hp,Polynomial.natDegree_derivative,dp,
      Nat.cast_mul,Nat.cast_sub hm,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
  rw [hw] at hl ⊢
  exact short_division hr hb (ht.pow 3).lim (ht.pow 3).top hc
    (by unfold remainder₂;ring) hl

theorem zero_both (hr : 0<r) (he : r+s≤0)
    (hp : Bound r s 0 P) (hq : Bound r s 0 Q)
    (hm : 0<m*b) (dp : (face r s 0 P).natDegree=m*b)
    (hl : ShortBoth m b r s 0 P Q V H) (I J : Polynomial K) :
    Close m r s 0 P Q V H ∧ Bound r s 0 (lower I P V H) ∧
      Bound r s 0 (upper I J P Q H) := by
  obtain ⟨ht,hh⟩ := zero_second hr he hp hq hm dp hl.second
  have hd : Sharp r s (0-s) (pderivY P) :=
    ⟨dy_limit hp,by rw [face_dy hp,Polynomial.derivative_ne_zero,dp];exact hm.ne'⟩
  have hc : (m:ℤ)*b-1 ≤ ((face r s (0-s) (pderivY P)).natDegree:ℤ) := by
    rw [face_dy hp,Polynomial.natDegree_derivative,dp,Nat.cast_sub hm,Nat.cast_mul,Nat.cast_one]
  have hi : Short r s (2*((m:ℤ)*0-s)) (m*b-1) (defect P Q V) := hl.first
  rw [mul_zero] at hi
  obtain ⟨hx,hv⟩ := short_division hr (dy_limit hq) hd.lim hd.top hc
    (show pderivY Q=pderivY P*V+defect P Q V by unfold defect;ring) hi
  have hb (L : Polynomial K) : Bound r s 0 (subAt H L) :=
    (subAt_bound hh le_rfl (le_refl L.natDegree)).weaken (by rw [mul_zero])
  refine ⟨⟨by rw [mul_zero];exact hx,ht⟩,?_,?_⟩
  · exact (hv.sub ((hp.mul hh).weaken (by omega))).add (hb I)
  exact (((times_bound hq 2).sub (((hp.pow 2).mul hh).weaken (by simp))).add
    (((times_bound hp 2).mul (hb I)).weaken (by simp))).sub (hb J)

end
end TruthMines.JacobianDoubleGap
