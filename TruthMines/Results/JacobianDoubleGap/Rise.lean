module

public import TruthMines.Results.JacobianDoubleGap.Admissible

/-!
# Excesses measured above the weight of the cleared denominator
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

/-- Relative weight after clearing the n-th power of the transverse derivative. -/
def relative (m n : ℕ) (r s d : ℤ) (p : ℤ × ℕ) :=
  weight r s p - n*(m*d-s)

structure Rise (m n : ℕ) (r s d j : ℤ) (F : LaurentPolyY K) : Prop where
  pos : 0<j
  exactWt : Sharp r s (n*(m*d-s)+j) F

theorem rise_of_point {p : ℤ × ℕ} (hr : 0<r) (hp : p ∈ F.coeff.support)
    (hh : n*(m*d-s)<weight r s p) : ∃ j, Rise m n r s d j F := by
  refine ⟨vWeight r s F-n*(m*d-s),sub_pos.mpr (hh.trans_le (weight_le_vWeight hp)),?_⟩
  rw [add_sub_cancel]
  exact sharp_exact hr.ne' s (by intro hz;simp [hz] at hp)

theorem change_num (t : Turn r s u v z)
    (he : inc ((pderivY P)^n)*x=inc F) (hr : 0<r) :
    inc ((pderivY (t.f P))^n)*liftAt hr t x = inc (t.L^n*t.f F) := by
  have hx := congrArg (liftAt hr t) he
  rw [map_mul,lift_inc,lift_inc,map_pow t.f] at hx
  rw [t.dy,mul_pow,map_mul,mul_assoc,hx,map_mul]

theorem change_bound (t : Turn r s u v z)
    (hf : Bound r s (n*(m*d-s)+j) F) :
    Bound u v (n*(m*d-v)+j) (t.L^n*t.f F) ∧
      face u v (n*(m*d-v)+j) (t.L^n*t.f F) =
        (face r s (n*(m*d-s)+j) F).comp (Polynomial.X+Polynomial.C z) := by
  rw [show (n:ℤ)*(m*d-v)+j=n*(s-v)+(n*(m*d-s)+j) by ring]
  exact t.shift _ hf

variable [CharZero K]

theorem Strict.lead_ratio (h : Strict m b r s d P Q B)
    {a : ℤ} (ht : Sharp r s a T) (he : inc T*x=inc F)
    (hf : Bound r s (a+j) F) (hj : 0≤j) (hk : Small r s 0 (ham P x)) :
    Ratio d j B (face r s (a+j) F) (face r s a T) := by
  have e := ratio_of_ham h.hr.ne' h.hp ht hf he hk (by have := h.margin;omega)
  obtain ⟨c,hc,hp⟩ := h.fp
  rw [hp] at e
  exact e.basic hc (by have := h.hm;omega) h.hb

theorem Strict.degree_num (h : Strict m b r s d P Q B)
    (ha : Admissible m P Q x) (he : inc ((pderivY P)^n)*x=inc F)
    (e : Rise m n r s d j F) :
    d*(((face r s (n*(m*d-s)+j) F).natDegree:ℤ)-n*(m*b-1)) = j*b := by
  have ht := h.first_den.pow n
  have hz := h.lead_ratio ht he e.exactWt.lim e.pos.le (ha.bracket h)
  have hx := (hz.indices h.hd e.pos h.hb e.exactWt.top ht.top 0).1
  have hp := Nat.mul_pos (show 0<m by have := h.hm;omega) h.pos
  rw [h.deg,h.first_den.lim.face_pow,Polynomial.natDegree_pow,face_dy h.hp,
    Polynomial.natDegree_derivative,h.dp,Nat.cast_mul,Nat.cast_sub hp,Nat.cast_mul,Nat.cast_one] at hx
  exact hx

theorem Strict.order_num (h : Strict m b r s d P Q B)
    (ha : Admissible m P Q x) (he : inc ((pderivY P)^n)*x=inc F)
    (e : Rise m n r s d j F) (hz : B.rootMultiplicity z=k) (hk : 0<k) :
    d*(((face r s (n*(m*d-s)+j) F).rootMultiplicity z:ℤ)-n*(m*k-1)) = j*k := by
  have ht := h.first_den.pow n
  have hr := h.lead_ratio ht he e.exactWt.lim e.pos.le (ha.bracket h)
  have hw := (hr.indices h.hd e.pos h.hb e.exactWt.top ht.top z).2
  have hx := h.fp.mult h.hb z
  rw [hz] at hx
  have hm := Nat.mul_pos (show 0<m by have := h.hm;omega) hk
  have ho := (derivative_order (hx.symm ▸ hm : 0<(face r s (m*d) P).rootMultiplicity z)).trans hx
  have hy : (↑((face r s (m*d) P).derivative.rootMultiplicity z):ℤ)=m*k-1 := by
    rw [← Nat.cast_mul];omega
  rw [hz,h.first_den.lim.face_pow,mult_power h.first_den.top,face_dy h.hp,Nat.cast_mul,hy] at hw
  exact hw

end
end TruthMines.JacobianDoubleGap
