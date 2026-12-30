module

public import TruthMines.Results.JacobianDoubleGap.Simultaneous

/-!
# Transporting both fixed polynomials through all strict faces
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

abbrev Fits (m : ℕ) (r s d : ℤ) (I J : Polynomial K) (P Q : LaurentPolyY K) :=
  Matches m r s d I J (inc P) (inc Q) (first P Q) (second P Q)

variable [CharZero K]

theorem Strict.child_match (h : Strict m b r s d P Q B) (t : Turn r s u v z)
    (hf : Fits m r s d I J P Q) : Fits m u v d I J (t.f P) (t.f Q) := by
  have hp := h.first_den.ne
  refine ⟨t.hu.ne',hf.hm,hf.hd,hf.hi,hf.hj,hf.hg,?_,?_,?_,?_,?_⟩
  · simpa only [lift_inc] using hf.hp.turn h.hr t
  · simpa only [lift_second h.hr t hp] using hf.hw.turn h.hr t
  · simpa only [residual,map_sub,lift_inc,lift_ev,lift_second h.hr t hp] using hf.ha.turn h.hr t
  · simpa only [lowForm,map_sub,map_mul,map_add,lift_inc,lift_ev,lift_first h.hr t hp,
      lift_second h.hr t hp] using hf.lo.turn h.hr t
  simpa only [highForm,map_sub,map_mul,map_add,map_pow,map_ofNat,lift_inc,lift_ev,
    lift_second h.hr t hp] using hf.hiFit.turn h.hr t

theorem Entry.keep_match (h : Entry m b u v D i P Q) (hd : r*i+s*b=d)
    (g : Strict m b r s d P Q B) (hf : Fits m u v D I J P Q) :
    Fits m r s d I J P Q := by
  have hl := h.keep hd g (.low hf.hi.le) hf.lo
  exact ⟨g.hr.ne',hf.hm,g.hd,hf.hi,hf.hj,hf.hg,small_inc g.hp,g.weights_slope.1,
    (g.deviation hl).weaken (by omega),hl,h.keep hd g (.high hf.hi.le hf.hj) hf.hiFit⟩

omit [CharZero K] in
theorem low_to_fraction (ht : Sharp r s w (pderivY P))
    (hb : Bound r s w (defect P Q V)) (hl : Bound r s 0 (lower I P V H)) :
    Small r s 0 (lowForm I (inc P) (first P Q) (inc H)) := by
  have hx : Small r s 0 (first P Q-inc V) := by
    refine ⟨_,_,_,ht,?_,by rw [add_zero];exact hb⟩
    rw [mul_sub,first_clear ht.ne,defect,map_sub,map_mul,mul_comm (inc V)]
  rw [show lowForm I (inc P) (first P Q) (inc H) = (first P Q-inc V)+inc (lower I P V H) by
    rw [inc_lower,lowForm,lowForm];ring]
  exact hx.add (small_inc hl)

end
end TruthMines.JacobianDoubleGap
