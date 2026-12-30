module

public import TruthMines.Results.JacobianDoubleGap.Divided

/-!
# Transferring all previous layers across the divided difference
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

variable [CharZero K]

theorem AtPole.cancel (h : AtPole m r s u v d D L i a b l I J P Q T F x) {c : K}
    (hz : Bound r s d Z) (hz' : Bound u v D Z)
    (hc : c≠0) (fz : face r s d Z=Polynomial.C c * Polynomial.X)
    (hn : Cap r s (d+a) l (F-Z*T))
    (ha : Band r s u v (m*d) L k n (diff I P Z)) :
    Band r s u v (d+a) (L-(m*D-D)+b) k (n-(m-1)+l) (F-Z*T) := by
  obtain ⟨Y,G,w,o,j,hy,hg,he⟩ := h.factor hz hz' hc fz hn
  let U := T*Y
  let A := diff I P Z
  let R := (F-Z*T)*G
  have ht := h.pt.mul hy h.hr h.hs
  have hb : Band r s u v (m*d+(a+w)) (L+(b+o)) k (n+(l+j)) (A*U) :=
    ha.mul_regular ht.lim ht.prev (ht.cap h.hr h.hs)
  have ht' : inc U*residual I (inc P) x = inc (A*U-R) := by
    change inc U*(inc A-residual I (inc P) x) = inc R at he
    rw [map_sub,map_mul inc A U,← he];ring
  have hl : Bound u v (L+(b+o)) (A*U-R) :=
    (h.ha.clear h.hu.ne' (ht.back h.hu.ne') ht').weaken (by have := h.hD;have := h.pos;omega)
  have hw : Bound r s (m*d+(a+w)) (A*U-R) :=
    hb.bound.sub (((h.diff_lim hz).mul hg.lim).weaken (by linarith))
  have hh := band_sub hb (full_band hw hl)
  rw [sub_sub_cancel] at hh
  exact hg.cancel h.hr h.hs (h.diff_lim hz) (hh.recast (by ring) (by linarith) (by omega))

theorem AtPole.delta (h : AtPole m r s u v d D L i a b l I J P Q T F x) {c : K}
    (hz : Bound r s d Z) (hz' : Bound u v D Z)
    (hc : c≠0) (fz : face r s d Z=Polynomial.C c * Polynomial.X)
    (hn : Cap r s (d+a) l (F-Z*T))
    (ha : Band r s u v (m*d) L k (m-2) (diff I P Z)) (hk : 0<k) :
    Stripe r s u v k (m-2) d (L-(m*D-D)) (1-m) (x-inc Z) := by
  refine ⟨T,F-Z*T,_,_,_,h.pt,?_,?_⟩
  · rw [mul_sub,h.defx,map_sub,map_mul,mul_comm (inc T)]
  apply layer_of_band h.hr h.hs hk
  · linear_combination h.pt.eq + h.scale - ((m:ℤ)-1)*h.slope
  exact (h.cancel hz hz' hc fz hn ha).weaken le_rfl (by omega)

theorem AtPole.final_delta (h : AtPole m r s u v d D L i a b l I J P Q T F x) {c : K}
    (hz : Bound r s d Z) (hz' : Bound u v D Z)
    (hc : c≠0) (fz : face r s d Z=Polynomial.C c * Polynomial.X)
    (hn : Cap r s (d+a) l (F-Z*T))
    (ha : Above r s u v (-d) L (diff I P Z)) :
    Above r s u v (a-m*d) (L-(m*D-D)+b) (F-Z*T) := by
  have hb : Band r s u v (m*d) L (m*d+d-1) (-l-1) (diff I P Z) :=
    ⟨h.hp.sub (subAt_bound hz h.hd.le h.degree.le),fun p hp hh => .inl (ha _ hp (by omega))⟩
  have ht := h.cancel hz hz' hc fz hn hb
  intro p hp hh
  exact (ht.cut _ hp (by omega)).resolve_right (by have := h.hm;omega)

end
end TruthMines.JacobianDoubleGap
