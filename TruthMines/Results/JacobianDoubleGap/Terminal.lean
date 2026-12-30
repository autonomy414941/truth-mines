module

public import TruthMines.Results.JacobianConsecutive.Crossing
public import TruthMines.Results.JacobianConsecutive.Correct
public import TruthMines.Results.JacobianDoubleGap.Forms

/-!
# Two directions at a last edge of basic height one
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDoubleGap

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive

noncomputable section

variable {K : Type*} [Field K]

/-- The slope difference and the scale L are kept as integer identities. -/
structure Terminal (m : ℕ) (r s u v d D L : ℤ) : Prop where
  hm : 3≤m
  hr : 0<r
  hu : 0<u
  hd : 0<d
  hD : 0<D
  hs : u*s<r*v
  slope : r*D-u*d = r*v-u*s
  sum : r+s = 3*(m*d)+d
  incoming : u+v = D+3*L
  scale : r*L = u*(m*d)
  room : 6*L ≤ m*D-D

variable {m : ℕ} {r s u v d D L a b k w o : ℤ}
variable {P Q F G Z H S R A B E : LaurentPolyY K} {I J : Polynomial K}

theorem Terminal.pos (h : Terminal m r s u v d D L) : 0<L :=
  pos_of_mul_pos_right (h.scale.symm ▸ mul_pos h.hu
    (mul_pos (by have := h.hm;omega : 0 < (m:ℤ)) h.hd) : 0 < r*L) h.hr.le

theorem Terminal.extra_space (h : Terminal m r s u v d D L) : D+3*L ≤ m*D-D := by
  linarith [mul_le_mul_of_nonneg_right (show (3:ℤ)≤m by exact_mod_cast h.hm) h.hD.le,h.room]

theorem Terminal.outside (h : Terminal m r s u v d D L)
    (ha : (m:ℤ)*d-d < a) (hj : m-1 ≤ b) (hw : r*o-u*a=(r*v-u*s)*b) :
    m*D-D < o := by
  have hh := mul_le_mul_of_nonneg_left hj (sub_pos.mpr h.hs).le
  apply lt_of_mul_lt_mul_left _ h.hr.le
  linarith only [hh,mul_lt_mul_of_pos_left ha h.hu,hw,
    congrArg (((m:ℤ)-1)*·) h.slope]

theorem Terminal.cap (h : Terminal m r s u v d D L)
    (ho : Bound u v (L+(m*D-D)/2) F) (hw : -d < w) :
    Cap r s w (m-2) F := by
  intro p hp he
  by_contra! hn
  have hx := weights r s u v p
  rw [he] at hx
  have hy : m*D-D < weight u v p + L :=
    h.outside (a:=w+m*d) (b:=p.2) (by omega) (by omega) (by linarith [h.scale])
  have := ho _ hp
  have := h.room
  have := h.pos
  omega

theorem Terminal.capA (h : Terminal m r s u v d D L)
    (ho : Bound u v ((m*D-D)/2) F) (hw : -(m*d) < w) :
    Cap r s w (m-2) F := by
  intro p hp he
  by_contra! hn
  have hx := weights r s u v p
  rw [he] at hx
  have hy : m*D-D < weight u v p + 2*L :=
    h.outside (a:=w+2*(m*d)) (b:=p.2) (by have := h.hd;omega) (by omega)
      (by linarith [h.scale])
  have := ho _ hp
  have := h.room
  have := h.pos
  omega

theorem num_eq (n : ℕ) [n.AtLeastTwo] : (ofNat(n):LaurentPolyY K) = C (ofNat(n):K) :=
  (map_ofNat (algebraMap K (LaurentPolyY K)) n).symm

theorem times_bound (h : Bound r s a F) (n : ℕ) [n.AtLeastTwo] :
    Bound r s a (ofNat(n)*F) := by rw [num_eq];exact h.scale _

end
end TruthMines.JacobianDoubleGap
