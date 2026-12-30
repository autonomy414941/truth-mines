module

public import TruthMines.Results.JacobianDoubleGap.Extra

/-!
# Eliminating all remaining positive layers of the second polynomial
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDoubleGap

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive

noncomputable section

variable {K : Type*} [Field K]

variable {m : ℕ} {r s u v d D L a b k w o : ℤ}
variable {P Q F G Z H S R A B E : LaurentPolyY K} {I J : Polynomial K}

theorem Control.second_split [CharZero K] (h : Control m r s u v d D L P H S B E)
    {t : K} (ht : t ≠ 0)
    (hz : Bound r s (m*d) Z) (hz' : Bound u v L Z)
    (fz : face r s (m*d) Z=Polynomial.C t)
    (hf : Bound r s k F) (hf' : Bound u v (L+(m*D-D)/2) F)
    (hg : Bound r s (m*d-d) G) (he : E=3*(Z*F)+G) :
    Above r s u v (-d) (2*L) F := by
  by_contra hn
  obtain ⟨a,Y,R,hw,_,eq,_,hy',hr,hr',hbad⟩ :=
    split_bad hf hf' (by have := h.room;have := h.pos;omega) hn
  have hy : Bound u v (3*L) (3*(Z*Y)) :=
    (times_bound (hz'.mul hy') 3).weaken (by omega)
  have hx := h.change (show E=3*(Z*Y)+(3*(Z*R)+G) by rw [he,eq];ring) hy
  exact hbad (hx.rule ht hz fz hr (h.cap hr' hw) (hg.weaken (by omega))
    rfl (by omega) (by linarith [h.scale]))

theorem Control.finish [CharZero K] (h : Control m r s u v d D L P H S B E)
    {t : K} (ht : t ≠ 0)
    (hz : Bound r s (m*d) Z) (hz' : Bound u v L Z)
    (fz : face r s (m*d) Z=Polynomial.C t)
    (hf : Bound r s k F) (hf' : Bound u v (L+(m*D-D)/2) F)
    (hg : Bound r s (m*d-d) G) (he : E=3*(Z*F)+G) :
    Bound r s 0 S := by
  obtain ⟨Y,R,eq,_,hy',hr⟩ := split_at hf (h.second_split ht hz hz' fz hf hf' hg he)
  have hy : Bound u v (3*L) (3*(Z*Y)) :=
    (times_bound (hz'.mul hy') 3).weaken (by omega)
  have hx := h.change (show E=3*(Z*Y)+(3*(Z*R)+G) by rw [he,eq];ring) hy
  have hb : Bound r s (m*d-d) (3*(Z*R)+G) :=
    ((times_bound (hz.mul hr) 3).weaken (by omega)).add hg
  exact (hx.less le_rfl hb (by intro;omega)).weaken (by omega)

theorem Control.result [CharZero K] (h : Control m r s u v d D L P H S B E)
    {t : K} (ht : t ≠ 0)
    (ha : Bound r s (m*d) A) (fa : face r s (m*d) A=Polynomial.C t)
    (ha' : Bound u v ((m*D-D)/2) A) (hk : I.natDegree ≤ m-2)
    (he : E=A^3+3*A*subAt H I) : Bound r s 0 S := by
  let k : ℤ := I.natDegree*d
  have hk' : k ≤ m*d-2*d := by
    have hm := h.hm
    dsimp [k]
    linarith [mul_le_mul_of_nonneg_right (show (I.natDegree:ℤ) ≤ m-2 by omega) h.hd.le]
  have hg : Bound r s k (subAt H I) := subAt_bound h.hh h.hd.le le_rfl
  obtain ⟨Z,R,eq,hz,hz',hr⟩ :=
    split_at ha (h.first_split ht ha fa ha' hg (mul_nonneg (by positivity) h.hd.le) he)
  have ht' : 0 ≤ (m:ℤ)*d := mul_nonneg (by positivity) h.hd.le
  have fz := (face_add_of_lower eq hr (by have := h.hd;omega)).symm.trans fa
  have hr' : Bound u v ((m*D-D)/2) R := by
    rw [show R=A-Z by rw [eq];ring]
    exact ha'.sub (hz'.weaken (by have := h.pos;have := h.room;omega))
  let G := 3*(R*(Z*R+subAt H I))+R^3
  have hb : Bound r s (m*d-d) G := rest_bound h.toTerminal hz hr hg hk'
  have hx := h.change (G:=Z^3) (F:=3*(Z*(Z*R+subAt H I))+G)
    (by dsimp [G];rw [he,eq];ring) (by simpa only [Nat.cast_ofNat] using hz'.pow 3)
  have hv : Bound r s k (Z*R) := (hz.mul hr).weaken (by omega)
  have hv' := hz'.mul hr'
  have hh := hx.extra_bound ht hz fz hv hv' hk hb rfl
  exact hx.finish ht hz hz' fz (hv.add hg) (hv'.add hh) hb rfl

end
end TruthMines.JacobianDoubleGap
