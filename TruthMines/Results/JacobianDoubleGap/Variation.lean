module

public import TruthMines.Results.JacobianDoubleGap.Clean

/-!
# First variation of the cubic error at a constant face
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDoubleGap

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive

noncomputable section

variable {K : Type*} [Field K]

variable {m : ℕ} {r s u v d D L a b k w o : ℤ}
variable {P Q F G Z H S R A B E : LaurentPolyY K} {I J : Polynomial K}

theorem vary {t : K}
    (he : E=A^3+3*A*G) (eq : A=Z+R)
    (hA : Bound r s w A) (fA : face r s w A=Polynomial.C t)
    (hz : Bound r s w Z) (hr : Bound r s a R) (ha : a<w)
    (hg : Bound r s k G) (hk : k<w+a) :
    Bound r s (2*w+a) (E-Z^3) ∧
    face r s (2*w+a) (E-Z^3) = Polynomial.C (3*t^2) * face r s a R := by
  have fz := (face_add_of_lower eq hr ha).symm.trans fA
  have hz' : Bound r s (2*w) (Z^2) := by simpa only [Nat.cast_ofNat] using hz.pow 2
  have fz' : face r s (2*w) (Z^2) = Polynomial.C (t^2) := by
    simpa only [Nat.cast_ofNat,fz,map_pow] using hz.face_pow 2
  apply lead_three hz' fz' hr
    (R:=3*(Z*R^2)+R^3+3*(A*G))
  · apply Bound.add
    · apply Bound.add
      · exact (times_bound (hz.mul (hr.pow 2)) 3).weaken (by norm_num;omega)
      exact (hr.pow 3).weaken (by norm_num;omega)
    exact (times_bound (hA.mul hg) 3).weaken (by omega)
  rw [he,eq]
  ring

theorem Terminal.scalar_inside (h : Terminal m r s u v d D L)
    {t : K} (hf : face r s (m*d) F=Polynomial.C t) :
    Inside r s u v (m*d) L F := by
  have hc : Cap r s (m*d) 0 F := cap_of_face h.hr.ne' (by rw [hf];simp)
  intro p hp hw
  have hj := hc _ hp hw
  have hx := weights r s u v p
  rw [hw,show (p.2:ℤ) = 0 by omega,mul_zero,← h.scale,sub_eq_zero] at hx
  exact (mul_left_cancel₀ h.hr.ne' hx).le

theorem Control.first_split [CharZero K] (h : Control m r s u v d D L P H S B E)
    {t : K} (ht : t ≠ 0)
    (ha : Bound r s (m*d) A) (fa : face r s (m*d) A=Polynomial.C t)
    (ha' : Bound u v ((m*D-D)/2) A) (hg : Bound r s k G) (hk : 0≤k)
    (he : E=A^3+3*A*G) :
    Above r s u v (k-m*d) L A := by
  by_contra hn
  obtain ⟨a,Z,R,hw,hw',eq,hz,hz',hr,hr',hbad⟩ :=
    split_bad ha ha' (by have := h.room;have := h.pos;omega) hn
  have hlt : a < m*d := by
    by_contra! hw''
    apply hbad
    intro p hp hp'
    by_contra! ho
    have hb : Z.coeff p = 0 := coeff_absent hz' (show L < u*p.1+v*p.2 from ho)
    have hi : p ∈ A.coeff.support := by
      rw [Finsupp.mem_support_iff,eq,coeff_add,hb,zero_add]
      exact Finsupp.mem_support_iff.mp hp
    exact ho.not_ge (h.scalar_inside fa _ hi (by omega))
  have hz'' : Bound u v (3*L) (Z^3) := by simpa only [Nat.cast_ofNat] using hz'.pow 3
  have h' := h.change (show E=Z^3+(E-Z^3) by ring) hz''
  obtain ⟨hb,fb⟩ := vary he eq ha fa hz hr hlt hg (by omega)
  have hc := cap_transfer h.hr.ne' (h.capA hr' (by omega : -(m*d)<a)) fb
  have hi := h'.clean (by have := h.hd;omega) hb hc
  exact hbad (Inside.pull h.toTerminal hi (mul_ne_zero (by norm_num) (pow_ne_zero _ ht))
    fb (by linarith [h.scale]))

/-- Beyond the first split there is a single possible term above the cutoff,
apart from the cube of the incoming part. -/
theorem rest_bound (h : Terminal m r s u v d D L)
    (hz : Bound r s (m*d) Z) (hr : Bound r s (k-m*d) R)
    (hg : Bound r s k G) (hk : k≤m*d-2*d) :
    Bound r s (m*d-d) (3*(R*(Z*R+G))+R^3) := by
  have hb : Bound r s k (Z*R+G) := ((hz.mul hr).weaken (by omega)).add hg
  apply Bound.add
  · exact (times_bound (hr.mul hb) 3).weaken (by have := h.hd;omega)
  have hx := mul_le_mul_of_nonneg_right (show (3:ℤ) ≤ m by exact_mod_cast h.hm) h.hd.le
  exact (hr.pow 3).weaken (by norm_num;have := h.hd;omega)

end
end TruthMines.JacobianDoubleGap
