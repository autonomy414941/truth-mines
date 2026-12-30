module

public import TruthMines.Results.JacobianIntermediate.Tilt

/-!
# The bracket makes the horizontal polynomial linear
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianIntermediate

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive JacobianDoubleGap

noncomputable section

variable {K : Type*} [Field K]

variable {r s u v d j l a e i M N : ℤ} {k m n b : ℕ}
variable {P Q F G E R W T Y : LaurentPolyY K} {z c : K}

theorem degrees_at_zero [CharZero K] (h : Pair 2 3 P Q)
    (hp : Sharp r s 0 P) (hn : 0<(face r s 0 P).natDegree)
    (hj : 0<j) (hq : Sharp r s j Q) :
    (face r s 0 P).natDegree=1 ∧ (face r s j Q).natDegree=0 := by
  have ht : r+s ≤ j := by
    obtain ⟨p,hp',q,hq',h₁,h₂⟩ := h.origin
    have h₂' : (p.2:ℤ)+q.2=1 := by exact_mod_cast h₂
    have h₃ := add_le_add (hp.lim _ hp') (hq.lim _ hq')
    unfold weight at h₃
    linarith only [h₃,congrArg (r*·) h₁,congrArg (s*·) h₂']
  obtain ⟨c,_,he⟩ := h.unit
  have h₁ : (face r s (j-(r+s)) (C c)).natDegree=0 := by
    rcases ht.eq_or_lt with he|he
    · rw [← he,sub_self,face_C,Polynomial.natDegree_C]
    rw [(bound_C r s c).face_zero (by omega),Polynomial.natDegree_zero]
  have h₂ := hp.lim.face_bracket hq.lim
  rw [he,zero_add,Int.cast_zero,map_zero,zero_mul,zero_mul,zero_sub] at h₂
  have h₃ := Polynomial.natDegree_mul_le (p:=Polynomial.C (r:K))
    (q:=face r s (j-(r+s)) (C c))
  rw [h₂,h₁,Polynomial.natDegree_C,Polynomial.natDegree_neg] at h₃
  have hc : Polynomial.C (j:K)≠0 := Polynomial.C_ne_zero.mpr (by exact_mod_cast hj.ne')
  have hd : Polynomial.derivative (face r s 0 P)≠0 :=
    fun hx => hn.ne' (Polynomial.derivative_eq_zero.mp hx)
  rw [Polynomial.natDegree_mul (mul_ne_zero hc hd) hq.top,Polynomial.natDegree_mul hc hd,
    Polynomial.natDegree_C,Polynomial.natDegree_derivative] at h₃
  omega

end
end TruthMines.JacobianIntermediate
