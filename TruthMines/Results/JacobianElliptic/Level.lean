module

public import TruthMines.Results.JacobianElliptic.Chain

/-!
# The terminal chart has zero Jacobian excess
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianElliptic

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive
open JacobianDoubleGap (Sharp sharp_exact sharp_one)
open JacobianIntermediate

noncomputable section

variable {K : Type*} [Field K]

variable {r s u v d j l a e i M N : ℤ} {k m n b : ℕ}
variable {P Q F G E R W T Y : LaurentPolyY K} {z c : K}

theorem bracket_floor (h : Pair 2 3 P Q) (hp : Sharp r s d P) (hq : Sharp r s j Q) :
    r+s≤d+j := by
  obtain ⟨p,hp',q,hq',h₁,h₂⟩ := h.origin
  have h₂' : (p.2:ℤ)+q.2=1 := by exact_mod_cast h₂
  have h₃ := add_le_add (hp.lim _ hp') (hq.lim _ hq')
  unfold weight at h₃
  linarith only [h₃,congrArg (r*·) h₁,congrArg (s*·) h₂']

theorem terminal_level [CharZero K] (h : Pair 2 3 P Q) (hp : Sharp r s 0 P)
    (hq : Sharp r s j Q) (hn : 0<(face r s 0 P).natDegree) (hj : 0<j) :
    r+s=j := by
  have ht := bracket_floor h hp hq
  rw [zero_add] at ht
  apply ht.eq_of_not_lt
  intro hh
  have hx := hp.lim.face_bracket hq.lim
  obtain ⟨a,_,ha⟩ := h.unit
  rw [ha,zero_add,(bound_C r s a).face_zero (sub_pos.mpr hh),mul_zero,
    Int.cast_zero,map_zero,zero_mul,zero_mul,zero_sub] at hx
  have hc : Polynomial.C (j:K)≠0 := Polynomial.C_ne_zero.mpr (by exact_mod_cast hj.ne')
  have hd : Polynomial.derivative (face r s 0 P)≠0 :=
    fun he => hn.ne' (Polynomial.derivative_eq_zero.mp he)
  exact (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hc hd) hq.top)) hx.symm

end
end TruthMines.JacobianElliptic
