module

public import TruthMines.Results.JacobianElliptic.Level
public import TruthMines.Results.JacobianConsecutive.Linked

/-!
# Equal powers with unequal orders force the Jacobian weight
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

theorem power_level [CharZero K] (h : Pair 2 3 P Q)
    (hp : Sharp r s d P) (hq : Sharp r s j Q) (hd : 0<d) (hj : 0<j)
    (hf : Sharp r s a (P^n)) (hg : Sharp r s a (Q^m))
    (hne : (face r s a (P^n)).rootMultiplicity 0 ≠
      (face r s a (Q^m)).rootMultiplicity 0) :
    ↑n*d=↑m*j ∧ r+s=d+j := by
  have hw := sharp_unique hf (hp.pow n)
  have hw' := sharp_unique hg (hq.pow m)
  have he := hw.symm.trans hw'
  refine ⟨he,(bracket_floor h hp hq).eq_of_not_lt ?_⟩
  intro hlt
  obtain ⟨c,_,hc⟩ := h.unit
  have hs := hp.lim.face_bracket hq.lim
  rw [hc,(bound_C r s c).face_zero (sub_pos.mpr hlt),mul_zero] at hs
  have hu : Ratio d j (face r s d P) (face r s j Q) 1 := by
    unfold Ratio
    rw [Polynomial.derivative_one,mul_zero,sub_zero,one_mul,mul_one]
    exact sub_eq_zero.mp hs.symm
  have hm := (hu.indices hd hj hp.top hq.top one_ne_zero 0).2
  rw [Polynomial.rootMultiplicity_eq_zero (p:=(1:Polynomial K)) (by simp [Polynomial.IsRoot.def]),Nat.cast_zero,sub_zero] at hm
  apply hne
  rw [show face r s a (P^n)=(face r s d P)^n by rw [hw,hp.lim.face_pow],
    show face r s a (Q^m)=(face r s j Q)^m by rw [hw',hq.lim.face_pow],
    mult_power hp.top,mult_power hq.top]
  apply Int.ofNat_inj.mp
  rw [Nat.cast_mul,Nat.cast_mul]
  apply mul_left_cancel₀ hd.ne'
  linear_combination (↑((face r s d P).rootMultiplicity 0):ℤ)*he-(m:ℤ)*hm

theorem root_regular [CharZero K] (h : Pair 2 3 P Q)
    (hp : Sharp r s d P) (hq : Sharp r s j Q) (hr : 0<r) (he : r+s=d+j)
    (hz : (face r s d P).IsRoot z) :
    (Polynomial.derivative (face r s d P)).eval z≠0 ∧ (face r s j Q).eval z≠0 := by
  obtain ⟨c,hc,he'⟩ := h.unit
  have hs := hp.lim.face_bracket hq.lim
  rw [he',← he,sub_self,face_C] at hs
  have ht := congrArg (Polynomial.eval z) hs
  simp only [Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_C,Polynomial.IsRoot.def.mp hz,
    mul_zero,zero_mul,zero_sub] at ht
  have hn : (r:K)*c≠0 := mul_ne_zero (by exact_mod_cast hr.ne') hc
  rw [ht,neg_ne_zero] at hn
  exact ⟨right_ne_zero_of_mul (left_ne_zero_of_mul hn),right_ne_zero_of_mul hn⟩

end
end TruthMines.JacobianElliptic
