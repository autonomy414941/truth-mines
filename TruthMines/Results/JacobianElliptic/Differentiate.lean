module

public import TruthMines.Results.JacobianElliptic.Contact

/-!
# A transverse derivative realized by a polynomial Jacobian bracket
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianElliptic

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive
open JacobianDoubleGap (Sharp sharp_exact sharp_one)
open JacobianIntermediate

noncomputable section

variable {K : Type*} [Field K]

variable {P Q F G E H Z T : MvPolynomial (Fin 2) K}
variable {r s d j w i l u v : ℤ} {z c : K} {A B : Polynomial K}
variable {f : MvPolynomial (Fin 2) K →+* LaurentPolyY K}
variable {m n g : ℕ} {a b x y t : Plane K}

namespace Contact

variable [CharZero K] (D : Contact P Q)

/-- Every nonzero transverse derivative occurs on the same plane. -/
theorem differentiate (hf : F≠0) (hd : (D.init F).derivative≠0) :
    ∃ G : MvPolynomial (Fin 2) K, G≠0 ∧ D.wt G=D.wt F+(D.wt D.Z-(D.r+D.s)) ∧
      ∃ c : K, c≠0 ∧ D.init G=Polynomial.C c*(D.init F).derivative := by
  obtain ⟨a,ha,he⟩ := D.bracket
  obtain ⟨b,hb⟩ := Polynomial.natDegree_eq_zero.mp D.constant
  have hb' : b≠0 := Polynomial.C_ne_zero.mp (hb.trans_ne (D.init_ne D.zn))
  let H := jacobianBracket D.Z F
  let u := D.wt D.Z+D.wt F-(D.r+D.s)
  have h := (D.sharp D.zn).lim.face_bracket (D.sharp hf).lim
  have h₁ := (D.sharp D.zn).lim.bracket (D.sharp hf).lim
  rw [he] at h h₁
  change Polynomial.C (D.r:K)*face D.r D.s u (C a*D.f H)=
    Polynomial.C (D.wt D.Z:K)*D.init D.Z*(D.init F).derivative-
    Polynomial.C (D.wt F:K)*(D.init D.Z).derivative*D.init F at h
  rw [← hb,Polynomial.derivative_C,mul_zero,zero_mul,sub_zero,← map_mul] at h
  have hn : (D.wt D.Z:K)*b≠0 := mul_ne_zero (by exact_mod_cast D.high.ne') hb'
  have hs : Sharp D.r D.s u (C a*D.f H) :=
    ⟨h₁,right_ne_zero_of_mul (h.symm ▸ mul_ne_zero (Polynomial.C_ne_zero.mpr hn) hd :
      Polynomial.C (D.r:K)*face D.r D.s u (C a*D.f H)≠0)⟩
  have hH : H≠0 := fun e => hs.ne (by rw [e,map_zero,mul_zero])
  have hc : Sharp D.r D.s 0 (C a) := ⟨bound_C _ _ _,by rw [face_C];exact Polynomial.C_ne_zero.mpr ha⟩
  have h₂ := sharp_unique hs (hc.mul (D.sharp hH))
  rw [h₂,hc.lim.face_mul (D.sharp hH).lim,face_C,← mul_assoc,← map_mul] at h
  have hr : (D.r:K)*a≠0 := mul_ne_zero (by exact_mod_cast D.pos.ne') ha
  refine ⟨H,hH,by unfold u at h₂;omega,(D.wt D.Z:K)*b/((D.r:K)*a),div_ne_zero hn hr,?_⟩
  apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hr)
  rw [← mul_assoc,← map_mul,mul_div_cancel₀ _ hr]
  exact h

end Contact

end
end TruthMines.JacobianElliptic
