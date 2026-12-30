module

public import TruthMines.Results.JacobianElliptic.Chart

/-!
# A transverse coordinate with constant initial polynomial
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianElliptic

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive
open JacobianDoubleGap (Sharp sharp_exact sharp_one)
open JacobianIntermediate

noncomputable section

variable {K : Type*} [Field K]

variable {P Q F G E H Z T : MvPolynomial (Fin 2) K}
variable {r s d j w i l u v : ℤ} {z c : K} {A B : Polynomial K}
variable {f : MvPolynomial (Fin 2) K →+* LaurentPolyY K}

/-- A linear coordinate becomes a Laurent unit before following the branch. -/
theorem axis (t : K) :
    ∃ Z : MvPolynomial (Fin 2) K, 0<Z.totalDegree ∧ IsUnit (beginChart t Z) := by
  let Z : MvPolynomial (Fin 2) K := MvPolynomial.X 1-MvPolynomial.C t*MvPolynomial.X 0
  have he : beginChart t Z=X := by
    rw [beginChart_eq,orient]
    have h : shearAut (-1) t (ofPoly Z)=Y := by
      unfold Z
      rw [map_sub,map_mul,ofPoly_X_one,ofPoly_C,ofPoly_X_zero,map_sub,map_mul,
        shearAut_Y,shearAut_C,shearAut_X,C_eq_monom,X,monom_mul_monom]
      simp
    rw [h,← ofPoly_X_one,toPoly_ofPoly,swapPoly_X_one,ofPoly_X_zero]
  refine ⟨Z,?_,by rw [he];exact ⟨⟨X,XInv,X_mul_XInv,(mul_comm _ _).trans X_mul_XInv⟩,rfl⟩⟩
  by_contra! hn
  have e := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hn)
  have h := congrArg (fun A => laurentBracket A (Y:LaurentPolyY K)) he
  rw [e,beginChart_C,laurentBracket_C_left,laurentBracket_X_Y] at h
  exact zero_ne_one h

theorem unit_face {F : LaurentPolyY K} (hu : IsUnit F)
    (hh : Sharp 1 i d F) (hd : 0<d) (hr : 0<r) (s : ℤ) :
    0<vWeight r s F ∧ (face r s (vWeight r s F) F).natDegree=0 := by
  obtain ⟨G,hg⟩ := hu.exists_right_inv
  have hn := ne_zero_of_eq_one hg
  have hm := (vWeight_and_leadForm_mul 0 1 hu.ne_zero (right_ne_zero_of_mul hn)).1
  have h₁ := (vWeight_and_leadForm_mul 0 1
    (one_ne_zero : (1:LaurentPolyY K)≠0) one_ne_zero).1
  rw [one_mul] at h₁
  rw [hg] at hm
  obtain ⟨p,hp,_⟩ := exists_mem_support_weight_eq_vWeight 0 1 (right_ne_zero_of_mul hn)
  have h₂ := weight_le_vWeight (ρ:=0) (σ:=1) hp
  have zero (q) (hq : q∈F.coeff.support) : q.2=0 := by
    have h₃ := weight_le_vWeight (ρ:=0) (σ:=1) hq
    simp only [weight,zero_mul,one_mul,zero_add] at h₂ h₃
    omega
  constructor
  · obtain ⟨u,hu,he⟩ := top_point hh.top
    apply lt_of_lt_of_le _ (weight_le_vWeight hu)
    have hx : (face 1 i d F).natDegree=0 := zero _ hu
    simp only [weight,hx,Nat.cast_zero,mul_zero,one_mul,add_zero] at he ⊢
    exact mul_pos hr (he.trans_gt hd)
  obtain ⟨_,h,_⟩ := top_point (sharp_exact hr.ne' s hu.ne_zero).top
  exact zero _ h

end
end TruthMines.JacobianElliptic
