module

public import TruthMines.Results.JacobianElliptic.Chart
public import TruthMines.Results.JacobianElliptic.Scaling

/-!
# The initial polynomial of a function on the base at positive weight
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

namespace Chart
variable (L : Chart K)

theorem fiber (hp : P≠0) (hd : 0<L.wt P) (c : K) :
    L.wt (P-MvPolynomial.C c)=L.wt P ∧ L.init (P-MvPolynomial.C c)=L.init P := by
  have hh : face L.r L.s (L.wt P) (L.f (P-MvPolynomial.C c))=L.init P := by
    rw [map_sub,L.constants,face_sub,(bound_C _ _ c).face_zero hd,sub_zero]
    rfl
  have hs : Sharp L.r L.s (L.wt P) (L.f (P-MvPolynomial.C c)) :=
    ⟨by rw [map_sub,L.constants];exact (L.sharp hp).lim.sub ((bound_C _ _ _).weaken hd.le),
      hh.trans_ne (L.init_ne hp)⟩
  exact ⟨L.wt_eq hs,(L.init_eq hs).trans hh⟩

theorem base_top [IsAlgClosed K] {A : Polynomial K} (hp : P≠0)
    (hd : 0<L.wt P) (ha : A≠0) :
    L.wt (Polynomial.aeval P A)=(A.natDegree:ℤ)*L.wt P ∧
      ∃ c : K, c≠0 ∧ L.init (Polynomial.aeval P A)=Polynomial.C c*(L.init P)^A.natDegree := by
  by_cases hn : A.natDegree=0
  · obtain ⟨a,rfl⟩ := Polynomial.natDegree_eq_zero.mp hn
    have hs := L.scalar (Polynomial.C_ne_zero.mp ha)
    rw [Polynomial.aeval_C,MvPolynomial.algebraMap_eq,L.wt_eq hs,L.init_eq hs,
      L.constants,face_C,Polynomial.natDegree_C,Nat.cast_zero,zero_mul,pow_zero]
    exact ⟨rfl,a,Polynomial.C_ne_zero.mp ha,(mul_one _).symm⟩
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root A
    (Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hn)).ne'
  obtain ⟨B,hb⟩ := Polynomial.dvd_iff_isRoot.mpr hz
  have hb' := right_ne_zero_of_mul (show (Polynomial.X-Polynomial.C z)*B≠0 by rw [← hb];exact ha)
  obtain ⟨hw,c,hc,hi⟩ := base_top hp hd hb'
  have hB : Polynomial.aeval P B≠0 := fun h => (mul_ne_zero (Polynomial.C_ne_zero.mpr hc)
    (pow_ne_zero _ (L.init_ne hp))) (hi.symm.trans (by
      rw [h,init,map_zero]
      exact (bound_zero _ _ (L.wt 0-1)).face_zero (by omega)))
  have hx : P-MvPolynomial.C z≠0 := by
    intro e
    have h₁ := L.sharp hp
    rw [show L.f P=C z by rw [sub_eq_zero.mp e,L.constants]] at h₁
    exact h₁.top ((bound_C _ _ z).face_zero hd)
  rw [hb,map_mul,map_sub,Polynomial.aeval_X,Polynomial.aeval_C,MvPolynomial.algebraMap_eq,
    Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero z) hb',Polynomial.natDegree_X_sub_C,
    L.wt_mul hx hB,L.init_mul hx hB,(L.fiber hp hd z).1,(L.fiber hp hd z).2,hw,hi,
    Nat.cast_add,Nat.cast_one,add_mul,one_mul,pow_add,pow_one]
  exact ⟨rfl,c,hc,by ring⟩
termination_by A.natDegree
decreasing_by
  rw [hb,Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero z) hb',
    Polynomial.natDegree_X_sub_C]
  omega

end Chart

end
end TruthMines.JacobianElliptic
