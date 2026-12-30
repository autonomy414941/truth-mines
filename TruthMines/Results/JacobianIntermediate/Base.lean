module

public import TruthMines.Results.JacobianIntermediate.Initial

/-!
# The initial polynomial of a coefficient over the P-line
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianIntermediate

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive JacobianDoubleGap

noncomputable section

variable {K : Type*} [Field K]

variable {P Q H F G E Z W T U V : MvPolynomial (Fin 2) K}
variable {m n d k : ℕ} {A B : Polynomial K} {z c : K}

/-- Even when the coefficient is zero the bound holds. -/
theorem map_over {f : MvPolynomial (Fin 2) K →+* LaurentPolyY K} {r s : ℤ}
    (hc : ∀ c, f (MvPolynomial.C c) = C c) (hP : Sharp r s 0 (f P)) (B : Polynomial K) :
    Bound r s 0 (f (Polynomial.aeval P B)) ∧
    face r s 0 (f (Polynomial.aeval P B))=B.comp (face r s 0 (f P)) := by
  induction B using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.aeval_C,MvPolynomial.algebraMap_eq,hc,face_C,Polynomial.C_comp]
    exact ⟨bound_C _ _ _,rfl⟩
  | add p q hp hq =>
    rw [map_add,map_add,face_add,Polynomial.add_comp,hp.2,hq.2]
    exact ⟨hp.1.add hq.1,rfl⟩
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,map_mul,map_mul,Polynomial.aeval_X,Polynomial.mul_comp,
      Polynomial.X_comp,← ih.2]
    exact ⟨by simpa only [zero_add] using ih.1.mul hP.lim,
      by simpa only [zero_add] using ih.1.face_mul hP.lim⟩

namespace Lens

variable (L : Lens P Q)

theorem on_base (B : Polynomial K) :
    Bound L.r L.s 0 (L.f (Polynomial.aeval P B)) ∧
    face L.r L.s 0 (L.f (Polynomial.aeval P B))=B.comp (face L.r L.s 0 (L.f P)) :=
  map_over L.constants L.first B

theorem base (hb : B≠0) : Sharp L.r L.s 0 (L.f (Polynomial.aeval P B)) := by
  refine ⟨(L.on_base B).1,?_⟩
  rw [(L.on_base B).2]
  intro he
  obtain ⟨_,hh⟩ := (Polynomial.comp_eq_zero_iff.mp he).resolve_left hb
  have h := congrArg Polynomial.natDegree hh
  rw [L.linear,Polynomial.natDegree_C] at h
  contradiction

include L in
theorem base_ne (hb : B≠0) : Polynomial.aeval P B≠0 :=
  fun he => (L.base hb).ne (by rw [he,map_zero])

theorem base_wt (hb : B≠0) : L.wt (Polynomial.aeval P B)=0 := L.wt_eq (L.base hb)

include L in
theorem q_ne : Q≠0 := fun he => L.second.ne ((congrArg L.f he).trans (map_zero _))

theorem q_wt : L.wt Q=L.j := L.wt_eq L.second

theorem q_initial : ∃ c : K, c≠0 ∧ L.initial Q=Polynomial.C c := by
  obtain ⟨c,hc⟩ := Polynomial.natDegree_eq_zero.mp L.fixed
  exact ⟨c,fun he => L.second.top (by rw [← hc,he,map_zero]),(L.initial_eq L.second).trans hc.symm⟩

end Lens

end
end TruthMines.JacobianIntermediate
