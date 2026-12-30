module

public import TruthMines.Results.JacobianIntermediate.Extreme
public import TruthMines.Results.JacobianIntermediate.ChainRule
public import TruthMines.Results.JacobianIntermediate.Rigidity

/-!
# At a pole the logarithmic moment has a scalar initial ratio to the original form
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianIntermediate

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive JacobianDoubleGap

noncomputable section

variable {K : Type*} [Field K]

variable {P Q H F G E Z W T U V : MvPolynomial (Fin 2) K}
variable {m n d k : ℕ} {B : Polynomial K} {z c : K} {A : ℕ → Polynomial K}

namespace Lens

variable (L : Lens P Q)

theorem base_scale (hc : c≠0) (hb : B≠0) :
    L.initial (Polynomial.aeval P (Polynomial.C c*B)) =
    Polynomial.C c * L.initial (Polynomial.aeval P B) := by
  rw [map_mul,Polynomial.aeval_C,MvPolynomial.algebraMap_eq,
    L.init_mul (MvPolynomial.C_ne_zero.mpr hc) (L.base_ne hb),
    L.initial_eq (L.constant_sharp hc),L.constants,face_C]

variable [CharZero K]

theorem moment_face (hf : F≠0) (hg : G≠0) (hb : B≠0)
    (hm : 0<m) (hn : 0<n) (ht : A (m+n)≠0) (ho : A 0≠0)
    (he : Polynomial.aeval P B * Q * F^m * G^n = form P A (m+n) F G) :
    L.wt (form P (moment m A) (m+n) F G) = L.wt (form P A (m+n) F G) ∧
    ∃ c : K, c≠0 ∧ L.initial (form P (moment m A) (m+n) F G) =
      Polynomial.C c * L.initial (form P A (m+n) F G) := by
  rcases L.alternatives hf hg hb he with hl|⟨_,hl⟩
  · have hc : (n:K)≠0 := by exact_mod_cast hn.ne'
    have hx : moment m A (m+n)=Polynomial.C (n:K)*A (m+n) := by
      rw [moment,Nat.cast_add,add_sub_cancel_left]
    have ha : moment m A (m+n)≠0 := hx.symm ▸ mul_ne_zero (Polynomial.C_ne_zero.mpr hc) ht
    have h₁ := L.high hf hg hl ht
    have h₂ := L.high hf hg hl ha
    refine ⟨h₂.1.trans h₁.1.symm,n,hc,?_⟩
    rw [h₂.2,h₁.2,hx,L.base_scale hc ht,mul_assoc]
  have hc : -(m:K)≠0 := neg_ne_zero.mpr (by exact_mod_cast hm.ne')
  have hx : moment m A 0=Polynomial.C (-(m:K))*A 0 := by rw [moment,Nat.cast_zero,zero_sub]
  have ha : moment m A 0≠0 := hx.symm ▸ mul_ne_zero (Polynomial.C_ne_zero.mpr hc) ho
  have h₁ := L.low hf hg hl ho (m+n)
  have h₂ := L.low hf hg hl ha (m+n)
  refine ⟨h₂.1.trans h₁.1.symm,-(m:K),hc,?_⟩
  rw [h₂.2,h₁.2,hx,L.base_scale hc ho,mul_assoc]

end Lens

end
end TruthMines.JacobianIntermediate
