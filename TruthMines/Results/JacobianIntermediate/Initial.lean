module

public import TruthMines.Results.JacobianIntermediate.Detect

/-!
# Weights and initial polynomials in a fixed chart
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianIntermediate

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive JacobianDoubleGap

noncomputable section

variable {K : Type*} [Field K]

variable {P Q H F G E Z W T U V : MvPolynomial (Fin 2) K}
variable {m n d k : ℕ} {A B : Polynomial K} {z c : K}

namespace Lens

variable (L : Lens P Q) {b : ℤ}

def wt (F : MvPolynomial (Fin 2) K) := vWeight L.r L.s (L.f F)
def initial (F : MvPolynomial (Fin 2) K) := face L.r L.s (L.wt F) (L.f F)

theorem sharp (hf : F≠0) : Sharp L.r L.s (L.wt F) (L.f F) :=
  sharp_exact L.pos.ne' L.s (fun he => hf (L.inj (he.trans (map_zero _).symm)))

theorem init_ne (hf : F≠0) : L.initial F≠0 := (L.sharp hf).top

theorem wt_eq (h : Sharp L.r L.s b (L.f F)) : L.wt F=b :=
  sharp_unique (sharp_exact L.pos.ne' L.s h.ne) h

theorem initial_eq (h : Sharp L.r L.s b (L.f F)) :
    L.initial F=face L.r L.s b (L.f F) := by rw [initial,L.wt_eq h]

theorem wt_mul (hf : F≠0) (hg : G≠0) : L.wt (F*G)=L.wt F+L.wt G :=
  L.wt_eq (by rw [map_mul];exact (L.sharp hf).mul (L.sharp hg))

theorem init_mul (hf : F≠0) (hg : G≠0) : L.initial (F*G)=L.initial F*L.initial G := by
  rw [initial,L.wt_mul hf hg,map_mul,(L.sharp hf).lim.face_mul (L.sharp hg).lim]
  rfl

theorem wt_pow (hf : F≠0) (n : ℕ) : L.wt (F^n)=↑n*L.wt F :=
  L.wt_eq (by rw [map_pow];exact (L.sharp hf).pow n)

theorem init_pow (hf : F≠0) (n : ℕ) : L.initial (F^n)=L.initial F^n := by
  rw [initial,L.wt_pow hf,map_pow,(L.sharp hf).lim.face_pow]
  rfl

theorem init_dvd (h : F ∣ G) (hg : G≠0) : L.initial F ∣ L.initial G := by
  obtain ⟨H,rfl⟩ := h
  rw [L.init_mul (left_ne_zero_of_mul hg) (right_ne_zero_of_mul hg)]
  exact dvd_mul_right _ _

theorem constant_sharp (hc : c≠0) : Sharp L.r L.s 0 (L.f (MvPolynomial.C c)) := by
  rw [L.constants]
  exact ⟨bound_C _ _ _,by rw [face_C];exact Polynomial.C_ne_zero.mpr hc⟩

theorem unit_wt (hu : IsUnit F) : L.wt F=0 := by
  obtain ⟨c,hc,rfl⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
  exact L.wt_eq (L.constant_sharp hc.ne_zero)

theorem unit_initial (hu : IsUnit F) : IsUnit (L.initial F) := by
  obtain ⟨c,hc,rfl⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
  rw [L.initial_eq (L.constant_sharp hc.ne_zero),L.constants,face_C]
  exact hc.map Polynomial.C

theorem init_fiber (c : K) :
    L.initial (P-MvPolynomial.C c)=face L.r L.s 0 (L.f P)-Polynomial.C c := by
  have he : face L.r L.s 0 (L.f (P-MvPolynomial.C c))=
      face L.r L.s 0 (L.f P)-Polynomial.C c := by
    rw [map_sub,L.constants,face_sub,face_C]
  have h : Sharp L.r L.s 0 (L.f (P-MvPolynomial.C c)) := by
    refine ⟨by rw [map_sub,L.constants];exact L.first.lim.sub (bound_C _ _ _),?_⟩
    intro hh
    have e := congrArg Polynomial.natDegree he
    rw [hh,Polynomial.natDegree_zero,Polynomial.natDegree_sub_C,L.linear] at e
    contradiction
  exact (L.initial_eq h).trans he

end Lens

end
end TruthMines.JacobianIntermediate
