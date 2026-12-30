module

public import TruthMines.Results.JacobianIntermediate.Initial
public import TruthMines.Results.JacobianIntermediate.Vertical

/-!
# Coprime vertical polynomials have no common initial root
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianIntermediate

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive JacobianDoubleGap

noncomputable section

variable {K : Type*} [Field K]

variable {P Q H F G E Z W T U V : MvPolynomial (Fin 2) K}
variable {m n d k : ℕ} {A B : Polynomial K} {z c : K}

theorem init_factor (L : Lens P Q) (hf : F≠0) (hz : (L.initial F).eval z=0) :
    ∃ E, Irreducible E ∧ E ∣ F ∧ (L.initial E).eval z=0 := by
  induction F using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hf rfl).elim
  | unit u hu =>
    exact (((L.unit_initial hu).map (Polynomial.evalRingHom z)).ne_zero hz).elim
  | mul a i ha hi ih =>
    rw [L.init_mul hi.ne_zero ha,Polynomial.eval_mul] at hz
    rcases mul_eq_zero.mp hz with e|e
    · exact ⟨i,hi,dvd_mul_right _ _,e⟩
    obtain ⟨E,hE,hd,he⟩ := ih ha e
    exact ⟨E,hE,dvd_mul_of_dvd_right hd _,he⟩

theorem fiber_root (h : IsPlanarKellerPair P Q) (L : Lens P Q)
    (he : E ∣ P-MvPolynomial.C c) (hz : (L.initial E).eval z=0) :
    (face L.r L.s 0 (L.f P)).eval z=c := by
  obtain ⟨D,hD⟩ := L.init_dvd he (fiber_ne h c)
  rw [L.init_fiber] at hD
  have hh := congrArg (Polynomial.eval z) hD
  rw [Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_mul,hz,zero_mul] at hh
  exact sub_eq_zero.mp hh

theorem separated [IsAlgClosed K] (h : IsPlanarKellerPair P Q) (L : Lens P Q)
    (hf : F≠0) (hg : G≠0) (vf : Vertical P F) (vg : Vertical P G)
    (hr : IsRelPrime F G) (hfz : (L.initial F).eval z=0) (hgz : (L.initial G).eval z=0) :
    False := by
  obtain ⟨E,hE,he,hez⟩ := init_factor L hf hfz
  obtain ⟨D,hD,hd,hdz⟩ := init_factor L hg hgz
  obtain ⟨a,ha⟩ := (vf.of_dvd he).component hE
  obtain ⟨b,hb⟩ := (vg.of_dvd hd).component hD
  have e := (fiber_root h L ha hez).symm.trans (fiber_root h L hb hdz)
  subst b
  have hx := ((hr.of_dvd_left he).of_dvd_right hd).mul_dvd ha hb
  have hn := Polynomial.natDegree_le_of_dvd (L.init_dvd hx (fiber_ne h a))
    (L.init_ne (fiber_ne h a))
  rw [L.init_fiber,Polynomial.natDegree_sub_C,L.linear,L.init_mul hE.ne_zero hD.ne_zero,
    Polynomial.natDegree_mul (L.init_ne hE.ne_zero) (L.init_ne hD.ne_zero)] at hn
  have pos {A : Polynomial K} (hn : A≠0) (hz : A.eval z=0) : 0<A.natDegree := by
    have ht := Polynomial.natDegree_le_of_dvd
      (Polynomial.dvd_iff_isRoot.mpr (show A.IsRoot z from hz)) hn
    rw [Polynomial.natDegree_X_sub_C] at ht
    exact ht
  have h₁ := pos (L.init_ne hE.ne_zero) hez
  have h₂ := pos (L.init_ne hD.ne_zero) hdz
  omega

end
end TruthMines.JacobianIntermediate
