module

public import TruthMines.Results.JacobianElliptic.Slide
public import TruthMines.Results.JacobianElliptic.Contact

/-!
# A terminal place over each root of the contact polynomial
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

/-- Transport from the contact to a pole, keeping the entire upper face. -/
structure Leg (D : Contact P Q) (z : K) (L : Pole P Q) : Prop where
  root : (D.init P).IsRoot z
  first : L.r=1
  last : L.s=D.r+D.s-1-D.wt P
  weight : L.wt Q=D.wt Q
  retain : ∀ {F : MvPolynomial (Fin 2) K}, F≠0 →
    Sharp 1 (D.r+D.s-1) (D.wt F) (L.f F) ∧
    (face 1 (D.r+D.s-1) (D.wt F) (L.f F)).natTrailingDegree=(D.init F).rootMultiplicity z

theorem Contact.follow [CharZero K] [IsAlgClosed K] (D : Contact P Q)
    (hz : (D.init P).IsRoot z) : ∃ L : Pole P Q, Leg D z L := by
  let t := Turn.translated D.pos D.s z
  let M := D.r+D.s-1
  let N := D.r+D.r*D.top-1
  have hlo : M≤N := by unfold M N;linarith only [D.cap]
  have carry {F : MvPolynomial (Fin 2) K} (hf : F≠0) :
      Sharp 1 M (D.wt F) (t.f (D.f F)) ∧
      (face 1 M (D.wt F) (t.f (D.f F))).natTrailingDegree=(D.init F).rootMultiplicity z := by
    have he := t.leading (D.sharp hf).lim
    refine ⟨⟨t.push (D.sharp hf).lim,?_⟩,?_⟩
    · rw [he,ne_eq,Polynomial.comp_X_add_C_eq_zero_iff]
      exact D.init_ne hf
    rw [he,← Polynomial.rootMultiplicity_eq_natTrailingDegree]
    rfl
  obtain ⟨hP,hP'⟩ := carry D.pn
  obtain ⟨g,hg,hs,hd⟩ := finish_linear hP (hP'.trans (D.simple hz)) D.first
  let f := g.comp (t.f.comp D.f)
  have ht {F : MvPolynomial (Fin 2) K} (hf : F≠0) :
      Sharp 1 M (D.wt F) (f F) ∧
      (face 1 M (D.wt F) (f F)).natTrailingDegree=(D.init F).rootMultiplicity z := by
    obtain ⟨h₁,h₂⟩ := carry hf
    obtain ⟨h₃,h₄⟩ := hg.keep le_rfl h₁
    exact ⟨h₃,(congrArg Polynomial.natTrailingDegree h₄).trans h₂⟩
  obtain ⟨hQ,hQ'⟩ := ht D.qn
  have hq : Sharp 1 (M-D.wt P) (D.wt Q) (f Q) :=
    lower_constant hQ (hQ'.trans (Polynomial.rootMultiplicity_eq_zero (D.regular hz).2))
      (sub_le_self _ D.first.le)
  have upper {F : MvPolynomial (Fin 2) K} (hf : F≠0) :
      Sharp 1 N (D.r*D.scale*F.totalDegree) (f F) := by
    rw [mul_assoc]
    exact (hg.keep hlo (turn_lift D.pos D.cap z (D.upper hf))).1
  let R : Route P Q := ⟨f,hg.inj.comp ((turn_injective t D.pos).comp D.inj),
    fun c => by simp only [f,RingHom.comp_apply,D.constants,t.constants,hg.const],
    hg.pair (t.pair D.pair),1,M-D.wt P,N,D.r*D.scale,by decide,mul_pos D.pos D.positive,
    by rw [one_mul];exact (sub_le_self _ D.first.le).trans hlo,
    upper,hs,by exact hd.trans_gt (by decide)⟩
  have hQ₀ : R.wt Q=D.wt Q := wt_sharp hq
  exact ⟨⟨R,D.second.trans_eq hQ₀.symm⟩,hz,rfl,rfl,hQ₀,ht⟩

end
end TruthMines.JacobianElliptic
