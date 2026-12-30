module

public import TruthMines.Results.JacobianIntermediate.Linear
public import Mathlib.Algebra.MvPolynomial.Nilpotent

/-!
# Charts at poles of Q over the P-line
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

/-- A Laurent chart in which P has a linear face at weight zero and
Q has a nonzero constant face at a strictly positive weight. -/
structure Lens (P Q : MvPolynomial (Fin 2) K) where
  f : MvPolynomial (Fin 2) K →+* LaurentPolyY K
  inj : Function.Injective f
  constants : ∀ c, f (MvPolynomial.C c) = C c
  r : ℤ
  s : ℤ
  j : ℤ
  pos : 0 < r
  pole : 0 < j
  first : Sharp r s 0 (f P)
  second : Sharp r s j (f Q)
  linear : (face r s 0 (f P)).natDegree = 1
  fixed : (face r s j (f Q)).natDegree = 0

theorem fiber_pair (h : IsPlanarKellerPair P Q) (c : K) :
    Pair 2 3 (ofPoly (P-MvPolynomial.C c)) (ofPoly Q) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨⟨by decide,by decide,by decide⟩,a,a.ne_zero,?_⟩
  rw [map_sub,ofPoly_C,laurentBracket_sub_left,laurentBracket_C_left,sub_zero,
    ← ofPoly_jacobianBracket,ha,ofPoly_C]

theorem fiber_degree (h : IsPlanarKellerPair P Q) (c : K) :
    0 < (P-MvPolynomial.C c).totalDegree := by
  by_contra! h₀
  have he := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h₀)
  obtain ⟨a,ha,hj⟩ := (fiber_pair h c).unit
  rw [he,ofPoly_C,laurentBracket_C_left] at hj
  have h' := congrArg (face 1 1 0) hj
  rw [face_C,(bound_zero 1 1 (-1)).face_zero (by decide)] at h'
  exact Polynomial.C_ne_zero.mpr ha h'.symm

theorem fiber_ne (h : IsPlanarKellerPair P Q) (c : K) : P-MvPolynomial.C c≠0 := by
  intro he
  have hn := fiber_degree h c
  rw [he,MvPolynomial.totalDegree_zero] at hn
  exact Nat.lt_irrefl _ hn

theorem from_seen [CharZero K] (h : IsPlanarKellerPair P Q) (t c : K)
    (hs : Seen 1 (beginChart t (P-MvPolynomial.C c)) (beginChart t Q) (beginChart t E)) :
    ∃ (L : Lens P Q) (i : ℤ), Sharp L.r L.s i (L.f E) ∧
      0 < (face L.r L.s i (L.f E)).natDegree := by
  obtain ⟨g,hg,hc,hj,_,_,r,s,j,i,_,_,_,hr,hp,hn,hj',hq,he,hd⟩ := hs
  have hpair := orient_pair (fiber_pair h c)
    (reg_iff.mpr (isPolynomialSupport_ofPoly _))
    (reg_iff.mpr (isPolynomialSupport_ofPoly _)) t
  obtain ⟨h₁,h₂⟩ := degrees_at_zero (hj hpair) hp hn hj' hq
  let f := g.comp (beginChart t)
  have hf : ∀ x, f (MvPolynomial.C x)=C x := fun x => by
    rw [show f=g.comp (beginChart t) by rfl,RingHom.comp_apply,beginChart_C,hc]
  have eq : f P=g (beginChart t (P-MvPolynomial.C c))+C c := by
    rw [← RingHom.comp_apply,show g.comp (beginChart t)=f by rfl,map_sub,hf,sub_add_cancel]
  have hf' : (face r s 0 (f P)).natDegree=1 := by
    rw [eq,face_add,face_C,Polynomial.natDegree_add_C]
    exact h₁
  have hp' : Sharp r s 0 (f P) := by
    refine ⟨by rw [eq];exact hp.lim.add (bound_C _ _ _),?_⟩
    intro hx
    rw [hx,Polynomial.natDegree_zero] at hf'
    contradiction
  exact ⟨⟨f,hg.comp (beginChart_inj t),hf,r,s,j,hr,hj',hp',hq,hf',h₂⟩,i,he,hd⟩

end
end TruthMines.JacobianIntermediate
