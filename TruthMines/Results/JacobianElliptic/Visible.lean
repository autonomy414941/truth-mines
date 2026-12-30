module

public import TruthMines.Results.JacobianIntermediate.Vertical
public import TruthMines.Results.JacobianElliptic.Axis

/-!
# Simultaneous detection of the multiplier and a transverse coordinate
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

variable [CharZero K] [IsAlgClosed K]

/-- The choice of factor precedes the choice of chart. -/
theorem visible_factor (h : IsPlanarKellerPair P Q) (hu : ¬IsUnit E) (he : E ∣ P-MvPolynomial.C c) :
    ∃ (L : Pole P Q) (Z : MvPolynomial (Fin 2) K), 0<Z.totalDegree ∧ IsUnit (L.f Z) ∧
      0 < (L.lens.initial E).natDegree := by
  let _ : Infinite K := Infinite.of_injective (fun i : ℕ => (i:K)) Nat.cast_injective
  have hp := fiber_degree h c
  have hn : E≠0 := ne_zero_of_dvd_ne_zero (fiber_ne h c) he
  have hd : 0 < E.totalDegree := by
    by_contra! h₀
    have eq := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h₀)
    have ha : E.coeff 0≠0 := fun hx => hn (eq.trans (by rw [hx,map_zero]))
    apply hu
    rw [eq]
    exact (isUnit_iff_ne_zero.mpr ha).map MvPolynomial.C
  obtain ⟨bp,fp⟩ := total_top hp rfl
  obtain ⟨be,fe⟩ := total_top hd rfl
  have ht : ∃ t : K, (face 1 1 (P-MvPolynomial.C c).totalDegree (ofPoly (P-MvPolynomial.C c)) *
      face 1 1 E.totalDegree (ofPoly E)).eval t ≠ 0 := by
    by_contra! hh
    exact mul_ne_zero fp fe (Polynomial.funext fun z => by rw [hh,Polynomial.eval_zero])
  obtain ⟨t,ht⟩ := ht
  rw [Polynomial.eval_mul] at ht
  obtain ⟨G,hg⟩ := he
  have hs : Seen 1 (beginChart t (P-MvPolynomial.C c)) (beginChart t Q) (beginChart t E) :=
    component_seen hp (orient_top bp (left_ne_zero_of_mul ht)) (beginChart_reg t Q)
      (show beginChart t (P-MvPolynomial.C c)=beginChart t E*beginChart t G by rw [hg,map_mul])
      (beginChart_reg t G) (positive_not_unit (orient_top be (right_ne_zero_of_mul ht)) hd)
      (orient_pair (fiber_pair h c) (reg_iff.mpr (isPolynomialSupport_ofPoly _))
        (reg_iff.mpr (isPolynomialSupport_ofPoly _)) t)

  obtain ⟨g,hg,hc,hj,N,a,r,s,j,i,ha,hl,hs',hr,hp,hn,hj',hq,he,hd⟩ := hs
  have hpair := orient_pair (fiber_pair h c)
    (reg_iff.mpr (isPolynomialSupport_ofPoly _))
    (reg_iff.mpr (isPolynomialSupport_ofPoly _)) t
  obtain ⟨h₁,_⟩ := degrees_at_zero (hj hpair) hp hn hj' hq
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
  have hpair' : Pair 2 3 (f P) (f Q) := by
    have hh : Pair 2 3 (ofPoly P) (ofPoly Q) := by simpa using fiber_pair h 0
    exact hj (orient_pair hh (reg_iff.mpr (isPolynomialSupport_ofPoly _))
      (reg_iff.mpr (isPolynomialSupport_ofPoly _)) t)
  let L : Route P Q := ⟨f,hg.comp (beginChart_inj t),hf,hpair',r,s,N,a,hr,ha,hs',
    fun hX => hl (beginChart_top t hX),hp',by omega⟩
  let D : Pole P Q := ⟨L,hj'.trans_eq (wt_sharp hq).symm⟩
  obtain ⟨Z,hZ,hZ'⟩ := axis t
  have he' : Sharp D.lens.r D.lens.s i (D.lens.f E) := he
  exact ⟨D,Z,hZ,hZ'.map g,by rw [D.lens.initial_eq he'];exact hd⟩

theorem visible (h : IsPlanarKellerPair P Q) (ht : T≠0) (hv : Vertical P T)
    (hn : ¬IsUnit T) :
    ∃ (L : Pole P Q) (Z : MvPolynomial (Fin 2) K), 0<Z.totalDegree ∧ IsUnit (L.f Z) ∧
      0 < (L.lens.initial T).natDegree := by
  obtain ⟨E,hi,hd⟩ := WfDvdMonoid.exists_irreducible_factor hn ht
  obtain ⟨c,hc⟩ := (hv.of_dvd hd).component hi
  obtain ⟨L,Z,hZ,hu,hv'⟩ := visible_factor h hi.not_isUnit hc
  exact ⟨L,Z,hZ,hu,hv'.trans_le
    (Polynomial.natDegree_le_of_dvd (L.lens.init_dvd hd ht) (L.lens.init_ne ht))⟩

end
end TruthMines.JacobianElliptic
