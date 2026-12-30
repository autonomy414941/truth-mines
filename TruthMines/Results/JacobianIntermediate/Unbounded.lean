module

public import TruthMines.Results.JacobianIntermediate.Route

/-!
# Bounded functions on all the Newton charts commute with P
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianIntermediate

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive
open JacobianDoubleGap (Sharp sharp_exact sharp_one)

noncomputable section

variable {K : Type*} [Field K]

variable {P Q H F G E Z W T U V : MvPolynomial (Fin 2) K}
variable {m n d k : ℕ} {B : Polynomial K} {z c : K} {A : ℕ → Polynomial K}

variable [CharZero K] [IsAlgClosed K]

private theorem found {X Y : LaurentPolyY K} (hm : 0<m) (hp : PureTop m X)
    (hy : Regular Y) (hj : laurentBracket X Y ≠ 0) :
    ∃ c : K, Seen 1 (X-C c) Y (X-C c) := by
  by_contra! h
  apply hj
  apply hp.dependent hm
  intro c i
  have hx := hp.fiber hm c
  obtain ⟨Z,R,hr,_,hs,hl⟩ := hx.divide ((hy.pow i).weaken (by rw [mul_zero]))
  refine ⟨R,⟨Z,by rw [hr,add_sub_cancel_right]⟩,hs,?_⟩
  have hb : Bound 1 1 (1*0) (1:LaurentPolyY K) := by
    rw [mul_zero]
    exact (sharp_one 1 1).lim
  simpa only [mul_zero,add_zero] using start_bound hm hx (mul_one _).symm hb (h c)
    (n:=i) (T:=Z) (by rw [one_mul,hr]) hl

/-- This detects a pole of T, with no hypothesis on the Jacobian of
P and T other than nonvanishing. The upper weights are simultaneous. -/
theorem unbounded (h : IsPlanarKellerPair P Q) (ht : jacobianBracket P T ≠ 0) :
    ∃ L : Route P Q, 0<L.wt T := by
  let _ : Infinite K := Infinite.of_injective (fun i : ℕ => (i:K)) Nat.cast_injective
  have hp : 0<P.totalDegree := by simpa using fiber_degree h 0
  obtain ⟨bp,fp⟩ := total_top hp rfl
  have he : ∃ t : K, (face 1 1 P.totalDegree (ofPoly P)).eval t ≠ 0 := by
    by_contra! hh
    exact fp (Polynomial.funext fun z => by rw [hh,Polynomial.eval_zero])
  obtain ⟨t,he⟩ := he
  have hj : laurentBracket (beginChart t P) (beginChart t T) ≠ 0 := by
    rw [beginChart_bracket,neg_ne_zero,map_ne_zero_iff _ (beginChart_inj t)]
    exact ht
  obtain ⟨c,g,hg,hc,hg',N,a,r,s,j,_,ha,hu,hs,hr,hx,hn,hj',hy,_⟩ :=
    found hp (orient_top bp he) (beginChart_reg t T) hj
  have hpair : Pair 2 3 (ofPoly P) (ofPoly Q) := by simpa using fiber_pair h 0
  let f := g.comp (beginChart t)
  have hpair' : Pair 2 3 (f P) (f Q) := hg' (orient_pair hpair
    (reg_iff.mpr (isPolynomialSupport_ofPoly _)) (reg_iff.mpr (isPolynomialSupport_ofPoly _)) t)
  have hf : ∀ x, f (MvPolynomial.C x)=C x := fun x => by
    rw [show f=g.comp (beginChart t) by rfl,RingHom.comp_apply,beginChart_C,hc]
  have eq : f P=g (orient t (ofPoly P)-C c)+C c := by
    rw [map_sub,hc,sub_add_cancel]
    rfl
  have hf' : 0<(face r s 0 (f P)).natDegree := by
    rw [eq,face_add,face_C,Polynomial.natDegree_add_C]
    exact hn
  have hp' : Sharp r s 0 (f P) := by
    refine ⟨by rw [eq];exact hx.lim.add (bound_C _ _ _),?_⟩
    intro e
    rw [e,Polynomial.natDegree_zero] at hf'
    contradiction
  refine ⟨⟨f,hg.comp (beginChart_inj t),hf,hpair',r,s,N,a,hr,ha,hs,
    fun hX => hu (beginChart_top t hX),hp',hf'⟩,?_⟩
  exact hj'.trans_eq (wt_sharp hy).symm

theorem has_pole (h : IsPlanarKellerPair P Q) : Nonempty (Pole P Q) := by
  have hj : jacobianBracket P Q≠0 := by
    obtain ⟨c,hc⟩ := h
    rw [hc]
    exact (map_ne_zero_iff MvPolynomial.C (MvPolynomial.C_injective (Fin 2) K)).mpr c.ne_zero
  obtain ⟨L,hL⟩ := unbounded h hj
  exact ⟨⟨L,hL⟩⟩

end
end TruthMines.JacobianIntermediate
