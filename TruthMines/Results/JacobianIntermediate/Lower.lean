module

public import TruthMines.Results.JacobianIntermediate.Start
public import TruthMines.Results.JacobianIntermediate.Fraction
public import TruthMines.Core.Algebra.Polynomial.PlanarJacobian.Calculus

/-!
# Reducing the second degree by shears over the base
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
variable {x y t u v : Plane K}

theorem subtract_base (h : IsPlanarKellerPair P Q) (B : Polynomial K) :
    IsPlanarKellerPair P (Q-Polynomial.aeval P B) := by
  obtain ⟨a,ha⟩ := h
  have he := jacobianBracket_add_right P (Q-Polynomial.aeval P B) (Polynomial.aeval P B)
  rw [sub_add_cancel,bracket_base,add_zero] at he
  exact ⟨a,he.symm.trans ha⟩

theorem Larger.subtract (h : Larger P Q x) (B : Polynomial K) :
    Larger P (Q-Polynomial.aeval P B) x := by
  refine ⟨?_,fun e => h.outside ?_⟩
  · rw [map_sub]
    exact (generated P x).sub_mem h.inside (ground_le _ (base_mem P _))
  apply (show generated P (inc (Q-Polynomial.aeval P B)) ≤ generated P (inc Q) from ?_) e
  rw [generated,IntermediateField.adjoin_simple_le_iff,map_sub]
  exact (generated P (inc Q)).sub_mem (gen_var P _) (ground_le _ (base_mem P _))

theorem degrees_positive (h : IsPlanarKellerPair P Q) :
    0<P.totalDegree ∧ 0<Q.totalDegree := by
  refine ⟨by simpa using fiber_degree h 0,?_⟩
  obtain ⟨a,ha⟩ := h
  by_contra! hn
  have e := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hn)
  have hh : jacobianBracket P Q=0 := by rw [e,jacobianBracket_C_right]
  rw [ha] at hh
  exact a.ne_zero (MvPolynomial.C_injective (Fin 2) K (hh.trans (map_zero _).symm))

private theorem drop (h : IsPlanarKellerPair P Q) (he : Q.totalDegree=P.totalDegree*n)
    (hc : face 1 1 Q.totalDegree (ofPoly Q) =
      Polynomial.C c*(face 1 1 P.totalDegree (ofPoly P))^n) :
    (Q-Polynomial.aeval P (Polynomial.C c*Polynomial.X^n)).totalDegree<Q.totalDegree := by
  let B := Polynomial.C c*Polynomial.X^n
  let R := Q-Polynomial.aeval P B
  have hn := (degrees_positive (subtract_base h B)).2
  have hr : R≠0 := fun e => hn.ne' (by change R.totalDegree=0;rw [e,MvPolynomial.totalDegree_zero])
  have hp := total_sharp (show P≠0 from fun e => (degrees_positive h).1.ne'
    (by rw [e,MvPolynomial.totalDegree_zero]))
  have hq := total_sharp (show Q≠0 from fun e => (degrees_positive h).2.ne'
    (by rw [e,MvPolynomial.totalDegree_zero]))
  have hu := (bound_C 1 1 c).mul (hp.lim.pow n)
  have hv := (bound_C 1 1 c).face_mul (hp.lim.pow n)
  have hw : (0:ℤ)+↑n*P.totalDegree=Q.totalDegree := by rw [he,Nat.cast_mul];ring
  rw [hw] at hu
  rw [hw,face_C,hp.lim.face_pow] at hv
  have e : ofPoly R=ofPoly Q-C c*ofPoly P^n := by
    unfold R B
    rw [map_sub,map_mul,map_pow,Polynomial.aeval_X,Polynomial.aeval_C,MvPolynomial.algebraMap_eq,
      map_mul,map_pow,ofPoly_C]
  have hb : Bound 1 1 Q.totalDegree (ofPoly R) := by rw [e];exact hq.lim.sub hu
  have ht : face 1 1 Q.totalDegree (ofPoly R)=0 := by rw [e,face_sub,hv,hc,sub_self]
  have hh := total_sharp hr
  have hh' := vWeight_le_of_bound hh.ne hb
  rw [wt_sharp hh] at hh'
  apply Int.ofNat_lt.mp
  apply hh'.lt_of_ne
  intro he'
  rw [← he'] at ht
  exact hh.top ht

theorem lower [CharZero K] (h : IsPlanarKellerPair P Q) (hd : P.totalDegree ∣ Q.totalDegree)
    (hl : 2<P.totalDegree+Q.totalDegree) :
    ∃ B : Polynomial K, (Q-Polynomial.aeval P B).totalDegree<Q.totalDegree := by
  obtain ⟨n,he⟩ := hd
  obtain ⟨hp,hq⟩ := degrees_positive h
  obtain ⟨bp,fp⟩ := total_top hp rfl
  obtain ⟨bq,fq⟩ := total_top hq rfl
  have hh := bp.face_bracket bq
  have hu : Linked P.totalDegree Q.totalDegree (face 1 1 P.totalDegree (ofPoly P))
      (face 1 1 Q.totalDegree (ofPoly Q)) := by
    obtain ⟨a,ha⟩ := h
    rw [← ofPoly_jacobianBracket,ha,ofPoly_C,(bound_C 1 1 (a:K)).face_zero (by omega),
      mul_zero] at hh
    exact sub_eq_zero.mp hh.symm
  have e : Linked (↑P.totalDegree*1) (↑P.totalDegree*↑n)
      (face 1 1 P.totalDegree (ofPoly P)) (face 1 1 Q.totalDegree (ofPoly Q)) := by
    rw [mul_one,← Nat.cast_mul,← he]
    exact hu
  obtain ⟨c,_,hc⟩ := (e.cancel (by exact_mod_cast hp.ne')).integral fp fq
  exact ⟨_,drop h he hc⟩

end
end TruthMines.JacobianIntermediate
