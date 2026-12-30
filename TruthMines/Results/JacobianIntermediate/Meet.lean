module

public import TruthMines.Results.JacobianIntermediate.Evaluate

/-!
# A common exponent and a common residue at every crossing
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianIntermediate

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive
open JacobianDoubleGap (Sharp sharp_exact sharp_one)

noncomputable section

variable {K : Type*} [Field K]

variable {P Q H F G E Z W T U V : MvPolynomial (Fin 2) K}
variable {m n d k l : ℕ} {B : ℕ → Polynomial K} {z c : K} {A : ℕ → Polynomial K}
variable {f : MvPolynomial (Fin 2) K →+* LaurentPolyY K} {r s D w : ℤ}
variable {j : ℤ} {W' : Place K}

/-- Both powers and both residue forms are specified by the given A and B,
before the chart f or the place on its face is chosen. -/
theorem equality_at_meet (ha : Leading A d m k) (hb : Leading B d n l)
    (he : form P A d F G=Q*form P B d F G)
    (hc : ∀ c, f (MvPolynomial.C c)=C c)
    (hp : Sharp r s D (f P)) (hd : 0<D) (hq : Sharp r s j (f Q)) (hj : 0<j)
    (hf : Sharp r s w (f F)) (hg : Sharp r s w (f G))
    (hw : W'.val (face r s w (f G)) < W'.val (face r s w (f F))) :
    n<m ∧ j=↑(m-n:ℕ)*D ∧
    (face r s D (f P))^m * residueForm A d m (face r s w (f F)) (face r s w (f G)) =
      face r s j (f Q) * ((face r s D (f P))^n *
        residueForm B d n (face r s w (f F)) (face r s w (f G))) := by
  obtain ⟨sa,ea⟩ := ha.initial hc hp hd hf hg hw
  obtain ⟨sb,eb⟩ := hb.initial hc hp hd hf hg hw
  rw [he,map_mul] at sa ea
  have h := sharp_unique sa (hq.mul sb)
  have h' : (↑m-↑n)*D=j := by linarith only [h]
  have hmn : n<m := Int.ofNat_lt.mp (sub_pos.mp
    (pos_of_mul_pos_left (h'.trans_gt hj) hd.le))
  rw [h,hq.lim.face_mul sb.lim,eb] at ea
  exact ⟨hmn,by rw [Nat.cast_sub hmn.le,h'],ea.symm⟩

/-- If the first face is linear with root 0 and the second constant,
the excess score of the leading numerator is a fixed multiple of
the order of the parameter. -/
theorem compare_at_meet (ha : Leading A d m k) (hb : Leading B d n l)
    {I J U V : Polynomial K} (hi : I≠0) (hj : J≠0) (hu : U.natDegree=1)
    (hz : U.IsRoot 0) (hv : V≠0) (hv' : V.natDegree=0)
    (hw : W'.val J < W'.val I)
    (he : U^m * residueForm A d m I J = V * (U^n * residueForm B d n I J)) :
    (↑k-↑l)*(W'.val I-W'.val J) = (↑n-↑m)*W'.val Polynomial.X := by
  have hU : U≠0 := by intro h;rw [h,Polynomial.natDegree_zero] at hu;contradiction
  have hV : W'.val V=0 := by
    obtain ⟨b,rfl⟩ := Polynomial.natDegree_eq_zero.mp hv'
    exact W'.const b
  obtain ⟨na,ea⟩ := ha.value W' hi hj hw
  obtain ⟨nb,eb⟩ := hb.value W' hi hj hw
  have h := congrArg W'.val he
  rw [W'.mul (pow_ne_zero m hU) na,W'.mul hv (mul_ne_zero (pow_ne_zero n hU) nb),
    W'.mul (pow_ne_zero n hU) nb,W'.pow hU,W'.pow hU,W'.linear hu hz,hV,ea,eb] at h
  rw [← score_diff hb.le ha.le]
  linarith only [h]

end
end TruthMines.JacobianIntermediate
