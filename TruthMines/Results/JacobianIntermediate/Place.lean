module

public import TruthMines.Results.JacobianIntermediate.Term
public import TruthMines.Results.JacobianConsecutive.Determinant

/-!
# Two orders on a transverse projective line
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianIntermediate

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive
open JacobianDoubleGap (Sharp sharp_exact sharp_one)

noncomputable section

variable {K : Type*} [Field K]

/-- Pole orders, including the order at infinity. -/
structure Place (K : Type*) [Field K] extends WeightFn (Polynomial K) where
  const : ∀ c, val (Polynomial.C c)=0

namespace Place

def finite (z : K) : Place K where
  val p := -(p.rootMultiplicity z:ℤ)
  mul ha hb := by rw [Polynomial.rootMultiplicity_mul (mul_ne_zero ha hb),Nat.cast_add,neg_add]
  add _ _ h := by
    have := Polynomial.rootMultiplicity_add z h
    omega
  const c := by rw [Polynomial.rootMultiplicity_C,Nat.cast_zero,neg_zero]

def infinity : Place K where
  val p := p.natDegree
  mul ha hb := by rw [Polynomial.natDegree_mul ha hb,Nat.cast_add]
  add := by
    intro p q _ _ _
    have := Polynomial.natDegree_add_le p q
    omega
  const c := by rw [Polynomial.natDegree_C,Nat.cast_zero]

theorem linear (W : Place K) {A : Polynomial K} (hd : A.natDegree=1) (hz : A.IsRoot 0) :
    W.val A = W.val Polynomial.X := by
  have hn : A≠0 := by intro e;rw [e,Polynomial.natDegree_zero] at hd;contradiction
  have he : A.degree=1 := by rw [Polynomial.degree_eq_natDegree hn,hd,Nat.cast_one]
  have h := Polynomial.eq_X_add_C_of_degree_eq_one he
  rw [Polynomial.coeff_zero_eq_eval_zero,Polynomial.IsRoot.def.mp hz,map_zero,add_zero] at h
  have hc := Polynomial.C_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hn)
  conv_lhs => rw [h]
  rw [W.mul hc Polynomial.X_ne_zero,W.const,zero_add]

theorem at_zero : (finite (0:K)).val Polynomial.X = -1 := by
  change -((Polynomial.X : Polynomial K).rootMultiplicity 0:ℤ) = -1
  rw [Polynomial.rootMultiplicity_eq_natTrailingDegree,map_zero,add_zero,Polynomial.comp_X]
  simp

/-- A zero of the quotient I/J at 0 forces a pole somewhere else,
allowing infinity. -/
theorem away [IsAlgClosed K] {I J : Polynomial K} (hj : J≠0)
    (hl : J.rootMultiplicity 0<I.rootMultiplicity 0) :
    ∃ W : Place K, W.val J<W.val I ∧ 0≤W.val Polynomial.X := by
  rcases lt_or_ge J.natDegree I.natDegree with hd|hd
  · refine ⟨infinity,?_,?_⟩
    · exact Int.ofNat_lt.mpr hd
    exact Int.natCast_nonneg _
  have ht : I.natDegree<(J*Polynomial.X).natDegree := by
    rw [Polynomial.natDegree_mul hj Polynomial.X_ne_zero,Polynomial.natDegree_X]
    omega
  obtain ⟨z,hz⟩ := missing_order ht
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hj Polynomial.X_ne_zero)] at hz
  have hn : z≠0 := by
    intro e
    subst z
    have hx : -((Polynomial.X:Polynomial K).rootMultiplicity 0:ℤ) = -1 := at_zero
    omega
  have he : (Polynomial.X:Polynomial K).rootMultiplicity z=0 :=
    Polynomial.rootMultiplicity_eq_zero (by rw [Polynomial.IsRoot.def,Polynomial.eval_X];exact hn)
  rw [he,add_zero] at hz
  exact ⟨finite z,neg_lt_neg (Int.ofNat_lt.mpr hz),show 0 ≤
    -((Polynomial.X:Polynomial K).rootMultiplicity z:ℤ) by rw [he];decide⟩

end Place

end
end TruthMines.JacobianIntermediate
