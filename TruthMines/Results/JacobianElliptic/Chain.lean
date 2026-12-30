module

public import TruthMines.Results.JacobianElliptic.Estimate
public import TruthMines.Results.JacobianIntermediate.Unbounded

/-!
# The scalar Jacobian of a Laurent chart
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

private theorem chain_var (hc : ∀ c, f (MvPolynomial.C c)=C c)
    (P : MvPolynomial (Fin 2) K) (a : LaurentPolyY K)
    (h : ∀ i, laurentBracket (f P) (f (MvPolynomial.X i))=
      a*f (jacobianBracket P (MvPolynomial.X i))) (Q : MvPolynomial (Fin 2) K) :
    laurentBracket (f P) (f Q)=a*f (jacobianBracket P Q) := by
  induction Q using MvPolynomial.induction_on with
  | C b => rw [hc,laurentBracket_C_right,jacobianBracket_C_right,map_zero,mul_zero]
  | add F G hf hg =>
    rw [map_add,laurentBracket_add_right,jacobianBracket_add_right,map_add,hf,hg,mul_add]
  | mul_X F i hf =>
    rw [map_mul,laurentBracket_mul_right,bracket_mul,map_add,map_mul,map_mul,h,hf]
    ring

theorem change_bracket (hc : ∀ c, f (MvPolynomial.C c)=C c)
    (P Q : MvPolynomial (Fin 2) K) :
    laurentBracket (f P) (f Q)=
      laurentBracket (f (MvPolynomial.X 0)) (f (MvPolynomial.X 1))*f (jacobianBracket P Q) := by
  apply chain_var hc
  intro i
  rw [laurentBracket_skew,jacobianBracket_skew,map_neg,mul_neg]
  congr 1
  apply chain_var hc
  intro j
  fin_cases i <;> fin_cases j
  · rw [laurentBracket_self,jacobianBracket_self,map_zero,mul_zero]
  · simp [jacobianBracket,MvPolynomial.pderiv_X]
  · rw [laurentBracket_skew]
    simp [jacobianBracket,MvPolynomial.pderiv_X]
  rw [laurentBracket_self,jacobianBracket_self,map_zero,mul_zero]

/-- Chart determinants remain nonzero scalars through ramification and shearing. -/
def Preserves (f : MvPolynomial (Fin 2) K →+* LaurentPolyY K) : Prop :=
  ∃ c : K, c≠0 ∧ ∀ U V, laurentBracket (f U) (f V)=C c*f (jacobianBracket U V)

theorem preserves_of_pair (h : IsPlanarKellerPair P Q)
    (hc : ∀ c, f (MvPolynomial.C c)=C c) (hj : Pair 2 3 (f P) (f Q)) : Preserves f := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨c,hc',hj'⟩ := hj.unit
  rw [change_bracket hc,ha,hc] at hj'
  refine ⟨c/(a:K),div_ne_zero hc' a.ne_zero,fun U V => ?_⟩
  have cm (b d : K) : C (b*d)=C b*C d := by rw [← ofPoly_C,map_mul,map_mul,ofPoly_C,ofPoly_C]
  have co : C (1:K)=1 := by rw [← ofPoly_C,map_one,map_one]
  rw [change_bracket hc,div_eq_mul_inv,cm,← hj',mul_assoc _ (C (a:K)),← cm,
    mul_inv_cancel₀ a.ne_zero,co,mul_one]

end
end TruthMines.JacobianElliptic
