module

public import TruthMines.Results.JacobianDoubleGap.Forms

/-!
# Cubic expression for the Jacobian
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDoubleGap

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive

noncomputable section

variable {K : Type*} [Field K]

variable (I J : Polynomial K) (P Q Z : LaurentPolyY K)

theorem upper_bracket :
    2*laurentBracket P Q =
      laurentBracket P (upper I J P Q Z) +
        (diff I P Z^2+subAt Z (extra I J))*laurentBracket P Z := by
  simp only [upper,extra,diff,laurentBracket_sub_right,laurentBracket_add_right,
    subAt_deriv,laurentBracket_mul_right,laurentBracket_self,pow_two,map_mul,map_sub,
    show laurentBracket P 2 = 0 by
      rw [← map_ofNat (algebraMap K (LaurentPolyY K)) 2];exact laurentBracket_C_right _ _]
  ring

theorem diff_bracket : laurentBracket (diff I P Z) Z = laurentBracket P Z := by
  rw [laurentBracket_skew,diff,laurentBracket_sub_right,subAt_deriv,laurentBracket_self,
    mul_zero,sub_zero,laurentBracket_skew,neg_neg]

theorem energy_bracket :
    6*laurentBracket P Q =
      3*laurentBracket P (upper I J P Q Z) + laurentBracket (energy I J P Z) Z := by
  have hx : laurentBracket (subAt Z (extra I J)) Z=0 := by
    rw [laurentBracket_skew,subAt_deriv,laurentBracket_self,mul_zero,neg_zero]
  rw [energy,laurentBracket_add_left,laurentBracket_pow_left,laurentBracket_mul_left,hx,
    laurentBracket_mul_left,show laurentBracket 3 Z = 0 by
      rw [← map_ofNat (algebraMap K (LaurentPolyY K)) 3];exact laurentBracket_C_left _ _,
    diff_bracket]
  rw [show C (↑(3:ℕ):K) = 3 by
    change algebraMap K (LaurentPolyY K) _ = _
    rw [map_natCast];norm_num]
  norm_num
  linear_combination 3 * upper_bracket I J P Q Z

theorem low_ham (P : LaurentPolyY K) (U W : RatY K) :
    ham P (lowForm I (inc P) U W) = ham P U - residual I (inc P) W * ham P W := by
  rw [lowForm,ham_add,ham_sub,ham_mul,ham_inc,laurentBracket_self,map_zero,ham_ev,residual]
  ring

theorem high_ham (P Q : LaurentPolyY K) (W : RatY K) :
    ham P (highForm I J (inc P) (inc Q) W) =
      2*inc (laurentBracket P Q) -
        (residual I (inc P) W^2+ev W (extra I J))*ham P W := by
  simp only [highForm,pow_two,ham_sub,ham_add,ham_mul,ham_two,ham_inc,laurentBracket_self,
    map_zero,ham_ev,extra,map_sub,map_mul,residual]
  ring

end
end TruthMines.JacobianDoubleGap
