module

public import TruthMines.Results.JacobianDoubleGap.Evaluation
public import TruthMines.Results.JacobianDoubleGap.Slopes

/-!
# The two fitted expressions and their polynomial specializations
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDoubleGap

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive

noncomputable section

variable {K : Type*} [Field K]

/-- Discrepancy at the second derivative. -/
def lowForm (I : Polynomial K) (P U Z : RatY K) := U-P*Z+ev Z I

/-- Twice the discrepancy for the original second component. -/
def highForm (I J : Polynomial K) (P Q Z : RatY K) :=
  2*Q-P^2*Z+2*P*ev Z I-ev Z J

/-- The lower-order term in the derivative of the second expression. -/
def extra (I J : Polynomial K) := J.derivative - I.derivative^2

def residual (I : Polynomial K) (P Z : RatY K) := P-ev Z I.derivative

def cubic (I J : Polynomial K) (P Z : RatY K) :=
  residual I P Z^3+3*residual I P Z*ev Z (extra I J)

/-- Expressions evaluated in the Laurent polynomial ring. -/
def lower (I : Polynomial K) (P V H : LaurentPolyY K) := V-P*H+subAt H I
def upper (I J : Polynomial K) (P Q H : LaurentPolyY K) :=
  2*Q-P^2*H+2*P*subAt H I-subAt H J

def diff (I : Polynomial K) (P H : LaurentPolyY K) := P-subAt H I.derivative
def energy (I J : Polynomial K) (P H : LaurentPolyY K) :=
  diff I P H^3+3*diff I P H*subAt H (extra I J)

variable (I J : Polynomial K) (P Q Z : LaurentPolyY K)

theorem inc_lower : inc (lower I P Q Z) = lowForm I (inc P) (inc Q) (inc Z) := by
  rw [lower,lowForm,map_add,map_sub,map_mul,inc_subAt]

theorem inc_upper : inc (upper I J P Q Z) = highForm I J (inc P) (inc Q) (inc Z) := by
  simp only [upper,highForm,map_add,map_sub,map_mul,map_pow,map_ofNat,inc_subAt]

theorem inc_diff : inc (diff I P Z) = residual I (inc P) (inc Z) := by
  rw [diff,residual,map_sub,inc_subAt]

theorem inc_energy : inc (energy I J P Z) = cubic I J (inc P) (inc Z) := by
  simp only [energy,cubic,map_add,map_mul,map_pow,map_ofNat,inc_subAt,inc_diff]

theorem low_dy (ht : pderivY P ≠ 0) :
    ham X (lowForm I (inc P) (first P Q) (second P Q)) =
      -(residual I (inc P) (second P Q)*ham X (second P Q)) := by
  rw [lowForm,ham_add,ham_sub,first_dy ht,ham_mul,ham_inc,bracket_X,ham_ev,residual]
  ring

theorem high_dy (ht : pderivY P ≠ 0) :
    ham X (highForm I J (inc P) (inc Q) (second P Q)) =
      2*lowForm I (inc P) (first P Q) (second P Q) * inc (pderivY P) -
      (residual I (inc P) (second P Q)^2+ev (second P Q) (extra I J))*ham X (second P Q) := by
  simp only [highForm,pow_two,ham_sub,ham_add,ham_mul,ham_two,ham_ev,ham_inc,bracket_X]
  rw [extra,map_sub,map_pow,residual,lowForm,← first_clear ht Q]
  ring

theorem upper_dy :
    pderivY (upper I J P Q Z) =
      2*(pderivY Q-(P*Z-subAt Z I)*pderivY P) -
      (diff I P Z^2+subAt Z (extra I J))*pderivY Z := by
  simp only [upper,extra,diff,map_add,map_sub,map_mul,pow_two,pderivY_mul,
    subAt_dy,show pderivY (2:LaurentPolyY K)=0 by
      rw [← map_ofNat (algebraMap K (LaurentPolyY K)) 2]; exact pderivY_C _]
  ring

end
end TruthMines.JacobianDoubleGap
