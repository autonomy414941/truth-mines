module

public import TruthMines.Results.JacobianDoubleGap.Taylor
public import TruthMines.Results.JacobianDoubleGap.Forms

/-!
# Taylor expansions in the second argument of the two fitted expressions
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDoubleGap

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive

noncomputable section

variable {K : Type*} [Field K]

variable [CharZero K] {z w p : RatY K} {m : ℕ} {I J : Polynomial K}

theorem Scale.expand_two (v : Scale K) (hp : v.ok m p) (hz : v.ok 1 z) (hw : v.ok 1 w)
    (hi : I.natDegree ≤ m+1) (hj : J.natDegree ≤ 2*m+1) (q : RatY K) :
    ∃ R, v.ok (2*m-2) R ∧
      2*(highForm I J p q z - highForm I J p q w) =
        2*(residual I p z ^ 2+ev z (extra I J))*(w-z) +
        (-2*residual I p z * ev z I.derivative.derivative +
          ev z (extra I J).derivative)*(w-z)^2 + (w-z)^3*R := by
  obtain ⟨R,hr,er⟩ := v.quadratic hz hw I
  obtain ⟨S,hs,es⟩ := v.quadratic hz hw J
  refine ⟨S-2*(p*R),v.sub (v.grow hs (by omega)) (v.grow (v.times (v.mul hp hr) 2) (by omega)),?_⟩
  simp only [highForm,residual,extra,pow_two,map_mul,map_sub,Polynomial.derivative_mul,map_add]
  linear_combination es - 2*p*er

theorem Scale.expand_three (v : Scale K) (hp : v.ok m p) (hz : v.ok 1 z) (hw : v.ok 1 w)
    (hi : I.natDegree ≤ m+1) (hj : J.natDegree ≤ 2*m+1) (q : RatY K) :
    ∃ R, v.ok (2*m-3) R ∧
      6*(highForm I J p q z - highForm I J p q w) =
        6*(residual I p z ^ 2+ev z (extra I J))*(w-z) +
        3*(-2*residual I p z * ev z I.derivative.derivative +
          ev z (extra I J).derivative)*(w-z)^2 +
        (2*ev z I.derivative.derivative^2 -
          2*residual I p z * ev z I.derivative.derivative.derivative +
          ev z (extra I J).derivative.derivative)*(w-z)^3 + (w-z)^4*R := by
  obtain ⟨R,hr,er⟩ := v.third hz hw I
  obtain ⟨S,hs,es⟩ := v.third hz hw J
  refine ⟨S-2*(p*R),v.sub (v.grow hs (by omega)) (v.grow (v.times (v.mul hp hr) 2) (by omega)),?_⟩
  simp only [highForm,residual,extra,pow_two,map_mul,map_sub,Polynomial.derivative_mul,map_add]
  linear_combination es - 2*p*er

end
end TruthMines.JacobianDoubleGap
