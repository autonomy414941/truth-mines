module

public import TruthMines.Results.KerrDeSitterKillingObstruction.Factors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Inverting both metric blocks on the open exterior. -/
@[expose] public noncomputable section
open Set Filter Matrix
open scoped Topology
open TruthMines.Core.Geometry.Lorentzian.Coordinate
namespace TruthMines.Results.KerrDeSitterKillingObstruction

namespace Parameters

/-- Inverse of the cyclic block as a sum of two rank-one forms. -/
def inverse (b : Parameters) (p : V) : Mat :=
  let r := p 0
  let x := p 1
  let k := b.Ξ^2 / (b.σ r x * b.Δ r * b.J x)
  let t := k*((b.a*(1-x^2))^2*b.Δ r - b.A r ^ 2*b.J x)
  let m := k*b.a*((1-x^2)*b.Δ r - b.A r*b.J x)
  let f := k*(b.Δ r-b.a^2*b.J x)
  !![b.Δ r / b.σ r x, 0, 0, 0;
     0, b.J x / b.σ r x, 0, 0;
     0, 0, t, m;
     0, 0, m, f]

private theorem block (a A D J s c z : ℝ) (h : A-a^2*s = z)
    (hd : D ≠ 0) (hj : J ≠ 0) (hc : c ≠ 0) (hz : z ≠ 0) :
    (!![D/z, 0, 0, 0;
        0, J/z, 0, 0;
        0, 0, c/(z*D*J)*((a*s)^2*D-A^2*J), c/(z*D*J)*a*(s*D-A*J);
        0, 0, c/(z*D*J)*a*(s*D-A*J), c/(z*D*J)*(D-a^2*J)] : Mat) *
    !![z/D, 0, 0, 0;
       0, z/J, 0, 0;
       0, 0, (-D+a^2*J)/(c*z), a*(s*D-A*J)/(c*z);
       0, 0, a*(s*D-A*J)/(c*z), (A^2*J-(a*s)^2*D)/(c*z)] = 1 := by
  subst z
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_four] <;>
    field_simp <;> ring

theorem Exterior.inv {b : Parameters} {l u : ℝ} (h : b.Exterior l u) {p : V}
    (hr : p 0 ∈ Ioo l u) (hx : p 1 ∈ Ioo (-1) 1) :
    (b.metric p)⁻¹ = b.inverse p := by
  apply Matrix.inv_eq_left_inv
  exact block b.a (b.A (p 0)) (b.Δ (p 0)) (b.J (p 1)) (1-p 1 ^ 2) (b.Ξ^2)
    (b.σ (p 0) (p 1)) (by unfold σ A; ring) (h.delta hr).ne' (h.angular hx).ne'
    (pow_ne_zero 2 h.xi.ne') (h.sig hr _).ne'

end Parameters

end TruthMines.Results.KerrDeSitterKillingObstruction
