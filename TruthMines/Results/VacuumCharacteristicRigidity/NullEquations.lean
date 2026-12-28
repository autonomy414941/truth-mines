module
public import TruthMines.Results.VacuumCharacteristicRigidity.AngularSource
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! # The scalar optical equations in a rotating screen basis -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
namespace TruthMines.Results.VacuumCharacteristicRigidity

namespace Spin

variable (s : Spin ℝ) (d : Fin 4 → Spin ℝ)
  (ric : ∀ i j, s.contraction d i j = 0)
  (ro : ∀ i j, s.screenRic d 0 i j = 0)
  (ri : ∀ i j, s.screenRic d 1 i j = 0)

include ric in
theorem ray_zero : (d 0).a = -s.square := by
  have h := s.ray d
  rw [ric] at h
  linarith

include ro in
theorem l_zero : (d 0).l = -s.a*s.l + s.trSource d 1 := by
  have h := s.trace_out d
  rw [ro,ro] at h
  linarith

include ri in
theorem a_zero : (d 1).a = -(1+s.κ+s.l)*s.a + s.trSource d (-1) := by
  have h := s.trace_inn d
  rw [ri,ri] at h
  linarith

include ro ric in
theorem kappa_zero : (d 0).κ = s.a*s.l/2 - s.pair + s.lapseSource d := by
  have h := s.lapse d
  rw [ric] at h
  unfold pair
  linarith [s.l_zero d ro]

include ro in
theorem shear_zero :
    2*(2*s.h*(d 0).h+2*s.k*(d 0).k) =
      -s.a*s.shear - s.l*s.pair + s.shearForce d := by
  have h := s.diag_out d
  have k := s.mix_out d
  rw [ro,ro] at h
  rw [ro] at k
  unfold shear pair shearForce
  linear_combination -4*s.h*h - 4*s.k*k

include ri in
theorem exterior_zero :
    (2*s.a*(d 1).a)/2 + 2*(2*s.x*(d 1).x + 2*s.y*(d 1).y) =
      -(2+2*s.κ+s.l)*s.square - s.l*s.a^2/2 - s.a*s.pair + s.exteriorForce d := by
  have x := s.diag_inn d
  have y := s.mix_inn d
  rw [ri,ri] at x
  rw [ri] at y
  unfold square pair exteriorForce
  linear_combination s.a * s.a_zero d ri - 4*s.x*x - 4*s.y*y

include ri ro in
theorem drift_zero (u v t : ℝ)
    (h : t - (d 1).a = (1+s.κ)*s.a + 4*(s.p*u+s.q*v)) :
    t - (d 0).l = s.drift d u v := by
  have a := s.a_zero d ri
  have l := s.l_zero d ro
  unfold trSource at a l
  unfold drift
  linarith

end Spin

end TruthMines.Results.VacuumCharacteristicRigidity
