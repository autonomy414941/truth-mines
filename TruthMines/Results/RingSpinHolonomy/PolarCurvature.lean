module

public import TruthMines.Results.RingSpinHolonomy.Statement.SpinLift
public import TruthMines.Results.RingSpinHolonomy.Cartesian
import Mathlib.Tactic.Ring

/-! Curvature components of the regular polar expansion. -/
@[expose] public noncomputable section
open Matrix TruthMines.Core.Geometry.Lorentzian.Coordinate
open scoped ContDiff Topology
namespace TruthMines.Results.RingSpinHolonomy

namespace Polar

variable (p : Polar)

theorem first_mixed :
    p.R 0 1 0 2 = 0 ∧
    p.R 0 2 0 2 = -(p.pq + p.qp) ∧
    p.R 0 3 0 2 = 0 ∧
    p.R 1 2 0 2 = 0 ∧
    p.R 1 3 0 2 = -p.cross ∧
    p.R 2 3 0 2 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [Polar.R, axisR_eq] <;>
    simp only [bracket, firstPartial, _root_.sub_apply, _root_.add_apply,
      ContinuousLinearMap.flip_apply] <;>
    simp [Polar.cart, product, coord, axis]
  ring

theorem second_mixed :
    p.R 0 1 1 2 = 0 ∧
    p.R 0 2 1 2 = 0 ∧
    p.R 0 3 1 2 = p.cross ∧
    p.R 1 2 1 2 = -(p.pq + p.qp) ∧
    p.R 1 3 1 2 = 0 ∧
    p.R 2 3 1 2 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [Polar.R, axisR_eq] <;>
    simp only [bracket, firstPartial, _root_.sub_apply, _root_.add_apply,
      ContinuousLinearMap.flip_apply] <;>
    simp [Polar.cart, product, coord, axis]
  ring

theorem axis_components :
    p.R 0 1 2 3 = -2 * p.cross ∧
    p.R 0 0 0 0 = 0 ∧
    p.R 1 0 1 0 = p.pp - 3*p.cp ∧
    p.R 2 0 2 0 = -(p.pq + p.qp) ∧
    p.R 3 0 3 0 = -(p.pq + p.qp) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [Polar.R, axisR_eq] <;>
    simp only [bracket, firstPartial, _root_.sub_apply, _root_.add_apply,
      ContinuousLinearMap.flip_apply] <;>
    simp [Polar.cart, product, coord, axis] <;> ring

end Polar

end TruthMines.Results.RingSpinHolonomy
