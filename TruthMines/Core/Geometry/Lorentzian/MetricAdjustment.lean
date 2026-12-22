module

public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Tactic.Ring

/-!
# The symmetric correction from the covariant derivative of a metric

This finite-dimensional identity is formulated on a topological vector space:
it needs neither a chosen fiber norm nor a definite metric. The order of the
slots is Q(Y,Z)(X) for the covariant derivative in direction X.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace TruthMines.Core.Geometry.Lorentzian.MetricAdjustment
variable {T : Type*} [AddCommGroup T] [TopologicalSpace T] [IsTopologicalAddGroup T]
  [Module ℝ T] [ContinuousSMul ℝ T] [T2Space T] [FiniteDimensional ℝ T]

/-- Lowered three-term metric defect, evaluated in direction `w`. -/
def lowerNum (Q : T →L[ℝ] T →L[ℝ] T →L[ℝ] ℝ) (u v w : T) : ℝ :=
  (1/2:ℝ) * (Q v w u + Q u w v - Q u v w)

/-- The lowered correction as a continuous covector in its last argument. -/
def lower (Q : T →L[ℝ] T →L[ℝ] T →L[ℝ] ℝ) (u v : T) : T →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := lowerNum Q u v
    map_add' := fun x y => by simp [lowerNum,map_add]; ring
    map_smul' := fun a x => by simp [lowerNum,map_smul,smul_eq_mul]; ring }

/-- If Q(Y,Z)(X) = (∇_X g)(Y,Z), the correction to a torsion-free reference
connection is the metric dual of the three-term permutation. -/
def correction (b : T →L[ℝ] T →L[ℝ] ℝ) (Q : T →L[ℝ] T →L[ℝ] T →L[ℝ] ℝ) : T →L[ℝ] T →L[ℝ] T :=
  (LinearMap.mk₂ ℝ (fun u v => b.inverse (lower Q u v))
    (fun x y v => by
      rw [←map_add]; apply congrArg b.inverse; ext w
      change lowerNum Q (x+y) v w = lowerNum Q x v w + lowerNum Q y v w
      simp [lowerNum,map_add]; ring)
    (fun a x v => by
      rw [←map_smul]; apply congrArg b.inverse; ext w
      change lowerNum Q (a • x) v w = a * lowerNum Q x v w
      simp [lowerNum,map_smul,smul_eq_mul]; ring)
    (fun u x y => by
      rw [←map_add]; apply congrArg b.inverse; ext w
      change lowerNum Q u (x+y) w = lowerNum Q u x w + lowerNum Q u y w
      simp [lowerNum,map_add]; ring)
    (fun a u x => by
      rw [←map_smul]; apply congrArg b.inverse; ext w
      change lowerNum Q u (a • x) w = a * lowerNum Q u x w
      simp [lowerNum,map_smul,smul_eq_mul]; ring)).toContinuousBilinearMap

theorem correction_lower (b : T →L[ℝ] T →L[ℝ] ℝ) (hi : b.IsInvertible)
    (Q : T →L[ℝ] T →L[ℝ] T →L[ℝ] ℝ) (u v w : T) :
    b (correction b Q u v) w = (1/2:ℝ) * (Q v w u + Q u w v - Q u v w) := by
  change b (b.inverse (lower Q u v)) w = _
  rw [hi.self_apply_inverse]
  rfl

theorem correction_symmetric (b : T →L[ℝ] T →L[ℝ] ℝ) (hi : b.IsInvertible)
    (Q : T →L[ℝ] T →L[ℝ] T →L[ℝ] ℝ) (hs : ∀ x y v, Q x y v = Q y x v)
    (u v : T) : correction b Q u v = correction b Q v u := by
  apply hi.injective
  ext1 w
  rw [correction_lower b hi,correction_lower b hi,hs u v w]
  ring

theorem correction_metric_identity (b : T →L[ℝ] T →L[ℝ] ℝ) (hi : b.IsInvertible)
    (Q : T →L[ℝ] T →L[ℝ] T →L[ℝ] ℝ) (hs : ∀ x y v, Q x y v = Q y x v) (u v w : T) :
    b (correction b Q u v) w + b (correction b Q u w) v = Q v w u := by
  rw [correction_lower b hi,correction_lower b hi,hs w v u]
  ring
end TruthMines.Core.Geometry.Lorentzian.MetricAdjustment
