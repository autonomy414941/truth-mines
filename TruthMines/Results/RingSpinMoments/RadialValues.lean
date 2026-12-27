module

public import TruthMines.Results.RingSpinMoments.RadialFactors
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The smooth radial numerators on the two axes and at T = 0. -/
@[expose] public noncomputable section
open Filter Polynomial
open scoped ContDiff Topology
namespace TruthMines.Results.RingSpinMoments

namespace Chart


variable {r : RingData} (q : Profiles r)

@[simp] lemma w_axis : atT (-signed) w = 0 := by simp [w]
@[simp] lemma z_axis : atT signed z = 0 := by simp [z]
@[simp] lemma z_opposite : atT (-signed) z = 2*signed := by simp [z,two_mul]
@[simp] lemma w_opposite : atT signed w = 2*signed := by simp [w,two_mul]
@[simp] lemma w_center : atT 0 w = signed := by simp [w]
@[simp] lemma z_center : atT 0 z = signed := by simp [z]

lemma centerG : G r (U q) = signed * atT 0 (ax q) := by
  simpa using congrArg (atT 0) (G_x q)

lemma centerAx : atT 0 (ay q) = atT 0 (ax q) := by
  simp [ax,ay]

lemma centerScale : D q^2 = algebraMap ℝ R (c r) * atT 0 (ax q) := by
  have h := size_eq q
  rw [centerG] at h
  apply signed_regular.left
  linear_combination h

variable {q} (u : Radial q)

lemma Radial.m_axis :
    atT (-signed) u.m = 4 * atT (-signed) (a q)^2 * atT (-signed) (ay q) := by
  have h := congrArg (atT (-signed)) u.xx
  simp only [radialNumerator,G_x,G_y,map_sub,map_mul,map_pow,vx_axis,z_opposite,
    w_axis,zero_mul,mul_zero,sub_zero,atT_X,neg_sq] at h
  apply ((signed_regular.pow 2).mul twice_regular).left
  linear_combination -h

lemma Radial.n_axis :
    atT signed u.n = 4 * atT signed (b q)^2 * atT signed (ax q) := by
  have h := congrArg (atT signed) u.yy
  simp only [radialNumerator,G_x,G_y,map_sub,map_mul,map_pow,vy_axis,w_opposite,
    z_axis,zero_mul,mul_zero,atT_X,map_neg] at h
  apply ((signed_regular.pow 2).mul twice_regular).left
  linear_combination h

lemma center_flat {m : Pol} (h : signed * atT 0 m = flatTerm q) :
    P r (U q) (U q)*atT 0 m = D q^2 * atT 0 (ax q)*atT 0 (ay q) := by
  have he := leading q
  rw [centerG] at he
  unfold flatTerm at h
  rw [centerG] at h
  rw [centerAx]
  apply (signed_regular.pow 2).left
  linear_combination signed * P r (U q) (U q) * h +
    signed * D q * atT 0 (ax q) * he

end Chart

end TruthMines.Results.RingSpinMoments
