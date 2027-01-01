module

public import TruthMines.Core.Geometry.QuaternionRotation

/-!
# Exact Quaternion `B⁴` Rotational Averaging on `SO(3)`

Re-exports the shared quaternion algebra, `SO(3)` rotation map, and exact `B⁴` spherical-cap
volume theorem from `TruthMines.Core.QuaternionRotation`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.RadoBallCovering

export TruthMines.Core.Geometry.QuaternionRotation (
  mk2 mk3 mk4 mk2_0 mk2_1 mk3_0 mk3_1 mk3_2 mk4_0 mk4_1 mk4_2 mk4_3
  eq_of_coords3 eq_of_coords4 norm_sq_eq_two norm_sq_eq_three norm_sq_eq_four
  inner_eq_three e3 norm_e3
  qmul qconj qmul_norm_sq qmul_norm qconj_norm_sq qconj_norm
  qmul_qconj_cancel_left qmul_qconj_cancel_right leftMulIsometry rightMulIsometry
  quatRotMap quatRotMap_norm_sq quatRotMap_norm quatRotMap_mul quatRotMap_qconj_cancel
  quatRotLinearIsometry inner_quatRotMap inner_quatRotMap_left_qconj
  exists_unitQuat_rot_e3 measurable_quatRotMap_const
  swap13 split2x2 volume_preserving_split2x2 volume_b4_cone_eq volume_b4_cap_eq
)

theorem qmul_assoc (a b c : EuclideanSpace ℝ (Fin 4)) :
    qmul (qmul a b) c = qmul a (qmul b c) := by
  ext k
  fin_cases k <;> dsimp only [qmul, mk4] <;> simp <;> ring

end TruthMines.Results.RadoBallCovering
