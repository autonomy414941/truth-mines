module

public import TruthMines.Results.RingSpinMoments.ProfilesToFields
import Mathlib.Tactic.Ring

/-! The physical derivatives of x and y in the two radial equations. -/
@[expose] public noncomputable section
open Filter Polynomial
open scoped ContDiff Topology
open TruthMines.Results.RingSpinMoments.Kelvin
namespace TruthMines.Results.RingSpinMoments

namespace Chart


variable {r : RingData} (q : Profiles r)

lemma d_u (v : Moving) :
    pack (dOp v (fieldU q)) = along (U1 q) * pack (dOp v halfDiff) := by
  rw [fieldU,d_composed,map_mul]
  have he : deriv (fun s => q.u s - 1) = deriv q.u :=
    funext fun s => ((q.u_smooth.differentiable (by simp) s).hasDerivAt.sub_const 1).deriv
  have e : ofFun (deriv (fun s => q.u s-1))
      (contDiff_infty_iff_deriv.mp (q.u_smooth.sub (contDiff_const (c := (1:ℝ))))).2 =
      U1 q := same.mpr (EventuallyEq.of_eq he)
  exact congrArg (fun a => along a * pack (dOp v halfDiff)) e

lemma d_d (v : Moving) :
    pack (dOp v (fieldD q)) = along (D1 q) * pack (dOp v halfDiff) := by
  rw [fieldD,d_composed,map_mul]
  rfl

lemma d_b (v : Moving) :
    pack (dOp v (fieldB q)) = along (B1 q) * pack (dOp v halfDiff) := by
  rw [fieldB,d_composed,map_mul]
  rfl

lemma d_X (v : Moving) :
    pack (directional v (fieldX q)) =
      along (U1 q) * pack (dOp v halfDiff) +
      (place X * along (D1 q) * pack (dOp v halfDiff) +
        along (D q) * pack (dOp v halfSum)) +
      (place X^2 * along (B1 q) * pack (dOp v halfDiff) +
        2 * place X * along (B q) * pack (dOp v halfSum)) := by
  rw [← dOp_apply]
  simp only [fieldX,pow_two,map_add,Derivation.leibniz,smul_eq_mul,map_mul,d_u,d_d,d_b,
    pack_half,pack_B,pack_D]
  ring

lemma d_Y (v : Moving) :
    pack (directional v (fieldY q)) =
      along (U1 q) * pack (dOp v halfDiff) -
      (place X * along (D1 q) * pack (dOp v halfDiff) +
        along (D q) * pack (dOp v halfSum)) +
      (place X^2 * along (B1 q) * pack (dOp v halfDiff) +
        2 * place X * along (B q) * pack (dOp v halfSum)) := by
  rw [← dOp_apply]
  simp only [fieldY,pow_two,map_add,map_sub,Derivation.leibniz,smul_eq_mul,map_mul,d_u,d_d,d_b,
    pack_half,pack_B,pack_D]
  ring

lemma d_X_fixed :
    pack (directional radialOne (fieldX q)) =
      place (-2*w*vx q (-1)) := by
  rw [d_X,d_diff_radial,d_sum_radial]
  simp only [vx,A0,A1,A2,map_mul,map_add,map_sub,map_neg,map_one,map_ofNat,
    map_pow,place_C,pack_diff,pack_w,pack_half]
  ring

lemma d_X_ray :
    pack (directional coord (fieldX q)) =
      place (-2*(w*vx q (-1)-z*vx q 1)) := by
  rw [d_X,d_diff_coord,d_sum_coord]
  simp only [vx,A0,A1,A2,w,z,map_mul,map_add,map_sub,map_neg,map_one,map_ofNat,
    map_pow,place_C,pack_diff,pack_t,pack_half]
  ring

lemma d_Y_fixed :
    pack (directional radialOne (fieldY q)) =
      place (-2*w*vy q (-1)) := by
  rw [d_Y,d_diff_radial,d_sum_radial]
  simp only [vy,A0,A1,A2,map_mul,map_add,map_sub,map_neg,map_one,map_ofNat,
    map_pow,place_C,pack_diff,pack_w,pack_half]
  ring

lemma d_Y_ray :
    pack (directional coord (fieldY q)) =
      place (-2*(w*vy q (-1)-z*vy q 1)) := by
  rw [d_Y,d_diff_coord,d_sum_coord]
  simp only [vy,A0,A1,A2,w,z,map_mul,map_add,map_sub,map_neg,map_one,map_ofNat,
    map_pow,place_C,pack_diff,pack_t,pack_half]
  ring

end Chart

end TruthMines.Results.RingSpinMoments
