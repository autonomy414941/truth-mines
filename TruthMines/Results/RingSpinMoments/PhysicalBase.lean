module

public import TruthMines.Results.RingSpinMoments.ActualMetric
public import TruthMines.Results.RingSpinMoments.PhysicalPolynomials
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The two radial identities in the physical frame, including both
axes. The common denominator is a unit at the inversion point. -/
@[expose] public noncomputable section
open Filter Polynomial
open scoped ContDiff Topology
open TruthMines.Results.RingSpinMoments.Kelvin
namespace TruthMines.Results.RingSpinMoments

namespace Chart


variable {r : RingData} {q : Profiles r} {u : Radial q} (v : Components q u)

lemma gap (q : Profiles r) : x q - y q = 2 * X * C (D q) := by
  unfold x y
  ring

lemma polynomial_first (u : Radial q) :
    (x q-y q)^2 * G r (x q)*G r (y q)*(w*rad q u.m - w*z*rad q u.cross) =
      den q * (P r (x q) (y q) *
        ((-2*(w*vx q (-1)-z*vx q 1)) * (-2*w*vx q (-1))* G r (y q) -
         (-2*(w*vy q (-1)-z*vy q 1)) * (-2*w*vy q (-1))* G r (x q))) := by
  have h : (-2*(w*vx q (-1)-z*vx q 1)) * (-2*w*vx q (-1))* G r (y q) -
      (-2*(w*vy q (-1)-z*vy q 1)) * (-2*w*vy q (-1))* G r (x q) =
      4*(w^2*radialNumerator q (-1) (-1) - w*z*radialNumerator q (-1) 1) := by
    unfold radialNumerator
    ring
  rw [h,u.xx,u.xy,gap,G_x,G_y]
  unfold den rad
  ring

lemma physical_first : RadialEntry r (metric v) (fieldX q) (fieldD q) radialOne := by
  unfold RadialEntry
  dsimp only
  rw [field_gap]
  apply near
  simp only [map_mul,map_sub,map_pow,r.map_base,← aeval_algHom_apply,pack_X,pack_Y,
    d_X_ray,d_Y_ray,d_X_fixed,d_Y_fixed,real_G,real_P]
  apply (place_unit (den_ne q)).isRegular.left
  have hp := packed_first v
  have he := congrArg place (polynomial_first u)
  simp only [map_G,map_P,map_mul,map_sub,map_pow] at he hp ⊢
  linear_combination (place (x q) - place (y q))^2 * G r (place (x q)) *
    G r (place (y q))*hp + he

lemma polynomial_both (u : Radial q) :
    (x q-y q)^2 * G r (x q)*G r (y q)*(w*rad q u.m - z*rad q u.n - 2*w*z*rad q u.cross) =
      den q * (P r (x q) (y q) *
        ((-2*(w*vx q (-1)-z*vx q 1)) * (-2*(w*vx q (-1)-z*vx q 1))* G r (y q) -
         (-2*(w*vy q (-1)-z*vy q 1)) * (-2*(w*vy q (-1)-z*vy q 1))* G r (x q))) := by
  have h : (-2*(w*vx q (-1)-z*vx q 1)) * (-2*(w*vx q (-1)-z*vx q 1))* G r (y q) -
      (-2*(w*vy q (-1)-z*vy q 1)) * (-2*(w*vy q (-1)-z*vy q 1))* G r (x q) =
      4*(w^2*radialNumerator q (-1) (-1) + z^2*radialNumerator q 1 1 - 2*w*z*radialNumerator q (-1) 1) := by
    unfold radialNumerator
    ring
  rw [h,u.xx,u.yy,u.xy,gap,G_x,G_y]
  unfold den rad
  ring

lemma physical_both : RadialEntry r (metric v) (fieldX q) (fieldD q) coord := by
  unfold RadialEntry
  dsimp only
  rw [field_gap]
  apply near
  simp only [map_mul,map_sub,map_pow,r.map_base,← aeval_algHom_apply,pack_X,pack_Y,
    d_X_ray,d_Y_ray,real_G,real_P]
  apply (place_unit (den_ne q)).isRegular.left
  have hp := packed_both v
  have he := congrArg place (polynomial_both u)
  simp only [map_G,map_P,map_mul,map_sub,map_pow] at he hp ⊢
  linear_combination (place (x q) - place (y q))^2 * G r (place (x q)) *
    G r (place (y q))*hp + he


end Chart

end TruthMines.Results.RingSpinMoments
