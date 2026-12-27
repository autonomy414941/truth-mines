module

public import TruthMines.Results.RingSpinMoments.Realization
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! The real inverted radii and their derivatives along both contractions. -/
@[expose] public noncomputable section
open Filter Polynomial
open scoped ContDiff Topology
open TruthMines.Results.RingSpinMoments.Kelvin
namespace TruthMines.Results.RingSpinMoments

namespace Chart


def halfSum := realField sumRadius sum_smooth
def halfDiff := realField diffRadius diff_smooth

lemma half_radius : t = 2*halfSum := by
  apply value_ext
  intro p
  rw [value_t,map_mul,map_ofNat]
  change ((radiusSq p : ℝ) : ℂ) = 2 * (sumRadius p : ℂ)
  simp [radiusSq,sumRadius,Fin.sum_univ_four]
  ring

lemma first_radius : Kelvin.w = halfDiff + halfSum := by
  apply value_ext
  intro p
  rw [map_add]
  change value p Kelvin.w = (diffRadius p : ℂ) + (sumRadius p : ℂ)
  simp [Kelvin.w,diffRadius,sumRadius]
  ring

lemma pack_t : pack t = 2 * place X := by
  rw [half_radius,map_mul,map_ofNat,place_X]
  rfl

lemma pack_w : pack Kelvin.w = place w := by
  rw [first_radius,w,map_add,map_add,place_C,place_X]
  rfl

lemma pack_z : pack (t-Kelvin.w) = -place z := by
  rw [map_sub,pack_t,pack_w,w,z,map_add,map_sub]
  ring

def dOp (v : Moving) : Derivation ℂ FieldFn FieldFn :=
  ∑ i, v i • (t • pd (basis i) - (2 * coord i) •
    ∑ j, coord j • pd (basis j))

lemma dOp_apply (v : Moving) (f : FieldFn) : dOp v f = directional v f := by
  simp [dOp,directional,cart,euler]

lemma radialDeriv (i : Axis) (v : Moving) :
    dOp v (coord i) = v i * t - 2*(∑ j, v j * coord j)*coord i := by
  rw [dOp_apply]
  simp only [directional,cart,euler,pd_coord,basis,Pi.single_apply]
  fin_cases i <;> simp [Fin.sum_univ_four] <;> ring

lemma d_sum (v : Moving) :
    dOp v halfSum = -2*(∑ i, v i * coord i)*halfSum := by
  have hd : dOp v t = -2*(∑ i, v i * coord i)*t := by
    rw [dOp_apply]
    simp only [directional,cart,euler,pd_t]
    simp only [t,Fin.sum_univ_four]
    ring
  have h2 : dOp v 2 = 0 := by rw [show (2:FieldFn) = 1+1 by ring,map_add]; simp
  rw [half_radius,Derivation.leibniz, h2,smul_zero,add_zero,smul_eq_mul] at hd
  have hu : IsUnit (2:FieldFn) := by
    simpa only [map_ofNat] using
      (isUnit_iff_ne_zero.mpr (by norm_num : (2:ℂ) ≠ 0)).map (algebraMap ℂ FieldFn)
  apply hu.isRegular.left
  linear_combination hd

lemma d_first (v : Moving) :
    dOp v Kelvin.w = 2*t*(v 0*coord 0 + v 1*coord 1) -
      4*(∑ i, v i*coord i)*Kelvin.w := by
  simp only [Kelvin.w,pow_two,map_add,Derivation.leibniz,radialDeriv,smul_eq_mul]
  ring

lemma d_sum_coord : dOp coord halfSum = -2*t*halfSum := by
  rw [d_sum]
  simp only [t,pow_two]

lemma d_sum_radial : dOp radialOne halfSum = -2*Kelvin.w*halfSum := by
  rw [d_sum]
  simp [radialOne,Kelvin.w,Fin.sum_univ_four,pow_two]

lemma d_diff (v : Moving) : dOp v halfDiff = dOp v Kelvin.w - dOp v halfSum := by
  rw [first_radius,map_add,add_sub_cancel_right]

lemma d_diff_coord : dOp coord halfDiff = -2*t*halfDiff := by
  rw [d_diff,d_sum_coord,d_first]
  have e : ∑ i, coord i*coord i = t := by simp only [t,pow_two]
  rw [e,show coord 0*coord 0+coord 1*coord 1=Kelvin.w by simp only [Kelvin.w,pow_two],
    first_radius]
  ring

lemma d_diff_radial :
    dOp radialOne halfDiff = -2*Kelvin.w*(2*halfDiff-halfSum) := by
  rw [d_diff,d_sum_radial,d_first]
  have e : ∑ i, radialOne i*coord i = Kelvin.w := by
    simp [radialOne,Kelvin.w,Fin.sum_univ_four,pow_two]
  rw [e,show radialOne 0*coord 0+radialOne 1*coord 1=Kelvin.w by
    simp [Kelvin.w,pow_two,radialOne],half_radius,first_radius]
  ring

end Chart

end TruthMines.Results.RingSpinMoments
