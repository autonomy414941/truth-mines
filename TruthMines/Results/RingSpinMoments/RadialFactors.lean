module

public import TruthMines.Results.RingSpinMoments.RadialNumerator
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Clear the two simple axis factors after removing the double
zero at the diagonal. This step uses the two signed radii as genuine
non-zero-divisors when restricted to the opposite axis. -/
@[expose] public noncomputable section
open Filter Polynomial
open scoped ContDiff Topology
namespace TruthMines.Results.RingSpinMoments

namespace Chart


lemma twice_regular : IsRegular (2*signed) := by
  apply IsRegular.mul _ signed_regular
  apply IsUnit.isRegular
  apply unit_at_zero
  norm_num [map_ofNat]

lemma remove_w {v n : Pol} (he : v = X^2*n) (h : atT (-signed) v = 0) :
    w ∣ n := by
  rw [w_dvd]
  rw [he,map_mul,map_pow,atT_X,neg_sq] at h
  exact isLeftRegular_iff_right_eq_zero_of_mul.mp (signed_regular.pow 2).left _ h

lemma remove_z {v n : Pol} (he : v = X^2*n) (h : atT signed v = 0) :
    z ∣ n := by
  rw [z_dvd]
  rw [he,map_mul,map_pow,atT_X] at h
  exact isLeftRegular_iff_right_eq_zero_of_mul.mp (signed_regular.pow 2).left _ h

variable {r : RingData} (q : Profiles r)

lemma radial_at_w (i : R) : atT (-signed) (radialNumerator q i 1) = 0 := by
  simp [radialNumerator,vx_axis,G]

lemma radial_at_z (i : R) : atT signed (radialNumerator q (-1) i) = 0 := by
  simp [radialNumerator,vy_axis,G]

def ax := a q * g r (x q)
def ay := b q * g r (y q)

lemma G_x : G r (x q) = w * ax q := by rw [G,x_factor,ax,mul_assoc]
lemma G_y : G r (y q) = z * ay q := by rw [G,y_factor,ay,mul_assoc]

def flatTerm := 4 * D q * U1 q * G r (U q)

structure Radial where
  m : Pol
  n : Pol
  cross : Pol
  xx : radialNumerator q (-1) (-1) = X^2 * (z*m)
  yy : radialNumerator q 1 1 = X^2 * (w * (-n))
  xy : radialNumerator q (-1) 1 = X^2 * (w*(z*cross))
  mx : signed * atT 0 m = flatTerm q
  ny : signed * atT 0 n = flatTerm q
  xy0 : atT 0 cross = 0

lemma build_radial : Nonempty (Radial q) := by
  obtain ⟨u,hu,hu0⟩ := (radial_numerator q (-1) (-1)).reduce
  obtain ⟨v,hv,hv0⟩ := (radial_numerator q 1 1).reduce
  obtain ⟨p,hp,hp0⟩ := (radial_numerator q (-1) 1).reduce
  obtain ⟨m,rfl⟩ := remove_z hu (radial_at_z q _)
  obtain ⟨n,rfl⟩ := remove_w hv (radial_at_w q _)
  obtain ⟨k,rfl⟩ := remove_w hp (radial_at_w q _)
  have h := (z_dvd _).mp (remove_z hp (radial_at_z q _))
  rw [map_mul,w,map_add,atT_C,atT_X,← two_mul] at h
  obtain ⟨j,rfl⟩ := (z_dvd _).mpr
    (isLeftRegular_iff_right_eq_zero_of_mul.mp twice_regular.left _ h)
  refine ⟨⟨m,-n,j,hu,by simpa using hv,hp,?_,?_,?_⟩⟩
  · simp only [z,map_mul,map_sub,atT_C,atT_X,sub_zero] at hu0
    unfold flatTerm
    linear_combination hu0
  · simp only [w,map_mul,map_add,atT_C,atT_X,add_zero] at hv0
    rw [map_neg,mul_neg]
    unfold flatTerm
    linear_combination -hv0
  · simp only [z,w,map_mul,map_sub,map_add,atT_C,atT_X,sub_zero,add_zero,
      neg_add_cancel,mul_zero,zero_mul] at hp0
    have hn := isLeftRegular_iff_right_eq_zero_of_mul.mp signed_regular.left
    exact hn _ (hn _ hp0)

end Chart

end TruthMines.Results.RingSpinMoments
