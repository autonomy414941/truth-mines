module

public import TruthMines.Results.RingSpinMoments.Center
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Polar coordinates expressed in R[T]. The variable T is half
the sum of the inverted squared radii, and s is half their difference.
The variables w and z represent the first squared radius and the
negative of the second one. -/
@[expose] public noncomputable section
open Filter Polynomial
open scoped ContDiff Topology
namespace TruthMines.Results.RingSpinMoments

namespace Chart


abbrev Pol := R[X]

def atT (s : R) : Pol →ₐ[ℝ] R := (aeval s).restrictScalars ℝ

@[simp] lemma atT_C (s a : R) : atT s (C a) = a := by
  change aeval s (C a) = _
  rw [aeval_C]
  rfl

@[simp] lemma atT_X (s : R) : atT s X = s := aeval_X _

lemma divisor (s : R) (p : Pol) : X - C s ∣ p ↔ atT s p = 0 := by
  rw [dvd_iff_isRoot]
  change p.eval s = 0 ↔ aeval s p = 0
  rw [aeval_def, Algebra.algebraMap_self]
  rfl

def w : Pol := C signed + X
def z : Pol := C signed - X

lemma w_dvd (p : Pol) : w ∣ p ↔ atT (-signed) p = 0 := by
  rw [← divisor, map_neg,sub_neg_eq_add,add_comm]
  rfl

lemma z_dvd (p : Pol) : z ∣ p ↔ atT signed p = 0 := by
  rw [← divisor, z]
  constructor <;> rintro ⟨v,rfl⟩ <;> exact ⟨-v,by ring⟩

lemma X_dvd (p : Pol) : X ∣ p ↔ atT 0 p = 0 := by
  rw [← divisor,map_zero,sub_zero]

variable {r : RingData} (q : Profiles r)

def a := C (D q) - z * C (B q)
def b := C (D q) - w * C (B q)

def x := C (U q) + X*C (D q) + X^2*C (B q)
def y := C (U q) - X*C (D q) + X^2*C (B q)

lemma x_factor : 1 + x q = w * a q := by
  unfold x a w z
  rw [show U q = signed*D q - signed^2*B q - 1 from eq_sub_of_add_eq (centered q)]
  simp only [map_sub,map_mul,map_pow,map_one]
  ring

lemma y_factor : 1 + y q = z * b q := by
  unfold y b z w
  rw [show U q = signed*D q - signed^2*B q - 1 from eq_sub_of_add_eq (centered q)]
  simp only [map_sub,map_mul,map_pow,map_one]
  ring

@[simp] lemma x_center : atT 0 (x q) = U q := by simp [x]
@[simp] lemma y_center : atT 0 (y q) = U q := by simp [y]

@[simp] lemma x_axis : atT (-signed) (x q) = -1 := by
  have h := congrArg (atT (-signed)) (x_factor q)
  simp only [map_add,map_one,map_mul,w,atT_C,atT_X,add_neg_cancel,zero_mul] at h
  exact eq_neg_of_add_eq_zero_right h

@[simp] lemma y_axis : atT signed (y q) = -1 := by
  have h := congrArg (atT signed) (y_factor q)
  simp only [map_add,map_one,map_mul,z,map_sub,atT_C,atT_X,sub_self,zero_mul] at h
  exact eq_neg_of_add_eq_zero_right h

@[simp] lemma a_center : atT 0 (a q) = D q - signed * B q := by simp [a,z]
@[simp] lemma b_center : atT 0 (b q) = D q - signed * B q := by simp [b,w]

end Chart

end TruthMines.Results.RingSpinMoments
