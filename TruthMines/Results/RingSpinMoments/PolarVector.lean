module

public import TruthMines.Results.RingSpinMoments.SecondOrder
import Mathlib.Tactic.Ring

/-! Radial vector fields. The sign −1 belongs to the first rotation
plane and +1 to the second. They act by T ∂T + (2s + σT) ∂s on the
two ring coordinates. -/
@[expose] public noncomputable section
open Filter Polynomial
open scoped ContDiff Topology
namespace TruthMines.Results.RingSpinMoments

namespace Chart


variable {r : RingData} (q : Profiles r)

def A0 := 2*signed*U1 q
def A1 := D q + 2*signed*D1 q
def A2 := 2*B q + 2*signed*B1 q

def vx (i : R) : Pol :=
  C (A0 q) + X*C (A1 q + i*U1 q) + X^2*C (A2 q + i*D1 q) + X^3*C (i*B1 q)

def vy (i : R) : Pol :=
  C (A0 q) + X*C (-A1 q + i*U1 q) + X^2*C (A2 q - i*D1 q) + X^3*C (i*B1 q)

lemma vx_jet (i : R) :
    Taylor2 (vx q i) (A0 q) (A1 q + i*U1 q) (A2 q + i*D1 q) := by
  simp only [Taylor2,vx,coeff_add,coeff_mul_C,coeff_C,coeff_X_pow]
  simp [coeff_X]

lemma vy_jet (i : R) :
    Taylor2 (vy q i) (A0 q) (-A1 q + i*U1 q) (A2 q - i*D1 q) := by
  simp only [Taylor2,vy,coeff_add,coeff_mul_C,coeff_C,coeff_X_pow]
  simp [coeff_X]

lemma vx_axis (i : R) :
    atT (-signed) (vx q i) = (1-i)*signed * atT (-signed) (a q) := by
  simp only [vx,A0,A1,A2,a,z,map_add,map_sub,map_mul,map_pow,atT_X,atT_C,centered_deriv]
  ring

lemma vy_axis (i : R) :
    atT signed (vy q i) = (1+i)*signed * atT signed (b q) := by
  simp only [vy,A0,A1,A2,b,w,map_add,map_sub,map_mul,map_pow,atT_X,atT_C,centered_deriv]
  ring

lemma vx_tangent : w ∣ vx q 1 := by rw [w_dvd,vx_axis,sub_self,zero_mul,zero_mul]
lemma vy_tangent : z ∣ vy q (-1) := by rw [z_dvd,vy_axis,add_neg_cancel,zero_mul,zero_mul]

end Chart

end TruthMines.Results.RingSpinMoments
