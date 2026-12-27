module

public import TruthMines.Results.RingSpinMoments.RadialValues
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The angular, radial and shift coefficients with a common denominator.
All expressions are polynomials in T with smooth coefficients in s.
The divided angular cross coefficient uses the two plane rotations. -/
@[expose] public noncomputable section
open Filter Polynomial
open scoped ContDiff Topology
namespace TruthMines.Results.RingSpinMoments

namespace Chart


variable {r : RingData} (q : Profiles r)

def hh := H r (x q) (y q) * H r (y q) (x q)
def den := C (D q)^2 * hh q * (ax q*ay q)
def m₁ := a q * mx r (x q) (y q)
def m₂ := b q * my r (x q) (y q)
def mu := algebraMap ℝ Pol (mass r)
def denB := C (D q) * lapse r (x q) (y q) * H r (x q) (y q)

def L₁ :=
  (H r (x q) (y q)*a q*F r (y q) (x q) -
    (2*X*C (D q))^2 * mu (r := r)*w*m₁ q^2) * (ax q*ay q)

def L₂ :=
  (H r (x q) (y q)*b q*F r (x q) (y q) +
    (2*X*C (D q))^2 * mu (r := r)*z*m₂ q^2) * (ax q*ay q)

def L₃ :=
  (C (D q)*H r (x q) (y q)*a q*b q*J r (x q) (y q) +
    2*X*C (D q)^2*mu (r := r)*m₁ q*m₂ q) * (ax q*ay q)

def rad (v : Pol) := P r (x q) (y q)*v*hh q

lemma flat₁ : atT 0 (L₁ q) = atT 0 (den q) := by
  simp only [L₁,den,hh,map_mul,map_sub,map_pow,map_H,map_F,x_center,y_center,atT_C,
    atT_X,mul_zero,zero_pow (by decide : 2 ≠ 0),zero_mul,sub_zero,F_same,centerScale]
  unfold ax
  rw [map_mul,map_g,x_center]
  ring

lemma flat₂ : atT 0 (L₂ q) = atT 0 (den q) := by
  rw [← flat₁ q]
  simp [L₂,L₁]

variable {q} (u : Radial q)

lemma radial_flat {v : Pol} (hv : signed * atT 0 v = flatTerm q) :
    atT 0 (rad q v) = atT 0 (den q) := by
  simp only [rad,den,map_mul,map_P,x_center,y_center,map_pow,atT_C,center_flat hv]
  ring

lemma x_flat : atT (-signed) (rad q u.m) = atT (-signed) (L₁ q) := by
  simp only [rad,L₁,hh,map_mul,map_sub,map_pow,map_P,map_H,map_F,x_axis,w_axis,
    mul_zero,zero_mul,sub_zero,u.m_axis]
  have he : atT (-signed) (ax q) = atT (-signed) (a q)*algebraMap ℝ R (g0 r) := by
    rw [ax,map_mul,map_g,x_axis,g_neg_one]
  rw [he]
  linear_combination -(atT (-signed) (a q))^2 * atT (-signed) (ay q) *
    H r (-1) (atT (-signed) (y q)) * F_neg_one r (atT (-signed) (y q))

lemma y_flat : atT signed (rad q u.n) = atT signed (L₂ q) := by
  simp only [rad,L₂,hh,map_mul,map_add,map_pow,map_P,map_H,map_F,y_axis,z_axis,
    mul_zero,zero_mul,add_zero,u.n_axis]
  have he : atT signed (ay q) = atT signed (b q)*algebraMap ℝ R (g0 r) := by
    rw [ay,map_mul,map_g,y_axis,g_neg_one]
  rw [he]
  have e := F_neg_one r (atT signed (x q))
  unfold P at e ⊢
  linear_combination -(atT signed (b q))^2 * atT signed (ax q) *
    H r (atT signed (x q)) (-1) * e

end Chart

end TruthMines.Results.RingSpinMoments
