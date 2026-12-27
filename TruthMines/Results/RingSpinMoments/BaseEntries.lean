module

public import TruthMines.Results.RingSpinMoments.AngularScale
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Factor the two base identities on the physical punctured end before restriction to a complex direction. -/
@[expose] public noncomputable section
open Filter Polynomial
open scoped Topology
namespace TruthMines.Results.RingSpinMoments


namespace Kelvin


variable {r : RingData} {H : SymmetricField} {B : MatFn} {x d : FieldFn} {n : Vec}

lemma Near.remove_power {f g : FieldFn} {k : ℕ}
    (h : Near (t^k*f) (t^k*g)) : Near f g := by
  unfold Near at *
  filter_upwards [h,self_mem_nhdsWithin] with p hp hn
  rw [map_mul,map_mul,map_pow] at hp
  exact mul_left_cancel₀ (pow_ne_zero k (value_t_ne hn)) hp

def width (d : FieldFn) : FieldFn := 2*d + euler d
def shear (d : FieldFn) : FieldFn := directional radialOne d - 2*w*d

lemma coord_other (x d : FieldFn) :
    directional coord (x-t*d) = -t * (euler x-t*width d) := by
  rw [direction_coord]
  unfold width
  rw [← euler_product]
  simp only [euler,map_sub,mul_sub,Finset.sum_sub_distrib]

lemma one_other (x d : FieldFn) :
    directional radialOne (x-t*d) = directional radialOne x-t*shear d := by
  rw [directional_diff]
  have e : ∑ i, radialOne i*coord i = w := by
    simp [w,radialOne,Fin.sum_univ_four,pow_two]
  rw [e]
  rfl

lemma RingEnd.radial_reduced (h : RingEnd r H B x d) {g : FieldFn}
    (hg : aeval x r.G - aeval (x-t*d) r.G = t*d*g) :
    Near (d^2 * aeval x r.G * aeval (x-t*d) r.G * (1+evaluate H.coeffs coord coord))
      (r.base x (x-t*d) * (-d*g*(euler x)^2 +
        (2*euler x-t*width d)*width d*aeval x r.G)) := by
  have ht := h.radial
  unfold RadialEntry at ht
  dsimp only at ht
  rw [eval_coord, coord_other, direction_coord, sub_sub_cancel] at ht
  apply Near.remove_power (k := 3)
  convert ht using 1
  · ring
  · linear_combination (r.base x (x-t*d) * t^2 * (euler x)^2) * hg

lemma RingEnd.mixed_reduced (h : RingEnd r H B x d) {g : FieldFn}
    (hg : aeval x r.G - aeval (x-t*d) r.G = t*d*g) :
    Near (d^2 * aeval x r.G * aeval (x-t*d) r.G *
      (w + t * evaluate H.coeffs coord radialOne))
      (r.base x (x-t*d) * (euler x * directional radialOne x * d * g -
        width d * directional radialOne x * aeval x r.G -
        (euler x-t*width d)*shear d*aeval x r.G)) := by
  have ht := h.mixed
  unfold RadialEntry at ht
  dsimp only at ht
  rw [eval_mixed, coord_other, one_other, direction_coord, sub_sub_cancel] at ht
  apply Near.remove_power (k := 2)
  convert ht using 1
  · ring
  · linear_combination -(r.base x (x-t*d) * t * euler x * directional radialOne x) * hg

end Kelvin

end TruthMines.Results.RingSpinMoments
