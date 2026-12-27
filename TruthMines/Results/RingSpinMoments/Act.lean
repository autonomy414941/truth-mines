module

public import TruthMines.Results.RingSpinMoments.Cartesian
import Mathlib.Tactic.Ring

/-! Factoring the physical decay from a differentiated field. -/
@[expose] public noncomputable section
open scoped ContDiff
namespace TruthMines.Results.RingSpinMoments


namespace Kelvin


lemma deriv_t (i : Axis) (p : Point) :
    fderiv ℝ t.val p (frame i p) = -2 * (p i : ℂ) * value p t := by
  have h : t.val = Complex.ofRealCLM ∘ radiusSq := by
    funext q
    exact value_t _
  rw [h, fderiv_comp p Complex.ofRealCLM.differentiableAt (radius_diff p),
    ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply, radius_frame, value_t]
  simp

lemma cart_product (i : Axis) (p : Point) (f : FieldFn) :
    value p (pd (frame i p) (t*f)) = value p t * value p (act i f) := by
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  simp only [act,map_add,map_mul,map_sub,value_cart,value_coord,value_pd,deriv_t,map_ofNat]
  ring

lemma value_t_ne {p : Point} (hp : p ≠ 0) : value p t ≠ 0 := by
  rw [value_t]
  exact_mod_cast radius_ne hp

end Kelvin

end TruthMines.Results.RingSpinMoments
