/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder.CosinePolynomial
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import TruthMines.Core.Analysis.SmoothDivision.WhitneyEven
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! # True zonal polar geometry using smooth stereographic radius maps

The sphere is realized in an actual Euclidean L² product. Near a pole
the angular variable is the norm of a smooth vector-valued map;
therefore the established ordinary radial Hölder bound applies.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set
open scoped NNReal ContDiff

namespace TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder

open TruthMines.Core.Analysis.SmoothDivision
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The true Euclidean space carrying one distinguished axis. -/
abbrev ZonalSpace (V : Type*) := WithLp 2 (ℝ × V)

/-- The actual cosine of the angle from the positive distinguished axis. -/
def zonalCos (x : ZonalSpace V) : ℝ := x.fst / ‖x‖

private theorem atan_factor_exists :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ ∀ t, Real.arctan t = t*h (t^2) :=
  exists_contDiff_mul_comp_sq_of_odd Real.contDiff_arctan Real.arctan_neg

private def atanFactor : ℝ → ℝ := atan_factor_exists.choose

private theorem atanFactor_smooth : ContDiff ℝ ∞ atanFactor := atan_factor_exists.choose_spec.1

private theorem atanFactor_eq (x : ℝ) : Real.arctan x = x*atanFactor (x^2) :=
  atan_factor_exists.choose_spec.2 x

def stereoVector (x : ZonalSpace V) : V := (‖x‖+x.fst)⁻¹ • x.snd

/-- The smooth stereographic angle vector. Its Euclidean norm is the
true positive polar angle wherever the positive-pole chart is defined. -/
@[no_expose] def northAngleVector (x : ZonalSpace V) : V :=
  (2*atanFactor (‖stereoVector x‖^2)) • stereoVector x

theorem northAngleVector_smooth {x : ZonalSpace V} (hx : x ≠ 0) (h : 0 < ‖x‖+x.fst) :
    ContDiffAt ℝ ∞ (northAngleVector : ZonalSpace V → V) x := by
  have hr : ContDiffAt ℝ ∞ (fun x : ZonalSpace V => ‖x‖+x.fst) x :=
    (contDiffAt_norm ℝ hx).add (WithLp.fstL 2 ℝ ℝ V).contDiff.contDiffAt
  have hs : ContDiffAt ℝ ∞ (stereoVector : ZonalSpace V → V) x :=
    (hr.inv h.ne').smul (WithLp.sndL 2 ℝ ℝ V).contDiff.contDiffAt
  exact (contDiffAt_const.mul (atanFactor_smooth.contDiffAt.comp x (hs.norm_sq ℝ))).smul hs

theorem northAngleVector_norm (x : ZonalSpace V) :
    ‖northAngleVector x‖ = 2*Real.arctan ‖stereoVector x‖ := by
  rw [northAngleVector,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    mul_assoc]
  congr 1
  calc
    _ = |‖stereoVector x‖*atanFactor (‖stereoVector x‖^2)| := by
      rw [abs_mul,abs_of_nonneg (norm_nonneg (stereoVector x)),mul_comm]
    _ = _ := by rw [← atanFactor_eq,abs_of_nonneg (Real.arctan_nonneg.mpr (norm_nonneg _))]

/-- The stereographic chart really returns the cosine of the polar
angle; this algebra uses the exact Euclidean norm, including the pole. -/
theorem northAngleVector_cos {x : ZonalSpace V} (h : 0 < ‖x‖+x.fst) :
    Real.cos ‖northAngleVector x‖ = zonalCos x := by
  have hr : 0 < ‖x‖ := by
    by_contra h'
    have hz : x=0 := norm_eq_zero.mp (le_antisymm (le_of_not_gt h') (norm_nonneg _))
    rw [hz] at h
    norm_num at h
  have hs : ‖stereoVector x‖^2 = ‖x.snd‖^2/(‖x‖+x.fst)^2 := by
    rw [stereoVector,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr h.le),mul_pow,inv_pow,div_eq_mul_inv,mul_comm]
  have hnorm := WithLp.prod_norm_sq_eq_of_L2 x
  have hnorm' : ‖x.snd‖^2 = ‖x‖^2-x.fst^2 := by
    rw [Real.norm_eq_abs,sq_abs] at hnorm
    linarith
  rw [northAngleVector_norm,Real.cos_two_mul,Real.cos_sq_arctan,hs,hnorm',zonalCos]
  have hd : 1+(‖x‖^2-x.fst^2)/(‖x‖+x.fst)^2 = 2*‖x‖/(‖x‖+x.fst) := by
    field_simp [h.ne']
    ring
  rw [hd]
  field_simp [hr.ne',h.ne']
  ring

/-- Negative-pole coordinates are the same genuine chart after the
antipodal isometry. -/
def southAngleVector (x : ZonalSpace V) : V := northAngleVector (-x)

theorem southAngleVector_smooth {x : ZonalSpace V} (hx : x ≠ 0) (h : 0 < ‖x‖-x.fst) :
    ContDiffAt ℝ ∞ (southAngleVector : ZonalSpace V → V) x := by
  have h' : 0 < ‖-x‖+(-x).fst := by simpa [sub_eq_add_neg] using h
  exact (northAngleVector_smooth (neg_ne_zero.mpr hx) h').comp x contDiffAt_id.neg

theorem southAngleVector_cos {x : ZonalSpace V} (h : 0 < ‖x‖-x.fst) :
    Real.cos (‖southAngleVector x‖+Real.pi) = zonalCos x := by
  rw [southAngleVector,Real.cos_add_pi,northAngleVector_cos (x := -x) (by simpa [sub_eq_add_neg] using h)]
  simp [zonalCos,neg_div]

end TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder
end
