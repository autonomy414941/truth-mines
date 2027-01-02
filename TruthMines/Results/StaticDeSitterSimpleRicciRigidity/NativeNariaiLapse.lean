/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeNariaiMetric
import Mathlib.Geometry.Manifold.VectorField.Pullback
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The actual Nariai lapse and radial field

The radial unit field is obtained by pulling back the ambient unit direction
with the actual invertible shell derivative. The lapse and its gradient have
the reference proper-distance expressions up to both horizons.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity

open Set Metric Bundle
open scoped Manifold ContDiff RealInnerProductSpace Topology
open TruthMines.Core.Geometry.Lorentzian

section Radial

variable {L : ℝ} [Fact (0 < L)]

theorem nariaiDerivative_invertible (z : ClosedCylinder3 L) :
    (nariaiDerivative z).IsInvertible := by
  have h : Function.Bijective (nariaiDerivative z) :=
    closedCylinder_param_mfderiv_bijective z
  let e := (LinearEquiv.ofBijective (nariaiDerivative z).toLinearMap h).toContinuousLinearEquiv
  exact ⟨e, rfl⟩

/-- Unit ambient radial direction, smooth away from the origin. -/
def ambientUnitDirection (x : Euc3) : Euc3 := ‖x‖⁻¹ • x

theorem ambientUnitDirection_smoothAt {x : Euc3} (hx : x ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) ambientUnitDirection x := by
  exact ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id

omit [Fact (0 < L)] in
theorem ambientUnitDirection_nariaiParam (z : ClosedCylinder3 L) :
    ambientUnitDirection (nariaiParam z) = (z.2 : Euc3) := by
  change ‖(cylinderToShell z : Euc3)‖⁻¹ • (cylinderToShell z : Euc3) = _
  rw [cylinderToShell_norm, cylinderToShell_val, smul_smul,
    inv_mul_cancel₀ (by linarith [z.1.property.1]), one_smul]

def ambientUnitVector (x : Euc3) : TangentSpace 𝓘(ℝ,Euc3) x := ambientUnitDirection x

/-- The actual pullback of the radial unit field. -/
def nariaiRadialUnit : PseudoRiemannianMetric.TangentField I3 (ClosedCylinder3 L) :=
  VectorField.mpullback I3 𝓘(ℝ,Euc3) nariaiParam ambientUnitVector

theorem nariaiRadialUnit_smooth :
    ContMDiff I3 I3.tangent ∞
      (T% (nariaiRadialUnit (L := L))) := by
  intro z
  have hx : nariaiParam z ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt
    (shell_norm_pos (cylinderToShell z)))
  have hV : ContMDiffAt 𝓘(ℝ,Euc3) (𝓘(ℝ,Euc3)).tangent ∞
      (T% ambientUnitVector) (nariaiParam z) :=
    by
      rw [contMDiffAt_vectorSpace_iff_contDiffAt]
      exact ambientUnitDirection_smoothAt hx
  exact hV.mpullback_vectorField_preimage (closedCylinder_param_smooth L z)
    (nariaiDerivative_invertible z) (by simp)

theorem nariaiRadialUnit_push (z : ClosedCylinder3 L) :
    nariaiDerivative z (nariaiRadialUnit z) = (z.2 : Euc3) := by
  change nariaiDerivative z ((nariaiDerivative z).inverse
    (ambientUnitDirection (nariaiParam z))) = _
  rw [(nariaiDerivative_invertible z).self_apply_inverse, ambientUnitDirection_nariaiParam]

/-- The radial unit field has radial differential one and angular differential
zero, derived from the actual differential of the shell parametrization. -/
theorem nariaiRadialUnit_coordinates (z : ClosedCylinder3 L) :
    cylinderRadialDifferential z (nariaiRadialUnit z) = 1 ∧
    cylinderDirectionDifferential z (nariaiRadialUnit z) = 0 := by
  let w : Euc3 := nariaiRadialUnit z
  let a : ℝ := cylinderRadialDifferential z w
  let u : Euc3 := cylinderDirectionDifferential z w
  have hpush : shellTangent (z.1 : ℝ) a (z.2 : Euc3) u = (z.2 : Euc3) :=
    (closedCylinder_param_mfderiv z w).symm.trans (nariaiRadialUnit_push z)
  have horth : inner ℝ (z.2 : Euc3) u = 0 :=
    cylinderDirectionCoordinate_orthogonal z w
  have hself : inner ℝ (z.2 : Euc3) (z.2 : Euc3) = 1 := by
    rw [real_inner_self_eq_norm_sq, sphere_norm_one]
    norm_num
  have ha : a = 1 := by
    have h := congrArg (fun v : Euc3 => inner ℝ (z.2 : Euc3) v) hpush
    change inner ℝ (z.2 : Euc3) (a • (z.2 : Euc3) + (1 + (z.1 : ℝ)) • u) = _ at h
    simpa only [inner_add_right, real_inner_smul_right, hself, horth, mul_one,
      mul_zero, add_zero] using h
  have hu : u = 0 := by
    change a • (z.2 : Euc3) + (1 + (z.1 : ℝ)) • u = _ at hpush
    rw [ha, one_smul, add_eq_left] at hpush
    exact (smul_eq_zero.mp hpush).resolve_left (by linarith [z.1.property.1])
  exact ⟨ha, hu⟩

theorem nariaiRadialUnit_pair (z : ClosedCylinder3 L) (w : TangentSpace I3 z) :
    nariaiCylinderMetric.form z (nariaiRadialUnit z) w = cylinderRadialDifferential z w := by
  change nariaiCylinderForm z (nariaiRadialUnit z) w = _
  rw [nariaiCylinderForm_apply, (nariaiRadialUnit_coordinates z).1,
    (nariaiRadialUnit_coordinates z).2, one_mul, inner_zero_left, add_zero]

theorem nariaiRadialUnit_norm (z : ClosedCylinder3 L) :
    nariaiCylinderMetric.form z (nariaiRadialUnit z) (nariaiRadialUnit z) = 1 :=
  (nariaiRadialUnit_pair z (nariaiRadialUnit z)).trans (nariaiRadialUnit_coordinates z).1

/-- The reference lapse, with the actual unit cosmological scale. -/
def nariaiLapse (z : ClosedCylinder3 L) : ℝ := Real.sin (cylinderRadialCoordinate z)

theorem nariaiLapse_smooth :
    ContMDiff I3 𝓘(ℝ,ℝ) ∞ (nariaiLapse (L := L)) :=
  Real.contDiff_sin.contMDiff.comp cylinderRadialCoordinate_smooth

theorem nariaiLapse_differential (z : ClosedCylinder3 L) (w : TangentSpace I3 z) :
    (show ℝ from mfderiv I3 𝓘(ℝ,ℝ) nariaiLapse z w) =
      Real.cos (cylinderRadialCoordinate z) * cylinderRadialDifferential z w := by
  have hR := (cylinderRadialCoordinate_smooth z).mdifferentiableAt (by simp)
  have hsin := (Real.contDiff_sin.contMDiff (cylinderRadialCoordinate z)).mdifferentiableAt
    (by simp : (∞ : ℕ∞ω) ≠ 0)
  change (show ℝ from mfderiv I3 𝓘(ℝ,ℝ) (Real.sin ∘ cylinderRadialCoordinate) z w) = _
  rw [mfderiv_comp z hsin hR]
  change (show ℝ from mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) Real.sin
    (cylinderRadialCoordinate z) (cylinderRadialDifferential z w)) = _
  rw [mfderiv_eq_fderiv]
  change fderiv ℝ Real.sin (cylinderRadialCoordinate z) (cylinderRadialDifferential z w) = _
  rw [(Real.hasDerivAt_sin _).hasFDerivAt.fderiv]
  simp [mul_comm]

/-- The actual gradient, via the musical isomorphism, is the radial unit
field multiplied by the derivative of the proper-distance lapse. -/
theorem nariaiLapse_gradient (z : ClosedCylinder3 L) :
    riemannianGrad nariaiCylinderMetric nariaiLapse z =
      Real.cos (cylinderRadialCoordinate z) • nariaiRadialUnit z := by
  apply nariaiCylinderMetric.eq_of_form_eq
  intro w
  have hgrad : nariaiCylinderMetric.form z
      (riemannianGrad nariaiCylinderMetric nariaiLapse z) w =
        (show ℝ from mfderiv I3 𝓘(ℝ,ℝ) nariaiLapse z w) := by
    change (nariaiCylinderMetric.musical z)
      ((nariaiCylinderMetric.musical z).symm (mfderiv I3 𝓘(ℝ,ℝ) nariaiLapse z).toLinearMap) w = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  rw [hgrad, nariaiLapse_differential, map_smul, smul_apply,
    nariaiRadialUnit_pair]
  rfl

theorem nariaiLapse_gradient_smooth :
    ContMDiff I3 I3.tangent ∞
      (T% (riemannianGrad nariaiCylinderMetric (nariaiLapse (L := L)))) := by
  have heq : riemannianGrad nariaiCylinderMetric (nariaiLapse (L := L)) =
      (fun z : ClosedCylinder3 L => Real.cos (cylinderRadialCoordinate z)) • nariaiRadialUnit :=
    funext nariaiLapse_gradient
  rw [heq]
  exact (Real.contDiff_cos.contMDiff.comp cylinderRadialCoordinate_smooth).smul_section
    nariaiRadialUnit_smooth

end Radial

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
