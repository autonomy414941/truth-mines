/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeNariaiRicci
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # True radial parallelism and the static vacuum equations for Nariai -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle ContinuousLinearMap
open scoped ContDiff Manifold RealInnerProductSpace Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity

theorem ambientUnitDirection_derivative {x : Euc3} (hx : x≠0) (u : Euc3) :
    fderiv ℝ ambientUnitDirection x u =
      ‖x‖⁻¹ • u - (‖x‖⁻¹ ^ 3*inner ℝ x u) • x := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hnorm : HasFDerivAt (fun z : Euc3 => ‖z‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
    have hs := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hn.ne')).comp_hasFDerivAt x
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    have hfun : (Real.sqrt ∘ fun z : Euc3 => ‖z‖^2) = fun z : Euc3 => ‖z‖ :=
      funext fun z => Real.sqrt_sq (norm_nonneg z)
    rw [hfun,Real.sqrt_sq hn.le] at hs
    refine hs.congr_fderiv ?_
    ext v
    simp only [smul_apply,innerSL_apply_apply,smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat]
    field_simp
  have hinv := (hasDerivAt_inv hn.ne').hasFDerivAt.comp x hnorm
  have hinv' : HasFDerivAt (fun z : Euc3 => ‖z‖⁻¹) _ x := hinv
  have h := hinv'.smul (hasFDerivAt_id x)
  have h' : HasFDerivAt ambientUnitDirection _ x := h
  rw [h'.fderiv]
  apply ext_inner_right ℝ
  intro v
  simp only [smul_apply,smul_eq_mul,add_apply,comp_apply,toSpanSingleton_apply,
    smulRight_apply,id_apply,_root_.id,innerSL_apply_apply,inner_add_left,inner_sub_left,real_inner_smul_left,inv_pow]
  ring

theorem nariaiAmbientGamma_radial {x : Euc3} (hx : x≠0) (u : Euc3) :
    nariaiAmbientGamma x (ambientUnitDirection x) u =
      -(fderiv ℝ ambientUnitDirection x u) := by
  rw [nariaiAmbientGamma_apply,ambientUnitDirection_derivative hx,ambientUnitDirection]
  apply ext_inner_right ℝ
  intro v
  simp only [real_inner_smul_left,real_inner_smul_right,inner_add_left,inner_sub_left,
    inner_neg_left,real_inner_self_eq_norm_sq]
  field_simp [norm_ne_zero_iff.mpr hx]
  ring

variable {L : ℝ} [Fact (0 < L)]
local notation "M" => ClosedCylinder3 L

theorem nariaiRadialUnit_parallel (p : M) (u : TangentSpace I3 p) :
    nariaiConnection nariaiRadialUnit p u=0 := by
  have hx : nariaiParam p≠0 := norm_ne_zero_iff.mp (ne_of_gt (shell_norm_pos (cylinderToShell p)))
  apply (nariaiDerivative_invertible p).injective
  change nariaiDerivative p (nariaiConnection (nariaiPullField ambientUnitDirection) p u)=_
  rw [nariaiConnection_pullField_push _ _ _ (ambientUnitDirection_smoothAt hx),
    nariaiAmbientGamma_radial hx,map_zero,add_neg_cancel]

theorem nariaiCos_differential (p : M) (u : TangentSpace I3 p) :
    (mvfderiv I3 (Real.cos ∘ cylinderRadialCoordinate) p) u =
      -nariaiLapse p * cylinderRadialDifferential p u := by
  change mfderiv I3 𝓘(ℝ,ℝ) (Real.cos ∘ cylinderRadialCoordinate) p u=_
  have hcos : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ Real.cos := (Real.contDiff_cos : ContDiff ℝ ∞ Real.cos).contMDiff
  rw [mfderiv_comp p ((hcos (cylinderRadialCoordinate p)).mdifferentiableAt (by simp))
    ((cylinderRadialCoordinate_smooth p).mdifferentiableAt (by simp)),mfderiv_eq_fderiv]
  change fderiv ℝ Real.cos (cylinderRadialCoordinate p) (cylinderRadialDifferential p u)=_
  rw [(Real.hasDerivAt_cos _).hasFDerivAt.fderiv]
  simp [nariaiLapse,mul_comm]

theorem nariaiLapse_covGrad (p : M) (u : TangentSpace I3 p) :
    nariaiConnection (riemannianGrad nariaiCylinderMetric nariaiLapse) p u =
      (-nariaiLapse p * cylinderRadialDifferential p u) • nariaiRadialUnit p := by
  have hg : riemannianGrad nariaiCylinderMetric (nariaiLapse (L:=L)) =
      (fun z : M => Real.cos (cylinderRadialCoordinate z)) • (nariaiRadialUnit (L:=L)) := by
    funext q
    change riemannianGrad nariaiCylinderMetric nariaiLapse q =
      Real.cos (cylinderRadialCoordinate q) • nariaiRadialUnit q
    exact nariaiLapse_gradient q
  have hcos : ContMDiff I3 𝓘(ℝ,ℝ) ∞ (fun z : M=>Real.cos (cylinderRadialCoordinate z)) :=
    (Real.contDiff_cos : ContDiff ℝ ∞ Real.cos).contMDiff.comp cylinderRadialCoordinate_smooth
  rw [hg,nariaiConnection.isCovariantDerivativeOnUniv.leibniz
    ((nariaiRadialUnit_smooth p).mdifferentiableAt (by simp))
    ((hcos p).mdifferentiableAt (by simp))]
  simp only [add_apply,smul_apply,smulRight_apply,nariaiRadialUnit_parallel,smul_zero,zero_add]
  change (mvfderiv I3 (Real.cos ∘ cylinderRadialCoordinate) p) u • nariaiRadialUnit p=_
  rw [nariaiCos_differential]

theorem nariaiLapse_staticRicci (p : M) (u v : TangentSpace I3 p) :
    nariaiLapse p * ricciTensor nariaiConnection nariaiConnection_smooth
      nariaiConnection_torsionFree p u v =
      nariaiCylinderMetric.form p (nariaiConnection (riemannianGrad nariaiCylinderMetric nariaiLapse) p u) v +
        1 * nariaiLapse p * nariaiCylinderMetric.form p u v := by
  rw [nariaiRicci_actual_eq,nariaiLapse_covGrad,map_smul,smul_apply,smul_eq_mul,
    nariaiRadialUnit_pair,nariaiAngularPair_metric]
  ring

theorem nariaiLapse_staticLaplacian (p : M) :
    LinearMap.trace ℝ (TangentSpace I3 p)
      (nariaiConnection (riemannianGrad nariaiCylinderMetric nariaiLapse) p).toLinearMap =
      -1 * nariaiLapse p := by
  have h : (nariaiConnection (riemannianGrad nariaiCylinderMetric nariaiLapse) p).toLinearMap =
      (-nariaiLapse p) • ((cylinderRadialDifferential p).toLinearMap.smulRight (nariaiRadialUnit p)) := by
    ext1 u
    rw [ContinuousLinearMap.coe_coe,nariaiLapse_covGrad,LinearMap.smul_apply,
      LinearMap.smulRight_apply,smul_smul]
    rfl
  rw [h,map_smul,LinearMap.trace_smulRight]
  change (-nariaiLapse p) * cylinderRadialDifferential p (nariaiRadialUnit p)=_
  rw [(nariaiRadialUnit_coordinates p).1,mul_one,neg_one_mul]

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
