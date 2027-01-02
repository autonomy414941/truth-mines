/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeNariaiAmbientCurvature
public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeNariaiLeviCivita
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The true native Nariai curvature and Ricci tensor -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle ContinuousLinearMap
open scoped ContDiff Manifold RealInnerProductSpace Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity

variable {L : ℝ} [Fact (0 < L)]
local notation "M" => ClosedCylinder3 L
local notation "Fld" => PseudoRiemannianMetric.TangentField I3 M
local notation "I₀" => 𝓘(ℝ,Euc3)

theorem nariaiConnection_pullField_push (Y : Euc3→Euc3) (p : M) (u : TangentSpace I3 p)
    (hY : ContDiffAt ℝ ∞ Y (nariaiParam p)) :
    nariaiDerivative p (nariaiConnection (nariaiPullField Y) p u) =
      fderiv ℝ Y (nariaiParam p) (nariaiDerivative p u) +
        nariaiAmbientGamma (nariaiParam p) (Y (nariaiParam p)) (nariaiDerivative p u) := by
  change nariaiDerivative p (nariaiConnFun (nariaiPullField Y) p u)=_
  rw [nariaiConnFun_push,show nariaiVelocity (nariaiPullField Y)=Y ∘ nariaiParam from
      funext (nariaiPullField_push Y)]
  change mfderiv I3 I₀ (Y ∘ nariaiParam) p u + _=_
  rw [mfderiv_comp p (hY.contMDiffAt.mdifferentiableAt (by simp))
    ((closedCylinder_param_smooth L p).mdifferentiableAt (by simp)),mfderiv_eq_fderiv]
  rfl

theorem nariaiAlong_const_eq (u v : Euc3) :
    along (nariaiConnection (L:=L)) (nariaiConstField u) (nariaiConstField v) =
      nariaiPullField (fun x => nariaiAmbientGamma x v u) := by
  funext p
  apply (nariaiDerivative_invertible p).injective
  change nariaiDerivative p (nariaiConnection (nariaiConstField v) p (nariaiConstField u p)) =
    nariaiVelocity (nariaiPullField _) p
  rw [nariaiConstField_connection_push,nariaiPullField_push]
  change nariaiAmbientGamma (nariaiParam p) v (nariaiVelocity (nariaiConstField u) p)=_
  rw [nariaiConstField_push]

theorem nariaiCurvature_push (p : M) (u v w : TangentSpace I3 p) :
    let a := nariaiDerivative p u
    let b := nariaiDerivative p v
    let c := nariaiDerivative p w
    let x := nariaiParam p
    nariaiDerivative p (curvatureTensor nariaiConnection nariaiConnection_smooth
      nariaiConnection_torsionFree p u v w) =
      nariaiInvNormSq x •
        (inner ℝ (nariaiAngularProjection x b) (nariaiAngularProjection x c) • nariaiAngularProjection x a -
          inner ℝ (nariaiAngularProjection x a) (nariaiAngularProjection x c) • nariaiAngularProjection x b) := by
  let a := nariaiDerivative p u
  let b := nariaiDerivative p v
  let c := nariaiDerivative p w
  let x := nariaiParam p
  have hx : x≠0 := norm_ne_zero_iff.mp (ne_of_gt (shell_norm_pos (cylinderToShell p)))
  have hΓ (i j : Euc3) : ContDiffAt ℝ ∞ (fun y=>nariaiAmbientGamma y i j) x :=
    (((nariaiAmbientGamma_smoothOn.contDiffAt
      ((isClosed_singleton (x:=(0:Euc3))).isOpen_compl.mem_nhds hx)).clm_apply
        contDiffAt_const).clm_apply contDiffAt_const)
  have ha : nariaiConstField a p=u := nariaiConstField_rev p u
  have hb : nariaiConstField b p=v := nariaiConstField_rev p v
  have hc : nariaiConstField c p=w := nariaiConstField_rev p w
  change nariaiDerivative p (curvatureTensor nariaiConnection nariaiConnection_smooth
    nariaiConnection_torsionFree p u v w)=_
  rw [← ha,← hb,← hc,curvatureTensor_apply _ _ _ isOpen_univ (mem_univ p)
    (nariaiConstField a) (nariaiConstField b) (nariaiConstField c)
    (nariaiConstField_smooth a).contMDiffOn (nariaiConstField_smooth b).contMDiffOn
    (nariaiConstField_smooth c).contMDiffOn]
  unfold curvature
  rw [nariaiAlong_const_eq,nariaiAlong_const_eq]
  change nariaiDerivative p
    (nariaiConnection (nariaiPullField (fun y=>nariaiAmbientGamma y c b)) p (nariaiConstField a p) -
      nariaiConnection (nariaiPullField (fun y=>nariaiAmbientGamma y c a)) p (nariaiConstField b p) -
      nariaiConnection (nariaiConstField c) p (VectorField.mlieBracket I3
        (nariaiConstField a) (nariaiConstField b) p))=_
  rw [nariaiConstField_bracket,map_zero,sub_zero,map_sub,
    nariaiConnection_pullField_push _ _ _ (hΓ c b),nariaiConnection_pullField_push _ _ _ (hΓ c a)]
  change fderiv ℝ (fun y=>nariaiAmbientGamma y c b) x (nariaiVelocity (nariaiConstField a) p) +
      nariaiAmbientGamma x (nariaiAmbientGamma x c b) (nariaiVelocity (nariaiConstField a) p) -
      (fderiv ℝ (fun y=>nariaiAmbientGamma y c a) x (nariaiVelocity (nariaiConstField b) p) +
        nariaiAmbientGamma x (nariaiAmbientGamma x c a) (nariaiVelocity (nariaiConstField b) p)) = _
  rw [nariaiConstField_push,nariaiConstField_push,← nariaiAmbientCurvature_eq hx]
  simp only [ha,hb,hc]
  abel

def nariaiAngularMap (p : M) : TangentSpace I3 p →L[ℝ] TangentSpace I3 p :=
  ContinuousLinearMap.id ℝ _ - (cylinderRadialDifferential p).smulRight (nariaiRadialUnit p)

def nariaiAngularPair (p : M) : TangentSpace I3 p →L[ℝ] TangentSpace I3 p →L[ℝ] ℝ :=
  realEuclideanBilin.bilinearComp (cylinderDirectionDifferential p) (cylinderDirectionDifferential p)

theorem nariaiAngularPair_apply (p : M) (u v : TangentSpace I3 p) :
    nariaiAngularPair p u v=inner ℝ (cylinderDirectionDifferential p u)
      (cylinderDirectionDifferential p v) := rfl

theorem nariaiAngularPair_symm (p : M) (u v : TangentSpace I3 p) :
    nariaiAngularPair p u v=nariaiAngularPair p v u := by
  simp only [nariaiAngularPair_apply]
  exact real_inner_comm _ _

theorem nariaiAngularPair_metric (p : M) (u v : TangentSpace I3 p) :
    nariaiCylinderMetric.form p u v =
      cylinderRadialDifferential p u * cylinderRadialDifferential p v + nariaiAngularPair p u v :=
  nariaiCylinderForm_apply p u v

theorem nariaiAngularMap_direction (p : M) (u : TangentSpace I3 p) :
    cylinderDirectionDifferential p (nariaiAngularMap p u)=cylinderDirectionDifferential p u := by
  simp only [nariaiAngularMap,sub_apply,id_apply,smulRight_apply,map_sub,map_smul,
    (nariaiRadialUnit_coordinates p).2,smul_zero,sub_zero]

theorem nariaiAngularMap_push (p : M) (u : TangentSpace I3 p) :
    nariaiDerivative p (nariaiAngularMap p u) = (1+(p.1 : ℝ)) • cylinderDirectionDifferential p u := by
  simp only [nariaiAngularMap,sub_apply,id_apply,smulRight_apply,map_sub,map_smul,nariaiRadialUnit_push]
  rw [show nariaiDerivative p u = shellTangent (p.1:ℝ) (cylinderRadialDifferential p u)
    (p.2:Euc3) (cylinderDirectionDifferential p u) from closedCylinder_param_mfderiv p u]
  unfold shellTangent
  abel

theorem nariaiAngularProjection_push (p : M) (u : TangentSpace I3 p) :
    nariaiAngularProjection (nariaiParam p) (nariaiDerivative p u) =
      nariaiDerivative p (nariaiAngularMap p u) := by
  let r := 1+(p.1:ℝ)
  have hr : r>0 := by dsimp [r]; linarith [p.1.property.1]
  let a := cylinderRadialDifferential p u
  let d := cylinderDirectionDifferential p u
  let n := (p.2:Euc3)
  have hn : inner ℝ n n=1 := by rw [real_inner_self_eq_norm_sq,sphere_norm_one]; norm_num
  have ho : inner ℝ n d=0 := cylinderDirectionCoordinate_orthogonal p u
  have hF : nariaiParam p=r • n := cylinderToShell_val p
  have hD : nariaiDerivative p u=a • n+r • d := closedCylinder_param_mfderiv p u
  have hN : ‖nariaiParam p‖=r := cylinderToShell_norm p
  have hI : inner ℝ (nariaiParam p) (nariaiDerivative p u)=r*a := by
    rw [hF,hD,real_inner_smul_left,inner_add_right,real_inner_smul_right,
      real_inner_smul_right,hn,ho]
    ring
  rw [nariaiAngularProjection,nariaiInvNormSq,hI,hN,hF,hD,nariaiAngularMap_push]
  rw [smul_smul,show (r^2)⁻¹*(r*a)*r=a by field_simp]
  change a • n+r • d-a • n=r • d
  abel

theorem nariaiAngularProjection_pair (p : M) (u v : TangentSpace I3 p) :
    nariaiInvNormSq (nariaiParam p) * inner ℝ
      (nariaiAngularProjection (nariaiParam p) (nariaiDerivative p u))
      (nariaiAngularProjection (nariaiParam p) (nariaiDerivative p v)) = nariaiAngularPair p u v := by
  rw [nariaiAngularProjection_push,nariaiAngularProjection_push,nariaiAngularMap_push,
    nariaiAngularMap_push,nariaiInvNormSq,show ‖nariaiParam p‖=1+(p.1:ℝ) from cylinderToShell_norm p,
    real_inner_smul_left,real_inner_smul_right,nariaiAngularPair_apply]
  have hr : 1+(p.1:ℝ) ≠ 0 := by linarith [p.1.property.1]
  field_simp

theorem nariaiCurvature_actual_eq (p : M) (u v w : TangentSpace I3 p) :
    curvatureTensor nariaiConnection nariaiConnection_smooth nariaiConnection_torsionFree p u v w =
      nariaiAngularPair p v w • nariaiAngularMap p u -
        nariaiAngularPair p u w • nariaiAngularMap p v := by
  apply (nariaiDerivative_invertible p).injective
  rw [nariaiCurvature_push,map_sub,map_smul,map_smul,← nariaiAngularProjection_push,
    ← nariaiAngularProjection_push,← nariaiAngularProjection_pair,← nariaiAngularProjection_pair]
  simp only [smul_sub,smul_smul]

theorem nariaiAngularMap_trace (p : M) :
    LinearMap.trace ℝ (TangentSpace I3 p) (nariaiAngularMap p).toLinearMap=2 := by
  change LinearMap.trace ℝ (TangentSpace I3 p)
    (LinearMap.id - (cylinderRadialDifferential p).toLinearMap.smulRight (nariaiRadialUnit p))=2
  rw [map_sub,LinearMap.trace_id,LinearMap.trace_smulRight]
  change (Module.finrank ℝ (TangentSpace I3 p):ℝ)-cylinderRadialDifferential p (nariaiRadialUnit p)=2
  rw [(nariaiRadialUnit_coordinates p).1]
  have h : Module.finrank ℝ (TangentSpace I3 p)=3 := by
    change Module.finrank ℝ Euc3=3
    simp [Euc3]
  rw [h]
  norm_num

/-- Native Ricci is exactly the angular metric, with radial eigenvalue zero. -/
theorem nariaiRicci_actual_eq (p : M) (u v : TangentSpace I3 p) :
    ricciTensor nariaiConnection nariaiConnection_smooth nariaiConnection_torsionFree p u v =
      nariaiAngularPair p u v := by
  let R := curvatureTensor nariaiConnection nariaiConnection_smooth nariaiConnection_torsionFree p
  change LinearMap.trace ℝ (TangentSpace I3 p) ((R.flip v).flip u).toLinearMap = _
  have hR : ((R.flip v).flip u).toLinearMap=
      nariaiAngularPair p v u • (nariaiAngularMap p).toLinearMap -
        (nariaiAngularPair p u).toLinearMap.smulRight (nariaiAngularMap p v) := by
    ext1 z
    change R z v u = _
    rw [nariaiCurvature_actual_eq]
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.smulRight_apply,
      coe_coe,nariaiAngularPair_symm p z u]
  rw [hR,map_sub,map_smul,nariaiAngularMap_trace,LinearMap.trace_smulRight]
  change nariaiAngularPair p v u * 2 - nariaiAngularPair p u (nariaiAngularMap p v) = _
  rw [nariaiAngularPair_apply p u (nariaiAngularMap p v), nariaiAngularMap_direction,
    ← nariaiAngularPair_apply, nariaiAngularPair_symm p v u]
  ring

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
