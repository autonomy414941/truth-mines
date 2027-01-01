/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativePhysicalTargetSemilinear
public import TruthMines.Results.KerrDeSitterUniqueness.NativeTwistMeridianPaths
public import TruthMines.Core.Analysis.EllipticRegularity.Analyticity.Semilinear

/-! # Classical analytic regularity for the actual physical fields

The semilinear system is the genuine orbit reduction of the native
Einstein metric in physical Euclidean coordinates. Analytic regularity
therefore gives analytic germs of the native twist, axial radius,
and conformal coefficient at every actual interior point. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff Laplacian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Analysis.EllipticRegularity.Analyticity
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

theorem meridianCoordinate_analyticAt (S:Space)(p:OrbitPlane):
    AnalyticAt ℝ (meridianCoordinate S false) p:=by
  have E:meridianCoordinate S false=fun q:OrbitPlane=>
      (S.μ*q.1)•EuclideanSpace.single (0:Fin 2) (1:ℝ)+q.2•EuclideanSpace.single (1:Fin 2) (1:ℝ):=by
    funext q
    exact meridianVector2_eq_basis _ _
  rw [E]
  exact ((analyticAt_const.mul ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt p)).smul analyticAt_const).add
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt p).smul analyticAt_const)

theorem native_target_analyticOnNhd (S:Space)(T:GlobalTwist S)(j:Fin 4):
    AnalyticOnNhd ℝ (targetComponent (actualTargetBackground S T) j) Exterior:=by
  intro p hp
  let z:=meridianCoordinate S false p
  have hz:z∈interiorDomain2 S:=by
    change (z 0,z 1)∈Ioo 0 (S.μ*Real.pi)×ˢIoo (0:ℝ) Real.pi
    dsimp [z]
    rw [meridianCoordinate_first,meridianCoordinate_last]
    exact ⟨⟨mul_pos S.μ_pos hp.1.1,mul_lt_mul_of_pos_left hp.1.2 S.μ_pos⟩,hp.2⟩
  obtain ⟨ho,hs,hf,he⟩:=actualPhysicalTarget_analytic_system S T
  have hU:AnalyticAt ℝ (actualPhysicalTarget S T) z:=
    semilinear_laplace_analyticAt ho hs hf (fun q hq=>(he q hq).1)
      (fun q hq=>(he q hq).2) hz
  have hcomp : AnalyticAt ℝ (actualPhysicalTarget S T ∘ meridianCoordinate S false) p := by
    exact AnalyticAt.comp hU (meridianCoordinate_analyticAt S p)
  have H : AnalyticAt ℝ ((EuclideanSpace.proj j)∘(actualPhysicalTarget S T ∘ meridianCoordinate S false)) p :=
    ((EuclideanSpace.proj j).analyticAt _).comp hcomp
  have E:((EuclideanSpace.proj j)∘(actualPhysicalTarget S T ∘ meridianCoordinate S false))=
      targetComponent (actualTargetBackground S T) j:=by
    funext q
    change actualPhysicalTarget S T (meridianCoordinate S false q) j=_
    rw [actualPhysicalTarget_apply]
    unfold physicalTargetScalar physicalTargetPoint
    rw [meridianCoordinate_leftInv]
  rw [←E]
  exact H

theorem native_spatial_twist_analytic (S:Space)(T:GlobalTwist S):
    AnalyticOnNhd ℝ T.Y Exterior∧AnalyticOnNhd ℝ S.V Exterior∧AnalyticOnNhd ℝ S.a Exterior:=by
  let A:=actualTargetBackground S T
  have hY:AnalyticOnNhd ℝ T.Y Exterior:=native_target_analyticOnNhd S T 3
  have hP:AnalyticOnNhd ℝ A.p Exterior:=native_target_analyticOnNhd S T 1
  have hQ:AnalyticOnNhd ℝ A.q Exterior:=native_target_analyticOnNhd S T 2
  have E:A.p=fun p=>Real.log (S.V p):=by
    change (nativeRegularFields S T).logAxial=_
    unfold RegularTrialFields.logAxial
    rw [nativeRegularFields_axial]
  have e:A.q=fun p=>S.a p+Real.log (S.V p):=nativeRegularFields_conformalLogField S T
  refine ⟨hY,?_,?_⟩
  · intro p hp
    have G:AnalyticAt ℝ (fun q=>Real.exp (A.p q)) p:=(hP p hp).rexp
    apply G.congr
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp] with q hq
    rw [E]
    exact Real.exp_log (V_pos S hq)
  · intro p hp
    have G:AnalyticAt ℝ (A.q-A.p) p:=(hQ p hp).sub (hP p hp)
    have X:A.q-A.p=S.a:=by funext q;rw [Pi.sub_apply,e,E];simp
    rwa [X] at G

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
