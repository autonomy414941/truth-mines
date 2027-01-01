/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeFilledCylinderMetricOverlap
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Tactic

/-! # Smooth evaluation of the actual local filled metric forms

Evaluate the native cap and principal forms on smooth tangent
sections. The bundled derivative of an actual smooth coordinate
function is smooth; its fibre component is the actual scalar or
complex derivative along the section. This proves smoothness of
the coordinate velocities and matrix pairings without assuming
that the pointwise local forms already constitute a global metric. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Bundle Matrix
open scoped ContDiff Manifold Topology BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.OpenMetricRealization
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
namespace TruthMines.Results.KerrDeSitterUniqueness.FilledSphere

local instance : Fact (Module.finrank ℝ ℂ=1+1) := ⟨Complex.finrank_real_complex⟩
local notation "IX" => filledCylinderModel
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "E4" => EuclideanSpace ℝ (Fin 4)
abbrev CylinderTangentField:=∀q:FilledCylinder,TangentSpace IX q
abbrev CylinderFieldSmoothAt (V:CylinderTangentField)(z:FilledCylinder):=
  ContMDiffAt IX filledCylinderModel.tangent ∞ (fun q=>TotalSpace.mk' CylinderModel q (V q)) z

/-- Actual vector-valued coordinate differential evaluated along a
genuine smooth tangent field. -/
private theorem tangentEval_smoothAt {F:Type*}[NormedAddCommGroup F][NormedSpace ℝ F]
    {f:FilledCylinder→F}{z:FilledCylinder}{V:CylinderTangentField}
    (hf:ContMDiffAt IX 𝓘(ℝ,F) ∞ f z)(hV:CylinderFieldSmoothAt V z):
    ContMDiffAt IX 𝓘(ℝ,F) ∞ (fun q=>mvfderiv IX f q (V q)) z:=by
  have ht:=hf.contMDiffAt_tangentMap (X:=TotalSpace.mk' CylinderModel z (V z)) (m:=∞) (by simp)
  have hc:=ht.comp z hV
  exact (contMDiff_snd_tangentBundle_modelSpace F 𝓘(ℝ,F)).contMDiffAt.comp z hc

private theorem complexRe_smooth {f:FilledCylinder→ℂ}{z:FilledCylinder}
    (hf:ContMDiffAt IX IC ∞ f z):ContMDiffAt IX IR ∞ (fun q=>(f q).re) z:=
  Complex.reCLM.contDiff.contMDiff.contMDiffAt.comp z hf

private theorem complexIm_smooth {f:FilledCylinder→ℂ}{z:FilledCylinder}
    (hf:ContMDiffAt IX IC ∞ f z):ContMDiffAt IX IR ∞ (fun q=>(f q).im) z:=
  Complex.imCLM.contDiff.contMDiff.contMDiffAt.comp z hf

private theorem planeDot_smooth {x u:FilledCylinder→ℂ}{z:FilledCylinder}
    (hx:ContMDiffAt IX IC ∞ x z)(hu:ContMDiffAt IX IC ∞ u z):
    ContMDiffAt IX IR ∞ (fun q=>planeDot (x q) (u q)) z:=by
  convert ((complexRe_smooth hx).mul (complexRe_smooth hu)).add
    ((complexIm_smooth hx).mul (complexIm_smooth hu)) using 1
  funext q
  rfl

private theorem planeCross_smooth {x u:FilledCylinder→ℂ}{z:FilledCylinder}
    (hx:ContMDiffAt IX IC ∞ x z)(hu:ContMDiffAt IX IC ∞ u z):
    ContMDiffAt IX IR ∞ (fun q=>planeCross (x q) (u q)) z:=by
  convert ((complexRe_smooth hx).mul (complexIm_smooth hu)).sub
    ((complexIm_smooth hx).mul (complexRe_smooth hu)) using 1
  funext q
  rfl

/-- The time, actual disk velocity and true surviving angular
component of a smooth vector field are smooth on the cap. -/
private theorem cylinderCapVelocity_data_smooth {upper:Bool}{z:FilledCylinder}
    (hz:z∈cylinderCapSet upper){V:CylinderTangentField}(hV:CylinderFieldSmoothAt V z):
    let w:=fun q=>cylinderCapVelocity upper q (V q)
    ContMDiffAt IX IR ∞ (fun q=>(w q).1) z∧
    ContMDiffAt IX IC ∞ (fun q=>(w q).2.1) z∧
    ContMDiffAt IX IR ∞ (fun q=>circlePhase (cylinderCircle upper q) (w q).2.2) z:=by
  intro w
  have hT:=tangentEval_smoothAt (f:=(Prod.fst:FilledCylinder→ℝ))
    (contMDiff_fst.contMDiffAt : ContMDiffAt IX IR ∞ Prod.fst z) hV
  have hN:=tangentEval_smoothAt (cylinderNormal_smoothAt hz) hV
  have hC:ContMDiffAt IX IC ∞ (fun q:FilledCylinder=>(cylinderCircle upper q:ℂ)) z:=
    (contMDiff_coe_sphere (E:=ℂ) (n:=1) (m:=∞)).contMDiffAt.comp z
      (cylinderCircle_smoothAt hz)
  have hCT:=tangentEval_smoothAt hC hV
  have hPhase:=planeCross_smooth hC hCT
  refine ⟨hT.congr_of_eventuallyEq ?_,hN.congr_of_eventuallyEq ?_,hPhase.congr_of_eventuallyEq ?_⟩
  · filter_upwards [(cylinderCapSet_open upper).mem_nhds hz] with q hq
    change (cylinderCapVelocity upper q (V q)).1=mfderiv IX IR (Prod.fst:FilledCylinder→ℝ) q (V q)
    rw [mfderiv_fst]
    exact (cylinderCapVelocity_components hq (V q)).1
  · filter_upwards [(cylinderCapSet_open upper).mem_nhds hz] with q hq
    exact (cylinderCapVelocity_components hq (V q)).2.1
  · filter_upwards [(cylinderCapSet_open upper).mem_nhds hz] with q hq
    have hCircle:MDifferentiableAt IX (𝓡 1) (cylinderCircle upper) q:=
      (cylinderCircle_smoothAt hq).mdifferentiableAt (by simp)
    have hcoe:MDifferentiableAt (𝓡 1) IC (fun c:Circle=>(c:ℂ)) (cylinderCircle upper q):=
      (contMDiff_coe_sphere (E:=ℂ) (n:=1) (m:=∞)).mdifferentiableAt (by simp)
    have J:=mvfderiv_comp_apply q hcoe hCircle (V q)
    change mvfderiv IX (fun q=>(cylinderCircle upper q:ℂ)) q (V q)=
      circleTangent (cylinderCircle upper q) (mfderiv IX (𝓡 1) (cylinderCircle upper) q (V q)) at J
    rw [←(cylinderCapVelocity_components hq (V q)).2.2] at J
    change planeCross (cylinderCircle upper q:ℂ) (circleTangent (cylinderCircle upper q) (w q).2.2)=_
    rw [J]

theorem cylinderCartesianVelocity_eval_smooth {upper:Bool}{z:FilledCylinder}
    (hz:z∈cylinderCapSet upper){V:CylinderTangentField}(hV:CylinderFieldSmoothAt V z)(i:Fin 4):
    ContMDiffAt IX IR ∞ (fun q=>cylinderCartesianVelocity upper q (V q) i) z:=by
  obtain ⟨hT,hN,hC⟩:=cylinderCapVelocity_data_smooth hz hV
  fin_cases i
  · exact complexRe_smooth hN
  · exact complexIm_smooth hN
  · exact hT
  · exact hC

theorem cylinderPolarVelocity_eval_smooth {upper:Bool}{z:FilledCylinder}
    (hz:z∈cylinderCapSet upper)(hz':z∈cylinderCapSet (!upper)){V:CylinderTangentField}(hV:CylinderFieldSmoothAt V z)(i:Fin 4):
    ContMDiffAt IX IR ∞ (fun q=>cylinderPolarVelocity upper q (V q) i) z:=by
  obtain ⟨hT,hN,hC⟩:=cylinderCapVelocity_data_smooth hz hV
  have hx:=cylinderNormal_smoothAt hz
  have hnorm:ContMDiffAt IX IR ∞ (fun q=>‖cylinderNormal upper q‖) z:=
    (contDiffAt_norm ℝ (n:=∞) (cylinderCap_overlap hz hz').1).contMDiffAt.comp z hx
  have hr:‖cylinderNormal upper z‖≠0:=norm_ne_zero_iff.mpr (cylinderCap_overlap hz hz').1
  have hD:ContMDiffAt IX IR ∞ (fun q=>
      planeDot (cylinderNormal upper q) (cylinderCapVelocity upper q (V q)).2.1/‖cylinderNormal upper q‖) z:=
    (planeDot_smooth hx hN).div₀ hnorm hr
  have hA:ContMDiffAt IX IR ∞ (fun q=>
      planeCross (cylinderNormal upper q) (cylinderCapVelocity upper q (V q)).2.1/‖cylinderNormal upper q‖^2) z:=
    (planeCross_smooth hx hN).div₀ (hnorm.pow 2) (pow_ne_zero 2 hr)
  cases upper
  · fin_cases i
    · exact hA
    · exact hC
    · exact hT
    · exact hD
  · fin_cases i
    · exact hC
    · exact hA
    · exact hT
    · exact hD.neg

private def capPositionLinear : (ℝ × ℂ)→L[ℝ]E₃:=
  ({toFun:=fun q=>cylinderCapPosition q.1 q.2
    map_add':=by intro x y;ext i;fin_cases i <;> rfl
    map_smul':=by intro r x;ext i;fin_cases i <;> simp [cylinderCapPosition]}: (ℝ × ℂ)→ₗ[ℝ]E₃).toContinuousLinearMap

private theorem capPosition_smoothAt {upper:Bool}{z:FilledCylinder}(hz:z∈cylinderCapSet upper):
    ContMDiffAt IX 𝓘(ℝ,E₃) ∞ (fun q=>cylinderCapPosition q.1 (cylinderNormal upper q)) z:=
  capPositionLinear.contDiff.contMDiff.contMDiffAt.comp z
    (contMDiff_fst.contMDiffAt.prodMk_space (cylinderNormal_smoothAt hz))

private theorem capMatrix_slots_smooth {R:ℝ}(F:FilledStaticProfiles R)(H:Bool→OrbitPlane→ℝ)
    {upper:Bool}{z:FilledCylinder}(hz:z∈nearCylinderCap R upper)
    (hS:∀i j:Fin 4,ContDiffOn ℝ ∞
      (fun w:E₃×ℝ=>elementaryFlatCartesianMetric (filledEdgeE F upper) (filledEdgeP F upper)
        (filledEdgeW F upper) (H upper) w.1 i j)
      {w:E₃×ℝ|‖radialProj w.1‖<R/4})(i j:Fin 4):
    ContMDiffAt IX IR ∞ (fun q=>cylinderCapMatrix F H upper q i j) z:=by
  let y:E₃×ℝ:=(cylinderCapPosition z.1 (cylinderNormal upper z),0)
  have hO:IsOpen {w:E₃×ℝ|‖radialProj w.1‖<R/4}:=
    isOpen_lt (radialProj.continuous.comp continuous_fst).norm continuous_const
  have hy:y∈{w:E₃×ℝ|‖radialProj w.1‖<R/4}:=by
    change ‖radialProj (cylinderCapPosition z.1 (cylinderNormal upper z))‖<R/4
    rw [cylinderCapPosition_radius]
    exact hz.2
  have hC:ContMDiffAt IX 𝓘(ℝ,E₃×ℝ) ∞
      (fun q:FilledCylinder=>(cylinderCapPosition q.1 (cylinderNormal upper q),(0:ℝ))) z:=
    (capPosition_smoothAt hz.1).prodMk_space contMDiffAt_const
  exact ((hS i j).contDiffAt (hO.mem_nhds hy)).contMDiffAt.comp z hC

private theorem polarPoint_smoothAt {z:FilledCylinder}(hz:z∈principalCylinderSet):
    ContMDiffAt IX 𝓘(ℝ,OrbitPlane) ∞ (cylinderPolarPoint false) z:=
  contMDiff_fst.contMDiffAt.prodMk_space
    ((contDiffAt_norm ℝ (n:=∞) (cylinderCap_overlap hz.1 hz.2).1).contMDiffAt.comp z
      (cylinderNormal_smoothAt hz.1))

private theorem polarMatrix_slots_smooth {R:ℝ}(F:FilledStaticProfiles R){z:FilledCylinder}
    (hz:z∈principalCylinderSet)(i j:Fin 4):
    ContMDiffAt IX IR ∞ (fun q=>filledPolarDiagonal F (cylinderPolarPoint false q) i j) z:=by
  let U: Set OrbitPlane:=(univ:Set ℝ)×ˢIoo 0 (Real.pi/2)
  have hU:IsOpen U:=isOpen_univ.prod isOpen_Ioo
  have O:=cylinderCap_overlap hz.1 hz.2
  have hq:cylinderPolarPoint false z∈U:=⟨mem_univ _,norm_pos_iff.mpr O.1,O.2.1⟩
  have hP:=((F.p_smooth.contDiffAt (hU.mem_nhds hq)).contMDiffAt).comp z (polarPoint_smoothAt hz)
  have hS:=((F.sigma_smooth.contDiffAt (hU.mem_nhds hq)).contMDiffAt).comp z (polarPoint_smoothAt hz)
  have hLog:=(((F.density_smooth.contDiffAt (hU.mem_nhds hq)).log
      (F.density_positive _ hq).ne').contMDiffAt).comp z (polarPoint_smoothAt hz)
  have hA:ContMDiffAt IX IR ∞ (fun q=>filledA F (cylinderPolarPoint false q)) z:=hLog.sub hP
  have H(s:FilledCylinder→ℝ)(hs:ContMDiffAt IX IR ∞ s z):
      ContMDiffAt IX IR ∞ (fun q=>Real.exp (2*s q)) z:=
    Real.contDiff_exp.contMDiff.contMDiffAt.comp z (contMDiffAt_const.mul hs)
  fin_cases i <;> fin_cases j
  all_goals first
    | exact H _ hP
    | exact H _ hA
    | exact H _ hS
    | exact contMDiffAt_const

private theorem smoothMatrix_eval {A:FilledCylinder→Matrix (Fin 4) (Fin 4) ℝ}
    {u v:FilledCylinder→E4}{z:FilledCylinder}
    (hA:∀i j,ContMDiffAt IX IR ∞ (fun q=>A q i j) z)
    (hu:∀i,ContMDiffAt IX IR ∞ (fun q=>u q i) z)
    (hv:∀i,ContMDiffAt IX IR ∞ (fun q=>v q i) z):
    ContMDiffAt IX IR ∞ (fun q=>matrixPair (A q) (u q) (v q)) z:=by
  simp only [matrixPair_apply]
  apply contMDiffAt_finsetSum
  intro i _
  apply contMDiffAt_finsetSum
  intro j _
  exact ((hA i j).mul (hu i)).mul (hv j)

theorem cylinderPolarForm_eval_smooth {R:ℝ}(F:FilledStaticProfiles R){z:FilledCylinder}
    (hz:z∈principalCylinderSet){V W:CylinderTangentField}(hV:CylinderFieldSmoothAt V z)(hW:CylinderFieldSmoothAt W z):
    ContMDiffAt IX IR ∞ (fun q=>cylinderPolarForm F false q (V q) (W q)) z:=
  smoothMatrix_eval (polarMatrix_slots_smooth F hz)
    (cylinderPolarVelocity_eval_smooth hz.1 hz.2 hV)
    (cylinderPolarVelocity_eval_smooth hz.1 hz.2 hW)

theorem cylinderCapForm_eval_smooth {R:ℝ}(F:FilledStaticProfiles R)(H:Bool→OrbitPlane→ℝ)
    {upper:Bool}{z:FilledCylinder}(hz:z∈nearCylinderCap R upper)
    (hS:∀i j:Fin 4,ContDiffOn ℝ ∞
      (fun w:E₃×ℝ=>elementaryFlatCartesianMetric (filledEdgeE F upper) (filledEdgeP F upper)
        (filledEdgeW F upper) (H upper) w.1 i j)
      {w:E₃×ℝ|‖radialProj w.1‖<R/4})
    {V W:CylinderTangentField}(hV:CylinderFieldSmoothAt V z)(hW:CylinderFieldSmoothAt W z):
    ContMDiffAt IX IR ∞ (fun q=>cylinderCapForm F H upper q (V q) (W q)) z:=
  smoothMatrix_eval (capMatrix_slots_smooth F H hz hS)
    (cylinderCartesianVelocity_eval_smooth hz.1 hV)
    (cylinderCartesianVelocity_eval_smooth hz.1 hW)

end TruthMines.Results.KerrDeSitterUniqueness.FilledSphere
