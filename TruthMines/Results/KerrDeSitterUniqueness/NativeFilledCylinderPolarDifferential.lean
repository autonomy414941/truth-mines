/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeFilledSpherePhaseDifferential
import all TruthMines.Results.KerrDeSitterUniqueness.NativeFilledSpherePolarAtlas
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Tactic

/-! # Actual Cartesian and polar velocities on the filled cylinder

The product of the real time line and the genuine filled sphere has
the two previously verified cap coordinate maps. Their actual
differentials are injective and the overlap exchanges the angular
velocities and reverses the inward radial velocity. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function
open scoped ContDiff Manifold Topology InnerProductSpace BigOperators
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.FilledSphere

local instance : Fact (Module.finrank ℝ ℂ=1+1) := ⟨Complex.finrank_real_complex⟩
abbrev FilledCylinder:=ℝ × FilledS3
abbrev CylinderCap:=ℝ × PolarCapCoords
abbrev CylinderModel:=ℝ × EuclideanSpace ℝ (Fin 3)
abbrev CapModel:=ℝ × (ℂ × EuclideanSpace ℝ (Fin 1))

abbrev CylinderChartModel:=ModelProd ℝ (EuclideanSpace ℝ (Fin 3))
abbrev CapChartModel:=ModelProd ℝ (ModelProd ℂ (EuclideanSpace ℝ (Fin 1)))

abbrev filledCylinderModel : ModelWithCorners ℝ CylinderModel CylinderChartModel:=
  ModelWithCorners.prod (𝓘(ℝ,ℝ)) (𝓡 3)
abbrev cylinderCapModel : ModelWithCorners ℝ CapModel CapChartModel:=
  ModelWithCorners.prod (𝓘(ℝ,ℝ)) (ModelWithCorners.prod (𝓘(ℝ,ℂ)) (𝓡 1))

local notation "IX" => filledCylinderModel
local notation "IY" => cylinderCapModel
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ModelWithCorners.prod (𝓘(ℝ,ℂ)) (𝓡 1)

def cylinderCapSet (upper:Bool):Set FilledCylinder:={z|z.2∈sphereCap upper}

theorem cylinderCapSet_open (upper:Bool):IsOpen (cylinderCapSet upper):=
  (sphereCap_open upper).preimage continuous_snd

def cylinderNormal (upper:Bool)(z:FilledCylinder):ℂ:=(sphereCapCoords upper z.2).1
def cylinderCircle (upper:Bool)(z:FilledCylinder):Circle:=(sphereCapCoords upper z.2).2

def cylinderCapCoords (upper:Bool)(z:FilledCylinder):CylinderCap:=
  (z.1,(cylinderNormal upper z,cylinderCircle upper z))
def cylinderCapParam (upper:Bool)(q:CylinderCap):FilledCylinder:=
  (q.1,polarCapMap upper q.2)

theorem cylinderCapParam_smooth (upper:Bool):
    ContMDiff IY IX ∞ (cylinderCapParam upper):=by
  change ContMDiff (ModelWithCorners.prod IR IP) (ModelWithCorners.prod IR (𝓡 3)) ∞
    (fun q:CylinderCap=>(q.1,polarCapMap upper q.2))
  exact contMDiff_fst.prodMk ((polarCapMap_smooth upper).comp contMDiff_snd)

theorem cylinderCapCoords_smoothAt {upper:Bool}{z:FilledCylinder}(hz:z∈cylinderCapSet upper):
    ContMDiffAt IX IY ∞ (cylinderCapCoords upper) z:=by
  have hm:=((sphereCapCoords_smoothOn upper).contMDiffAt ((sphereCap_open upper).mem_nhds hz)).comp z
    (contMDiff_snd.contMDiffAt : ContMDiffAt (ModelWithCorners.prod IR (𝓡 3)) (𝓡 3) ∞ Prod.snd z)
  exact contMDiff_fst.contMDiffAt.prodMk hm

theorem cylinderCapParam_coords {upper:Bool}{z:FilledCylinder}(hz:z∈cylinderCapSet upper):
    cylinderCapParam upper (cylinderCapCoords upper z)=z:=by
  apply Prod.ext
  · rfl
  · exact polarCapMap_sphereCapCoords hz

/-- The actual tangent differential of the cylinder cap coordinate
map. -/
def cylinderCapVelocity (upper:Bool)(z:FilledCylinder):
    TangentSpace IX z→L[ℝ]CapModel:=
  mfderiv IX IY (cylinderCapCoords upper) z

theorem cylinderCapVelocity_injective {upper:Bool}{z:FilledCylinder}(hz:z∈cylinderCapSet upper):
    Injective (cylinderCapVelocity upper z):=by
  have hE:(cylinderCapParam upper)∘(cylinderCapCoords upper)=ᶠ[𝓝 z] id:=by
    filter_upwards [(cylinderCapSet_open upper).mem_nhds hz] with x hx
    exact cylinderCapParam_coords hx
  have hp:MDifferentiableAt IY IX (cylinderCapParam upper) (cylinderCapCoords upper z):=
    (cylinderCapParam_smooth upper).mdifferentiableAt (by simp)
  have hc:MDifferentiableAt IX IY (cylinderCapCoords upper) z:=
    (cylinderCapCoords_smoothAt hz).mdifferentiableAt (by simp)
  have hleft(u:TangentSpace IX z):
      mfderiv IY IX (cylinderCapParam upper) (cylinderCapCoords upper z)
        (cylinderCapVelocity upper z u)=u:=by
    change mfderiv IY IX (cylinderCapParam upper) (cylinderCapCoords upper z)
      (mfderiv IX IY (cylinderCapCoords upper) z u)=u
    rw [←mfderiv_comp_apply z hp hc u,hE.mfderiv_eq (I:=IX) (I':=IX),mfderiv_id]
    rfl
  intro u v huv
  rw [←hleft u,←hleft v,huv]

theorem cylinderNormal_smoothAt {upper:Bool}{z:FilledCylinder}(hz:z∈cylinderCapSet upper):
    ContMDiffAt IX IC ∞ (cylinderNormal upper) z:=
  (cylinderCapCoords_smoothAt hz).snd.fst

theorem cylinderCircle_smoothAt {upper:Bool}{z:FilledCylinder}(hz:z∈cylinderCapSet upper):
    ContMDiffAt IX (𝓡 1) ∞ (cylinderCircle upper) z:=
  (cylinderCapCoords_smoothAt hz).snd.snd

/-- Reading the components of the genuine tangent derivative gives
the derivatives of each actual coordinate. -/
theorem cylinderCapVelocity_components {upper:Bool}{z:FilledCylinder}(hz:z∈cylinderCapSet upper)
    (u:TangentSpace IX z):
    let V:=cylinderCapVelocity upper z u
    V.1=u.1∧
    V.2.1=mvfderiv IX (cylinderNormal upper) z u∧
    V.2.2=mfderiv IX (𝓡 1) (cylinderCircle upper) z u:=by
  intro V
  have hN:MDifferentiableAt IX IC (cylinderNormal upper) z:=
    (cylinderNormal_smoothAt hz).mdifferentiableAt (by simp)
  have hC:MDifferentiableAt IX (𝓡 1) (cylinderCircle upper) z:=
    (cylinderCircle_smoothAt hz).mdifferentiableAt (by simp)
  have hT:MDifferentiableAt IX IR (Prod.fst:FilledCylinder→ℝ) z:=mdifferentiableAt_fst
  have H:=mfderiv_prodMk hT (hN.prodMk hC)
  change cylinderCapVelocity upper z =
    (mfderiv IX IR (Prod.fst:FilledCylinder→ℝ) z).prod
      (mfderiv IX IP (fun q=> (cylinderNormal upper q,cylinderCircle upper q)) z) at H
  rw [mfderiv_prodMk hN hC,mfderiv_fst] at H
  rw [show V=cylinderCapVelocity upper z u from rfl,H]
  exact ⟨rfl,rfl,rfl⟩

/-- Position of the genuine Cartesian normal disk with its time
coordinate, in the original elementary-flatness tensor order. -/
def cylinderCapPosition (s:ℝ)(x:ℂ):E₃:=WithLp.toLp 2 ![x.re,x.im,s]

theorem cylinderCapPosition_radius (s:ℝ)(x:ℂ):‖radialProj (cylinderCapPosition s x)‖=‖x‖:=by
  have H:=radialNorm_sq (cylinderCapPosition s x)
  rw [show cylinderCapPosition s x 0=x.re from rfl,show cylinderCapPosition s x 1=x.im from rfl,
    ] at H
  have Hx:‖x‖^2=x.re^2+x.im^2:=by rw [Complex.sq_norm,Complex.normSq_apply];ring
  nlinarith [norm_nonneg (radialProj (cylinderCapPosition s x)),norm_nonneg x]

theorem cylinderCapPosition_radialPoint (s:ℝ)(x:ℂ):
    radialPoint (cylinderCapPosition s x)=(‖x‖,s):=by
  exact Prod.ext (cylinderCapPosition_radius s x) rfl

/-- Actual cap velocity in the Cartesian normal-plane, time,
surviving-circle order of the elementary-flatness matrix. -/
def cylinderCapVelocityPack (c:Circle):CapModel→L[ℝ](EuclideanSpace ℝ (Fin 4)):=
  ({ toFun:=fun u=>WithLp.toLp 2 ![u.2.1.re,u.2.1.im,u.1,circlePhase c u.2.2]
     map_add':=by
       intro u v
       ext i
       fin_cases i <;> simp
     map_smul':=by
       intro r u
       ext i
       fin_cases i <;> simp }:CapModel→ₗ[ℝ](EuclideanSpace ℝ (Fin 4))).toContinuousLinearMap

theorem cylinderCapVelocityPack_injective (c:Circle):Injective (cylinderCapVelocityPack c):=by
  intro u v h
  have h0:u.2.1.re=v.2.1.re:=congrArg (fun z:EuclideanSpace ℝ (Fin 4)=>z 0) h
  have h1:u.2.1.im=v.2.1.im:=congrArg (fun z:EuclideanSpace ℝ (Fin 4)=>z 1) h
  have h2:u.1=v.1:=congrArg (fun z:EuclideanSpace ℝ (Fin 4)=>z 2) h
  have h3:circlePhase c u.2.2=circlePhase c v.2.2:=congrArg (fun z:EuclideanSpace ℝ (Fin 4)=>z 3) h
  exact Prod.ext h2 (Prod.ext (Complex.ext h0 h1) (circlePhase_injective c h3))

def cylinderCartesianVelocity (upper:Bool)(z:FilledCylinder):
    TangentSpace IX z→L[ℝ](EuclideanSpace ℝ (Fin 4)):=
  (cylinderCapVelocityPack (cylinderCircle upper z)).comp (cylinderCapVelocity upper z)

theorem cylinderCartesianVelocity_injective {upper:Bool}{z:FilledCylinder}(hz:z∈cylinderCapSet upper):
    Injective (cylinderCartesianVelocity upper z):=
  (cylinderCapVelocityPack_injective _).comp (cylinderCapVelocity_injective hz)

/-- The actual overlap coordinate identity on the filled cylinder. -/
theorem cylinderCap_overlap {upper:Bool}{z:FilledCylinder}
    (hz:z∈cylinderCapSet upper)(hz':z∈cylinderCapSet (!upper)):
    let x:=cylinderNormal upper z
    let c:=cylinderCircle upper z
    x≠0∧‖x‖<Real.pi/2∧
    cylinderNormal (!upper) z=(Real.pi/2-‖x‖) • (c:ℂ)∧
    cylinderCircle (!upper) z=normalizeCircle x:=by
  intro x c
  let a:=sphereCapCoords upper z.2
  have ha:a∈polarDisk:=sphereCapCoords_mem hz
  have he:polarCapMap upper a=z.2:=polarCapMap_sphereCapCoords hz
  have hcap:z.2∈sphereCap (!upper):=hz'
  have h0:a.1≠0:=(polarCap_overlap_iff ha).mp (he.symm ▸ hcap)
  have H:=spherePolarCap_transition (upper:=upper) ha h0
  rw [he] at H
  exact ⟨h0,ha,congrArg Prod.fst H,congrArg Prod.snd H⟩

/-- The true differentiated overlap, before any metric is introduced.
The remaining-circle derivative is the derivative of the old
normal direction; the new normal Cartesian derivative is obtained
by differentiating its radius times the old surviving circle. -/
theorem cylinderCap_overlap_differential {upper:Bool}{z:FilledCylinder}
    (hz:z∈cylinderCapSet upper)(hz':z∈cylinderCapSet (!upper))(u:TangentSpace IX z):
    let x:=cylinderNormal upper z
    let c:=cylinderCircle upper z
    let d:=‖x‖
    let V:=cylinderCapVelocity upper z u
    let V':=cylinderCapVelocity (!upper) z u
    V'.2.1=(-(planeDot x V.2.1/d)) • (c:ℂ)+(Real.pi/2-d) • circleTangent c V.2.2 ∧
    V'.2.2=mfderiv IC (𝓡 1) normalizeCircle x V.2.1:=by
  intro x c d V V'
  have hO:=cylinderCap_overlap hz hz'
  have hd0:x≠0:=hO.1
  have hN:MDifferentiableAt IX IC (cylinderNormal upper) z:=
    (cylinderNormal_smoothAt hz).mdifferentiableAt (by simp)
  have hC:MDifferentiableAt IX (𝓡 1) (cylinderCircle upper) z:=
    (cylinderCircle_smoothAt hz).mdifferentiableAt (by simp)
  have hE:(cylinderNormal (!upper))=ᶠ[𝓝 z]
      (fun q=> (Real.pi/2-‖cylinderNormal upper q‖) • (cylinderCircle upper q:ℂ)):=by
    filter_upwards [(cylinderCapSet_open upper).mem_nhds hz,
      (cylinderCapSet_open (!upper)).mem_nhds hz'] with q qh qh'
    exact (cylinderCap_overlap qh qh').2.2.1
  have hE':(cylinderCircle (!upper))=ᶠ[𝓝 z] normalizeCircle∘cylinderNormal upper:=by
    filter_upwards [(cylinderCapSet_open upper).mem_nhds hz,
      (cylinderCapSet_open (!upper)).mem_nhds hz'] with q qh qh'
    exact (cylinderCap_overlap qh qh').2.2.2
  have hn:MDifferentiableAt IC IR (fun y:ℂ=>‖y‖) x:=
    (contDiffAt_norm ℝ (n:=∞) hd0).contMDiffAt.mdifferentiableAt (by simp)
  have hRadius:MDifferentiableAt IX IR (fun q=>‖cylinderNormal upper q‖) z:=hn.comp z hN
  have hRadder:mvfderiv IX (fun q=>‖cylinderNormal upper q‖) z u=planeDot x V.2.1/d:=by
    have J:=mvfderiv_comp_apply z hn hN u
    change mvfderiv IX (fun q=>‖cylinderNormal upper q‖) z u=
      mvfderiv IC (fun w:ℂ=>‖w‖) x (mfderiv IX IC (cylinderNormal upper) z u) at J
    rw [mvfderiv_eq_fderiv] at J
    have K:mfderiv IX IC (cylinderNormal upper) z u=V.2.1:=
      (cylinderCapVelocity_components hz u).2.1.symm
    rw [K] at J
    exact J.trans (norm_fderiv_planeDot hd0 _)
  have hk:MDifferentiableAt IX IR (fun q=>Real.pi/2-‖cylinderNormal upper q‖) z:=
    mdifferentiableAt_const.sub hRadius
  have hCoe:MDifferentiableAt (𝓡 1) IC (fun c:Circle=>(c:ℂ)) c:=
    (contMDiff_coe_sphere (E:=ℂ) (n:=1) (m:=∞)).mdifferentiableAt (by simp)
  have hCircleCoe:MDifferentiableAt IX IC (fun q=>(cylinderCircle upper q:ℂ)) z:=hCoe.comp z hC
  have hCder:mvfderiv IX (fun q=>(cylinderCircle upper q:ℂ)) z u=circleTangent c V.2.2:=by
    have J:=mvfderiv_comp_apply z hCoe hC u
    change mvfderiv IX (fun q=>(cylinderCircle upper q:ℂ)) z u=
      circleTangent c (mfderiv IX (𝓡 1) (cylinderCircle upper) z u) at J
    rw [←(cylinderCapVelocity_components hz u).2.2] at J
    exact J
  constructor
  · rw [(cylinderCapVelocity_components hz' u).2.1]
    have D:=hE.mfderiv_eq (I:=IX) (I':=IC)
    have D':mvfderiv IX (cylinderNormal (!upper)) z=
        mvfderiv IX (fun q=>(Real.pi/2-‖cylinderNormal upper q‖) • (cylinderCircle upper q:ℂ)) z:=by
      exact D
    rw [D',mvfderiv_fun_smul hk hCircleCoe,add_apply,smul_apply,
      ContinuousLinearMap.smulRight_apply,hCder,
      mvfderiv_fun_sub mdifferentiableAt_const hRadius,mvfderiv_const,
      sub_apply,zero_apply,zero_sub,hRadder]
    change (Real.pi/2-d) • circleTangent c V.2.2+
      (-(planeDot x V.2.1/d)) • (c:ℂ)=_
    exact add_comm _ _
  · rw [(cylinderCapVelocity_components hz' u).2.2,hE'.mfderiv_eq (I:=IX) (I':=𝓡 1)]
    change mfderiv IX (𝓡 1) (normalizeCircle∘cylinderNormal upper) z u=mfderiv IC (𝓡 1) normalizeCircle x V.2.1
    rw [mfderiv_comp_apply z ((normalizeCircle_smoothAt hd0).mdifferentiableAt (by simp)) hN u]
    have J:mfderiv IX IC (cylinderNormal upper) z u=V.2.1:=
      (cylinderCapVelocity_components hz u).2.1.symm
    rw [J]

/-- In the actual overlap the inward polar radial velocity changes
sign, and the collapsing and surviving angular velocities exchange
places. -/
theorem cylinderCap_overlap_polar_velocity {upper:Bool}{z:FilledCylinder}
    (hz:z∈cylinderCapSet upper)(hz':z∈cylinderCapSet (!upper))(u:TangentSpace IX z):
    let x:=cylinderNormal upper z
    let c:=cylinderCircle upper z
    let x':=cylinderNormal (!upper) z
    let c':=cylinderCircle (!upper) z
    let V:=cylinderCapVelocity upper z u
    let V':=cylinderCapVelocity (!upper) z u
    V'.1=V.1∧
    planeDot x' V'.2.1/‖x'‖= -(planeDot x V.2.1/‖x‖)∧
    planeCross x' V'.2.1/‖x'‖^2=circlePhase c V.2.2∧
    circlePhase c' V'.2.2=planeCross x V.2.1/‖x‖^2:=by
  intro x c x' c' V V'
  let r:=Real.pi/2-‖x‖
  let a:=planeDot x V.2.1/‖x‖
  let w:=circleTangent c V.2.2
  have O:=cylinderCap_overlap hz hz'
  have hr:0<r:=sub_pos.mpr O.2.1
  have hx':x'=r • (c:ℂ):=O.2.2.1
  have hc':c'=normalizeCircle x:=O.2.2.2
  have hn:‖x'‖=r:=by rw [hx',norm_smul,Real.norm_eq_abs,abs_of_pos hr,Circle.norm_coe,mul_one]
  have D:=cylinderCap_overlap_differential hz hz' u
  have hV':V'.2.1=(-a) • (c:ℂ)+r • w:=D.1
  have hd:planeDot (c:ℂ) w=0:=circleTangent_orthogonal c _
  have he:planeDot (c:ℂ) (c:ℂ)=1:=by rw [planeDot_self,Circle.norm_coe,one_pow]
  have hΦ:planeCross (c:ℂ) w=circlePhase c V.2.2:=rfl
  refine ⟨(cylinderCapVelocity_components hz' u).1.trans (cylinderCapVelocity_components hz u).1.symm,?_,?_,?_⟩
  · change planeDot x' V'.2.1/‖x'‖= -a
    rw [hn,hx',hV',planeDot_smul_base,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,he,hd,mul_zero,add_zero,mul_one]
    field_simp
  · rw [hn,hx',hV',planeCross_smul_base,map_add,map_smul,map_smul,planeCross_self,smul_zero,
      zero_add,smul_eq_mul,hΦ]
    field_simp
  · rw [hc',D.2,normalizeCircle_phase_derivative O.1]

end TruthMines.Results.KerrDeSitterUniqueness.FilledSphere
