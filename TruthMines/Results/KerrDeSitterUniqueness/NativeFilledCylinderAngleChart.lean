/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeFilledCylinderGlobalMetric
public import TruthMines.Results.KerrDeSitterUniqueness.NativeStaticCircularEinstein
public import TruthMines.Core.Geometry.ConstantRank.InverseFunction
import Mathlib.Tactic

/-! # Actual real-angle charts on the principal filled cylinder

The raw four real coordinates have the exact order
(φ, τ, t, θ). The two circle exponentials have oriented speed one,
so the parametrization has precisely the previously established
native polar velocities. The native inverse function theorem supplies
smooth local inverse germs. The pullback of the conditional globally
filled metric is the original raw static metric, not a coordinate
surrogate for a yet-unproved Einstein metric. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Matrix
open scoped ContDiff Manifold Topology BigOperators
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.OpenMetricRealization
open TruthMines.Core.Geometry.ConstantRank
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.StaticCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.FilledSphere

local instance : Fact (Module.finrank ℝ ℂ=1+1) := ⟨Complex.finrank_real_complex⟩
local notation "IX" => filledCylinderModel
local notation "IY" => cylinderCapModel
local notation "IV" => 𝓘(ℝ,Vec4)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "IP" => ModelWithCorners.prod IC (𝓡 1)
local notation "E4" => EuclideanSpace ℝ (Fin 4)

theorem circleExp_coe_fderiv (s u:ℝ):
    fderiv ℝ (fun t:ℝ=>(Circle.exp t:ℂ)) s u=u • ((Circle.exp s:ℂ)*Complex.I):=by
  have H:=((Complex.ofRealCLM.hasFDerivAt (x:=s)).mul_const Complex.I).cexp
  change HasFDerivAt (fun t:ℝ=>Complex.exp ((t:ℂ)*Complex.I)) _ s at H
  rw [show (fun t:ℝ=>(Circle.exp t:ℂ))=(fun t:ℝ=>Complex.exp ((t:ℂ)*Complex.I)) by rfl,H.fderiv]
  simp only [_root_.smul_apply,Complex.ofRealCLM_apply,smul_eq_mul,Circle.coe_exp,Complex.real_smul]
  ring

theorem circleExp_tangent (s u:ℝ):
    circleTangent (Circle.exp s) (mfderiv IR (𝓡 1) Circle.exp s u)=
      u • ((Circle.exp s:ℂ)*Complex.I):=by
  have hC:MDifferentiableAt (𝓡 1) IC (fun c:Circle=>(c:ℂ)) (Circle.exp s):=
    (contMDiff_coe_sphere (E:=ℂ) (n:=1) (m:=∞)).mdifferentiableAt (by simp)
  have hE:MDifferentiableAt IR (𝓡 1) Circle.exp s:=
    (contMDiff_circleExp (m:=∞)).mdifferentiableAt (by simp)
  change mvfderiv (𝓡 1) (fun c:Circle=>(c:ℂ)) (Circle.exp s)
    (mfderiv IR (𝓡 1) Circle.exp s u)=_
  rw [←mvfderiv_comp_apply s hC hE u,mvfderiv_eq_fderiv]
  exact circleExp_coe_fderiv s u

private theorem circle_cross_I (c:Circle):planeCross (c:ℂ) ((c:ℂ)*Complex.I)=1:=by
  have H:((c:ℂ).re)^2+((c:ℂ).im)^2=1:=by
    have h:=Complex.sq_norm (c:ℂ)
    rw [Circle.norm_coe,one_pow,Complex.normSq_apply] at h
    nlinarith
  rw [planeCross_apply,Complex.mul_im,Complex.mul_re]
  simp
  nlinarith

private theorem circle_dot_I (c:Circle):planeDot (c:ℂ) ((c:ℂ)*Complex.I)=0:=by
  rw [planeDot_apply,Complex.mul_im,Complex.mul_re]
  simp
  ring

/-- Oriented angular speed in the actual unit circle tangent. -/
theorem circleExp_phase (s u:ℝ):
    circlePhase (Circle.exp s) (mfderiv IR (𝓡 1) Circle.exp s u)=u:=by
  change planeCross (Circle.exp s:ℂ) (circleTangent (Circle.exp s)
    (mfderiv IR (𝓡 1) Circle.exp s u))=u
  rw [circleExp_tangent,map_smul,circle_cross_I,smul_eq_mul,mul_one]

def principalAngleDomain:Set Vec4:={q|q 3∈Ioo 0 (Real.pi/2)}

theorem principalAngleDomain_open:IsOpen principalAngleDomain:=
  isOpen_Ioo.preimage (continuous_apply 3)

/-- The true lower-cap representation of the raw real coordinates. -/
def cylinderAngleCap (q:Vec4):CylinderCap:=
  (q 2,(q 3 • (Circle.exp (q 0):ℂ),Circle.exp (q 1)))

def cylinderAngleParam (q:Vec4):FilledCylinder:=cylinderCapParam false (cylinderAngleCap q)

private theorem angleProj_smooth(i:Fin 4):ContMDiff IV IR ∞ (fun q:Vec4=>q i):=
  ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 4=>ℝ) i).contDiff).contMDiff

private theorem angleCircle_smooth(i:Fin 4):ContMDiff IV (𝓡 1) ∞ (fun q:Vec4=>Circle.exp (q i)):=
  (contMDiff_circleExp (m:=∞)).comp (angleProj_smooth i)

private theorem angleNormal_smooth:ContMDiff IV IC ∞
    (fun q:Vec4=>q 3 • (Circle.exp (q 0):ℂ)):=
  (angleProj_smooth 3).smul ((contMDiff_coe_sphere (E:=ℂ) (n:=1) (m:=∞)).comp (angleCircle_smooth 0))

theorem cylinderAngleCap_smooth:ContMDiff IV IY ∞ cylinderAngleCap:=
  (angleProj_smooth 2).prodMk (angleNormal_smooth.prodMk (angleCircle_smooth 1))

theorem cylinderAngleParam_smooth:ContMDiff IV IX ∞ cylinderAngleParam:=
  (cylinderCapParam_smooth false).comp cylinderAngleCap_smooth

theorem cylinderAngleCap_norm (q:Vec4)(hq:q∈principalAngleDomain):
    ‖(cylinderAngleCap q).2.1‖=q 3:=by
  change ‖q 3 • (Circle.exp (q 0):ℂ)‖=q 3
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hq.1,Circle.norm_coe,mul_one]

theorem cylinderAngleParam_explicit (q:Vec4)(hq:q∈principalAngleDomain):
    (cylinderAngleParam q).1=q 2∧
    (cylinderAngleParam q).2.1=WithLp.toLp 2
      (Real.sin (q 3) • (Circle.exp (q 0):ℂ),Real.cos (q 3) • (Circle.exp (q 1):ℂ)):=by
  exact ⟨rfl,(spherePolarCap_angles ⟨hq.1.le,hq.2.le⟩ (q 0) (q 1)).1⟩

theorem cylinderAngleParam_principal (q:Vec4)(hq:q∈principalAngleDomain):
    cylinderAngleParam q∈principalCylinderSet:=by
  have h:= (cylinderAngleParam_explicit q hq).2
  have hs:Real.sin (q 3)≠0:=(Real.sin_pos_of_pos_of_lt_pi hq.1 (by linarith [hq.2,Real.pi_pos])).ne'
  have hc:Real.cos (q 3)≠0:=(Real.cos_pos_of_mem_Ioo ⟨by linarith [hq.1,Real.pi_pos],hq.2⟩).ne'
  constructor
  · change capSurvivor false (cylinderAngleParam q).2.1≠0
    rw [h]
    exact smul_ne_zero hc (Circle.coe_ne_zero _)
  · change capSurvivor true (cylinderAngleParam q).2.1≠0
    rw [h]
    exact smul_ne_zero hs (Circle.coe_ne_zero _)

theorem cylinderAngleCap_inverse (q:Vec4)(hq:q∈principalAngleDomain):
    cylinderCapCoords false (cylinderAngleParam q)=cylinderAngleCap q:=by
  apply Prod.ext
  · rfl
  · change sphereCapCoords false (polarCapMap false (cylinderAngleCap q).2)=(cylinderAngleCap q).2
    apply sphereCapCoords_polarCapMap
    change ‖(cylinderAngleCap q).2.1‖<Real.pi/2
    rw [cylinderAngleCap_norm q hq]
    exact hq.2

/-- Every point in the actual principal region is reached by the
real-angle coordinates. Periodicity does not assert global injectivity. -/
theorem cylinderAngleParam_image_principal:
    cylinderAngleParam '' principalAngleDomain=principalCylinderSet:=by
  ext z
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact cylinderAngleParam_principal q hq
  · intro hz
    let x:=cylinderNormal false z
    let c:=cylinderCircle false z
    obtain ⟨φ,hφ⟩:=Circle.exp_surjective (normalizeCircle x)
    obtain ⟨τ,hτ⟩:=Circle.exp_surjective c
    have H:=cylinderCap_overlap hz.1 hz.2
    let q:Vec4:=![φ,τ,z.1,‖x‖]
    have hq:q∈principalAngleDomain:=
      ⟨norm_pos_iff.mpr H.1,H.2.1⟩
    refine ⟨q,hq,?_⟩
    have he:cylinderAngleCap q=cylinderCapCoords false z:=by
      apply Prod.ext
      · rfl
      · apply Prod.ext
        · change ‖x‖ • (Circle.exp φ:ℂ)=x
          rw [hφ,norm_smul_normalizeCircle]
        · exact hτ
    change cylinderCapParam false (cylinderAngleCap q)=z
    rw [he,cylinderCapParam_coords hz.1]

theorem cylinderAnglePolarPoint (q:Vec4)(hq:q∈principalAngleDomain):
    cylinderPolarPoint false (cylinderAngleParam q)=orbitProj q:=by
  have H:=congrArg (fun z:CylinderCap=>z.2.1) (cylinderAngleCap_inverse q hq)
  apply Prod.ext
  · rfl
  · change ‖cylinderNormal false (cylinderAngleParam q)‖=q 3
    change cylinderNormal false (cylinderAngleParam q)=(cylinderAngleCap q).2.1 at H
    rw [H,cylinderAngleCap_norm q hq]

private theorem angleProj_mfderiv (i:Fin 4)(q u:Vec4):
    mfderiv IV IR (fun z:Vec4=>z i) q u=u i:=by
  rw [mfderiv_eq_fderiv]
  change fderiv ℝ (⇑(ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 4=>ℝ) i)) q u=_
  rw [(ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 4=>ℝ) i).fderiv]
  rfl

private theorem angleNormal_mfderiv (q u:Vec4):
    mvfderiv IV (fun z:Vec4=>z 3 • (Circle.exp (z 0):ℂ)) q u=
      u 3 • (Circle.exp (q 0):ℂ)+q 3 • (u 0 • ((Circle.exp (q 0):ℂ)*Complex.I)):=by
  let L:Vec4→L[ℝ]ℝ:=ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 4=>ℝ) 0
  let L3:Vec4→L[ℝ]ℝ:=ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 4=>ℝ) 3
  have hE:DifferentiableAt ℝ (fun t:ℝ=>(Circle.exp t:ℂ)) (q 0):=
    (((contMDiff_coe_sphere (E:=ℂ) (n:=1) (m:=∞)).comp
      (contMDiff_circleExp (m:=∞))).contDiff.contDiffAt).differentiableAt (by simp)
  have hE':HasFDerivAt (fun t:ℝ=>(Circle.exp t:ℂ))
      (fderiv ℝ (fun t:ℝ=>(Circle.exp t:ℂ)) (L q)) (L q):=hE.hasFDerivAt
  have h1:HasFDerivAt (fun z:Vec4=>(Circle.exp (z 0):ℂ))
      ((fderiv ℝ (fun t:ℝ=>(Circle.exp t:ℂ)) (q 0)).comp L) q:=by
    exact hE'.comp q L.hasFDerivAt
  have H:= L3.hasFDerivAt.smul h1
  rw [mvfderiv_eq_fderiv]
  change fderiv ℝ (⇑L3 • (fun z:Vec4=>(Circle.exp (z 0):ℂ))) q u=_
  rw [H.fderiv]
  change q 3 • fderiv ℝ (fun t:ℝ=>(Circle.exp t:ℂ)) (q 0) (u 0)+u 3 • (Circle.exp (q 0):ℂ)=_
  rw [circleExp_coe_fderiv,add_comm]

private theorem angleCircle_mfderiv (i:Fin 4)(q u:Vec4):
    mfderiv IV (𝓡 1) (fun z:Vec4=>Circle.exp (z i)) q u=
      mfderiv IR (𝓡 1) Circle.exp (q i) (u i):=by
  have hE:MDifferentiableAt IR (𝓡 1) Circle.exp (q i):=
    (contMDiff_circleExp (m:=∞)).mdifferentiableAt (by simp)
  have hL:MDifferentiableAt IV IR (fun z:Vec4=>z i) q:=
    (angleProj_smooth i).mdifferentiableAt (by simp)
  calc
    _ = mfderiv IR (𝓡 1) Circle.exp (q i) (mfderiv IV IR (fun z:Vec4=>z i) q u) :=
      mfderiv_comp_apply q hE hL u
    _ = _ := by rw [angleProj_mfderiv]

theorem cylinderAngleCap_velocity (q u:Vec4):
    mfderiv IV IY cylinderAngleCap q u=
      (u 2,(u 3 • (Circle.exp (q 0):ℂ)+q 3 • (u 0 • ((Circle.exp (q 0):ℂ)*Complex.I)),
        mfderiv IR (𝓡 1) Circle.exp (q 1) (u 1))):=by
  have hT:MDifferentiableAt IV IR (fun z:Vec4=>z 2) q:=(angleProj_smooth 2).mdifferentiableAt (by simp)
  have hN:MDifferentiableAt IV IC (fun z:Vec4=>z 3 • (Circle.exp (z 0):ℂ)) q:=
    angleNormal_smooth.mdifferentiableAt (by simp)
  have hC:MDifferentiableAt IV (𝓡 1) (fun z:Vec4=>Circle.exp (z 1)) q:=
    (angleCircle_smooth 1).mdifferentiableAt (by simp)
  change mfderiv IV (ModelWithCorners.prod IR IP) (fun z:Vec4=>(z 2,(z 3 • (Circle.exp (z 0):ℂ),Circle.exp (z 1)))) q u=_
  rw [mfderiv_prodMk hT (hN.prodMk hC),mfderiv_prodMk hN hC]
  change (mfderiv IV IR (fun z:Vec4=>z 2) q u,
    (mvfderiv IV (fun z:Vec4=>z 3 • (Circle.exp (z 0):ℂ)) q u,
    mfderiv IV (𝓡 1) (fun z:Vec4=>Circle.exp (z 1)) q u))=_
  rw [angleProj_mfderiv,angleNormal_mfderiv,angleCircle_mfderiv]

/-- The precise raw real-angle derivative, in the native polar tangent frame. -/
theorem cylinderAngleParam_polar_velocity (q u:Vec4)(hq:q∈principalAngleDomain):
    cylinderPolarVelocity false (cylinderAngleParam q) (mfderiv IV IX cylinderAngleParam q u)=
      WithLp.toLp 2 u:=by
  have hp:=cylinderAngleParam_principal q hq
  have hc:(cylinderCapCoords false) ∘ cylinderAngleParam =ᶠ[𝓝 q] cylinderAngleCap:=by
    filter_upwards [principalAngleDomain_open.mem_nhds hq] with z hz
    exact cylinderAngleCap_inverse z hz
  have hD:MDifferentiableAt IX IY (cylinderCapCoords false) (cylinderAngleParam q):=
    (cylinderCapCoords_smoothAt hp.1).mdifferentiableAt (by simp)
  have hP:MDifferentiableAt IV IX cylinderAngleParam q:=cylinderAngleParam_smooth.mdifferentiableAt (by simp)
  have hV:cylinderCapVelocity false (cylinderAngleParam q) (mfderiv IV IX cylinderAngleParam q u)=
      mfderiv IV IY cylinderAngleCap q u:=by
    change mfderiv IX IY (cylinderCapCoords false) (cylinderAngleParam q)
      (mfderiv IV IX cylinderAngleParam q u)=_
    rw [←mfderiv_comp_apply q hD hP,hc.mfderiv_eq (I:=IV) (I':=IY)]
    rfl
  have hn: cylinderNormal false (cylinderAngleParam q)=q 3 • (Circle.exp (q 0):ℂ):=
    congrArg (fun z:CylinderCap=>z.2.1) (cylinderAngleCap_inverse q hq)
  have hs: cylinderCircle false (cylinderAngleParam q)=Circle.exp (q 1):=
    congrArg (fun z:CylinderCap=>z.2.2) (cylinderAngleCap_inverse q hq)
  have hnormal:‖q 3 • (Circle.exp (q 0):ℂ)‖=q 3:=cylinderAngleCap_norm q hq
  have hR:q 3≠0:=hq.1.ne'
  change polarVelocityPack false (cylinderNormal false (cylinderAngleParam q))
    (cylinderCircle false (cylinderAngleParam q))
    (cylinderCapVelocity false (cylinderAngleParam q) (mfderiv IV IX cylinderAngleParam q u))=_
  rw [hV,cylinderAngleCap_velocity,hn,hs]
  ext i
  fin_cases i
  · change planeCross (q 3 • (Circle.exp (q 0):ℂ))
      (u 3 • (Circle.exp (q 0):ℂ)+q 3 • (u 0 • ((Circle.exp (q 0):ℂ)*Complex.I)))/
        ‖q 3 • (Circle.exp (q 0):ℂ)‖^2 = u 0
    rw [planeCross_smul_base,map_add,map_smul,map_smul,map_smul,planeCross_self,circle_cross_I,hnormal]
    simp only [smul_eq_mul,mul_zero,zero_add,mul_one]
    field_simp
  · exact circleExp_phase _ _
  · rfl
  · change planeDot (q 3 • (Circle.exp (q 0):ℂ))
      (u 3 • (Circle.exp (q 0):ℂ)+q 3 • (u 0 • ((Circle.exp (q 0):ℂ)*Complex.I)))/
        ‖q 3 • (Circle.exp (q 0):ℂ)‖ = u 3
    rw [planeDot_smul_base,map_add,map_smul,map_smul,map_smul,planeDot_self,Circle.norm_coe,circle_dot_I,hnormal]
    simp [smul_eq_mul,hR]

/-- The parametrization is a genuine smooth local coordinate chart at
every principal point, with smooth native inverse germs. -/
theorem cylinderAngleParam_localDiffeomorph {q:Vec4}(hq:q∈principalAngleDomain):
    IsLocalDiffeomorphAt IV IX ∞ cylinderAngleParam q:=by
  let D:=mfderiv IV IX cylinderAngleParam q
  let P:=cylinderPolarVelocity false (cylinderAngleParam q)
  have hp:=cylinderAngleParam_principal q hq
  have hi:Injective P:=cylinderPolarVelocity_injective hp.1 hp.2
  have he(u:Vec4):P (D u)=WithLp.toLp 2 u:=cylinderAngleParam_polar_velocity q u hq
  have hbij:Bijective D:=by
    constructor
    · intro u v huv
      have h:=congrArg P huv
      rw [he,he] at h
      exact congrArg WithLp.ofLp h
    · intro v
      refine ⟨WithLp.ofLp (P v),hi ?_⟩
      rw [he]
  exact isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    (Eventually.of_forall cylinderAngleParam_smooth) hbij

/-- The old raw static coordinate matrix in its literal original order. -/
theorem filledPolarDiagonal_eq_staticMetric {R:ℝ}(F:FilledStaticProfiles R)(q:Vec4):
    filledPolarDiagonal F (orbitProj q)=staticMetric F.density F.pField F.sigmaField q:=by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The actual native metric pullback, evaluated on raw real tangent
vectors, is exactly the original static coordinate tensor. -/
theorem filledCylinder_angle_pullback {R:ℝ}(F:FilledStaticProfiles R)
    (G:PseudoRiemannianMetric IX FilledCylinder)
    (hG:∀z∈principalCylinderSet,G.form z=cylinderPolarForm F false z)
    (q u v:Vec4)(hq:q∈principalAngleDomain):
    let z:=cylinderAngleParam q
    G.form z (mfderiv IV IX cylinderAngleParam q u)
      (mfderiv IV IX cylinderAngleParam q v)=
      ∑i:Fin 4,∑j:Fin 4,staticMetric F.density F.pField F.sigmaField q i j*u i*v j:=by
  dsimp
  rw [hG _ (cylinderAngleParam_principal q hq)]
  change matrixPair (filledPolarDiagonal F (cylinderPolarPoint false (cylinderAngleParam q)))
    (cylinderPolarVelocity false (cylinderAngleParam q) (mfderiv IV IX cylinderAngleParam q u))
    (cylinderPolarVelocity false (cylinderAngleParam q) (mfderiv IV IX cylinderAngleParam q v))=_
  rw [cylinderAngleParam_polar_velocity q u hq,cylinderAngleParam_polar_velocity q v hq,
    cylinderAnglePolarPoint q hq,filledPolarDiagonal_eq_staticMetric,matrixPair_apply]

theorem filledCylinder_angle_pullback_entry {R:ℝ}(F:FilledStaticProfiles R)
    (G:PseudoRiemannianMetric IX FilledCylinder)
    (hG:∀z∈principalCylinderSet,G.form z=cylinderPolarForm F false z)
    (q:Vec4)(hq:q∈principalAngleDomain)(i j:Fin 4):
    G.form (cylinderAngleParam q) (mfderiv IV IX cylinderAngleParam q (basisVec4 i))
      (mfderiv IV IX cylinderAngleParam q (basisVec4 j))=
      staticMetric F.density F.pField F.sigmaField q i j:=by
  rw [filledCylinder_angle_pullback F G hG q _ _ hq]
  classical
  simp [basisVec4,mul_ite,Finset.sum_ite_eq']

end TruthMines.Results.KerrDeSitterUniqueness.FilledSphere
