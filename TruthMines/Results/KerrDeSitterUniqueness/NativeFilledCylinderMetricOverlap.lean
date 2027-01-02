/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeFilledCylinderPolarDifferential
public import TruthMines.Core.Geometry.Lorentzian.OpenMetricRealization
public import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic

/-! # Actual polar and Cartesian metric forms on the filled cylinder

The local smooth even profiles and the elementary-flat trace are
explicit data. Their positive-side matches are the original
principal strip fields, not boundary regularity conclusions.
We construct the actual polar form and both cap forms on the
native tangent spaces and prove exact equality on their overlap.
No globally glued metric or curvature statement is made here. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Matrix Metric
open scoped ContDiff Manifold Topology Matrix BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.OpenMetricRealization
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
namespace TruthMines.Results.KerrDeSitterUniqueness.FilledSphere

local notation "IX" => filledCylinderModel
local notation "E4" => EuclideanSpace ℝ (Fin 4)

def principalCylinderSet:Set FilledCylinder:=cylinderCapSet false∩cylinderCapSet true
def nearCylinderCap (R:ℝ)(upper:Bool):Set FilledCylinder:=
  cylinderCapSet upper∩{z|‖cylinderNormal upper z‖<R/4}

/-- Principal strip point (time, angle) using either actual cap. -/
def cylinderPolarPoint (upper:Bool)(z:FilledCylinder):OrbitPlane:=
  (z.1,if upper then Real.pi/2-‖cylinderNormal upper z‖ else ‖cylinderNormal upper z‖)

theorem cylinderPolarPoint_eq {z:FilledCylinder}(hz:z∈principalCylinderSet):
    cylinderPolarPoint true z=cylinderPolarPoint false z:=by
  have O:=cylinderCap_overlap hz.1 hz.2
  have hR:0<Real.pi/2-‖cylinderNormal false z‖:=sub_pos.mpr O.2.1
  have hn:‖cylinderNormal true z‖=Real.pi/2-‖cylinderNormal false z‖:=by
    have hN:cylinderNormal true z=(Real.pi/2-‖cylinderNormal false z‖) • (cylinderCircle false z:ℂ):=O.2.2.1
    rw [hN,norm_smul,Real.norm_eq_abs,abs_of_pos hR,Circle.norm_coe,mul_one]
  apply Prod.ext
  · rfl
  · change Real.pi/2-‖cylinderNormal true z‖=‖cylinderNormal false z‖
    rw [hn]
    ring

/-- Genuine polar velocities in the raw static metric order
(φ,τ,t,θ). The upper normal radius is inward from θ=π/2. -/
def polarVelocityPack (upper:Bool)(x:ℂ)(c:Circle):CapModel→L[ℝ]E4:=
  ({ toFun:=fun u=>
       if upper then WithLp.toLp 2 ![circlePhase c u.2.2,planeCross x u.2.1/‖x‖^2,u.1,-(planeDot x u.2.1/‖x‖)]
       else WithLp.toLp 2 ![planeCross x u.2.1/‖x‖^2,circlePhase c u.2.2,u.1,planeDot x u.2.1/‖x‖]
     map_add':=by
       intro u v
       cases upper <;> ext i <;> fin_cases i <;> simp [add_div]
       ring
     map_smul':=by
       intro r u
       have hD:planeDot x ((r:ℂ)*u.2.1)=r*planeDot x u.2.1:=by
         change planeDot x (r • u.2.1)=_
         rw [map_smul,smul_eq_mul]
       have hC:planeCross x ((r:ℂ)*u.2.1)=r*planeCross x u.2.1:=by
         change planeCross x (r • u.2.1)=_
         rw [map_smul,smul_eq_mul]
       cases upper <;> ext i <;> fin_cases i <;> simp [hD,hC] <;> ring
     }:CapModel→ₗ[ℝ]E4).toContinuousLinearMap

theorem polarVelocityPack_injective (upper:Bool){x:ℂ}(hx:x≠0)(c:Circle):
    Injective (polarVelocityPack upper x c):=by
  intro u v huv
  let w:=u-v
  have H:polarVelocityPack upper x c w=0:=by rw [show w=u-v from rfl,map_sub,huv,sub_self]
  have ht:w.1=0:=by
    cases upper <;> exact congrArg (fun z:E4=>z 2) H
  have hr:planeDot x w.2.1/‖x‖=0:=by
    cases upper
    · exact congrArg (fun z:E4=>z 3) H
    · exact neg_eq_zero.mp (congrArg (fun z:E4=>z 3) H)
  have ha:planeCross x w.2.1/‖x‖^2=0:=by
    cases upper
    · exact congrArg (fun z:E4=>z 0) H
    · exact congrArg (fun z:E4=>z 1) H
  have hs:circlePhase c w.2.2=0:=by
    cases upper
    · exact congrArg (fun z:E4=>z 1) H
    · exact congrArg (fun z:E4=>z 0) H
  have Hx:w.2.1=0:=planePolar_velocity_zero hx hr ha
  have Hc:w.2.2=0:=circlePhase_injective c (by rw [map_zero];exact hs)
  exact sub_eq_zero.mp (Prod.ext ht (Prod.ext Hx Hc))

def cylinderPolarVelocity (upper:Bool)(z:FilledCylinder):TangentSpace IX z→L[ℝ]E4:=
  (polarVelocityPack upper (cylinderNormal upper z) (cylinderCircle upper z)).comp
    (cylinderCapVelocity upper z)

theorem cylinderPolarVelocity_injective {upper:Bool}{z:FilledCylinder}
    (hz:z∈cylinderCapSet upper)(hz':z∈cylinderCapSet (!upper)):
    Injective (cylinderPolarVelocity upper z):=
  (polarVelocityPack_injective upper (cylinderCap_overlap hz hz').1 _).comp (cylinderCapVelocity_injective hz)

theorem cylinderPolarVelocity_eq {z:FilledCylinder}(hz:z∈principalCylinderSet):
    cylinderPolarVelocity true z=cylinderPolarVelocity false z:=by
  ext u i
  have H:=cylinderCap_overlap_polar_velocity (upper:=false) hz.1 hz.2 u
  fin_cases i
  · exact H.2.2.2
  · exact H.2.2.1
  · exact H.1
  · exact congrArg Neg.neg H.2.1 |>.trans (neg_neg _)

/-- Inputs to the local metric comparison. All smoothness, parity,
trace and positive-side matching hypotheses are explicit; in
particular this does not claim that any particular limit has them. -/
structure FilledStaticProfiles (R:ℝ) where
  density : OrbitPlane→ℝ
  pField : OrbitPlane→ℝ
  sigmaField : OrbitPlane→ℝ
  density_positive : ∀z∈(univ:Set ℝ)×ˢIoo 0 (Real.pi/2),0<density z
  density_smooth : ContDiffOn ℝ ∞ density ((univ:Set ℝ)×ˢIoo 0 (Real.pi/2))
  p_smooth : ContDiffOn ℝ ∞ pField ((univ:Set ℝ)×ˢIoo 0 (Real.pi/2))
  sigma_smooth : ContDiffOn ℝ ∞ sigmaField ((univ:Set ℝ)×ˢIoo 0 (Real.pi/2))
  edgeSigma : Bool→OrbitPlane→ℝ
  edgeRegular : Bool→OrbitPlane→ℝ
  edgeQuotient : Bool→OrbitPlane→ℝ
  edgeSigma_smooth : ∀upper,ContDiffOn ℝ ∞ (edgeSigma upper) (signedNormalStrip R)
  edgeRegular_smooth : ∀upper,ContDiffOn ℝ ∞ (edgeRegular upper) (signedNormalStrip R)
  edgeLogQuotient_smooth : ∀upper,ContDiffOn ℝ ∞ (fun q=>Real.log (edgeQuotient upper q)) (signedNormalStrip R)
  edgeSigma_even : ∀upper d t,|d|<R→edgeSigma upper (-d,t)=edgeSigma upper (d,t)
  edgeRegular_even : ∀upper d t,|d|<R→edgeRegular upper (-d,t)=edgeRegular upper (d,t)
  edgeQuotient_even : ∀upper d t,|d|<R→edgeQuotient upper (-d,t)=edgeQuotient upper (d,t)
  edgeQuotient_positive : ∀upper,∀q∈signedNormalStrip R,0<edgeQuotient upper q
  trace_match : ∀upper t,Real.log (edgeQuotient upper (0,t))=edgeSigma upper (0,t)+edgeRegular upper (0,t)
  positive_match : ∀upper d t,0<d→d<R→
    let q:OrbitPlane:=(t,if upper then Real.pi/2-d else d)
    edgeSigma upper (d,t)=sigmaField q∧
    edgeRegular upper (d,t)=(if upper then pField q else Real.log (density q)-pField q)∧
    d*edgeQuotient upper (d,t)=density q

def filledA {R:ℝ}(F:FilledStaticProfiles R)(q:OrbitPlane):ℝ:=Real.log (F.density q)-F.pField q

def filledPolarDiagonal {R:ℝ}(F:FilledStaticProfiles R)(q:OrbitPlane):Matrix (Fin 4) (Fin 4) ℝ:=
  Matrix.diagonal ![Real.exp (2*F.pField q),Real.exp (2*filledA F q),Real.exp (2*F.sigmaField q),Real.exp (2*F.sigmaField q)]

def filledEdgeE {R:ℝ}(F:FilledStaticProfiles R)(upper:Bool)(q:OrbitPlane):ℝ:=
  Real.exp (2*F.edgeSigma upper q)
def filledEdgeP {R:ℝ}(F:FilledStaticProfiles R)(upper:Bool)(q:OrbitPlane):ℝ:=
  (F.edgeQuotient upper q)^2*Real.exp (-2*F.edgeRegular upper q)
def filledEdgeW {R:ℝ}(F:FilledStaticProfiles R)(upper:Bool)(q:OrbitPlane):ℝ:=
  Real.exp (2*F.edgeRegular upper q)

def cylinderCapMatrix {R:ℝ}(F:FilledStaticProfiles R)(H:Bool→OrbitPlane→ℝ)(upper:Bool)(z:FilledCylinder):
    Matrix (Fin 4) (Fin 4) ℝ:=
  elementaryFlatCartesianMetric (filledEdgeE F upper) (filledEdgeP F upper) (filledEdgeW F upper)
    (H upper) (cylinderCapPosition z.1 (cylinderNormal upper z))

/-- Native actual tangent forms, not assumed to be glued. -/
def cylinderPolarForm {R:ℝ}(F:FilledStaticProfiles R)(upper:Bool)(z:FilledCylinder):
    TangentSpace IX z→L[ℝ]TangentSpace IX z→L[ℝ]ℝ:=
  (matrixPair (filledPolarDiagonal F (cylinderPolarPoint upper z))).bilinearComp
    (cylinderPolarVelocity upper z) (cylinderPolarVelocity upper z)

def cylinderCapForm {R:ℝ}(F:FilledStaticProfiles R)(H:Bool→OrbitPlane→ℝ)(upper:Bool)(z:FilledCylinder):
    TangentSpace IX z→L[ℝ]TangentSpace IX z→L[ℝ]ℝ:=
  (matrixPair (cylinderCapMatrix F H upper z)).bilinearComp
    (cylinderCartesianVelocity upper z) (cylinderCartesianVelocity upper z)

theorem cylinderPolarForm_eq {R:ℝ}(F:FilledStaticProfiles R){z:FilledCylinder}(hz:z∈principalCylinderSet):
    cylinderPolarForm F true z=cylinderPolarForm F false z:=by
  simp only [cylinderPolarForm,cylinderPolarPoint_eq hz,cylinderPolarVelocity_eq hz]

private theorem matrixPair_quad (A:Matrix (Fin 4) (Fin 4) ℝ)(u:E4):
    matrixPair A u u=star (fun i=>u i) ⬝ᵥ (A *ᵥ (fun i=>u i)):=by
  rw [matrixPair_apply]
  simp only [dotProduct,Matrix.mulVec,Pi.star_apply,star_trivial,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem matrixPair_symm (A:Matrix (Fin 4) (Fin 4) ℝ)(hA:A.IsHermitian)(u v:E4):
    matrixPair A u v=matrixPair A v u:=
  ((Matrix.isSymm_toBilin_iff_isSymm ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis)).2
    hA.isSymm).eq u v

private theorem matrixPair_pos {A:Matrix (Fin 4) (Fin 4) ℝ}(hA:A.PosDef){u:E4}(hu:u≠0):
    0<matrixPair A u u:=by
  rw [matrixPair_quad]
  apply (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2
  intro h
  apply hu
  ext i
  exact congrFun h i

theorem filledPolarDiagonal_posDef {R:ℝ}(F:FilledStaticProfiles R)(q:OrbitPlane):
    (filledPolarDiagonal F q).PosDef:=by
  unfold filledPolarDiagonal
  apply Matrix.PosDef.diagonal
  intro i
  fin_cases i <;> exact Real.exp_pos _

theorem cylinderPolarForm_pos {R:ℝ}(F:FilledStaticProfiles R){z:FilledCylinder}(hz:z∈principalCylinderSet)
    {u:TangentSpace IX z}(hu:u≠0):0<cylinderPolarForm F false z u u:=by
  exact matrixPair_pos (filledPolarDiagonal_posDef F _) (fun H=>hu
    ((cylinderPolarVelocity_injective hz.1 hz.2) (by rw [map_zero];exact H)))

theorem cylinderPolarForm_symm {R:ℝ}(F:FilledStaticProfiles R)(upper:Bool)(z:FilledCylinder)(u v:TangentSpace IX z):
    cylinderPolarForm F upper z u v=cylinderPolarForm F upper z v u:=
  matrixPair_symm _ (filledPolarDiagonal_posDef F _).isHermitian _ _

theorem cylinderCapForm_pos {R:ℝ}(F:FilledStaticProfiles R)(H:Bool→OrbitPlane→ℝ)
    {upper:Bool}{z:FilledCylinder}(hz:z∈cylinderCapSet upper)(hM:(cylinderCapMatrix F H upper z).PosDef)
    {u:TangentSpace IX z}(hu:u≠0):0<cylinderCapForm F H upper z u u:=
  matrixPair_pos hM (fun E=>hu ((cylinderCartesianVelocity_injective hz) (by rw [map_zero];exact E)))

theorem cylinderCapForm_symm {R:ℝ}(F:FilledStaticProfiles R)(H:Bool→OrbitPlane→ℝ)
    {upper:Bool}{z:FilledCylinder}(hM:(cylinderCapMatrix F H upper z).PosDef)(u v:TangentSpace IX z):
    cylinderCapForm F H upper z u v=cylinderCapForm F H upper z v u:=
  matrixPair_symm _ hM.isHermitian _ _

/-- Literal principal quadratic form in the genuine polar components. -/
theorem cylinderPolarForm_quad {R:ℝ}(F:FilledStaticProfiles R)(upper:Bool)(z:FilledCylinder)(u:TangentSpace IX z):
    let q:=cylinderPolarPoint upper z
    let w:=cylinderPolarVelocity upper z u
    cylinderPolarForm F upper z u u=
      Real.exp (2*F.pField q)*(w 0)^2+Real.exp (2*filledA F q)*(w 1)^2+
      Real.exp (2*F.sigmaField q)*((w 2)^2+(w 3)^2):=by
  intro q w
  change matrixPair (filledPolarDiagonal F q) w w=_
  rw [matrixPair_apply]
  simp [filledPolarDiagonal,Fin.sum_univ_four]
  ring

/-- The collapsing warp on the actual positive overlap is exactly
the other principal exponent. -/
private theorem edge_weight_match {R:ℝ}(F:FilledStaticProfiles R)(upper:Bool)
    {d t:ℝ}(hd:0<d)(hdR:d<R)(hθ:(if upper then Real.pi/2-d else d)∈Ioo 0 (Real.pi/2)):
    let q:OrbitPlane:=(t,if upper then Real.pi/2-d else d)
    filledEdgeE F upper (d,t)=Real.exp (2*F.sigmaField q)∧
    filledEdgeW F upper (d,t)=(if upper then Real.exp (2*F.pField q) else Real.exp (2*filledA F q))∧
    d^2*filledEdgeP F upper (d,t)=(if upper then Real.exp (2*filledA F q) else Real.exp (2*F.pField q)):=by
  intro q
  obtain ⟨hσ,hh,hg⟩:=F.positive_match upper d t hd hdR
  have hv:0<F.density q:=F.density_positive q ⟨mem_univ _,hθ⟩
  have hD:(F.density q)^2=Real.exp (2*Real.log (F.density q)):=by
    rw [show 2*Real.log (F.density q)=Real.log (F.density q)+Real.log (F.density q) by ring,Real.exp_add,Real.exp_log hv]
    ring
  refine ⟨by rw [filledEdgeE,hσ],?_,?_⟩
  · cases upper <;> simp only [filledEdgeW,hh,filledA,q,Bool.false_eq_true,ite_false,ite_true]
  · rw [filledEdgeP,←mul_assoc,←mul_pow,hg,hD,←Real.exp_add,hh]
    cases upper <;> simp only [filledA,q,Bool.false_eq_true,ite_false,ite_true] <;> congr 1 <;> ring

/-- A native local metric chapter: both actual cap matrices exist
with their original positive-definite/smooth slots, the actual
principal form is symmetric positive, and the two local tangent
forms equal the principal form on the real overlaps. -/
theorem filledStatic_local_metric_forms {R:ℝ}(hR:0<R)(F:FilledStaticProfiles R):
    ∃H:Bool→OrbitPlane→ℝ,
      (∀upper,ContDiff ℝ ∞ (H upper)∧∀x y,H upper (-x,y)=H upper (x,y))∧
      (∀upper i j,ContDiffOn ℝ ∞
        (fun z:E₃×ℝ=>elementaryFlatCartesianMetric (filledEdgeE F upper) (filledEdgeP F upper)
          (filledEdgeW F upper) (H upper) z.1 i j)
        {z:E₃×ℝ|‖radialProj z.1‖<R/4})∧
      (∀upper,∀z∈nearCylinderCap R upper,(cylinderCapMatrix F H upper z).PosDef)∧
      (∀upper,∀z∈nearCylinderCap R upper, z∈principalCylinderSet→
        cylinderCapForm F H upper z=cylinderPolarForm F false z):=by
  have Data(upper:Bool):=elementaryFlat_local_cartesian_tensor_extension hR
      (F.edgeSigma upper) (F.edgeRegular upper) (F.edgeQuotient upper)
      (F.edgeSigma_smooth upper) (F.edgeRegular_smooth upper) (F.edgeLogQuotient_smooth upper)
      (F.edgeSigma_even upper) (F.edgeRegular_even upper) (F.edgeQuotient_even upper)
      (F.edgeQuotient_positive upper) (F.trace_match upper)
  let H:=fun upper=>Classical.choose (Data upper)
  have hD(upper:Bool):=Classical.choose_spec (Data upper)
  have hM(upper:Bool)(z:FilledCylinder)(hz:z∈nearCylinderCap R upper):
      (cylinderCapMatrix F H upper z).PosDef:=by
    have hd:‖radialProj (cylinderCapPosition z.1 (cylinderNormal upper z))‖≤R/4:=by
      rw [cylinderCapPosition_radius]
      exact hz.2.le
    exact (hD upper).2.2.2.2.1 _ hd
  refine ⟨H,fun upper=>⟨(hD upper).1,(hD upper).2.1⟩,
    fun upper=>(hD upper).2.2.2.1,hM,?_⟩
  intro upper z hz hp
  have hother:z∈cylinderCapSet (!upper):=by
    cases upper
    · exact hp.2
    · exact hp.1
  have O:=cylinderCap_overlap hz.1 hother
  let x:=cylinderNormal upper z
  let c:=cylinderCircle upper z
  let d:=‖x‖
  let q:=cylinderPolarPoint upper z
  have hd:0<d:=norm_pos_iff.mpr O.1
  have hsmall:d<R:=hz.2.trans (by linarith)
  have hθ:(if upper then Real.pi/2-d else d)∈Ioo 0 (Real.pi/2):=by
    cases upper
    · exact ⟨hd,O.2.1⟩
    · exact ⟨sub_pos.mpr O.2.1,sub_lt_self _ hd⟩
  have W:=edge_weight_match F upper hd hsmall hθ (t:=z.1)
  have hr:‖radialProj (cylinderCapPosition z.1 x)‖≤R/4:=by
    rw [cylinderCapPosition_radius]
    exact hz.2.le
  have hnr:radialProj (cylinderCapPosition z.1 x)≠0:=by
    apply norm_ne_zero_iff.mp
    rw [cylinderCapPosition_radius]
    exact hd.ne'
  have hquad(u:TangentSpace IX z):cylinderCapForm F H upper z u u=cylinderPolarForm F upper z u u:=by
    let v:=cylinderCartesianVelocity upper z u
    let V:=cylinderCapVelocity upper z u
    have J:matrixPair (cylinderCapMatrix F H upper z) v v=
        filledEdgeE F upper (d,z.1)*((planeDot x V.2.1/d)^2+V.1^2)+
        d^2*filledEdgeP F upper (d,z.1)*(planeCross x V.2.1/d^2)^2+
        filledEdgeW F upper (d,z.1)*(circlePhase c V.2.2)^2:=by
      rw [matrixPair_quad]
      have hOff:=(hD upper).2.2.2.2.2.2 (cylinderCapPosition z.1 x) hr hnr (fun i=>v i)
      change star (fun i=>v i) ⬝ᵥ
        (elementaryFlatCartesianMetric (filledEdgeE F upper) (filledEdgeP F upper)
          (filledEdgeW F upper) (H upper) (cylinderCapPosition z.1 x) *ᵥ (fun i=>v i)) = _
      change star (fun i=>v i) ⬝ᵥ
        (elementaryFlatCartesianMetric (filledEdgeE F upper) (filledEdgeP F upper)
          (filledEdgeW F upper) (H upper) (cylinderCapPosition z.1 x) *ᵥ (fun i=>v i)) =
        lift3 (filledEdgeE F upper) (cylinderCapPosition z.1 x)*
          (((cylinderCapPosition z.1 x 0*v 0+cylinderCapPosition z.1 x 1*v 1)/
            ‖radialProj (cylinderCapPosition z.1 x)‖)^2+v 2^2)+
        ‖radialProj (cylinderCapPosition z.1 x)‖^2*lift3 (filledEdgeP F upper) (cylinderCapPosition z.1 x)*
          ((cylinderCapPosition z.1 x 0*v 1-cylinderCapPosition z.1 x 1*v 0)/
            ‖radialProj (cylinderCapPosition z.1 x)‖^2)^2+
        lift3 (filledEdgeW F upper) (cylinderCapPosition z.1 x)*v 3^2 at hOff
      rw [hOff,cylinderCapPosition_radius]
      simp only [lift3,cylinderCapPosition_radialPoint]
      rfl
    change matrixPair (cylinderCapMatrix F H upper z) v v=cylinderPolarForm F upper z u u
    rw [J,cylinderPolarForm_quad,W.1,W.2.1,W.2.2]
    cases upper <;> dsimp [q,cylinderPolarPoint,d,x,c,V,cylinderPolarVelocity,polarVelocityPack] <;> ring
  have hEq:cylinderCapForm F H upper z=cylinderPolarForm F upper z:=by
    ext u v
    have Huv:=hquad (u+v)
    simp only [map_add,_root_.add_apply] at Huv
    rw [cylinderCapForm_symm F H (hM upper z hz) v u,cylinderPolarForm_symm F upper z v u] at Huv
    linarith only [Huv,hquad u,hquad v]
  rw [hEq]
  cases upper
  · rfl
  · exact cylinderPolarForm_eq F hp

end TruthMines.Results.KerrDeSitterUniqueness.FilledSphere
