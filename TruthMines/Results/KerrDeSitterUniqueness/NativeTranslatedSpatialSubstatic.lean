/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeTranslatedCylinderScalarSystem
public import TruthMines.Results.KerrDeSitterUniqueness.NativeSpatialSubstatic
import all TruthMines.Results.KerrDeSitterUniqueness.NativeTranslatedCylinderScalarSystem
import Mathlib.Tactic

/-! The actual physical coefficients of the substatic identities.
The horizontal covariant indices are transported by the affine
coordinate scale and the constant lapse factor cancels in each
lapse ratio. These are local scalar coefficient identities, not a
new spatial manifold, geometric extension, or splitting result. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def substaticScale (μ:ℝ)(i:Fin 2):ℝ:=if i=0 then μ⁻¹ else 1

def translatedSpatialPull (S:Space)(c a:ℝ)(f:OrbitPlane→ℝ)(z:E₂):ℝ:=
  a*f (translatedCylinderPoint S c z)

theorem translatedSpatialPull_smooth (S:Space)(c a:ℝ){f:OrbitPlane→ℝ}(hf:ContDiff ℝ ∞ f):
    ContDiff ℝ ∞ (translatedSpatialPull S c a f):=
  contDiff_const.mul (hf.comp ((physicalTargetPoint_smooth S).comp (contDiff_id.add contDiff_const)))

theorem translatedSpatialPull_first (S:Space)(c a:ℝ){f:OrbitPlane→ℝ}(hf:ContDiff ℝ ∞ f)
    (i:Fin 2)(z:E₂):
    partialDeriv i (translatedSpatialPull S c a f) z=
      a*substaticScale S.μ i*orbD i f (translatedCylinderPoint S c z):=by
  let A:=blowupAffine (translatedCylinderCenter c) 1
  have hEq:translatedSpatialPull S c a f=blowupScalar (physicalTargetScalar S f)
      (translatedCylinderCenter c) 1 a 0:=by
    funext w
    unfold translatedSpatialPull blowupScalar physicalTargetScalar
    rw [translatedCylinderAffine_eq,add_zero]
  have hd:DifferentiableAt ℝ (physicalTargetScalar S f) (A z):=
    (hf.comp (physicalTargetPoint_smooth S)).differentiable (by simp) _
  rw [hEq,blowupScalar_partial hd i,mul_one,physicalTargetScalar_partial S
    (hf.differentiable (by simp) _) i,translatedCylinderAffine_eq]
  fin_cases i
  · change a*d S.μ 0 f (translatedCylinderPoint S c z)=a*substaticScale S.μ 0*orbD 0 f (translatedCylinderPoint S c z)
    rw [d0,show dxConformal=orbD 0 from rfl]
    simp only [substaticScale,ite_true];ring
  · change a*d S.μ 1 f (translatedCylinderPoint S c z)=a*substaticScale S.μ 1*orbD 1 f (translatedCylinderPoint S c z)
    rw [d1,show dyConformal=orbD 1 from rfl]
    simp [substaticScale]

theorem translatedSpatialPull_second (S:Space)(c a:ℝ){f:OrbitPlane→ℝ}(hf:ContDiff ℝ ∞ f)
    (i j:Fin 2)(z:E₂):
    partialDeriv i (partialDeriv j (translatedSpatialPull S c a f)) z=
      a*substaticScale S.μ i*substaticScale S.μ j*orbDD i j f (translatedCylinderPoint S c z):=by
  have H:partialDeriv j (translatedSpatialPull S c a f)=
      translatedSpatialPull S c (a*substaticScale S.μ j) (orbD j f):=by
    funext w
    rw [translatedSpatialPull_first S c a hf j]
    rfl
  rw [H,translatedSpatialPull_first S c _ (orbD_smooth hf j) i]
  ring

private theorem translatedSpatialPull_lap (S:Space)(c a:ℝ){f:OrbitPlane→ℝ}(hf:ContDiff ℝ ∞ f)(z:E₂):
    Δ (translatedSpatialPull S c a f) z=a*lap S.μ f (translatedCylinderPoint S c z):=by
  rw [euclidean_laplacian_eq_partial_sum (translatedSpatialPull_smooth S c a hf).contDiffAt,
    Fin.sum_univ_two,translatedSpatialPull_second S c a hf,translatedSpatialPull_second S c a hf]
  unfold lap substaticScale
  norm_num
  ring

private theorem translatedSpatialPull_dot (S:Space)(c a b:ℝ){f g:OrbitPlane→ℝ}
    (hf:ContDiff ℝ ∞ f)(hg:ContDiff ℝ ∞ g)(z:E₂):
    physicalGradientDot (translatedSpatialPull S c a f) (translatedSpatialPull S c b g) z=
      a*b*dot S.μ f g (translatedCylinderPoint S c z):=by
  simp only [physicalGradientDot,Fin.sum_univ_two,translatedSpatialPull_first S c a hf,
    translatedSpatialPull_first S c b hg]
  unfold dot substaticScale
  norm_num
  ring

def physicalSubstaticGamma (σ:E₂→ℝ)(z:E₂)(k i j:Fin 2):ℝ:=
  conformalSymbols 1 (partialDeriv 0 σ z) (partialDeriv 1 σ z) k i j

def physicalSubstaticHess (σ f:E₂→ℝ)(z:E₂)(i j:Fin 2):ℝ:=
  partialDeriv i (partialDeriv j f) z-
    ∑k:Fin 2,physicalSubstaticGamma σ z k i j*partialDeriv k f z

def physicalSubstaticTrace (σ f:E₂→ℝ)(z:E₂):ℝ:=
  Δ f z/Real.exp (2*σ z)

def physicalSubstaticDot (σ f g:E₂→ℝ)(z:E₂):ℝ:=
  physicalGradientDot f g z/Real.exp (2*σ z)

def physicalSubstaticMetric (σ:E₂→ℝ)(z:E₂)(i j:Fin 2):ℝ:=
  if i=j then Real.exp (2*σ z) else 0

def physicalSubstaticRicci (σ:E₂→ℝ)(z:E₂)(i j:Fin 2):ℝ:=
  if i=j then -Δ σ z else 0

def physicalSubstaticLapseRatio (σ U V:E₂→ℝ)(z:E₂):ℝ:=
  physicalSubstaticTrace σ U z/U z+physicalSubstaticDot σ U V z/(U z*V z)

def physicalSubstaticBase (σ U V:E₂→ℝ)(z:E₂)(i j:Fin 2):ℝ:=
  physicalSubstaticRicci σ z i j-physicalSubstaticHess σ V z i j/V z-
    physicalSubstaticHess σ U z i j/U z+
      physicalSubstaticLapseRatio σ U V z*physicalSubstaticMetric σ z i j

def physicalSubstaticAngular (σ U V:E₂→ℝ)(z:E₂):ℝ:=
  -physicalSubstaticTrace σ V z/V z-physicalSubstaticDot σ U V z/(U z*V z)+
    physicalSubstaticLapseRatio σ U V z

def physicalSubstaticTwistB (V Y:E₂→ℝ)(z:E₂)(i:Fin 2):ℝ:=
  partialDeriv i Y z/(2*(V z)^2)

def physicalSubstaticTwistSq (σ V Y:E₂→ℝ)(z:E₂):ℝ:=
  (∑i:Fin 2,(physicalSubstaticTwistB V Y z i)^2)/Real.exp (2*σ z)

private theorem translatedSpatialGamma (S:Space)(c:ℝ)(z:E₂)(k i j:Fin 2):
    physicalSubstaticGamma (translatedSpatialPull S c 1 S.a) z k i j*substaticScale S.μ k=
      substaticScale S.μ i*substaticScale S.μ j*
        horizGamma S (translatedCylinderPoint S c z) k i j:=by
  unfold physicalSubstaticGamma
  rw [translatedSpatialPull_first S c 1 S.a_smooth,translatedSpatialPull_first S c 1 S.a_smooth,horizGamma_eq]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [conformalSymbols,substaticScale] <;> field_simp [S.μ_pos.ne']

theorem translatedSpatialHess (S:Space)(c a:ℝ){f:OrbitPlane→ℝ}(hf:ContDiff ℝ ∞ f)
    (z:E₂)(i j:Fin 2):
    physicalSubstaticHess (translatedSpatialPull S c 1 S.a) (translatedSpatialPull S c a f) z i j=
      a*substaticScale S.μ i*substaticScale S.μ j*horizHess S f i j (translatedCylinderPoint S c z):=by
  let σ:=translatedSpatialPull S c 1 S.a
  let p:=translatedCylinderPoint S c z
  have G(k:Fin 2):physicalSubstaticGamma σ z k i j*partialDeriv k (translatedSpatialPull S c a f) z=
      (a*substaticScale S.μ i*substaticScale S.μ j)*
        (horizGamma S p k i j*orbD k f p):=by
    rw [translatedSpatialPull_first S c a hf]
    calc
      _=a*(physicalSubstaticGamma σ z k i j*substaticScale S.μ k)*orbD k f p:=by ring
      _=_:=by rw [translatedSpatialGamma S c z k i j];ring
  unfold physicalSubstaticHess horizHess
  rw [translatedSpatialPull_second S c a hf]
  dsimp [σ,p] at G
  rw [Fin.sum_univ_two,Fin.sum_univ_two,G 0,G 1]
  ring

private theorem translatedSpatialTrace (S:Space)(c a:ℝ){f:OrbitPlane→ℝ}(hf:ContDiff ℝ ∞ f)(z:E₂):
    physicalSubstaticTrace (translatedSpatialPull S c 1 S.a) (translatedSpatialPull S c a f) z=
      a*spatialHorizontalTrace S f (translatedCylinderPoint S c z):=by
  rw [physicalSubstaticTrace,translatedSpatialPull_lap S c a hf,spatialHorizontalTrace_eq]
  simp [translatedSpatialPull]
  ring

private theorem translatedSpatialDot (S:Space)(c a b:ℝ){f g:OrbitPlane→ℝ}
    (hf:ContDiff ℝ ∞ f)(hg:ContDiff ℝ ∞ g)(z:E₂):
    physicalSubstaticDot (translatedSpatialPull S c 1 S.a)
      (translatedSpatialPull S c a f) (translatedSpatialPull S c b g) z=
      a*b*spatialHorizontalDot S f g (translatedCylinderPoint S c z):=by
  rw [physicalSubstaticDot,translatedSpatialPull_dot S c a b hf hg,spatialHorizontalDot_eq]
  simp [translatedSpatialPull]
  ring

private theorem translatedSpatialMetric (S:Space)(c:ℝ)(z:E₂)(i j:Fin 2):
    physicalSubstaticMetric (translatedSpatialPull S c 1 S.a) z i j=
      substaticScale S.μ i*substaticScale S.μ j*Q S (translatedCylinderPoint S c z) i j:=by
  fin_cases i <;> fin_cases j <;>
    simp [physicalSubstaticMetric,translatedSpatialPull,substaticScale,Q,CircularNative.sym2]
  field_simp [S.μ_pos.ne']

private theorem translatedSpatialRicci (S:Space)(c:ℝ)(z:E₂)(i j:Fin 2):
    physicalSubstaticRicci (translatedSpatialPull S c 1 S.a) z i j=
      substaticScale S.μ i*substaticScale S.μ j*horizRic S (translatedCylinderPoint S c z) i j:=by
  unfold physicalSubstaticRicci
  rw [translatedSpatialPull_lap S c 1 S.a_smooth,horizRic_eq]
  fin_cases i <;> fin_cases j <;> simp [substaticScale]
  field_simp [S.μ_pos.ne']

private theorem translatedSpatialLapseRatio (S:Space)(c a:ℝ)(ha:a≠0)(z:E₂)
    (hz:translatedCylinderPoint S c z∈Exterior):
    physicalSubstaticLapseRatio (translatedSpatialPull S c 1 S.a)
      (translatedSpatialPull S c a S.U) (translatedSpatialPull S c 1 S.V) z=
      spatialLapseRatio S (translatedCylinderPoint S c z):=by
  rw [physicalSubstaticLapseRatio,translatedSpatialTrace S c a (U_smooth S),
    translatedSpatialDot S c a 1 (U_smooth S) (V_smooth S)]
  unfold spatialLapseRatio translatedSpatialPull
  field_simp [ha,(U_pos S hz).ne',(V_pos S hz).ne']

/-- The actual physical horizontal covariant coefficient, including
a constant positive or negative nonzero lapse normalization. -/
theorem translatedSpatialSubstaticBase (S:Space)(c a:ℝ)(ha:a≠0)(z:E₂)
    (hz:translatedCylinderPoint S c z∈Exterior)(i j:Fin 2):
    physicalSubstaticBase (translatedSpatialPull S c 1 S.a)
      (translatedSpatialPull S c a S.U) (translatedSpatialPull S c 1 S.V) z i j=
      substaticScale S.μ i*substaticScale S.μ j*spatialSubstaticBase S (translatedCylinderPoint S c z) i j:=by
  rw [physicalSubstaticBase,translatedSpatialRicci,
    translatedSpatialHess S c 1 (V_smooth S),translatedSpatialHess S c a (U_smooth S),
    translatedSpatialLapseRatio S c a ha z hz,translatedSpatialMetric]
  unfold translatedSpatialPull spatialSubstaticBase spatialBaseRicci
  field_simp [ha,(U_pos S hz).ne',(V_pos S hz).ne']

theorem translatedSpatialSubstaticAngular (S:Space)(c a:ℝ)(ha:a≠0)(z:E₂)
    (hz:translatedCylinderPoint S c z∈Exterior):
    physicalSubstaticAngular (translatedSpatialPull S c 1 S.a)
      (translatedSpatialPull S c a S.U) (translatedSpatialPull S c 1 S.V) z=
      spatialSubstaticAngular S (translatedCylinderPoint S c z):=by
  rw [physicalSubstaticAngular,translatedSpatialTrace S c 1 (V_smooth S),
    translatedSpatialDot S c a 1 (U_smooth S) (V_smooth S),
    translatedSpatialLapseRatio S c a ha z hz]
  unfold translatedSpatialPull spatialSubstaticAngular spatialAngularRicci
  field_simp [ha,(U_pos S hz).ne',(V_pos S hz).ne']

theorem translatedSpatialTwistB (S:Space)(T:GlobalTwist S)(c:ℝ)(z:E₂)(i:Fin 2):
    physicalSubstaticTwistB (translatedSpatialPull S c 1 S.V) (translatedSpatialPull S c 1 T.Y) z i=
      substaticScale S.μ i*spatialTwistB S T (translatedCylinderPoint S c z) i:=by
  rw [physicalSubstaticTwistB,translatedSpatialPull_first S c 1 T.smooth]
  simp [translatedSpatialPull,spatialTwistB,mul_div_assoc]

theorem translatedSpatialTwistSq (S:Space)(T:GlobalTwist S)(c:ℝ)(z:E₂):
    physicalSubstaticTwistSq (translatedSpatialPull S c 1 S.a)
      (translatedSpatialPull S c 1 S.V) (translatedSpatialPull S c 1 T.Y) z=
      spatialTwistSq S T (translatedCylinderPoint S c z):=by
  rw [physicalSubstaticTwistSq,spatialTwistSq_eq]
  simp only [Fin.sum_univ_two,translatedSpatialTwistB]
  unfold spatialTwistB translatedSpatialPull dot substaticScale
  norm_num
  ring

def physicalSubstaticSystemAt (σ U V Y:E₂→ℝ)(z:E₂):Prop:=
  (∀i j:Fin 2,physicalSubstaticBase σ U V z i j=
    2*physicalSubstaticTwistB V Y z i*physicalSubstaticTwistB V Y z j)∧
    physicalSubstaticAngular σ U V z=4*physicalSubstaticTwistSq σ V Y z

/-- The exact coefficient identities for any translated interior
point of the actual original solution. -/
theorem translatedSpatialSubstatic_system (S:Space)(T:GlobalTwist S)(c a:ℝ)
    (ha:a≠0)(z:E₂)(hz:translatedCylinderPoint S c z∈Exterior):
    physicalSubstaticSystemAt (translatedSpatialPull S c 1 S.a)
      (translatedSpatialPull S c a S.U) (translatedSpatialPull S c 1 S.V)
      (translatedSpatialPull S c 1 T.Y) z:=by
  constructor
  · intro i j
    rw [translatedSpatialSubstaticBase S c a ha z hz,spatialSubstaticBase_eq S T hz,
      translatedSpatialTwistB,translatedSpatialTwistB]
    ring
  · rw [translatedSpatialSubstaticAngular S c a ha z hz,spatialSubstaticAngular_eq S T hz,translatedSpatialTwistSq]

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
