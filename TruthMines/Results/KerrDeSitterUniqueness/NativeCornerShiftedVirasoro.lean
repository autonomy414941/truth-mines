/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerVirasoro
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0NormalizedDensity
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerHalfPlaneSystem
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerReflectedMeasure
import all TruthMines.Results.KerrDeSitterUniqueness.NativeOpenHorizonGeometry
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerHalfPlaneSystem
import Mathlib.Tactic

/-! # The actual first-moment normalized traceless corner equations

The density is divided by the true first sine moment, and the three
scalar logarithms are shifted by half its logarithm. The twist
coefficient uses the original axial logarithm and the original twist
field. All first and second derivatives are the genuine shifted
Euclidean derivatives. No passage to an actual asymptotic limit is
asserted here.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem cornerNormalizedPull_partial (M t:ℝ){f:OrbitPlane→ℝ}{z:E₂}
    (hf:DifferentiableAt ℝ f (cornerShiftEquiv t z))(i:Fin 2):
    partialDeriv i (cornerNormalizedPull M t f) z=orbD i f (cornerShiftEquiv t z)/M:=by
  have hf':DifferentiableAt ℝ f (euclideanPlane (horizonAffine t 0 false z)):=hf
  have hs:DifferentiableAt ℝ (f∘euclideanPlane) (horizonAffine t 0 false z):=
    hf'.comp _ euclideanPlane.differentiableAt
  let g:E₂→ℝ:=(f∘euclideanPlane)∘horizonAffine t 0 false
  have hd:DifferentiableAt ℝ g z:=hs.comp z ((horizonAffine_smooth t 0 false).differentiable (by simp) z)
  have H:partialDeriv i (cornerNormalizedPull M t f) z=M⁻¹*partialDeriv i g z:=by
    unfold partialDeriv
    rw [cornerNormalizedPull_eq,
      (((M⁻¹ • ContinuousLinearMap.id ℝ ℝ):ℝ→L[ℝ]ℝ).hasFDerivAt.comp z hd.hasFDerivAt).fderiv]
    rfl
  rw [H,show partialDeriv i g z=partialDeriv i (f∘euclideanPlane) (horizonAffine t 0 false z) by
    dsimp only [g];rw [horizonAffine_partial t 0 false hs i];simp [horizonSign],
    plane_partial hf' i]
  change M⁻¹*orbD i f (cornerShiftEquiv t z)=orbD i f (cornerShiftEquiv t z)/M
  ring

theorem cornerNormalizedPull_second_partial (M t:ℝ){f:OrbitPlane→ℝ}{z:E₂}
    (hf:ContDiffAt ℝ ∞ f (cornerShiftEquiv t z))(i j:Fin 2):
    partialDeriv i (partialDeriv j (cornerNormalizedPull M t f)) z=
      orbD i (orbD j f) (cornerShiftEquiv t z)/M:=by
  have ev:∀ᶠ w in 𝓝 z,DifferentiableAt ℝ f (cornerShiftEquiv t w):=
    (euclideanPlane.contDiff.comp (horizonAffine_smooth t 0 false)).continuous.continuousAt.tendsto.eventually
      (((hf.of_le (by simp:(1:ℕ∞ω)≤∞)).eventually (by norm_num)).mono fun _ h=>h.differentiableAt (by norm_num))
  have he:partialDeriv j (cornerNormalizedPull M t f)=ᶠ[𝓝 z] cornerNormalizedPull M t (orbD j f):=by
    filter_upwards [ev] with w hw
    exact cornerNormalizedPull_partial M t hw j
  have hs:ContDiffAt ℝ ∞ (orbD j f) (cornerShiftEquiv t z):=
    (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  calc
    _=partialDeriv i (cornerNormalizedPull M t (orbD j f)) z:=by
      change (fderiv ℝ (partialDeriv j (cornerNormalizedPull M t f)) z) (stdBasis i)=
        (fderiv ℝ (cornerNormalizedPull M t (orbD j f)) z) (stdBasis i)
      rw [he.fderiv_eq]
    _=_:=cornerNormalizedPull_partial M t (hs.differentiableAt (by simp)) i

def nativeCornerShiftedRawP (S:Space)(T:GlobalTwist S)(left north:Bool)(r0 t:ℝ):E₂→ℝ :=
  cornerNormalizedPull 1 t (logCornerP S T left north r0)

def nativeCornerShiftedActualY (S:Space)(T:GlobalTwist S)(left north:Bool)(r0 t:ℝ):E₂→ℝ :=
  cornerNormalizedPull 1 t (logCornerActualY S T left north r0)

def nativeCornerD0NormalizedP (S:Space)(T:GlobalTwist S)(left north:Bool)(r0 t:ℝ)(z:E₂):ℝ :=
  nativeCornerShiftedRawP S T left north r0 t z-Real.log (nativeCornerDensityMoment S T left north r0 t)/2

def nativeCornerD0NormalizedA (S:Space)(T:GlobalTwist S)(left north:Bool)(r0 t:ℝ)(z:E₂):ℝ :=
  cornerNormalizedPull 1 t (logCornerA S left north r0) z-Real.log (nativeCornerDensityMoment S T left north r0 t)/2

def nativeCornerD0NormalizedSigma (S:Space)(T:GlobalTwist S)(left north:Bool)(r0 t:ℝ)(z:E₂):ℝ :=
  cornerNormalizedPull 1 t (logCornerSigma S left north r0) z-Real.log (nativeCornerDensityMoment S T left north r0 t)/2

theorem nativeCornerD0Normalized_log_eq (S:Space)(T:GlobalTwist S)(left north:Bool)(r0 t:ℝ)
    (hD:0<nativeCornerDensityMoment S T left north r0 t){z:E₂}
    (hz:logCornerMap S.μ left north r0 (cornerShiftEquiv t z)∈Exterior):
    Real.log (nativeCornerD0NormalizedDensity S T left north r0 t z)=
      nativeCornerD0NormalizedA S T left north r0 t z+nativeCornerD0NormalizedP S T left north r0 t z:=by
  unfold nativeCornerD0NormalizedDensity nativeCornerD0NormalizedA nativeCornerD0NormalizedP
    nativeCornerShiftedRawP cornerNormalizedPull
  rw [Real.log_div (logCornerR_pos S T left north r0 hz).ne' hD.ne',
    logCorner_density_log_eq S T left north r0 hz]
  ring

/-- Literal normalized density equations, with the actual two
hyperbolic twist components and their exact original energy. -/
theorem nativeCornerD0Normalized_traceless_constraints (S:Space)(T:GlobalTwist S)(left north:Bool)
    {r0:ℝ}(hr:0<r0)(t:ℝ)
    (hD:0<nativeCornerDensityMoment S T left north r0 t){z:E₂}
    (hz:logCornerMap S.μ left north r0 (cornerShiftEquiv t z)∈Exterior):
    let q:=nativeCornerD0NormalizedDensity S T left north r0 t
    let a:=nativeCornerD0NormalizedA S T left north r0 t
    let p:=nativeCornerD0NormalizedP S T left north r0 t
    let σ:=nativeCornerD0NormalizedSigma S T left north r0 t
    let Z:=hyperbolicZ (nativeCornerShiftedRawP S T left north r0 t)
      (nativeCornerShiftedActualY S T left north r0 t)
    partialDeriv 0 (partialDeriv 0 q) z-partialDeriv 1 (partialDeriv 1 q) z-
      2*(partialDeriv 0 σ z*partialDeriv 0 q z-partialDeriv 1 σ z*partialDeriv 1 q z)-
      2*q z*(partialDeriv 0 a z*partialDeriv 0 p z-partialDeriv 1 a z*partialDeriv 1 p z)+
      2*q z*((Z 0 z)^2-(Z 1 z)^2)=0∧
    partialDeriv 0 (partialDeriv 1 q) z-partialDeriv 0 σ z*partialDeriv 1 q z-
      partialDeriv 1 σ z*partialDeriv 0 q z-
      q z*(partialDeriv 0 a z*partialDeriv 1 p z+partialDeriv 1 a z*partialDeriv 0 p z)+
      2*q z*Z 0 z*Z 1 z=0∧
    (∑i:Fin 2,(Z i z)^2)=logCornerTwistSource S T left north r0 (cornerShiftEquiv t z):=by
  let w:=cornerShiftEquiv t z
  let D:=nativeCornerDensityMoment S T left north r0 t
  let R:=logCornerR S T left north r0
  let A:=logCornerA S left north r0
  let P:=logCornerP S T left north r0
  let Y:=logCornerActualY S T left north r0
  let sbar:=logCornerSigma S left north r0
  let q:=nativeCornerD0NormalizedDensity S T left north r0 t
  let a:=nativeCornerD0NormalizedA S T left north r0 t
  let p:=nativeCornerD0NormalizedP S T left north r0 t
  let σ:=nativeCornerD0NormalizedSigma S T left north r0 t
  let Z:=hyperbolicZ (nativeCornerShiftedRawP S T left north r0 t)
    (nativeCornerShiftedActualY S T left north r0 t)
  obtain ⟨hsP,hsY,hsA,_⟩:=corner_orbit_fields_smoothAt S T left north r0 hz
  have hsR:ContDiffAt ℝ ∞ R w:=(logCornerR_smooth S T left north r0).contDiffAt
  have hS:ContDiffAt ℝ ∞ sbar w:=(logCornerSigma_smooth_reflected S left north hr).contDiffAt
  have qv:q z=R w/D:=rfl
  have qd(i:Fin 2):partialDeriv i q z=orbD i R w/D:=
    cornerNormalizedPull_partial D t (hsR.differentiableAt (by simp)) i
  have qdd(i j:Fin 2):partialDeriv i (partialDeriv j q) z=orbD i (orbD j R) w/D:=
    cornerNormalizedPull_second_partial D t hsR i j
  have ad(i:Fin 2):partialDeriv i a z=orbD i A w:=by
    change partialDeriv i (fun v=>cornerNormalizedPull 1 t A v-Real.log D/2) z=_
    unfold partialDeriv
    rw [fderiv_sub_const]
    change partialDeriv i (cornerNormalizedPull 1 t A) z=_
    rw [cornerNormalizedPull_partial 1 t (hsA.differentiableAt (by simp)),div_one]
  have pd(i:Fin 2):partialDeriv i p z=orbD i P w:=by
    change partialDeriv i (fun v=>cornerNormalizedPull 1 t P v-Real.log D/2) z=_
    unfold partialDeriv
    rw [fderiv_sub_const]
    change partialDeriv i (cornerNormalizedPull 1 t P) z=_
    rw [cornerNormalizedPull_partial 1 t (hsP.differentiableAt (by simp)),div_one]
  have sd(i:Fin 2):partialDeriv i σ z=orbD i sbar w:=by
    change partialDeriv i (fun v=>cornerNormalizedPull 1 t sbar v-Real.log D/2) z=_
    unfold partialDeriv
    rw [fderiv_sub_const]
    change partialDeriv i (cornerNormalizedPull 1 t sbar) z=_
    rw [cornerNormalizedPull_partial 1 t (hS.differentiableAt (by simp)),div_one]
  have Zd(i:Fin 2):Z i z=(1/2)*Real.exp (-2*P w)*orbD i Y w:=by
    unfold Z hyperbolicZ nativeCornerShiftedActualY nativeCornerShiftedRawP
    rw [cornerNormalizedPull_partial 1 t (hsY.differentiableAt (by simp)),div_one]
    change (1/2)*Real.exp (-2*(P w/1))*orbD i Y w=_
    rw [div_one]
  have hexp:Real.exp (4*P w)=Real.exp (2*P w)*Real.exp (2*P w):=by
    rw [←Real.exp_add]
    congr 1
    ring
  obtain ⟨H0,H1⟩:=nativeLogCorner_traceless_constraints S T left north hr hz
  change orbD 0 (orbD 0 R) w-orbD 1 (orbD 1 R) w-
    2*(orbD 0 sbar w*orbD 0 R w-orbD 1 sbar w*orbD 1 R w)-
    2*R w*(orbD 0 A w*orbD 0 P w-orbD 1 A w*orbD 1 P w)+
    R w/(2*Real.exp (4*P w))*((orbD 0 Y w)^2-(orbD 1 Y w)^2)=0 at H0
  change orbD 0 (orbD 1 R) w-orbD 0 sbar w*orbD 1 R w-orbD 1 sbar w*orbD 0 R w-
    R w*(orbD 0 A w*orbD 1 P w+orbD 1 A w*orbD 0 P w)+
    R w/(2*Real.exp (4*P w))*orbD 0 Y w*orbD 1 Y w=0 at H1
  rw [hexp] at H0 H1
  change partialDeriv 0 (partialDeriv 0 q) z-partialDeriv 1 (partialDeriv 1 q) z-
    2*(partialDeriv 0 σ z*partialDeriv 0 q z-partialDeriv 1 σ z*partialDeriv 1 q z)-
    2*q z*(partialDeriv 0 a z*partialDeriv 0 p z-partialDeriv 1 a z*partialDeriv 1 p z)+
    2*q z*((Z 0 z)^2-(Z 1 z)^2)=0∧
    partialDeriv 0 (partialDeriv 1 q) z-partialDeriv 0 σ z*partialDeriv 1 q z-
    partialDeriv 1 σ z*partialDeriv 0 q z-
    q z*(partialDeriv 0 a z*partialDeriv 1 p z+partialDeriv 1 a z*partialDeriv 0 p z)+
    2*q z*Z 0 z*Z 1 z=0∧(∑i:Fin 2,(Z i z)^2)=logCornerTwistSource S T left north r0 w
  refine ⟨?_,?_,?_⟩
  · rw [qdd 0 0,qdd 1 1,qd 0,qd 1,ad 0,ad 1,pd 0,pd 1,sd 0,sd 1,qv,Zd 0,Zd 1]
    rw [show -2*P w= -(2*P w) by ring,Real.exp_neg]
    linear_combination (norm:= (field_simp [show D≠0 from hD.ne',Real.exp_ne_zero];ring)) D⁻¹*H0
  · rw [qdd 0 1,qd 0,qd 1,ad 0,ad 1,pd 0,pd 1,sd 0,sd 1,qv,Zd 0,Zd 1]
    rw [show -2*P w= -(2*P w) by ring,Real.exp_neg]
    linear_combination (norm:= (field_simp [show D≠0 from hD.ne',Real.exp_ne_zero];ring)) D⁻¹*H1
  · let v:=microscopicEuclidean w
    have hv:euclideanPlane v=w:=microscopicEuclidean_plane _
    have hdom:v∈logCornerDifferenceDomain S left north r0:=by
      change logCornerMap S.μ left north r0 (euclideanPlane v)∈Exterior
      rwa [hv]
    have H: (∑i:Fin 2,(hyperbolicZ (P∘euclideanPlane) (Y∘euclideanPlane) i v)^2)=
        logCornerTwistSource S T left north r0 (euclideanPlane v):=
      (nativeLogCorner_halfPlane_system S T left north hr hdom).2.2.1
    have E(i:Fin 2):Z i z=hyperbolicZ (P∘euclideanPlane) (Y∘euclideanPlane) i v:=by
      rw [Zd,hyperbolicZ,plane_partial (show DifferentiableAt ℝ Y (euclideanPlane v) by
        rw [hv];exact hsY.differentiableAt (by simp)) i]
      simp [hv]
    rw [show (fun i:Fin 2=>(Z i z)^2)=(fun i=>(hyperbolicZ (P∘euclideanPlane) (Y∘euclideanPlane) i v)^2)
      from funext fun i=>congrArg (·^2) (E i)]
    rwa [hv] at H

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
