/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeBusemannCriticalChain
public import TruthMines.Results.KerrDeSitterUniqueness.NativeBusemannAxisBoundary
import Mathlib.Tactic

/-! # Strict weighted Laplacian at an actual positive interior critical point

The actual energy/tensor derivative, weighted trace, corrected
symmetric Bochner identity and target Hessian bound instantiate the
finite critical-point inequality in the native physical frame.
No boundary critical point is approximated by fictitious interior
critical points. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Matrix
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Bochner

namespace TruthMines.Results.KerrDeSitterUniqueness.BusemannTarget

theorem ef2NativeEnergy_pos_of_F (S : Space) (T : GlobalTwist S) {p : OrbitPlane}
    (hp : p∈Exterior) (hF : 0<nativeBusemannF S T p) :
    0<ef2ActualEnergy S.μ (nativeAreaFields S T) p := by
  rw [nativeBusemannF_eq_raw S T hp.2] at hF
  have hW:0<targetWeightSum (relativeAxisTwistValue T true) (relativeAxisTwistValue T false)
    (nativeHyperbolicMap S T p):=targetWeightSum_pos _ _ (nativeHyperbolicMap_positive S T hp)
  change 0<ef2ActualEnergy S.μ (nativeAreaFields S T) p*
    (targetWeightSum (relativeAxisTwistValue T true) (relativeAxisTwistValue T false)
      (nativeHyperbolicMap S T p))⁻¹^4 at hF
  exact pos_of_mul_pos_left hF (pow_nonneg (inv_nonneg.mpr hW.le) _)

theorem ef2NativeLogF_germ (S : Space) (T : GlobalTwist S) {p : OrbitPlane}
    (hp : p∈Exterior) (hE:0<ef2ActualEnergy S.μ (nativeAreaFields S T) p) :
    Real.log∘nativeBusemannF S T=ᶠ[𝓝 p]
      fun q=>2*ef2NativePotential S T q+Real.log (ef2ActualEnergy S.μ (nativeAreaFields S T) q) := by
  let F:=nativeAreaFields S T
  let E:=ef2ActualEnergy S.μ F
  have hEc := (ef2NativeEnergy_C2 S T hp).continuousAt
  filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp,
    hEc.tendsto.eventually (lt_mem_nhds hE)] with q hq he
  have hW:0<targetWeightSum (relativeAxisTwistValue T true) (relativeAxisTwistValue T false)
    (nativeHyperbolicMap S T q):=targetWeightSum_pos _ _ (nativeHyperbolicMap_positive S T hq)
  rw [Function.comp_apply,nativeBusemannF_eq_raw S T hq.2]
  unfold nativeBusemannRawF ef2NativePotential ef2NativeTargetPotential targetPotential
  change Real.log (E q*(targetWeightSum _ _ _ )⁻¹^4)=_
  rw [Real.log_mul he.ne' (pow_ne_zero _ (inv_ne_zero hW.ne')),Real.log_pow,Real.log_inv]
  change _=2*(-2*Real.log (targetWeightSum _ _ _))+Real.log (E q)
  ring

theorem ef2NativeCriticalContraction (S : Space) (T : GlobalTwist S) {p : OrbitPlane}
    (hp : p∈Exterior) (hE : 0<ef2ActualEnergy S.μ (nativeAreaFields S T) p)
    (hcrit:∀i:Fin 2,orbitD i (Real.log∘nativeBusemannF S T) p=0) :
    ∀ i,ef2CriticalContraction (ef2ActualDiff S.μ (nativeAreaFields S T) p)
      (ef2ActualHessian S.μ (nativeAreaFields S T) p) i=
      -ef2MatrixNormSq (ef2ActualDiff S.μ (nativeAreaFields S T) p)*
        ef2TargetDot (ef2ActualDiff S.μ (nativeAreaFields S T) p) (ef2NativeN S T p) i := by
  let F:=nativeAreaFields S T
  let E:=ef2ActualEnergy S.μ F
  have Ed := (ef2NativeEnergy_C2 S T hp).differentiableAt (by norm_num)
  have vd := (ef2NativePotential_C2 S T hp).differentiableAt (by norm_num)
  intro i
  rw [←ef2NativeEnergy_rate S T hp i,ef2ActualDiff_norm S.μ F
    ((V_smooth S).differentiable (by simp) p) (V_pos S hp),ef2NativeN_dot S T hp i]
  have H:=hcrit i
  change directional (planarBasis i) (Real.log∘nativeBusemannF S T) p=0 at H
  rw [directional_congr _ (ef2NativeLogF_germ S T hp hE)] at H
  change orbitD i (fun q=>2*ef2NativePotential S T q+Real.log (E q)) p=0 at H
  rw [orbitD_linear 2 vd (Ed.log hE.ne') i] at H
  have L:orbitD i (fun q=>Real.log (E q)) p=(E p)⁻¹*orbitD i E p:=
    dir_chain (v:=planarBasis i) Ed (Real.hasDerivAt_log hE.ne')
  rw [L] at H
  have C:(E p)⁻¹*orbitD i E p= -2*orbitD i (ef2NativePotential S T) p:=by linarith only [H]
  change ef2OrbitUnit S.μ F.k p i*orbitD i E p/2=
    -E p*(ef2OrbitUnit S.μ F.k p i*orbitD i (ef2NativePotential S T) p)
  calc _= (E p*ef2OrbitUnit S.μ F.k p i/2)*((E p)⁻¹*orbitD i E p):=by
        have hEn:E p≠0:=hE.ne'
        field_simp [hEn]
       _=_:=by rw [C];ring

private theorem ef2NativeEnergy_log_lap (S : Space) (T : GlobalTwist S) {p : OrbitPlane}
    (hp : p∈Exterior) (hE : 0<ef2ActualEnergy S.μ (nativeAreaFields S T) p) :
    let F:=nativeAreaFields S T
    let E:=ef2ActualEnergy S.μ F
    Bochner.lap S.μ F.k (logDensity F) (fun q=>Real.log (E q)) p=
      Bochner.lap S.μ F.k (logDensity F) E p/E p-
        gradSq S.μ F.k E p/(E p)^2 := by
  let F:=nativeAreaFields S T
  let E:=ef2ActualEnergy S.μ F
  have Ec:ContDiffAt ℝ 2 E p:=ef2NativeEnergy_C2 S T hp
  have G:∀ᶠ z in 𝓝 (E p),HasDerivAt Real.log z⁻¹ z:=by
    filter_upwards [eventually_ne_nhds hE.ne'] with z hz
    exact Real.hasDerivAt_log hz
  change Bochner.lap S.μ F.k (logDensity F) (fun q=>Real.log (E q)) p=_
  unfold Bochner.lap gradSq
  rw [lap_chain S.μ Ec G (hasDerivAt_inv hE.ne'),
    dot_chain_right S.μ (logDensity F) (Ec.differentiableAt (by norm_num)) (Real.hasDerivAt_log hE.ne')]
  ring

theorem ef2NativeLogF_lap (S : Space) (T : GlobalTwist S) {p : OrbitPlane} (hp : p∈Exterior)
    (hE : 0<ef2ActualEnergy S.μ (nativeAreaFields S T) p) :
    let F:=nativeAreaFields S T
    let E:=ef2ActualEnergy S.μ F
    Bochner.lap S.μ F.k (logDensity F) (Real.log∘nativeBusemannF S T) p=
      2*Bochner.lap S.μ F.k (logDensity F) (ef2NativePotential S T) p+
      Bochner.lap S.μ F.k (logDensity F) E p/E p-gradSq S.μ F.k E p/(E p)^2 := by
  let F:=nativeAreaFields S T
  let E:=ef2ActualEnergy S.μ F
  have hc:ContDiffAt ℝ 2 (fun q=>Real.log (E q)) p:=(ef2NativeEnergy_C2 S T hp).log hE.ne'
  have hv:=ef2NativePotential_C2 S T hp
  have hρ:DifferentiableAt ℝ (orbitRadius F) p:=((U_smooth S).mul (V_smooth S)).differentiable (by simp) p
  have hn:orbitRadius F p≠0:=mul_ne_zero (U_pos S hp).ne' (V_pos S hp).ne'
  change Bochner.lap S.μ F.k (logDensity F) (Real.log∘nativeBusemannF S T) p=_
  rw [lap_congr S.μ F.k (logDensity F) (ef2NativeLogF_germ S T hp hE)]
  have H:Bochner.lap S.μ F.k (logDensity F) (fun q=>2*ef2NativePotential S T q+Real.log (E q)) p=
      2*Bochner.lap S.μ F.k (logDensity F) (ef2NativePotential S T) p+
        Bochner.lap S.μ F.k (logDensity F) (fun q=>Real.log (E q)) p:=by
    rw [lap_eq_drift hρ hn,lap_eq_drift hρ hn,lap_eq_drift hρ hn,
      drift_linear S.μ 2 (orbitRadius F) hv hc]
    ring
  rw [H,ef2NativeEnergy_log_lap S T hp hE]
  ring

theorem ef2NativeEnergy_lap_frame (S : Space) (T : GlobalTwist S) {p : OrbitPlane}
    (hp : p∈Exterior) :
    let F:=nativeAreaFields S T
    let E:=ef2ActualEnergy S.μ F p
    let A:=ef2ActualDiff S.μ F p
    let H:=ef2ActualHessian S.μ F p
    let D:=ef2ActualDrift S.μ F p
    Bochner.lap S.μ F.k (logDensity F) (ef2ActualEnergy S.μ F) p=
      2*ef2HessianTensorNormSq H D+E^2+2*A.det^2+4*(2*S.Λ/(S.V p)^2)*E := by
  let F:=nativeAreaFields S T
  have hv:0<F.axial p:=V_pos S hp
  have E2:ContDiffAt ℝ 2 (energy S.μ F) p:=by
    have H:ContDiffAt ℝ 2 (fun q=>(1/2:ℝ)*ef2ActualEnergy S.μ F q) p:=
      contDiffAt_const.mul (ef2NativeEnergy_C2 S T hp)
    convert H using 1
    funext q
    unfold ef2ActualEnergy
    ring
  have W:Bochner.lap S.μ F.k (logDensity F) (ef2ActualEnergy S.μ F) p=
      2*Bochner.lap S.μ F.k (logDensity F) (energy S.μ F) p:=by
    have L:ef2ActualEnergy S.μ F=(fun q=>2*energy S.μ F q+0):=by funext q; simp [ef2ActualEnergy]
    have A:=conformalLap_linear S.μ 2 E2 (g:=fun _=>0) contDiffAt_const
    have D(i:Fin 2):=orbitD_linear 2 (E2.differentiableAt (by norm_num)) (g:=fun _=>0) (differentiableAt_const 0) i
    rw [L]
    unfold Bochner.lap
    rw [A]
    have zero (i:Fin 2):orbitD i (fun _:OrbitPlane=>(0:ℝ))=fun _=>0:=funext fun _=>directional_const 0
    simp only [dot_forms,Bochner.dot,Bochner.d]
    rw [D 0,D 1,zero,zero]
    have zeroLap:conformalLaplacian S.μ (fun _:OrbitPlane=>(0:ℝ)) p=0:=by
      change S.μ⁻¹^2*orbitD 0 (orbitD 0 (fun _=>0)) p+orbitD 1 (orbitD 1 (fun _=>0)) p=0
      rw [zero,zero,zero,zero]
      ring
    rw [zeroLap];ring
  change Bochner.lap S.μ F.k (logDensity F) (ef2ActualEnergy S.μ F) p=_
  rw [W,native_target_energy_identity_symmetric S T hp,
    ef2ActualHessian_norm S.μ F p S.μ_pos.ne' hv.ne',ef2ActualDiff_det S.μ F p hv.ne']
  unfold ef2ActualEnergy
  dsimp only [F,nativeAreaFields]
  ring

/-- Strict positivity of the weighted logarithmic Laplacian at a
genuine positive critical point in the exterior. -/
theorem nativeBusemannLogLap_critical_positive (S : Space) (T : GlobalTwist S)
    (hJ : T.J≠0) {p : OrbitPlane} (hp : p∈Exterior) (hF : 0<nativeBusemannF S T p)
    (hcrit:∀i:Fin 2,orbitD i (Real.log∘nativeBusemannF S T) p=0) :
    let F:=nativeAreaFields S T
    0<Bochner.lap S.μ F.k (logDensity F) (Real.log∘nativeBusemannF S T) p := by
  let F:=nativeAreaFields S T
  let Efun:=ef2ActualEnergy S.μ F
  let A:=ef2ActualDiff S.μ F p
  let H:=ef2ActualHessian S.μ F p
  let D:=ef2ActualDrift S.μ F p
  let n:=ef2NativeN S T p
  let lam:=2*S.Λ/(S.V p)^2
  have hv:=V_pos S hp
  have hE:0<Efun p:=ef2NativeEnergy_pos_of_F S T hp hF
  have hAE:ef2MatrixNormSq A=Efun p:=ef2ActualDiff_norm S.μ F
    ((V_smooth S).differentiable (by simp) p) hv
  have hlam:0<lam:=div_pos (mul_pos (by norm_num) S.Λ_pos) (sq_pos_of_pos hv)
  have hw:ContDiffAt ℝ 2 (logRadius F) p:=((V_smooth S).contDiffAt.of_le (by simp)).log hv.ne'
  have hk:DifferentiableAt ℝ F.k p:=(S.a_smooth.differentiable (by simp) p).add (hw.differentiableAt (by norm_num))
  have hs:=ef2ActualHessian_symmetric S.μ_pos.ne' hk hw (T.smooth.contDiffAt.of_le (by simp))
  have hc:=ef2NativeCriticalContraction S T hp hE hcrit
  have hfinite:=ef2_critical_general_positive A H D ef2ActualTensionDirection n lam
    (hAE.symm ▸ hE) hlam hs ef2ActualTensionDirection_unit (ef2NativeN_norm_lt S T hJ hp)
    (ef2ActualTrace_native S T hp) hc
  have hr (i:Fin 2):ef2OrbitUnit S.μ F.k p i*orbitD i Efun p/2=
      -Efun p*ef2TargetDot A n i:=by
    rw [ef2NativeEnergy_rate S T hp i,hc i,hAE]
  have hgrad:gradSq S.μ F.k Efun p/(Efun p)^2=4*∑ i,(ef2TargetDot A n i)^2:=by
    rw [ef2NativeGradSq_sum S T p Efun]
    have X(i:Fin 2):ef2OrbitUnit S.μ F.k p i*orbitD i Efun p=
        -2*Efun p*ef2TargetDot A n i:=by linarith only [hr i]
    change (∑ i,(ef2OrbitUnit S.μ F.k p i*orbitD i Efun p)^2)/(Efun p)^2=_
    simp_rw [X]
    simp only [Fin.sum_univ_two]
    field_simp [hE.ne']
    ring
  have henergy:Bochner.lap S.μ F.k (logDensity F) Efun p/Efun p=
      2*ef2HessianTensorNormSq H D/Efun p+Efun p+2*A.det^2/Efun p+4*lam:=by
    have L:Bochner.lap S.μ F.k (logDensity F) Efun p=
        2*ef2HessianTensorNormSq H D+(Efun p)^2+2*A.det^2+4*lam*Efun p:=
      ef2NativeEnergy_lap_frame S T hp
    rw [L]
    field_simp [hE.ne']
  have hlap:=ef2NativeLogF_lap S T hp hE
  have hbound:=ef2NativePotential_lap_lower S T hp
  dsimp only at hlap hbound
  change 0<Bochner.lap S.μ F.k (logDensity F) (Real.log∘nativeBusemannF S T) p
  rw [hlap,henergy,hgrad]
  unfold ef2CriticalGeneralLower at hfinite
  dsimp only at hfinite
  rw [hAE] at hfinite
  change -(ef2MatrixNormSq A-∑ k,(ef2TargetDot A n k)^2)-
    2*lam*(∑ a,n a*ef2ActualTensionDirection a)≤_ at hbound
  rw [hAE] at hbound
  linarith only [hfinite,hbound]

end TruthMines.Results.KerrDeSitterUniqueness.BusemannTarget
end
