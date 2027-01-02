/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeInfiniteLapseFrameExpansion
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NativeInfiniteStripOpticalFamily
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.OpticalExpansionFocusing
import all TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.OpticalExpansionFocusing
import all TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.OpticalFocusing
import Mathlib.Tactic

/-! # The actual pointwise lapse flow of the translated fields

The true optical affine family supplies its own normal direction and
turning relation. The physical substatic frame identity yields the
normal derivative of H/U; the area speed of the same fields gives
the actual density derivative. All equations are on the principal
strip, where U and V are positive. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

local notation "Plane" => (ℝ × ℝ)

/-- The actual comparison fields in physical product coordinates;
their twist sign is the native comparison convention. -/
def infiniteLapseComparisonFields (σ U V Y:E₂→ℝ):AreaMetric.Fields:=
  ⟨U∘microscopicEuclidean,V∘microscopicEuclidean,σ∘microscopicEuclidean,
    fun p=>-Y (microscopicEuclidean p)⟩

def infiniteLapseFlowDensity (σ U V Y:E₂→ℝ)(φ:Plane→Plane)(z:Plane):ℝ:=
  areaSpeed 1 (infiniteLapseComparisonFields σ U V Y) (φ z) (planeD 0 φ z)

def infiniteLapseFlowSquaredSpeed (σ U V Y:E₂→ℝ)(φ:Plane→Plane)(z:Plane):ℝ:=
  squaredMeridianSpeed 1 (infiniteLapseComparisonFields σ U V Y) φ z

def infiniteLapseFlowExpansion (σ U V Y:E₂→ℝ)(φ:Plane→Plane)(z:Plane):ℝ:=
  orbitD 1 (infiniteLapseFlowSquaredSpeed σ U V Y φ) z/
    (2*(U (microscopicEuclidean (φ z)))^2*infiniteLapseFlowSquaredSpeed σ U V Y φ z)

def infiniteLapseFlowMean (σ U V Y:E₂→ℝ)(φ:Plane→Plane)(z:Plane):ℝ:=
  U (microscopicEuclidean (φ z))*infiniteLapseFlowExpansion σ U V Y φ z

def infiniteLapseFlowNormal (U:E₂→ℝ)(φ:Plane→Plane)(z:Plane)(i:OrbitSlot):ℝ:=
  (if i=0 then (planeD 1 φ z).1 else (planeD 1 φ z).2)/U (microscopicEuclidean (φ z))

def infiniteLapseFlowAngular (U V:E₂→ℝ)(φ:Plane→Plane)(z:Plane):ℝ:=
  (∑i:OrbitSlot,infiniteLapseFlowNormal U φ z i*orbitD i (V∘microscopicEuclidean) (φ z))/
    V (microscopicEuclidean (φ z))

def infiniteLapseFlowSecondFormSq (σ U V Y:E₂→ℝ)(φ:Plane→Plane)(z:Plane):ℝ:=
  (infiniteLapseFlowMean σ U V Y φ z-infiniteLapseFlowAngular U V φ z)^2+
    (infiniteLapseFlowAngular U V φ z)^2

def infiniteLapseFlowTwistNormal (U V Y:E₂→ℝ)(φ:Plane→Plane)(z:Plane):ℝ:=
  ∑i:OrbitSlot,infiniteLapseFlowNormal U φ z i*
    (orbitD i (Y∘microscopicEuclidean) (φ z)/(2*(V (microscopicEuclidean (φ z)))^2))

private theorem infiniteLapse_frame_scale {σ U V Y:E₂→ℝ} (θ:Plane→ℝ){q:Plane}
    (v0:0<V (microscopicEuclidean q))(i:OrbitSlot):
    let F:=infiniteLapseComparisonFields σ U V Y
    let a:=σ∘microscopicEuclidean
    V (microscopicEuclidean q)*tangentFrame 1 F.k θ q i=tangentFrame 1 a θ q i∧
    V (microscopicEuclidean q)*normalFrame 1 F.k θ q i=normalFrame 1 a θ q i := by
  dsimp only
  let F:=infiniteLapseComparisonFields σ U V Y
  let a:=σ∘microscopicEuclidean
  let v:=V∘microscopicEuclidean
  have hv0:0<v q:=v0
  have E:Real.exp (-F.k q)=Real.exp (-a q)/v q:=by
    change Real.exp (-(a q+Real.log (v q)))=_
    rw [show -(a q+Real.log (v q))= -a q-Real.log (v q) by ring,
      Real.exp_sub,Real.exp_log hv0]
  change v q*tangentFrame 1 F.k θ q i=tangentFrame 1 a θ q i∧
    v q*normalFrame 1 F.k θ q i=normalFrame 1 a θ q i
  constructor
  · simp only [tangentFrame,E]
    fin_cases i <;> norm_num <;> field_simp [hv0.ne']
  · simp only [normalFrame,E]
    fin_cases i <;> norm_num <;> field_simp [hv0.ne']

private theorem infiniteLapse_weighted_curvature {σ U V Y:E₂→ℝ} (θ:Plane→ℝ){q:Plane}
    (ha:DifferentiableAt ℝ (σ∘microscopicEuclidean) q)
    (hv:DifferentiableAt ℝ (V∘microscopicEuclidean) q)
    (v0:0<V (microscopicEuclidean q)):
    let F:=infiniteLapseComparisonFields σ U V Y
    V (microscopicEuclidean q)*(frameD (normalFrame 1 F.k θ) F.k q-
      frameD (tangentFrame 1 F.k θ) θ q)=
      infiniteLapseMeanCurvature (σ∘microscopicEuclidean) (V∘microscopicEuclidean) θ q := by
  dsimp only
  let F:=infiniteLapseComparisonFields σ U V Y
  let a:=σ∘microscopicEuclidean
  let v:=V∘microscopicEuclidean
  let N:=normalFrame 1 a θ
  let T:=tangentFrame 1 a θ
  have sn(f:Plane→ℝ):v q*frameD (normalFrame 1 F.k θ) f q=frameD N f q:=by
    unfold frameD
    have E(i:OrbitSlot):v q*normalFrame 1 F.k θ q i=N q i:=
      (infiniteLapse_frame_scale (σ:=σ) (U:=U) (Y:=Y) θ v0 i).2
    rw [mul_add,←mul_assoc,←mul_assoc,E 0,E 1]
  have st(f:Plane→ℝ):v q*frameD (tangentFrame 1 F.k θ) f q=frameD T f q:=by
    unfold frameD
    have E(i:OrbitSlot):v q*tangentFrame 1 F.k θ q i=T q i:=
      (infiniteLapse_frame_scale (σ:=σ) (U:=U) (Y:=Y) θ v0 i).1
    rw [mul_add,←mul_assoc,←mul_assoc,E 0,E 1]
  have hs(i:OrbitSlot):orbitD i F.k q=orbitD i a q+orbitD i (fun p=>Real.log (v p)) q:=
    directional_add_real _ ha (hv.log v0.ne')
  have hn:frameD N F.k q=frameD N a q+frameD N v q/v q:=by
    have l:=frameD_log N hv v0
    simp only [frameD,hs] at l ⊢
    linear_combination l
  change v q*(frameD (normalFrame 1 F.k θ) F.k q-frameD (tangentFrame 1 F.k θ) θ q)=_
  rw [mul_sub,sn,st,hn]
  unfold infiniteLapseMeanCurvature infiniteLapseMeridianCurvature infiniteLapseAngularCurvature
  ring

/-- The literal pointwise rates and the actual moving-frame
realization of the geometric quantities of the same normal family. -/
structure InfiniteLapseFlowRates (σ U V Y:E₂→ℝ)(φ:Plane→Plane)(z:Plane):Prop where
  expansion_rate : HasDerivAt (fun t=>infiniteLapseFlowExpansion σ U V Y φ (z.1,t))
    (-infiniteLapseFlowSecondFormSq σ U V Y φ z-2*(infiniteLapseFlowTwistNormal U V Y φ z)^2) z.2
  density_rate : HasDerivAt (fun t=>infiniteLapseFlowDensity σ U V Y φ (z.1,t))
    (U (microscopicEuclidean (φ z))*infiniteLapseFlowMean σ U V Y φ z*
      infiniteLapseFlowDensity σ U V Y φ z) z.2
  geometry : ∃θ:Plane→ℝ,ContDiffAt ℝ 2 θ (φ z)∧
    infiniteLapseFlowNormal U φ z=normalFrame 1 (σ∘microscopicEuclidean) θ (φ z)∧
    infiniteLapseFlowMean σ U V Y φ z=
      infiniteLapseMeanCurvature (σ∘microscopicEuclidean) (V∘microscopicEuclidean) θ (φ z)∧
    infiniteLapseFlowSecondFormSq σ U V Y φ z=
      (infiniteLapseMeridianCurvature (σ∘microscopicEuclidean) θ (φ z))^2+
      (infiniteLapseAngularCurvature (σ∘microscopicEuclidean) (V∘microscopicEuclidean) θ (φ z))^2∧
    infiniteLapseFlowTwistNormal U V Y φ z=
      infiniteLapseTwistNormal (σ∘microscopicEuclidean) (V∘microscopicEuclidean)
        (Y∘microscopicEuclidean) θ (φ z)∧
    planeD 1 φ z=U (microscopicEuclidean (φ z))•
      framePlane (normalFrame 1 (σ∘microscopicEuclidean) θ (φ z))

/-- The genuine lapse-normal pointwise derivatives. Local smooth
fields and an actual optical geodesic family are the only analytic
inputs, together with the actual physical substatic coefficient at
the point. -/
theorem infiniteLapseFlow_pointwise {O:Set E₂}(Oo:IsOpen O)
    {σ U V Y:E₂→ℝ}(hσ:ContDiffOn ℝ ∞ σ O)(hU:ContDiffOn ℝ ∞ U O)
    (hV:ContDiffOn ℝ ∞ V O)(hY:ContDiffOn ℝ ∞ Y O)
    {φ:Plane→Plane}{z:Plane}(hq:microscopicEuclidean (φ z)∈O)
    (U0:0<U (microscopicEuclidean (φ z)))(V0:0<V (microscopicEuclidean (φ z)))
    (hs:physicalSubstaticSystemAt σ U V Y (microscopicEuclidean (φ z)))
    (reg:ContDiffAt ℝ 3 φ z)(nz:planeD 0 φ z≠0)
    (unit:∀ᶠ x in 𝓝 z,conformalAreaPair 1 (fun p=>σ (microscopicEuclidean p)-Real.log (U (microscopicEuclidean p)))
      (φ x) (planeD 1 φ x) (planeD 1 φ x)=1)
    (orth:∀ᶠ x in 𝓝 z,conformalAreaPair 1 (fun p=>σ (microscopicEuclidean p)-Real.log (U (microscopicEuclidean p)))
      (φ x) (planeD 0 φ x) (planeD 1 φ x)=0)
    (geo:∀ᶠ x in 𝓝 z,planeD 1 (planeD 1 φ) x=
      conformalAcceleration 1 (fun p=>σ (microscopicEuclidean p)-Real.log (U (microscopicEuclidean p)))
        (φ x) (planeD 1 φ x)):
    InfiniteLapseFlowRates σ U V Y φ z := by
  let q:=φ z
  let a:=σ∘microscopicEuclidean
  let u:=U∘microscopicEuclidean
  let v:=V∘microscopicEuclidean
  let y:=Y∘microscopicEuclidean
  let F:=infiniteLapseComparisonFields σ U V Y
  let E:=infiniteLapseFlowSquaredSpeed σ U V Y φ
  let R:=infiniteLapseFlowExpansion σ U V Y φ
  let l:=fun p=>Real.log (u p)
  have ar(p:Plane)(hp:microscopicEuclidean p∈O):ContDiffAt ℝ ∞ a p:=
    (hσ.contDiffAt (Oo.mem_nhds hp)).comp p microscopicEuclidean_smooth.contDiffAt
  have ur(p:Plane)(hp:microscopicEuclidean p∈O):ContDiffAt ℝ ∞ u p:=
    (hU.contDiffAt (Oo.mem_nhds hp)).comp p microscopicEuclidean_smooth.contDiffAt
  have vr(p:Plane)(hp:microscopicEuclidean p∈O):ContDiffAt ℝ ∞ v p:=
    (hV.contDiffAt (Oo.mem_nhds hp)).comp p microscopicEuclidean_smooth.contDiffAt
  have dA:ContDiffAt ℝ 2 a q:=(ar q hq).of_le (by simp)
  have dU:ContDiffAt ℝ 2 u q:=(ur q hq).of_le (by simp)
  have u0:0<u q:=U0
  have v0:0<v q:=V0
  obtain ⟨θ,hθ,vel,turn⟩:=wavefront_geodesic_angle (μ:=1) (by norm_num) reg dA (dU.log u0.ne')
    nz unit orth.self_of_nhds geo
  let N:=normalFrame 1 a θ
  let NA:=normalFrame 1 F.k θ
  let TA:=tangentFrame 1 F.k θ
  let H:=infiniteLapseMeanCurvature a v θ
  have im:∀ᶠ w in 𝓝 z,microscopicEuclidean (φ w)∈O:=
    (microscopicEuclidean_smooth.continuous.continuousAt.comp reg.continuousAt).tendsto.eventually (Oo.mem_nhds hq)
  have up:∀ᶠ w in 𝓝 z,0<u (φ w):=
    (dU.continuousAt.comp reg.continuousAt).eventually (eventually_gt_nhds u0)
  have vp:∀ᶠ w in 𝓝 z,0<v (φ w):=
    ((vr q hq).continuousAt.comp reg.continuousAt).eventually (eventually_gt_nhds v0)
  have velH:planeD 1 φ=ᶠ[𝓝 z] fun w=>u (φ w)•framePlane (N (φ w)):=by
    filter_upwards [vel,up] with w h hw
    exact h.trans (by rw [Real.exp_log hw])
  have velA:planeD 1 φ=ᶠ[𝓝 z] fun w=>orbitRadius F (φ w)•framePlane (NA (φ w)):=by
    filter_upwards [velH,vp] with w h hw
    rw [h]
    have e:framePlane (N (φ w))=v (φ w)•framePlane (NA (φ w)):=by
      apply Prod.ext
      · exact (infiniteLapse_frame_scale (σ:=σ) (U:=U) (Y:=Y) θ hw 0).2.symm
      · exact (infiniteLapse_frame_scale (σ:=σ) (U:=U) (Y:=Y) θ hw 1).2.symm
    rw [e,smul_smul]
    rfl
  have orthF(w:Plane)(hu:0<u (φ w))(hv:0<v (φ w))
      (ow:conformalAreaPair 1 (fun p=>a p-Real.log (u p))
        (φ w) (planeD 0 φ w) (planeD 1 φ w)=0):
      areaMetric 1 F (φ w) (planeD 0 φ w) (planeD 1 φ w)=0:=by
    have r0:0<orbitRadius F (φ w):=mul_pos hu hv
    rw [optical_pair_comparison r0]
    have h:F.k (φ w)-Real.log (orbitRadius F (φ w))=a (φ w)-Real.log (u (φ w)):=by
      change a (φ w)+Real.log (v (φ w))-Real.log (u (φ w)*v (φ w))=_
      rw [Real.log_mul hu.ne' hv.ne'];ring
    unfold conformalAreaPair at ow ⊢
    simp only [smul_apply,smul_eq_mul,h]
    rw [show Real.exp (2*(a (φ w)-Real.log (u (φ w)))) *
      flatAreaPair 1 (planeD 0 φ w) (planeD 1 φ w)=0 from ow,mul_zero]
  have Eq:∀ᶠ w in 𝓝 z,orbitD 1 E w=2*u (φ w)*H (φ w)*E w:=by
    filter_upwards [reg.eventually (by norm_num),reg.continuousAt.tendsto.eventually (hθ.eventually (by norm_num)),
      im,velA.eventuallyEq_nhds,orth,up,vp] with w rw' θw hw vw ow uw pw
    have kd:DifferentiableAt ℝ F.k (φ w):=
      ((ar _ hw).differentiableAt (by simp)).add (((vr _ hw).differentiableAt (by simp)).log pw.ne')
    have rd:DifferentiableAt ℝ (orbitRadius F) (φ w):=
      ((ur _ hw).differentiableAt (by simp)).mul ((vr _ hw).differentiableAt (by simp))
    have ow':=orthF w uw pw ow
    rw [vw.self_of_nhds,metric_pair_comparison,map_smul,smul_eq_mul] at ow'
    have Q:areaMetric 1 F (φ w) (planeD 0 φ w) (framePlane (NA (φ w)))=0:=by
      rw [metric_pair_comparison]
      exact (mul_eq_zero.mp ow').resolve_left (mul_pos uw pw).ne'
    have d:=optical_area_speed_jet (μ:=1) (by norm_num) (θ:=θ) (ρ:=orbitRadius F)
      (rw'.of_le (by norm_num)) kd rd (θw.differentiableAt (by norm_num)) vw Q
    change orbitD 1 E w=2*orbitRadius F (φ w)*
      (frameD NA F.k (φ w)-frameD TA θ (φ w))*E w at d
    calc orbitD 1 E w=_:=d
      _ = _ :=by
        change 2*(u (φ w)*v (φ w))*(frameD NA F.k (φ w)-frameD TA θ (φ w))*E w=_
        have cur:v (φ w)*(frameD NA F.k (φ w)-frameD TA θ (φ w))=H (φ w):=
          infiniteLapse_weighted_curvature (U:=U) (Y:=Y) θ
            ((ar _ hw).differentiableAt (by simp)) ((vr _ hw).differentiableAt (by simp)) pw
        rw [show 2*(u (φ w)*v (φ w))*(frameD NA F.k (φ w)-frameD TA θ (φ w))=
          2*u (φ w)*(v (φ w)*(frameD NA F.k (φ w)-frameD TA θ (φ w))) by ring,cur]
  have Ep:0<E z:=squared_speed_positive (μ:=1) (by norm_num) nz
  have Epos:∀ᶠ w in 𝓝 z,0<E w:=
    (planeD_regular (reg.of_le (by norm_num)) 0).continuousAt.eventually (eventually_ne_nhds nz) |>.mono
      (fun w hw=>squared_speed_positive (μ:=1) (by norm_num) hw)
  have R_eq:R=ᶠ[𝓝 z] fun w=>H (φ w)/u (φ w):=by
    filter_upwards [Eq,up,Epos] with w he hw ep
    change orbitD 1 E w/(2*(u (φ w))^2*E w)=_
    rw [he]
    field_simp [hw.ne',ep.ne']
  have Hd:DifferentiableAt ℝ H q:=by
    have hk:=kappa_differentiable (μ:=1) dA hθ
    have dN(i:OrbitSlot):=(frame_component_differentiable 1 (dA.differentiableAt (by norm_num))
      (hθ.differentiableAt (by norm_num)) i).2
    have dV(i:OrbitSlot):DifferentiableAt ℝ (orbitD i v) q:=
      (directional_contDiffAt (n:=1) (planarBasis i) ((vr q hq).of_le (by simp))).differentiableAt (by simp)
    have nv:DifferentiableAt ℝ (frameD N v) q:=((dN 0).mul (dV 0)).add ((dN 1).mul (dV 1))
    have ang:DifferentiableAt ℝ (infiniteLapseAngularCurvature a v θ) q:=by
      unfold infiniteLapseAngularCurvature
      simp only [div_eq_mul_inv]
      exact nv.mul ((hasDerivAt_inv v0.ne').differentiableAt.comp q ((vr q hq).differentiableAt (by simp)))
    exact hk.add ang
  have Ud:=dU.differentiableAt (by norm_num)
  have φd:=reg.differentiableAt (by norm_num)
  have hscale(f:Plane→ℝ):directional (planeD 1 φ z) f q=u q*frameD N f q:=by
    rw [velH.self_of_nhds,frameD_directional]
    change directional (u q•framePlane (N q)) f q=_
    unfold directional
    rw [map_smul]
    rfl
  have HdP:HasDerivAt (fun t=>H (φ (z.1,t))) (u q*frameD N H q) z.2:=by
    have A:=Hd.hasFDerivAt.comp_hasDerivAt z.2 (planeD_time_section φd)
    change HasDerivAt _ (directional (planeD 1 φ z) H q) z.2 at A
    rw [hscale] at A;exact A
  have UdP:HasDerivAt (fun t=>u (φ (z.1,t))) (u q*frameD N u q) z.2:=by
    have A:=Ud.hasFDerivAt.comp_hasDerivAt z.2 (planeD_time_section φd)
    change HasDerivAt _ (directional (planeD 1 φ z) u q) z.2 at A
    rw [hscale] at A;exact A
  have R_slice:(fun t=>R (z.1,t))=ᶠ[𝓝 z.2] fun t=>H (φ (z.1,t))/u (φ (z.1,t)):=by
    have t:Tendsto (fun t:ℝ=>(z.1,t)) (𝓝 z.2) (𝓝 z):=
      (continuous_const.prodMk continuous_id).continuousAt.tendsto
    exact t.eventually R_eq
  have H_eq:infiniteLapseFlowMean σ U V Y φ z=H q:=by
    unfold infiniteLapseFlowMean
    rw [show infiniteLapseFlowExpansion σ U V Y φ z=H q/u q from R_eq.self_of_nhds]
    change u q*(H q/u q)=H q
    field_simp [u0.ne']
  have N_eq:infiniteLapseFlowNormal U φ z=N q:=by
    funext i
    fin_cases i <;> simp [infiniteLapseFlowNormal,velH.self_of_nhds,framePlane,smul_eq_mul,U0.ne',q,u]
  have Ang:infiniteLapseFlowAngular U V φ z=infiniteLapseAngularCurvature a v θ q:=by
    unfold infiniteLapseFlowAngular infiniteLapseAngularCurvature
    rw [N_eq]
    simp [Fin.sum_univ_two,frameD,N,q,v]
  have II_eq:infiniteLapseFlowSecondFormSq σ U V Y φ z=
      (infiniteLapseMeridianCurvature a θ q)^2+(infiniteLapseAngularCurvature a v θ q)^2:=by
    rw [infiniteLapseFlowSecondFormSq,H_eq,Ang]
    dsimp only [H,infiniteLapseMeanCurvature]
    ring
  have B_eq:infiniteLapseFlowTwistNormal U V Y φ z=infiniteLapseTwistNormal a v y θ q:=by
    unfold infiniteLapseFlowTwistNormal infiniteLapseTwistNormal
    rw [N_eq]
    rfl
  have rate:=infiniteLapse_frame_expansion_rate Oo hσ hU hV hY hq U0 V0 hs hθ turn
  have Rder:HasDerivAt (fun t=>R (z.1,t))
      (-infiniteLapseFlowSecondFormSq σ U V Y φ z-2*(infiniteLapseFlowTwistNormal U V Y φ z)^2) z.2:=by
    have A:HasDerivAt (fun t=>H (φ (z.1,t))/u (φ (z.1,t))) _ z.2:=HdP.div UdP u0.ne'
    convert A.congr_of_eventuallyEq R_slice using 1
    rw [II_eq,B_eq]
    change frameD N H q-H q*frameD N u q/u q=
      -(infiniteLapseMeridianCurvature a θ q)^2-(infiniteLapseAngularCurvature a v θ q)^2-
        2*(infiniteLapseTwistNormal a v y θ q)^2 at rate
    have hrate:-(infiniteLapseMeridianCurvature a θ q^2+infiniteLapseAngularCurvature a v θ q^2)-
        2*(infiniteLapseTwistNormal a v y θ q)^2=frameD N H q-H q*frameD N u q/u q:=by
      linarith only [rate]
    rw [hrate,show φ (z.1,z.2)=q from rfl]
    field_simp [u0.ne']
    ring
  refine ⟨Rder,?_,θ,hθ,N_eq,H_eq,II_eq,B_eq,velH.self_of_nhds⟩
  have kd:DifferentiableAt ℝ F.k q:=
    (dA.differentiableAt (by norm_num)).add (((vr q hq).differentiableAt (by simp)).log v0.ne')
  have Ed:DifferentiableAt ℝ E z:=by
    have K:=kd.comp z φd
    have B:=(planeD_regular (reg.of_le (by norm_num)) 0).differentiableAt (by norm_num)
    have D:DifferentiableAt ℝ
      (fun w=>Real.exp (2*F.k (φ w))*((1:ℝ)^2*(planeD 0 φ w).1*(planeD 0 φ w).1+
        (planeD 0 φ w).2*(planeD 0 φ w).2)) z:=
      (K.const_mul 2).exp.mul (((B.fst.const_mul ((1:ℝ)^2)).mul B.fst).add (B.snd.mul B.snd))
    convert D using 1
    funext w
    simp only [E,infiniteLapseFlowSquaredSpeed,squaredMeridianSpeed,metric_pair_comparison,
      conformalAreaPair,smul_apply,smul_eq_mul,flatAreaPair_apply,F]
  have Eder:=orbitD_time_section Ed
  have dd:=(Real.hasDerivAt_sqrt Ep.ne').comp z.2 Eder
  have den_eq:infiniteLapseFlowDensity σ U V Y φ=ᶠ[𝓝 z] fun w=>Real.sqrt (E w):=by
    filter_upwards [vp] with w hw
    have sq:=areaSpeed_sq 1 F hw (planeD 0 φ w)
    change (infiniteLapseFlowDensity σ U V Y φ w)^2=E w at sq
    rw [←sq]
    exact (Real.sqrt_sq (show 0 ≤ infiniteLapseFlowDensity σ U V Y φ w from areaSpeed_nonneg 1 F _ _)).symm
  have den_slice:(fun t=>infiniteLapseFlowDensity σ U V Y φ (z.1,t))=ᶠ[𝓝 z.2]
      fun t=>Real.sqrt (E (z.1,t)):=by
    have t:Tendsto (fun t:ℝ=>(z.1,t)) (𝓝 z.2) (𝓝 z):=
      (continuous_const.prodMk continuous_id).continuousAt.tendsto
    exact t.eventually den_eq
  convert dd.congr_of_eventuallyEq den_slice using 1
  rw [Eq.self_of_nhds,H_eq,den_eq.self_of_nhds]
  have E0:=Real.sqrt_pos.2 Ep
  change (u q*H q)*Real.sqrt (E z)=1/(2*Real.sqrt (E z))*(2*u q*H q*E z)
  field_simp [E0.ne']
  rw [Real.sq_sqrt Ep.le]

/-- The compact infinite-strip optical family satisfies the pointwise
rate equations at each admitted principal point, with no division
by the axial radius at an axis. -/
theorem infiniteLapseFlow_rates_of_family {O:Set E₂}(Oo:IsOpen O)
    {σ U V Y:E₂→ℝ}(hσ:ContDiffOn ℝ ∞ σ O)(hU:ContDiffOn ℝ ∞ U O)
    (hV:ContDiffOn ℝ ∞ V O)(hY:ContDiffOn ℝ ∞ Y O)
    {β:ℝ→Plane}{φ:Plane→Plane}{δ:ℝ}
    (family:InfiniteStripOpticalFamily
      (fun p=>σ (microscopicEuclidean p)-Real.log (U (microscopicEuclidean p))) β φ δ)
    {z:Plane}(hz:z∈Ioo (0:ℝ) 1×ˢIoo (-δ) δ)
    (hq:microscopicEuclidean (φ z)∈O)
    (U0:0<U (microscopicEuclidean (φ z)))(V0:0<V (microscopicEuclidean (φ z)))
    (hs:physicalSubstaticSystemAt σ U V Y (microscopicEuclidean (φ z))):
    InfiniteLapseFlowRates σ U V Y φ z := by
  have E:∀ᶠ w in 𝓝 z,w∈Ioo (0:ℝ) 1×ˢIoo (-δ) δ:=(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz
  have Z:∀ᶠ w in 𝓝 z,w∈Icc (0:ℝ) 1×ˢIoo (-δ) δ:=
    E.mono (fun w hw=>⟨Ioo_subset_Icc_self hw.1,hw.2⟩)
  exact infiniteLapseFlow_pointwise Oo hσ hU hV hY hq U0 V0 hs
    (family.regular _ Z.self_of_nhds) (family.tangent_nonzero _ Z.self_of_nhds)
    (Z.mono fun w hw=>family.unit w hw) (Z.mono fun w hw=>family.orth w hw)
    (Z.mono fun w hw=>family.acceleration w hw)

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
