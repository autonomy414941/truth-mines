/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerPhysicalJacobian
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerReflectedPotentials
public import TruthMines.Results.KerrDeSitterUniqueness.NativeTwistHarmonicAffine
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.AreaHessian
import Mathlib.Tactic

/-! # Exact corner/open-axis density transport

The logarithmic corner square potential differs from the physical axis
potential by a harmonic logarithmic radius and a constant. Its true
negative Laplacian scales by the physical Jacobian. The conformal
gradient differs by the unit derivative of that logarithmic radius.
The bounded outer overlap gives ordinary integral comparisons, not a
uniform family estimate or any seam compactness theorem. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory
open scoped ContDiff Topology Laplacian BigOperators
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.Comparison

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def logCornerAxisGradient (S : Space) (left north : Bool) (r0 : ℝ) (z : E₂) : ℝ :=
  ‖fderiv ℝ (logCornerSigma S left north r0 ∘ euclideanPlane) z‖

def logCornerAxisSquareDensity (S : Space) (T : GlobalTwist S) (left north : Bool)
    (r0 B : ℝ) (z : E₂) : ℝ :=
  -conformalLaplacian 1 (logCornerW S T left north r0 (axisSquareEta B)) (euclideanPlane z)

theorem logCornerAxisGradient_native (S : Space) (left north : Bool) {r0 : ℝ}
    (hr : 0<r0) (z : E₂) :
    logCornerAxisGradient S left north r0 z=
      Real.sqrt (conformalDot 1 (logCornerSigma S left north r0)
        (logCornerSigma S left north r0) (euclideanPlane z)) :=
  cornerPacked_gradient_norm ((logCornerSigma_smooth_reflected S left north hr).differentiable (by simp) _)

theorem logCornerAxisGradient_continuous (S : Space) (left north : Bool) {r0 : ℝ}
    (hr : 0<r0) : Continuous (logCornerAxisGradient S left north r0) := by
  have hs : ContDiff ℝ ∞ (logCornerSigma S left north r0∘euclideanPlane) :=
    (logCornerSigma_smooth_reflected S left north hr).comp euclideanPlane.contDiff
  exact (hs.fderiv_right (m:=0) (by simp)).continuous.norm

private theorem logCorner_constLap (c : ℝ) (z : OrbitPlane) :
    conformalLaplacian 1 (fun _=>c) z=0 := by
  have H (i:Fin 2) : directional (directions i) (fun _:OrbitPlane=>c)=(fun _=>0) :=
    funext fun _=>directional_const _
  unfold conformalLaplacian dxConformal dyConformal
  rw [H 0,H 1]
  simp [directional_const]

/-- True Jacobian scaling of the negative Laplacian, including the regular
rotation axis. Only local smoothness of the actual axis field is used. -/
theorem logCornerAxisSquareDensity_eq (S : Space) (T : GlobalTwist S) (left north : Bool)
    {r0 δ a b B : ℝ} (hr : 0<r0) (ha : 0<a) (hb : b<S.μ*Real.pi)
    (hδ : 0<δ) (hδπ : δ<Real.pi) {z : E₂}
    (hz : logCornerMap S.μ left north r0 (euclideanPlane z) ∈ nativeOpenAxisWindow S north δ a b) :
    logCornerAxisSquareDensity S T left north r0 B z=
      (logCornerRadius r0 (euclideanPlane z))^2*
        nativeOpenAxisSquareDensity S T north B
          (physicalTargetPoint S (logCornerPhysicalMap S left north r0 z)) := by
  let p := euclideanPlane z
  let m := logCornerMap S.μ left north r0
  let W := nativeAxisSquarePotential S T north (axisSquareEta B)
  let f := W∘m
  let g := fun q=>Real.log (logCornerRadius r0 q)
  have hs : ContDiffAt ℝ ∞ W (m p) :=
    nativeOpenAxisSquarePotential_smoothAt S T north ha hb hδ hδπ hz
  have hf : ContDiffAt ℝ ∞ f p := hs.comp p (logCornerMap_smooth _ _ _ _).contDiffAt
  have hg : ContDiffAt ℝ ∞ g p := (logCorner_logRadius_smooth hr).contDiffAt
  have hf2 : ContDiffAt ℝ 2 f p := hf.of_le (by simp)
  have hg2 : ContDiffAt ℝ 2 g p := hg.of_le (by simp)
  have h : conformalLaplacian 1 (logCornerW S T left north r0 (axisSquareEta B)) p =
      (logCornerRadius r0 p)^2*conformalLaplacian S.μ W (m p) := by
    change conformalLaplacian 1 ((fun q=>f q+g q)-(fun _=>Real.log (logCornerKappa S left))) p=_
    rw [lap_sub_local 1 (hf2.add hg2) contDiffAt_const,logCorner_constLap,sub_zero,
      conformalLap_add 1 hf2 hg2,logCorner_logRadius_laplacian hr,add_zero,
      logCornerPull_laplacian S.μ r0 left north hs]
  rw [logCornerPhysicalMap_target,logCornerAxisSquareDensity,nativeOpenAxisSquareDensity,h]
  ring

theorem logCornerAxisSquareDensity_euclidean (S : Space) (T : GlobalTwist S) (left north : Bool)
    {r0 δ a b B : ℝ} (hr : 0<r0) (ha : 0<a) (hb : b<S.μ*Real.pi)
    (hδ : 0<δ) (hδπ : δ<Real.pi) {z : E₂}
    (hz : logCornerMap S.μ left north r0 (euclideanPlane z) ∈ nativeOpenAxisWindow S north δ a b) :
    logCornerAxisSquareDensity S T left north r0 B z=
      -Laplacian.laplacian
        (logCornerW S T left north r0 (axisSquareEta B)∘euclideanPlane) z := by
  have hW : ContDiffAt ℝ ∞ (nativeAxisSquarePotential S T north (axisSquareEta B))
      (logCornerMap S.μ left north r0 (euclideanPlane z)) :=
    nativeOpenAxisSquarePotential_smoothAt S T north ha hb hδ hδπ hz
  have h : ContDiffAt ℝ ∞ (logCornerW S T left north r0 (axisSquareEta B)) (euclideanPlane z) :=
    ((hW.comp _ (logCornerMap_smooth _ _ _ _).contDiffAt).add
      (logCorner_logRadius_smooth hr).contDiffAt).sub contDiffAt_const
  rw [logCornerAxisSquareDensity,cornerPacked_laplacian h]

/-- The derivative of the log radius contributes at most one to the true
Euclidean gradient norm in either direction. -/
theorem logCornerAxisGradient_compare (S : Space) (left north : Bool) {r0 : ℝ}
    (hr : 0<r0) (z : E₂) :
    let r:=logCornerRadius r0 (euclideanPlane z)
    let G:=nativeOpenAxisGradient S (physicalTargetPoint S (logCornerPhysicalMap S left north r0 z))
    logCornerAxisGradient S left north r0 z≤r*G+1 ∧
      r*G≤logCornerAxisGradient S left north r0 z+1 := by
  let p:=euclideanPlane z
  let m:=logCornerMap S.μ left north r0
  let r:=logCornerRadius r0 p
  let f: E₂→ℝ:=(S.a∘m)∘euclideanPlane
  let g: E₂→ℝ:=fun x=>Real.log r0-x 0
  have hS := S.a_smooth.comp (logCornerMap_smooth S.μ left north r0)
  have hf : ContDiff ℝ ∞ f := hS.comp euclideanPlane.contDiff
  have hg : ContDiff ℝ ∞ g := by
    change ContDiff ℝ ∞ (fun x:E₂=>Real.log r0-(EuclideanSpace.proj (0:Fin 2)) x)
    exact contDiff_const.sub (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).contDiff
  have hfd : ‖fderiv ℝ f z‖=r*nativeOpenAxisGradient S (m p) := by
    rw [show ‖fderiv ℝ f z‖=
      Real.sqrt (conformalDot 1 (S.a∘m) (S.a∘m) p) from cornerPacked_gradient_norm (hS.differentiable (by simp) _)]
    have h:=logCornerPull_dot S.μ r0 left north (z:=p) (f:=S.a) (g:=S.a)
      (S.a_smooth.differentiable (by simp) _) (S.a_smooth.differentiable (by simp) _)
    change conformalDot 1 (S.a∘m) (S.a∘m) p=r^2*targetGradientDot S.μ S.a S.a (m p) at h
    rw [h,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (logCornerRadius_pos hr _).le]
    congr 1
    unfold nativeOpenAxisGradient targetGradientDot
    rw [dot_eq_dsum]
  have hgd : ‖fderiv ℝ g z‖≤1 := by
    have he : fderiv ℝ g z= -(EuclideanSpace.proj (0:Fin 2)) := by
      have h0 : HasFDerivAt (fun _ : E₂=>Real.log r0) (0:E₂→L[ℝ]ℝ) z := hasFDerivAt_const _ _
      have h1 : HasFDerivAt (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2))
          (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)) z := (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).hasFDerivAt
      have hh := (h0.sub h1).fderiv
      change fderiv ℝ g z=0-EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2) at hh
      simpa only [zero_sub] using hh
    rw [he,norm_neg]
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro v
    change ‖v 0‖≤1*‖v‖
    simpa only [one_mul] using PiLp.norm_apply_le v (0:Fin 2)
  have he : logCornerSigma S left north r0∘euclideanPlane=f+g := by
    funext x
    change S.a (m (euclideanPlane x))+Real.log (logCornerRadius r0 (euclideanPlane x))=_
    rw [logCorner_logRadius_eq hr]
    rfl
  change logCornerAxisGradient S left north r0 z≤r*nativeOpenAxisGradient S
      (physicalTargetPoint S (logCornerPhysicalMap S left north r0 z))+1 ∧ _
  rw [logCornerPhysicalMap_target,logCornerAxisGradient,he,fderiv_add
    (hf.differentiable (by simp) z) (hg.differentiable (by simp) z),←hfd]
  constructor
  · exact (norm_add_le _ _).trans (add_le_add (le_refl _) hgd)
  · have H:=norm_sub_le (fderiv ℝ f z+fderiv ℝ g z) (fderiv ℝ g z)
    rw [add_sub_cancel_right] at H
    exact H.trans (add_le_add (le_refl _) hgd)

/-- The bounded outer logarithmic seam specified by the actual polar
overlap geometry, with a small negative longitudinal margin. -/
def logCornerAxisOuterSeam : Set E₂ :=
  euclideanPlane ⁻¹' (Icc (-Real.log (5/4)) (Real.log 2)×ˢ Icc 0 (Real.pi/6))

theorem logCornerAxisOuterSeam_compact : IsCompact logCornerAxisOuterSeam := by
  have he : logCornerAxisOuterSeam=
      microscopicEuclidean '' (Icc (-Real.log (5/4)) (Real.log 2)×ˢ Icc 0 (Real.pi/6)) := by
    ext z
    constructor
    · intro hz
      exact ⟨euclideanPlane z,hz,microscopicEuclidean_leftInv z⟩
    · rintro ⟨p,hp,rfl⟩
      change euclideanPlane (microscopicEuclidean p)∈Icc (-Real.log (5/4)) (Real.log 2)×ˢ Icc 0 (Real.pi/6)
      rw [microscopicEuclidean_plane]
      exact hp
  rw [he]
  exact (isCompact_Icc.prod isCompact_Icc).image microscopicEuclidean_smooth.continuous

theorem logCornerAxisOuterSeam_sector : logCornerAxisOuterSeam⊆logCornerAxisSector :=
  fun _ hz=>hz.2

theorem logCornerAxisOuterSeam_window (S : Space) (left north : Bool) {r0 δ : ℝ}
    (hr : 0<r0) (hrδ : r0≤δ) (hrx : r0≤S.μ*Real.pi/2) {z : E₂}
    (hz : z∈logCornerAxisOuterSeam) :
    physicalTargetPoint S (logCornerPhysicalMap S left north r0 z)∈
      nativeOpenAxisWindow S north δ (r0/4) (S.μ*Real.pi-r0/4) := by
  rw [logCornerPhysicalMap_target]
  let p:=logCornerMap S.μ left north r0 (euclideanPlane z)
  obtain ⟨h1,h2,h3⟩:=logCorner_outer_axis_overlap S.μ_pos hr hrδ hrx left north hz.1 hz.2
  exact ⟨⟨(div_le_iff₀ S.μ_pos).2 (by linarith only [h1]),
    (le_div_iff₀ S.μ_pos).2 (by linarith only [h2])⟩,h3⟩

/-- On any measurable subset of the bounded true seam, integrability of
the actual physical negative-Laplacian and corner negative-Laplacian is
established and their ordinary integrals are identical. The two unweighted
gradient norms have the indicated true radius comparisons. -/
theorem logCornerAxisOuterSeam_transport (S : Space) (T : GlobalTwist S) (left north : Bool)
    {r0 δ B : ℝ} (hr : 0<r0) (hrδ : r0≤δ) (hrx : r0≤S.μ*Real.pi/2)
    (hδ : 0<δ) (hδπ : δ<Real.pi) {D : Set E₂}
    (hD : MeasurableSet D) (hsub : D⊆logCornerAxisOuterSeam) :
    let P:=logCornerPhysicalMap S left north r0 '' D
    let Gp:=nativeOpenAxisGradient S ∘ physicalTargetPoint S
    let Hp:=nativeOpenAxisSquareDensity S T north B ∘ physicalTargetPoint S
    let Gc:=logCornerAxisGradient S left north r0
    let Hc:=logCornerAxisSquareDensity S T left north r0 B
    IntegrableOn Gp P volume ∧ IntegrableOn Hp P volume ∧
      IntegrableOn Gc D volume ∧ IntegrableOn Hc D volume ∧
      (∫ z in P,Hp z)=(∫ z in D,Hc z) ∧
      (r0/2)*(∫ z in D,Gc z)≤(∫ z in P,Gp z)+(5*r0/4)*(volume : Measure E₂).real D ∧
      (∫ z in P,Gp z)≤(5*r0/4)*(∫ z in D,Gc z)+(5*r0/4)*(volume : Measure E₂).real D := by
  let m:=logCornerPhysicalMap S left north r0
  let O:=logCornerAxisOuterSeam
  let P:=m '' D
  let P₀:=m '' O
  let Gp:=nativeOpenAxisGradient S∘physicalTargetPoint S
  let Hp:=nativeOpenAxisSquareDensity S T north B∘physicalTargetPoint S
  let Gc:=logCornerAxisGradient S left north r0
  let Hc:=logCornerAxisSquareDensity S T left north r0 B
  let r:=fun z:E₂=>logCornerRadius r0 (euclideanPlane z)
  let C:=5*r0/4
  let a:=r0/4
  let b:=S.μ*Real.pi-r0/4
  have ha : 0<a := by dsimp [a]; positivity
  have hb : b<S.μ*Real.pi := by dsimp [b]; linarith
  have hO : IsCompact O := logCornerAxisOuterSeam_compact
  have hP₀ : IsCompact P₀ := hO.image (logCornerPhysicalMap_smooth S left north r0).continuous
  have hPP : P⊆P₀ := Set.image_mono hsub
  have hsector : D⊆logCornerAxisSector := hsub.trans logCornerAxisOuterSeam_sector
  have hmap (x : E₂) (hx : x∈P₀) : physicalTargetPoint S x∈nativeOpenAxisWindow S north δ a b := by
    rcases hx with ⟨z,hz,rfl⟩
    exact logCornerAxisOuterSeam_window S left north hr hrδ hrx hz
  have cg : Continuous Gp :=
    (nativeOpenAxisGradient_continuous S).comp (physicalTargetPoint_smooth S).continuous
  have hGp : IntegrableOn Gp P volume := (cg.continuousOn.integrableOn_compact hP₀).mono_set hPP
  have hHp : IntegrableOn Hp P volume :=
    (((nativeOpenAxisSquareDensity_continuousOn S T north ha hb hδ hδπ).comp
      (physicalTargetPoint_smooth S).continuous.continuousOn hmap).integrableOn_compact hP₀).mono_set hPP
  have hGc : IntegrableOn Gc D volume :=
    ((logCornerAxisGradient_continuous S left north hr).continuousOn.integrableOn_compact hO).mono_set hsub
  have hH (z : E₂) (hz : z∈D) : Hc z=(r z)^2*Hp (m z) := by
    apply logCornerAxisSquareDensity_eq S T left north hr ha hb hδ hδπ
    have H:=logCornerAxisOuterSeam_window S left north hr hrδ hrx (hsub hz)
    rwa [logCornerPhysicalMap_target] at H
  have hHr : IntegrableOn (fun z=>(r z)^2*Hp (m z)) D volume :=
    (logCornerPhysicalMap_integrableOn_iff S left north hr hD hsector Hp).mp hHp
  have hHc : IntegrableOn Hc D volume := hHr.congr_fun (fun z hz=>(hH z hz).symm) hD
  have hHeq : (∫ z in P,Hp z)=(∫ z in D,Hc z) :=
    (logCornerPhysicalMap_integral S left north hr hD hsector Hp).trans
      (setIntegral_congr_fun hD fun z hz=>(hH z hz).symm)
  have hrG : IntegrableOn (fun z=>(r z)^2*Gp (m z)) D volume :=
    (logCornerPhysicalMap_integrableOn_iff S left north hr hD hsector Gp).mp hGp
  have hGeq : (∫ z in P,Gp z)=(∫ z in D,(r z)^2*Gp (m z)):=
    logCornerPhysicalMap_integral S left north hr hD hsector Gp
  let _ : IsFiniteMeasure (volume.restrict D : Measure E₂) :=
    isFiniteMeasure_restrict.mpr ((measure_mono hsub).trans_lt hO.measure_lt_top).ne
  have hconst : (∫ _z in D,C)=C*(volume : Measure E₂).real D := by
    rw [setIntegral_const,smul_eq_mul,mul_comm]
  refine ⟨hGp,hHp,hGc,hHc,hHeq,?_,?_⟩
  · rw [hGeq,←integral_const_mul,←hconst,←integral_add hrG (integrable_const C)]
    apply setIntegral_mono_on (hGc.const_mul _) (hrG.add (integrable_const C)) hD
    intro z hz
    change (r0/2)*Gc z≤(r z)^2*Gp (m z)+C
    have hrp : 0≤r z := (logCornerRadius_pos hr _).le
    have ⟨hlo,hhi⟩:=logCorner_outer_radius_bounds hr (θ:=z 1) (hsub hz).1
    have hc : 0≤Gc z := norm_nonneg _
    have H:Gc z≤r z*Gp (m z)+1 := (logCornerAxisGradient_compare S left north hr z).1
    calc
      _ ≤ r z*Gc z := mul_le_mul_of_nonneg_right hlo hc
      _ ≤ r z*(r z*Gp (m z)+1) := mul_le_mul_of_nonneg_left H hrp
      _ = (r z)^2*Gp (m z)+r z := by ring
      _ ≤ _ := add_le_add (le_refl _) (show r z≤C from hhi)
  · rw [hGeq,←integral_const_mul,←hconst,←integral_add (hGc.const_mul C) (integrable_const C)]
    apply setIntegral_mono_on hrG ((hGc.const_mul C).add (integrable_const C)) hD
    intro z hz
    change (r z)^2*Gp (m z)≤C*Gc z+C
    have hrp : 0≤r z := (logCornerRadius_pos hr _).le
    have ⟨_,hhi⟩:=logCorner_outer_radius_bounds hr (θ:=z 1) (hsub hz).1
    have H:r z*Gp (m z)≤Gc z+1 := (logCornerAxisGradient_compare S left north hr z).2
    have hc : 0≤Gc z := norm_nonneg _
    calc
      _ = r z*(r z*Gp (m z)) := by ring
      _ ≤ r z*(Gc z+1) := mul_le_mul_of_nonneg_left H hrp
      _ ≤ C*(Gc z+1) := mul_le_mul_of_nonneg_right hhi (by positivity)
      _ = _ := by ring

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
