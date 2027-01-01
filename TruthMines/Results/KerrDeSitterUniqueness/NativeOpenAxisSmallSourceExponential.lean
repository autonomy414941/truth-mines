/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisMatchedDiskInputs
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskSymmetricEndpointSelection
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskInteriorSourceExponential
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerInteriorMatchedDiskInputs
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerRetainedBand
import Mathlib.Tactic

/-! # Small-source endpoint disks at an ordinary open axis

The actual matched signed-disk source is nonnegative, with a uniformly
bounded ordinary integral. The existing symmetric endpoint selection
gives two small-source disks at opposite diameter endpoints. At any
such small-source disk the existing conformal exponential estimate
controls both the real conformal factor and the actual potential,
without imposing a trace bound.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff ENNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem axis_endpoint_ball_subset {R h s:ℝ}
    (hR:0<R)(hh:h≤R/32)(hs:|s|≤2*R):
    closedBall (microscopicEuclidean (s,0)) (4*h)⊆ball (0:E₂) (3*R):=by
  intro z hz
  let c:=microscopicEuclidean (s,0)
  have hdist:‖z-c‖≤4*h:=by simpa only [mem_closedBall,dist_eq_norm] using hz
  have hc:‖c‖≤2*R:=by
    have H:=microscopicEuclidean_norm_le ((s,0):OrbitPlane)
    exact (show ‖c‖≤|s| by simpa [c] using H).trans hs
  have htri:=norm_add_le (z-c) c
  rw [sub_add_cancel] at htri
  apply mem_ball_zero_iff.mpr
  linarith

/-- The actual signed matched field has uniformly bounded nonnegative
source mass on the original ordinary-axis disk. -/
theorem nativeOpenAxis_matched_source_mass_bound {Λ J A r0 δ B Mmax:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)
    (hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hMmax:0≤Mmax):
    ∃N≥0,∀ (S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ),
      S.Λ=Λ → T.J=J → S.horizonAreaLeft≤A → S.horizonAreaRight≤A →
      (r0≤S.μ*Real.pi/2) → r0/4≤c → c≤S.μ*Real.pi-r0/4 →
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B) →
      nativePolarNormalization S T r0 δ B (r0/4)≤Mmax →
      let R:=r0/2048
      let D:=nativeOpenAxisReferenceDisk (r0/4)
      let f:=(fun z=>Real.log (S.U z*S.V z))∘nativeOpenAxisChart S north c
      let m:=(∫z in D,f z)/volume.real D
      let q:=fun z=>nativeOpenAxisReflectedW S T north c B z-m
      ContDiffOn ℝ ∞ q (ball 0 (4*R))∧
      (∀z∈ball 0 (3*R),0≤-Δ q z)∧
      IntegrableOn (fun z=>-Δ q z) (ball 0 (3*R))∧
      (∫z in ball 0 (3*R),-Δ q z)≤N:=by
  obtain ⟨N,hN,H⟩:=nativeOpenAxis_matched_disk_inputs (A:=A) hΛ hJ hr hry hrδ hδ hδπ hB hMmax
  refine ⟨N,hN,?_⟩
  intro S T north c hS hT ha hb hrx hc hc' hcoll hM
  obtain ⟨hq,_,hneg,_,_,_,hsrc,_,_⟩:=H S T north c hS hT ha hb hrx hc hc' hcoll hM
  exact ⟨hq,fun z hz=>neg_nonneg.mpr (hneg z hz),hsrc⟩

/-- Choose the common small radius before the solution, and select both
opposite diameter endpoints with genuinely small ordinary source mass. -/
theorem nativeOpenAxis_matched_select_endpoint_small_mass {Λ J A r0 δ B Mmax ε:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)
    (hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hMmax:0≤Mmax)(hε:0<ε):
    ∃h>0,h≤(r0/2048)/32∧
      ∀ (S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ),
      S.Λ=Λ → T.J=J → S.horizonAreaLeft≤A → S.horizonAreaRight≤A →
      (r0≤S.μ*Real.pi/2) → r0/4≤c → c≤S.μ*Real.pi-r0/4 →
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B) →
      nativePolarNormalization S T r0 δ B (r0/4)≤Mmax →
      let R:=r0/2048
      let D:=nativeOpenAxisReferenceDisk (r0/4)
      let f:=(fun z=>Real.log (S.U z*S.V z))∘nativeOpenAxisChart S north c
      let m:=(∫z in D,f z)/volume.real D
      let q:=fun z=>nativeOpenAxisReflectedW S T north c B z-m
      ∃s∈Icc (5*R/4) (7*R/4),
        (IntegrableOn (fun z=>-Δ q z) (ball (microscopicEuclidean (s,0)) (4*h))∧
          (∫z in ball (microscopicEuclidean (s,0)) (4*h),-Δ q z)≤ε)∧
        (IntegrableOn (fun z=>-Δ q z) (ball (microscopicEuclidean (-s,0)) (4*h))∧
          (∫z in ball (microscopicEuclidean (-s,0)) (4*h),-Δ q z)≤ε):=by
  classical
  let R:=r0/2048
  have hR:0<R:=by positivity
  obtain ⟨N,hN,H⟩:=nativeOpenAxis_matched_source_mass_bound (A:=A) hΛ hJ hr hry hrδ hδ hδπ hB hMmax
  obtain ⟨h,hh,hhR,_hsmall,Hsel⟩:=exists_symmetric_endpoint_small_mass_radius hR hN hε
  refine ⟨h,hh,hhR,?_⟩
  intro S T north c hS hT ha hb hrx hc hc' hcoll hM
  dsimp only
  let D:=nativeOpenAxisReferenceDisk (r0/4)
  let f:=(fun z=>Real.log (S.U z*S.V z))∘nativeOpenAxisChart S north c
  let m:=(∫z in D,f z)/volume.real D
  let q:=fun z=>nativeOpenAxisReflectedW S T north c B z-m
  let V:=ball (0:E₂) (3*R)
  let F:=V.indicator (fun z=>-Δ q z)
  obtain ⟨hq,hn,hI,hMass⟩:=H S T north c hS hT ha hb hrx hc hc' hcoll hM
  have heq(z:E₂)(hz:z∈V):F z= -Δ q z:=indicator_of_mem hz _
  have hFc:ContinuousOn (fun z=>-Δ q z) V:=by
    intro z hz
    exact (retainedBand_laplacian_continuousAt
      (hq.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith:3*R≤4*R) hz)))).neg.continuousWithinAt
  have hFm:Measurable F:=hFc.measurable_piecewise continuous_zero.continuousOn measurableSet_ball
  have hF0(z:E₂):0≤F z:=indicator_nonneg (fun z hz=>hn z hz) _
  have hFI:IntegrableOn F V:=hI.congr_fun (fun z hz=>(heq z hz).symm) measurableSet_ball
  have hFM:(∫z in V,F z)≤N:=by rw [setIntegral_congr_fun measurableSet_ball heq];exact hMass
  obtain ⟨s,hs,hplus,hminus⟩:=Hsel F hFm hF0 hFI hFM
  have hs0:0<s:=by linarith [hs.1]
  have hsa:|s|≤2*R:=by rw [abs_of_pos hs0];linarith [hs.2]
  have sub (s':ℝ)(hs':|s'|≤2*R):ball (microscopicEuclidean (s',0)) (4*h)⊆V:=
    ball_subset_closedBall.trans (axis_endpoint_ball_subset hR hhR hs')
  have transfer (s':ℝ)(hs':|s'|≤2*R)
      (H':IntegrableOn F (ball (microscopicEuclidean (s',0)) (4*h))∧
        (∫z in ball (microscopicEuclidean (s',0)) (4*h),F z)≤ε):
      IntegrableOn (fun z=>-Δ q z) (ball (microscopicEuclidean (s',0)) (4*h))∧
        (∫z in ball (microscopicEuclidean (s',0)) (4*h),-Δ q z)≤ε:=by
    refine ⟨H'.1.congr_fun (fun z hz=>heq z (sub s' hs' hz)) measurableSet_ball,?_⟩
    rw [←setIntegral_congr_fun measurableSet_ball (fun z hz=>heq z (sub s' hs' hz))]
    exact H'.2
  exact ⟨s,hs,transfer s hsa hplus,transfer (-s) (by rwa [abs_neg]) hminus⟩

/-- A genuinely small source integral on a translated endpoint disk
gives the prescribed finite conformal exponential order, in the
unchanged matched ordinary-axis gauge. -/
theorem nativeOpenAxis_matched_small_source_exponential {Λ J A r0 δ B Mmax h k:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)
    (hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hMmax:0≤Mmax)
    (hh:0<h)(hhR:h≤(r0/2048)/32)(hk:0<k):
    ∃C≥0,∀ (S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ),
      S.Λ=Λ → T.J=J → S.horizonAreaLeft≤A → S.horizonAreaRight≤A →
      (r0≤S.μ*Real.pi/2) → r0/4≤c → c≤S.μ*Real.pi-r0/4 →
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B) →
      nativePolarNormalization S T r0 δ B (r0/4)≤Mmax →
      ∀s:ℝ, |s|≤2*(r0/2048) →
      let x:=microscopicEuclidean (s,0)
      let D:=nativeOpenAxisReferenceDisk (r0/4)
      let f:=(fun z=>Real.log (S.U z*S.V z))∘nativeOpenAxisChart S north c
      let m:=(∫z in D,f z)/volume.real D
      let q:=fun z=>nativeOpenAxisReflectedW S T north c B z-m
      let σ:=nativeOpenAxisReflectedSigma S north c
      let Q:=fun z=>2*S.Λ*Real.exp (2*σ z)
      (∫z in ball x (2*h),-Δ q z)≤surfaceMass/(2*k) →
      IntegrableOn (fun z=>Real.exp (k*σ z)) (ball x h)∧
      (∫z in ball x h,Real.exp (k*σ z))≤C∧
      IntegrableOn (fun z=>|Q z|^(k/2)) (ball x h)∧
      (∫z in ball x h,|Q z|^(k/2))≤C:=by
  let R:=r0/2048
  have hR:0<R:=by positivity
  obtain ⟨N,hN,H0⟩:=nativeOpenAxis_matched_disk_inputs (A:=A) hΛ hJ hr hry hrδ hδ hδπ hB hMmax
  obtain ⟨C0,hC0,HC⟩:=disk_small_source_conformal_exponential hh hN hN hN hk
  let Cσ:=Real.exp (k*retainedCorrectionBound B)*C0
  let CQ:=(2*Λ)^(k/2)*Cσ
  have hCσ:0≤Cσ:=by positivity
  refine ⟨max Cσ CQ,hCσ.trans (le_max_left _ _),?_⟩
  intro S T north c hS hT ha hb hrx hc hc' hcoll hM s hs
  dsimp only
  intro hmass
  let x:=microscopicEuclidean (s,0)
  let D:=nativeOpenAxisReferenceDisk (r0/4)
  let f:=(fun z=>Real.log (S.U z*S.V z))∘nativeOpenAxisChart S north c
  let m:=(∫z in D,f z)/volume.real D
  let q:=fun z=>nativeOpenAxisReflectedW S T north c B z-m
  let p:=fun z=>nativeAxisLogLapse S (nativeOpenAxisChart S north c z)-m
  let σ:=nativeOpenAxisReflectedSigma S north c
  let Q:=fun z=>2*S.Λ*Real.exp (2*σ z)
  obtain ⟨hq,hp,hneg,hqI,hpI,hgI,_,hσupper,_⟩:=H0 S T north c hS hT ha hb hrx hc hc' hcoll hM
  let V:=ball (0:E₂) (3*R)
  let E:=horizonAffineEquiv s 0 false
  have hE(z:E₂):E z=x+z:=by
    change horizonAffine (x 0) (x 1) false z=x+z
    exact center_affine_eq_add x z
  have sub (v:ℝ)(hv:v≤4*h):ball x v⊆V:=
    fun z hz=>axis_endpoint_ball_subset hR hhR hs (closedBall_subset_closedBall hv (ball_subset_closedBall hz))
  have hpre (v:ℝ):E⁻¹' ball x v=ball 0 v:=by
    ext z
    change dist (E z) x<v↔dist z 0<v
    rw [hE,dist_eq_norm,dist_zero_right,show x+z-x=z by abel]
  have hpres:MeasurePreserving E volume volume:=horizonAffine_preserving _ _ _
  have cv (F:E₂→ℝ)(v:ℝ):(∫z in ball 0 v,F (E z))=∫z in ball x v,F z:=by
    rw [←hpre v]
    conv_rhs=>rw [←hpres.map_eq,setIntegral_map_equiv]
  have hmap (v:ℝ)(hv:v≤4*h){z:E₂}(hz:z∈ball 0 v):E z∈V:=
    sub v hv (by rw [←hpre v] at hz;exact hz)
  let q':=q∘horizonAffine s 0 false
  let p':=p∘horizonAffine s 0 false
  have hqAt (v:ℝ)(hv:v≤4*h){z:E₂}(hz:z∈ball 0 v):ContDiffAt ℝ ∞ q (E z):=
    hq.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith:3*R≤4*R) (hmap v hv hz)))
  have hpAt (v:ℝ)(hv:v≤4*h){z:E₂}(hz:z∈ball 0 v):ContDiffAt ℝ ∞ p (E z):=
    hp.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith:3*R≤4*R) (hmap v hv hz)))
  have hq':ContDiffOn ℝ ∞ q' (ball 0 (4*h)):=
    fun z hz=>((hqAt _ le_rfl hz).comp z (horizonAffine_smooth s 0 false).contDiffAt).contDiffWithinAt
  have hp':ContDiffOn ℝ ∞ p' (ball 0 (4*h)):=
    fun z hz=>((hpAt _ le_rfl hz).comp z (horizonAffine_smooth s 0 false).contDiffAt).contDiffWithinAt
  have hLap (v:ℝ)(hv:v≤4*h)(z:E₂)(hz:z∈ball 0 v):Δ q' z=Δ q (E z):=
    horizonAffine_laplacian s 0 false (hqAt v hv hz)
  have hneg':∀z∈ball 0 (2*h),Δ q' z≤0:=fun z hz=>by
    rw [hLap _ (by linarith) _ hz]
    exact hneg _ (hmap _ (by linarith) hz)
  have hE':(∫z in ball 0 (2*h),-Δ q' z)≤surfaceMass/(2*k):=by
    rw [setIntegral_congr_fun measurableSet_ball (fun z hz=>by rw [hLap _ (by linarith) _ hz]),
      cv (fun z=>-Δ q z)]
    exact hmass
  have hqL:(∫z in ball 0 (2*h),|q' z|)≤N:=by
    change (∫z in ball 0 (2*h),|q (E z)|)≤N
    rw [cv (fun z=>|q z|)]
    exact (setIntegral_mono_set hqI.1 (Eventually.of_forall (fun _=>abs_nonneg _))
      (Eventually.of_forall (sub _ (by linarith)))).trans hqI.2
  have hpL:(∫z in ball 0 h,|p' z|)≤N:=by
    change (∫z in ball 0 h,|p (E z)|)≤N
    rw [cv (fun z=>|p z|)]
    exact (setIntegral_mono_set hpI.1 (Eventually.of_forall (fun _=>abs_nonneg _))
      (Eventually.of_forall (sub _ (by linarith)))).trans hpI.2
  have hpG:diskDirichletEnergy p' 0 h≤N:=by
    unfold diskDirichletEnergy
    simp_rw [gradientMagnitude_sq_eq_gradSq]
    rw [setIntegral_congr_fun measurableSet_ball (fun z hz=>horizonAffine_gradSq s 0 false
      ((hpAt _ (by linarith) hz).differentiableAt (by simp)))]
    change (∫z in ball 0 (3*h),gradSq p (E z))≤N
    rw [cv (gradSq p)]
    exact (setIntegral_mono_set hgI.1 (Eventually.of_forall (gradSq_nonneg p))
      (Eventually.of_forall (sub _ (by linarith)))).trans hgI.2
  obtain ⟨hI,hC⟩:=HC p' q' hp' hq' hneg' hqL hE' hpG hpL
  have hσC:Continuous σ:=(nativeOpenAxisReflectedSigma_smooth S north c).continuous
  have hσi:IntegrableOn (fun z=>Real.exp (k*σ z)) (ball x h):=
    ((Real.continuous_exp.comp (continuous_const.mul hσC)).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hσi':IntegrableOn (fun z=>Real.exp (k*σ (E z))) (ball 0 h):=by
    rw [←hpre h]
    exact (hpres.integrableOn_comp_preimage E.measurableEmbedding).mpr hσi
  have hσb:(∫z in ball x h,Real.exp (k*σ z))≤Cσ:=by
    rw [←cv (fun z=>Real.exp (k*σ z)) h]
    calc
      _≤∫z in ball 0 h,Real.exp (k*retainedCorrectionBound B)*Real.exp (k*(q' z-p' z)):=by
        apply setIntegral_mono_on hσi' (hI.const_mul _) measurableSet_ball
        intro z hz
        rw [←Real.exp_add]
        apply Real.exp_le_exp.mpr
        have J:=hσupper (E z) (hmap _ (by linarith) hz)
        change σ (E z)≤q' z-p' z+retainedCorrectionBound B at J
        nlinarith [mul_le_mul_of_nonneg_left J hk.le]
      _≤Cσ:=by rw [integral_const_mul];exact mul_le_mul_of_nonneg_left hC (Real.exp_nonneg _)
  have hQeq(z:E₂):Q z=2*Λ*Real.exp (2*σ z):=by dsimp [Q];rw [hS]
  have hQ0(z:E₂):0≤Q z:=by rw [hQeq];positivity
  have hQpow(z:E₂):|Q z|^(k/2)=(2*Λ)^(k/2)*Real.exp (k*σ z):=by
    rw [abs_of_nonneg (hQ0 _),hQeq,Real.mul_rpow (by positivity) (Real.exp_nonneg _),←Real.exp_mul]
    congr 1;congr 1;ring
  have hQi:IntegrableOn (fun z=>|Q z|^(k/2)) (ball x h):=by simp_rw [hQpow];exact hσi.const_mul _
  have hQb:(∫z in ball x h,|Q z|^(k/2))≤CQ:=by
    simp_rw [hQpow]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hσb (by positivity)
  exact ⟨hσi,hσb.trans (le_max_left _ _),hQi,hQb.trans (le_max_right _ _)⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
