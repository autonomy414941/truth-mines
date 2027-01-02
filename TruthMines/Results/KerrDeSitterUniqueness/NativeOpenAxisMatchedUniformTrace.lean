/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisSelectedAnnularDensity
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisCurrentRawData
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerAnnularRangeTrace
import all TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisRegularEnergy
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEscapingLocalInputs

/-! # Actual ordinary-axis matched trace from the selected annular current

The selected half-annular range has a uniform true matched density
and derivative. The genuine unweighted lapse and twist energy
integrals bound its actual current mass. Applying the ordinary
half-disk divergence theorem on a radius in that range gives the
positive normal trace integral in the same reference gauge.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff ENNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The actual matched trace integral on the ordinary open axis,
conditional only on the fixed family and prior normalization inputs.
The annular range is selected from its actual endpoint source masses,
not from an assumed uniform trace. -/
theorem nativeOpenAxis_matched_uniform_trace {Λ J A r0 δ B Mmax:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hr:0<r0)(hry:r0≤Real.pi/2)
    (hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hMmax:0≤Mmax):
    ∃C≥0,∀ (S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ),
      S.Λ=Λ → T.J=J → S.horizonAreaLeft≤A → S.horizonAreaRight≤A →
      r0≤S.μ*Real.pi/2 → r0/4≤c → c≤S.μ*Real.pi-r0/4 →
      (∀north p,p∈relativeAxisCollar north δ → |nativeAxisNormalizedTwist S T north p|≤B) →
      nativePolarNormalization S T r0 δ B (r0/4)≤Mmax →
      let R:=r0/2048
      let Dref:=nativeOpenAxisReferenceDisk (r0/4)
      let f:=(fun z=>Real.log (S.U z*S.V z))∘nativeOpenAxisChart S north c
      let m:=(∫z in Dref,f z)/volume.real Dref
      let W:=fun x:ℝ=>Real.exp (nativeOpenAxisReflectedW S T north c B (microscopicEuclidean (x,0))-m)
      IntegrableOn W (Icc (-R) R)∧(∫x in Icc (-R) R,W x)≤C := by
  let R:=r0/2048
  have hR:0<R:=by positivity
  obtain ⟨b,hb,hbR,D,hD,H0⟩:=nativeOpenAxis_matched_selected_annular_density (A:=A)
    hΛ hJ hr hry hrδ hδ hδπ hB hMmax
  change b≤R/4 at hbR
  obtain ⟨N,hN,H1⟩:=nativeOpenAxis_matched_current_raw_data hr hry hrδ hδ hδπ hB hMmax
  let V:=volume.real (ball (0:E₂) (2*R))
  let C0:=D*V+2*D*(1+B)*(Real.sqrt N*Real.sqrt V)
  let C:=C0/(2*b)+1
  refine ⟨C,by dsimp [C,C0,V];positivity,?_⟩
  intro S T north c hS hT hAL hAR hrx hc hc' htw hM R' Dref f m W
  obtain ⟨s,hs,Hs⟩:=H0 S T north c hS hT hAL hAR hrx hc hc' htw hM
  obtain ⟨hSmooth,hReg,hT⟩:=H1 S T north c m hrx hc hc' htw hM
  let U:=upperHalfAnnulusRange (s-b) (s+b)
  let K:=ball (0:E₂) (2*R)∩{z:E₂|0<z 1}
  let G:=nativeOpenAxisMatchedCurrent S T north c m
  let ρ:=nativeOpenAxisMatchedDensity S north c m
  let a:=nativeOpenAxisMatchedLogLapse S north c m
  let p:=nativeOpenAxisChart S north c
  let v:=fun z=>‖planarGradient a z‖
  let Traw:=targetTwistEnergy S.μ (actualTargetBackground S T)∘p
  let e:=fun z=>Real.sqrt (Traw z)
  change s∈Icc (5*R/4) (7*R/4) at hs
  have hRA:R≤s-b:=by linarith [hs.1]
  have hBR:s+b≤2*R:=by linarith [hs.2]
  have hA:0<s-b:=hR.trans_le hRA
  have hAB:s-b<s+b:=by linarith
  have hSub:U⊆ball (0:E₂) (2*R):=fun _ hz=>ball_subset_ball hBR hz.1.1
  have hKsub:U⊆K:=fun z hz=>⟨hSub hz,hz.2⟩
  have hU:MeasurableSet U:=(measurableSet_ball.diff measurableSet_closedBall).inter
    (measurableSet_lt measurable_const (EuclideanSpace.proj (𝕜:=ℝ) 1).continuous.measurable)
  have hUFin:volume U≠⊤:=((measure_mono hSub).trans_lt measure_ball_lt_top).ne
  have hV:volume.real U≤V:=measureReal_mono hSub (measure_ball_lt_top.ne)
  have hv:∀z,0≤v z:=fun _=>norm_nonneg _
  have he:∀z,0≤e z:=fun _=>Real.sqrt_nonneg _
  have hT0(z:E₂):0≤Traw z:=by
    change 0≤targetTwistEnergy S.μ (actualTargetBackground S T) (p z)
    rw [targetTwistEnergy_eq_sum_B]
    exact Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hT2:∀z,e z^2=Traw z:=fun z=>Real.sq_sqrt (hT0 z)
  change IntegrableOn (fun z=>v z^2) K∧_≤N at hReg
  change IntegrableOn Traw K∧_≤N at hT
  have h2:IntegrableOn (fun z=>v z^2) U∧(∫z in U,v z^2)≤N:=
    ⟨hReg.1.mono_set hKsub,(setIntegral_mono_set hReg.1 (Eventually.of_forall fun _=>sq_nonneg _)
      hKsub.eventuallySubset).trans hReg.2⟩
  have h3:IntegrableOn (fun z=>e z^2) U∧(∫z in U,e z^2)≤N:=by
    simp_rw [hT2]
    exact ⟨hT.1.mono_set hKsub,(setIntegral_mono_set hT.1 (Eventually.of_forall hT0)
      hKsub.eventuallySubset).trans hT.2⟩
  obtain ⟨vi,vn⟩:=range_nonneg_L1_of_square hUFin hv h2.1
  obtain ⟨ei,en⟩:=range_nonneg_L1_of_square hUFin he h3.1
  let L:=Real.sqrt N*Real.sqrt V
  have vB:(∫z in U,v z)≤L:=vn.trans (mul_le_mul (Real.sqrt_le_sqrt h2.2) (Real.sqrt_le_sqrt hV)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have eB:(∫z in U,e z)≤L:=en.trans (mul_le_mul (Real.sqrt_le_sqrt h3.2) (Real.sqrt_le_sqrt hV)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  change ContDiffOn ℝ ∞ G (ball 0 (3*R)) at hSmooth
  have hGc:ContinuousOn G (closedBall 0 (2*R)):=
    hSmooth.continuousOn.mono (closedBall_subset_ball (by linarith))
  have hGi:IntegrableOn (fun z=>‖G z‖) U:=
    (hGc.norm.integrableOn_compact (isCompact_closedBall 0 _)).mono_set (hSub.trans ball_subset_closedBall)
  let H:=fun z=>D+2*D*(v z+B*e z)
  have hvi:IntegrableOn (fun z=>v z+B*e z) U:=vi.add (ei.const_mul B)
  let μ:Measure E₂:=volume.restrict U
  let :IsFiniteMeasure μ:=isFiniteMeasure_restrict.mpr hUFin
  have hDint:IntegrableOn (fun _:E₂=>D) U:=integrable_const _
  have Hi:IntegrableOn H U:=hDint.add (hvi.const_mul (2*D))
  have hGeom(z:E₂)(hz:z∈ball (0:E₂) (2*R))(hz1:0<z 1):
      p z∈Exterior∧p z∈relativeAxisCollar north δ:=by
    have hnorm:‖z‖<2*R:=mem_ball_zero_iff.mp hz
    have h0:=abs_lt.mp ((microscopic_coordinate_abs_le z 0).trans_lt hnorm)
    have h1:|z 1|<2*R:=(microscopic_coordinate_abs_le z 1).trans_lt hnorm
    have hdom:z∈nativeOpenAxisChartDomain S c δ:=by
      change 0<c+z 0∧c+z 0<S.μ*Real.pi∧|z 1|<δ
      dsimp [R] at h0 h1
      exact ⟨by linarith [hc,hr],by linarith [hc',hr],by linarith [hrδ,hr]⟩
    exact native_regular_chart_positive_geometry S north c hδπ hdom hz1
  have hpt:∀z∈U,‖G z‖≤H z:=by
    intro z hz
    obtain ⟨hx,hcoll⟩:=hGeom z (hSub hz) hz.2
    have hbnd:=nativeOpenAxisMatchedCurrent_norm_le S T north c m hx
    have hdens:=Hs z hz
    have hρ:ρ z≤D:=hdens.1
    have hρD:‖planarGradient ρ z‖≤D:=by
      rw [planarGradient_norm_fderiv]
      exact hdens.2
    change ‖G z‖≤‖planarGradient ρ z‖+2*ρ z*(v z+|nativeAxisNormalizedTwist S T north (p z)| * e z) at hbnd
    have hbb:=htw north (p z) hcoll
    have hfactor:0≤v z+|nativeAxisNormalizedTwist S T north (p z)| * e z:=
      add_nonneg (hv z) (mul_nonneg (abs_nonneg _) (he z))
    exact hbnd.trans (add_le_add hρD (mul_le_mul
      (mul_le_mul_of_nonneg_left hρ (by norm_num))
      (add_le_add (le_refl (v z)) (mul_le_mul_of_nonneg_right hbb (he z)))
      hfactor (by positivity)))
  have hMass:(∫z in U,‖G z‖)≤C0:=by
    apply (setIntegral_mono_on hGi Hi hU hpt).trans
    unfold H
    rw [integral_add hDint (hvi.const_mul (2*D)),integral_const_mul,integral_add vi (ei.const_mul B),
      integral_const_mul,integral_const,smul_eq_mul,measureReal_def,Measure.restrict_apply_univ]
    have hB':=add_le_add vB (mul_le_mul_of_nonneg_left eB hB)
    have hB'':=mul_le_mul_of_nonneg_left hB' (show 0≤2*D by positivity)
    have hM':=add_le_add (mul_le_mul_of_nonneg_right hV hD) hB''
    change _≤D*V+2*D*(1+B)*L
    exact hM'.trans_eq (by ring)
  have hC:0≤C0:=by dsimp [C0,V];positivity
  have hdiv:∀z∈ball (0:E₂) (s+b),0<z 1→TruthMines.Core.Topology.BrouwerDegree.divergence G z=0:=by
    intro z hz hz1
    exact nativeOpenAxisMatchedCurrent_divergence S T north c m (hGeom z (ball_subset_ball hBR hz) hz1).1
  have hsign:∀x∈Icc (-(s+b)) (s+b),0≤G (microscopicEuclidean (x,0)) 1:=by
    intro x hx
    exact (nativeOpenAxisMatchedCurrent_edge S T north c m B x
      (by dsimp [R] at hBR;linarith [hc,hx.1,hr])
      (by dsimp [R] at hBR;linarith [hc',hx.2,hr])).2.2.2.le
  have Hflux:=halfDisk_normal_flux_le_annular_range_mass hR hRA hA hAB hR hC G
    (hSmooth.mono (ball_subset_ball (by linarith))) hdiv hsign ⟨hGi,hMass⟩
  have hEq(x:ℝ)(hx:x∈Icc (-R) R):G (microscopicEuclidean (x,0)) 1=W x:=
    (nativeOpenAxisMatchedCurrent_edge S T north c m B x
      (by dsimp [R] at hx;linarith [hc,hx.1,hr])
      (by dsimp [R] at hx;linarith [hc',hx.2,hr])).2.2.1
  have hWi:IntegrableOn W (Icc (-R) R):=Hflux.1.congr_fun hEq measurableSet_Icc
  have hWb:(∫x in Icc (-R) R,W x)≤C0/(s+b-(s-b))+1:=by
    rw [←setIntegral_congr_fun measurableSet_Icc hEq]
    exact Hflux.2
  change IntegrableOn W (Icc (-R) R)∧(∫x in Icc (-R) R,W x)≤C
  refine ⟨hWi,?_⟩
  simpa only [C,show s+b-(s-b)=2*b by ring] using hWb

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
