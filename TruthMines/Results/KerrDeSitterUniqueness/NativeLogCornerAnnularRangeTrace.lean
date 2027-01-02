/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerAnnularTrace
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHalfAnnulusRangeFlux
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerAnnularTrace

/-! # Actual current flux on an arbitrary selected radial subrange -/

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

private theorem range_nonneg_L1_of_square {U:Set E₂}(hU:volume U≠⊤){f:E₂→ℝ}
    (hn:∀z,0≤f z)(hi2:IntegrableOn (fun z=>f z^2) U):
    IntegrableOn f U ∧ (∫z in U,f z)≤Real.sqrt (∫z in U,f z^2)*Real.sqrt (volume.real U):=by
  let μ:Measure E₂:=volume.restrict U
  let :IsFiniteMeasure μ:=isFiniteMeasure_restrict.mpr hU
  have hm:AEStronglyMeasurable f μ:=by
    have he:f=Real.sqrt∘(fun z=>f z^2):=funext fun z=>(Real.sqrt_sq (hn z)).symm
    rw [he]
    exact Real.continuous_sqrt.comp_aestronglyMeasurable hi2.aestronglyMeasurable
  have h2:MemLp f 2 μ:=(memLp_two_iff_integrable_sq hm).2 hi2
  have h1:MemLp (fun _:E₂=>(1:ℝ)) 2 μ:=memLp_const _
  have H:=integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (by simpa only [ENNReal.ofReal_ofNat] using h2)
    (by simpa only [ENNReal.ofReal_ofNat] using h1)
  simp only [Real.norm_eq_abs,abs_of_nonneg (hn _),abs_one,mul_one,Real.rpow_two,
    ←Real.sqrt_eq_rpow,one_pow,integral_const,smul_eq_mul,μ,measureReal_def,Measure.restrict_apply_univ] at H
  exact ⟨h2.integrable (by norm_num),by simpa only [mul_one,measureReal_def] using H⟩

/-- Literal range version of the current flux estimate. The actual uniform
density and gradient on the selected range, and unweighted moments, are
the explicit inputs; the whole original annulus need not be good. -/
theorem logCorner_conditional_annular_range_trace (S:Space)(T:GlobalTwist S)
    (left north upper:Bool){r0 R A B:ℝ}(hr:0<r0)(hrx:r0<S.μ*Real.pi)(hry:r0<Real.pi)
    (hR:0<R)(hRA:R≤A)(hAB:A<B)(hBR:B≤2*R)(hRθ:2*R<Real.pi/2)
    (m t:ℝ)(ht:2*R≤t){Btw D N:ℝ}(hBtw:0≤Btw)(hD:0≤D)(_hN:0≤N)
    (hSmooth:ContDiffOn ℝ ∞ (logCornerHalfDiskCurrent S T left north upper r0 m t) (ball 0 (3*R)))
    (hb:∀z∈upperHalfAnnulusRange A B,|logCornerB S T left north r0 (logCornerCurrentChart upper t z)|≤Btw)
    (hρ:∀z∈upperHalfAnnulusRange A B,logCornerMatchedR S T left north r0 m (logCornerCurrentChart upper t z)≤D)
    (hρD:∀z∈upperHalfAnnulusRange A B,
      currentNorm (fun i=>orbD i (logCornerMatchedR S T left north r0 m)) (logCornerCurrentChart upper t z)≤D)
    (h2:let f:=if upper then logCornerMatchedP S T left north r0 m else logCornerMatchedA S left north r0 m
      let g:=fun z=>currentNorm (fun i=>orbD i f) (logCornerCurrentChart upper t z)^2
      IntegrableOn g (upperHalfAnnulusRange A B)∧(∫z in upperHalfAnnulusRange A B,g z)≤N)
    (hT:let g:=fun z=>logCornerTwistSource S T left north r0 (logCornerCurrentChart upper t z)
      IntegrableOn g (upperHalfAnnulusRange A B)∧(∫z in upperHalfAnnulusRange A B,g z)≤N):
    let W:=fun x:ℝ=>Real.exp (cornerRetainedOrbitW S T left north upper r0 Btw (t+x,cornerNormalOffset upper)-m)
    let V:=volume.real (ball (0:E₂) (2*R))
    let C:=D*V+2*D*(1+Btw)*(Real.sqrt N*Real.sqrt V)
    IntegrableOn W (Ioo (-R) R)∧(∫x in Ioo (-R) R,W x)≤C/(B-A)+1:=by
  let U:=upperHalfAnnulusRange A B
  let G:=logCornerHalfDiskCurrent S T left north upper r0 m t
  let p:=logCornerCurrentChart upper t
  let f:=if upper then logCornerMatchedP S T left north r0 m else logCornerMatchedA S left north r0 m
  let v:=fun z=>currentNorm (fun i=>orbD i f) (p z)
  let e:=fun z=>Real.sqrt (logCornerTwistSource S T left north r0 (p z))
  let V:=volume.real (ball (0:E₂) (2*R))
  let C:=D*V+2*D*(1+Btw)*(Real.sqrt N*Real.sqrt V)
  have hA:0<A:=hR.trans_le hRA
  have hU:MeasurableSet U:= (measurableSet_ball.diff measurableSet_closedBall).inter
    (measurableSet_lt measurable_const (EuclideanSpace.proj (𝕜:=ℝ) 1).continuous.measurable)
  have hSub:U⊆ball (0:E₂) (2*R):=fun _ hz=>ball_subset_ball hBR hz.1.1
  have hUFin:volume U≠⊤:=((measure_mono hSub).trans_lt measure_ball_lt_top).ne
  have hV:volume.real U≤V:=measureReal_mono hSub (measure_ball_lt_top.ne)
  have hv:∀z,0≤v z:=fun _=>norm_nonneg _
  have he:∀z,0≤e z:=fun _=>Real.sqrt_nonneg _
  have hT2:∀z,e z^2=logCornerTwistSource S T left north r0 (p z):=
    fun z=>Real.sq_sqrt (logCornerTwistSource_nonneg S T left north r0 (p z))
  change IntegrableOn (fun z=>v z^2) U∧_≤N at h2
  have h3:IntegrableOn (fun z=>e z^2) U∧(∫z in U,e z^2)≤N:=by
    simp_rw [hT2];exact hT
  obtain ⟨vi,vn⟩:=range_nonneg_L1_of_square hUFin hv h2.1
  obtain ⟨ei,en⟩:=range_nonneg_L1_of_square hUFin he h3.1
  let L:=Real.sqrt N*Real.sqrt V
  have vB:(∫z in U,v z)≤L:=vn.trans (mul_le_mul (Real.sqrt_le_sqrt h2.2) (Real.sqrt_le_sqrt hV)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have eB:(∫z in U,e z)≤L:=en.trans (mul_le_mul (Real.sqrt_le_sqrt h3.2) (Real.sqrt_le_sqrt hV)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hGc:ContinuousOn G (closedBall 0 (2*R)):=
    hSmooth.continuousOn.mono (closedBall_subset_ball (by linarith))
  have hGi:IntegrableOn (fun z=>‖G z‖) U:=
    (hGc.norm.integrableOn_compact (isCompact_closedBall 0 _)).mono_set (hSub.trans ball_subset_closedBall)
  let H:=fun z=>D+2*D*(v z+Btw*e z)
  have hvi:IntegrableOn (fun z=>v z+Btw*e z) U:=vi.add (ei.const_mul Btw)
  let μ:Measure E₂:=volume.restrict U
  let :IsFiniteMeasure μ:=isFiniteMeasure_restrict.mpr hUFin
  have hDint:IntegrableOn (fun _:E₂=>D) U:=integrable_const _
  have Hi:IntegrableOn H U:=hDint.add (hvi.const_mul (2*D))
  have hptr:∀z∈U,logCornerMap S.μ left north r0 (p z)∈Exterior:=by
    intro z hz
    exact cornerCurrentChart_interior S left north upper hr hrx hry ht hRθ ⟨hSub hz,hz.2⟩
  have hpt:∀z∈U,‖G z‖≤H z:=by
    intro z hz
    have hbnd:=logCornerHalfDiskCurrent_norm_le S T left north upper hr m t (hptr z hz) (hb z hz)
    change ‖G z‖≤currentNorm (fun i=>orbD i (logCornerMatchedR S T left north r0 m)) (p z)+
      2*logCornerMatchedR S T left north r0 m (p z)*(v z+Btw*e z) at hbnd
    exact hbnd.trans (add_le_add (hρD z hz) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hρ z hz) (show (0:ℝ)≤2 by norm_num))
      (add_nonneg (hv z) (mul_nonneg hBtw (he z)))))
  have hM:(∫z in U,‖G z‖)≤C:=by
    apply (setIntegral_mono_on hGi Hi hU hpt).trans
    unfold H
    rw [integral_add hDint (hvi.const_mul (2*D)),integral_const_mul,integral_add vi (ei.const_mul Btw),
      integral_const_mul,integral_const,smul_eq_mul,measureReal_def,Measure.restrict_apply_univ]
    have hB' := add_le_add vB (mul_le_mul_of_nonneg_left eB hBtw)
    have hB'' := mul_le_mul_of_nonneg_left hB' (show 0≤2*D by positivity)
    have hM' := add_le_add (mul_le_mul_of_nonneg_right hV hD) hB''
    change _≤D*V+2*D*(1+Btw)*L
    exact hM'.trans_eq (by ring)
  have hC:0≤C:=by dsimp [C,V];positivity
  have hdiv:∀z∈ball (0:E₂) B,0<z 1→TruthMines.Core.Topology.BrouwerDegree.divergence G z=0:=by
    intro z hz hz1
    exact logCornerHalfDiskCurrent_divergence S T left north upper r0 m t
      (cornerCurrentChart_interior S left north upper hr hrx hry ht hRθ ⟨ball_subset_ball hBR hz,hz1⟩)
  have hsign:∀x∈Icc (-B) B,0≤G (microscopicEuclidean (x,0)) 1:=by
    intro x hx
    exact (logCornerHalfDiskCurrent_edge S T left north upper hr hrx hry m t x (by linarith [hx.1])).2.2.le
  have Hflux:=halfDisk_normal_flux_le_annular_range_mass hR hRA hA hAB hR hC G
    (hSmooth.mono (ball_subset_ball (by linarith))) hdiv hsign ⟨hGi,hM⟩
  let W:=fun x:ℝ=>Real.exp (cornerRetainedOrbitW S T left north upper r0 Btw (t+x,cornerNormalOffset upper)-m)
  have hEq(x:ℝ)(hx:x∈Icc (-R) R):G (microscopicEuclidean (x,0)) 1=W x:=
    logCornerHalfDiskCurrent_edge_exp_eq S T left north upper hr hrx hry Btw m t x (by linarith [hx.1])
  have hWi:IntegrableOn W (Icc (-R) R):=Hflux.1.congr_fun hEq measurableSet_Icc
  have hWb:(∫x in Icc (-R) R,W x)≤C/(B-A)+1:=by
    rw [←setIntegral_congr_fun measurableSet_Icc hEq]
    exact Hflux.2
  have hsub:Ioo (-R) R⊆Icc (-R) R:=fun _ hx=>⟨hx.1.le,hx.2.le⟩
  exact ⟨hWi.mono_set hsub,(setIntegral_mono_set hWi (Eventually.of_forall fun _=>Real.exp_nonneg _)
    (Eventually.of_forall hsub)).trans hWb⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
