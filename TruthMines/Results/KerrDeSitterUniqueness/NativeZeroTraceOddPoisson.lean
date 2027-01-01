/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticRegularEdgeWeak
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerScalarProductGeometry
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskEvenStripGeometry
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticRegularEdgeWeak
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerAngularCutoff
import all TruthMines.Results.KerrDeSitterUniqueness.LocalDiskCommonGradientWeakLimit
import Mathlib.Tactic

/-! # Weak odd Poisson reflection with a true zero L¹ trace

The trace is stipulated in ordinary line integrals. Its Fubini
consequence controls the two derivatives of a one-sided cutoff when
testing against functions vanishing on the edge. This proves the
distributional odd reflection, without a boundary continuity premise.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff Laplacian BigOperators
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Results.KerrDeSitterUniqueness.NativeStrip
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- Ordinary zero trace approached from positive normal heights. -/
def ZeroLineL1Trace (r:ℝ)(u:E₂→ℝ):Prop:=
  ∀a b:ℝ,a≤b→∀ε>0,∃δ>0,δ≤r∧∀d∈Ioo 0 δ,
    (∫s in Icc a b,|u (cornerProductChart 0 (s,d))|)≤ε

/-- The actual integrated trace controls the mass of a thin rectangle. -/
theorem zeroLineL1Trace_thin_mass {r:ℝ}{u:E₂→ℝ}(_hr:0<r)
    (ht:ZeroLineL1Trace r u)
    {a b:ℝ}(hab:a≤b)(hi:IntegrableOn u (cornerPackedRect a b 0 r))
    {ε:ℝ}(hε:0<ε):
    ∃δ>0,δ≤r∧∀d∈Ioo 0 δ,
      (∫z in cornerPackedRect a b 0 d,|u z|)≤d*ε:=by
  obtain ⟨δ,hδ,hδr,H⟩:=ht a b hab ε hε
  refine ⟨δ,hδ,hδr,?_⟩
  intro d hd
  let G:=fun p:OrbitPlane=>|u (cornerProductChart 0 p)|
  let A:=Icc a b
  let B:=Icc (0:ℝ) d
  have hsub:cornerPackedRect a b 0 d⊆cornerPackedRect a b 0 r:=
    fun z hz=>⟨hz.1,hz.2.1,hz.2.2.trans (hd.2.le.trans hδr)⟩
  have hA:IntegrableOn (fun z=>|u z|) (cornerPackedRect a b 0 r):=hi.abs
  have hI:=hA.mono_set hsub
  have hP:IntegrableOn G (A×ˢB):=by
    have J:IntegrableOn (fun z=>|u z|) (cornerPackedRect a b 0 (0+d)):=by simpa only [zero_add] using hI
    exact (cornerPackedRect_integrableOn _ a b 0 d).1 J
  have hG:Integrable G ((volume.restrict A).prod (volume.restrict B)):=by
    rw [Measure.prod_restrict,←Measure.volume_eq_prod]
    exact hP
  have E:(∫z in cornerPackedRect a b 0 d,|u z|)=∫y in B,∫x in A,G (x,y):=by
    have J:=cornerPackedRect_integral (fun z=>|u z|) a b 0 d
    rw [zero_add] at J
    rw [J]
    change (∫p in A×ˢB,G p)=_
    rw [Measure.volume_eq_prod,←Measure.prod_restrict]
    exact integral_prod_symm _ hG
  have hBeq:(volume:Measure ℝ).restrict B=volume.restrict (Ioo 0 d):=
    Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
  rw [E]
  change (∫y, (∫x in A,G (x,y)) ∂volume.restrict B)≤_
  rw [hBeq]
  have hOuter:IntegrableOn (fun y=>∫x in A,G (x,y)) (Ioo 0 d):=by
    change Integrable (fun y=>∫x in A,G (x,y)) (volume.restrict (Ioo 0 d))
    rw [←hBeq]
    exact hG.integral_prod_right
  calc
    _≤∫_ in Ioo (0:ℝ) d,ε:=setIntegral_mono_on hOuter (integrableOn_const (hs:=measure_Ioo_lt_top.ne))
      measurableSet_Ioo (fun y hy=>H y ⟨hy.1,hy.2.trans hd.2⟩)
    _=d*ε:=by rw [setIntegral_const,Measure.real_def,Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal hd.1.le];rfl

private theorem normal_partial (k:ℝ→ℝ)(hk:ContDiff ℝ ∞ k)(i:Fin 2)(z:E₂):
    partialDeriv i (fun w:E₂=>k (w 1)) z=if i=1 then deriv k (z 1) else 0:=by
  let P:E₂→L[ℝ]ℝ:=EuclideanSpace.proj (1:Fin 2)
  change fderiv ℝ (k∘P) z (stdBasis i)=_
  rw [fderiv_comp z (hk.differentiable (by simp) (P z)) P.differentiableAt,P.fderiv]
  have H:P (stdBasis i)=if i=1 then 1 else 0:=by
    simp [P,stdBasis,PiLp.single_apply,eq_comm]
  rw [ContinuousLinearMap.comp_apply,H]
  split
  · rfl
  · exact map_zero _

private theorem normal_comp_smooth (k:ℝ→ℝ)(hk:ContDiff ℝ ∞ k):
    ContDiff ℝ ∞ (fun z:E₂=>k (z 1)):=
  hk.comp (EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).contDiff

private theorem edgeTest_lap {ψ:E₂→ℝ}(hs:ContDiff ℝ ∞ ψ)(n:ℕ)(z:E₂):
    Δ (edgeTest n ψ) z=cornerEdgeCutoff n (z 1)*Δ ψ z+
      2*deriv (cornerEdgeCutoff n) (z 1)*partialDeriv 1 ψ z+
        deriv (deriv (cornerEdgeCutoff n)) (z 1)*ψ z:=by
  let k:=cornerEdgeCutoff n
  have hk:=cornerEdgeCutoff_smooth n
  have hk':ContDiff ℝ ∞ (deriv k):=(contDiff_infty_iff_deriv.mp hk).2
  have h0:partialDeriv 0 (edgeTest n ψ)=fun w=>k (w 1)*partialDeriv 0 ψ w:=by
    funext w;rw [edgeTest_partial hs n 0 w];simp [k]
  have h1:partialDeriv 1 (edgeTest n ψ)=fun w=>k (w 1)*partialDeriv 1 ψ w+deriv k (w 1)*ψ w:=by
    funext w;rw [edgeTest_partial hs n 1 w];simp [k]
  have D(i:Fin 2):ContDiff ℝ ∞ (partialDeriv i ψ):=partialDeriv_smooth hs i
  have A:=normal_comp_smooth k hk
  have B:=normal_comp_smooth (deriv k) hk'
  rw [euclidean_laplacian_eq_partial_sum (edgeTest_smooth n hs).contDiffAt,
    euclidean_laplacian_eq_partial_sum hs.contDiffAt,Fin.sum_univ_two,Fin.sum_univ_two,h0,h1]
  rw [partialDeriv_mul (A.differentiable (by simp) z) ((D 0).differentiable (by simp) z),
    partialDeriv_add ((A.mul (D 1)).differentiable (by simp) z) ((B.mul hs).differentiable (by simp) z),
    partialDeriv_mul (A.differentiable (by simp) z) ((D 1).differentiable (by simp) z),
    partialDeriv_mul (B.differentiable (by simp) z) (hs.differentiable (by simp) z)]
  rw [normal_partial k hk 0 z,normal_partial k hk 1 z,normal_partial (deriv k) hk' 1 z]
  dsimp [k]
  ring

private theorem transition_second_zero {x:ℝ}(hx:x∉Icc (0:ℝ) 1):
    deriv (deriv Real.smoothTransition) x=0:=by
  have H:∀ᶠ y in 𝓝 x,y∉Icc (0:ℝ) 1:=isClosed_Icc.isOpen_compl.mem_nhds hx
  have h:deriv Real.smoothTransition=ᶠ[𝓝 x] (fun _=>0):=
    H.mono fun _ hy=>smoothTransition_deriv_zero_outside hy
  rw [h.deriv_eq,deriv_const]

private theorem cutoff_second (n:ℕ)(d:ℝ):
    deriv (deriv (cornerEdgeCutoff n)) d=(cornerAngularScale n)^2*
      deriv (deriv Real.smoothTransition) (cornerAngularScale n*d-1):=by
  let k:=cornerAngularScale n
  have e:deriv (cornerEdgeCutoff n)=fun x=>k*deriv Real.smoothTransition (k*x-1):=
    funext (cornerEdgeCutoff_deriv n)
  have h:HasDerivAt (fun x:ℝ=>k*x-1) k d:=by simpa using ((hasDerivAt_id d).const_mul k).sub_const (1:ℝ)
  have hs:ContDiff ℝ ∞ (deriv Real.smoothTransition):=(contDiff_infty_iff_deriv.mp (Real.smoothTransition.contDiff:ContDiff ℝ ∞ Real.smoothTransition)).2
  have H:=(((hs.differentiable (by simp) (k*d-1)).hasDerivAt.comp d h).const_mul k).deriv
  rw [e]
  change deriv (fun y=>k*(deriv Real.smoothTransition∘fun x=>k*x-1) y) d=_
  rw [H]
  change k*(deriv (deriv Real.smoothTransition) (k*d-1)*k)=_
  ring

private theorem cutoff_derivatives_bound:
    ∃M≥0,∀n:ℕ,∀d:ℝ,
      |deriv (cornerEdgeCutoff n) d|≤cornerAngularScale n*M∧
      |deriv (deriv (cornerEdgeCutoff n)) d|≤(cornerAngularScale n)^2*M∧
      (2/cornerAngularScale n<d→deriv (cornerEdgeCutoff n) d=0∧
        deriv (deriv (cornerEdgeCutoff n)) d=0):=by
  obtain ⟨M,hM,H⟩:=exists_bound_deriv_smoothTransition
  have hs:ContDiff ℝ ∞ (deriv Real.smoothTransition):=(contDiff_infty_iff_deriv.mp (Real.smoothTransition.contDiff:ContDiff ℝ ∞ Real.smoothTransition)).2
  obtain ⟨L,HL⟩:=
    (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn (hs.continuous_deriv (by simp)).continuousOn
  let N:=M+|L|
  have hN:0≤N:=by dsimp [N];positivity
  refine ⟨N,hN,?_⟩
  intro n d
  let k:=cornerAngularScale n
  have hk:0<k:=cornerAngularScale_pos n
  rw [cornerEdgeCutoff_deriv,cutoff_second]
  refine ⟨?_,?_,?_⟩
  · rw [abs_mul,abs_of_pos hk]
    exact mul_le_mul_of_nonneg_left ((H _).trans (by dsimp [N];linarith [abs_nonneg L])) hk.le
  · rw [abs_mul,abs_of_nonneg (sq_nonneg k)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg k)
    by_cases h:k*d-1∈Icc (0:ℝ) 1
    · exact (show |deriv (deriv Real.smoothTransition) (k*d-1)|≤L by
          simpa only [Real.norm_eq_abs] using HL _ h).trans (by dsimp [N];linarith [le_abs_self L])
    · rw [transition_second_zero h,abs_zero];exact hN
  · intro hd
    have hn:k*d-1∉Icc (0:ℝ) 1:=by
      intro h
      have J:2<d*k:=(div_lt_iff₀ hk).mp hd
      linarith [h.2,mul_comm k d]
    rw [smoothTransition_deriv_zero_outside hn,transition_second_zero hn,mul_zero,mul_zero]
    exact ⟨rfl,rfl⟩

private theorem zero_test_linear_bound {r:ℝ}{ψ:E₂→ℝ}
    (hψ:IsSmoothTestOn (nativeCornerStrip (-r) r) ψ)(h0:∀z:E₂,z 1=0→ψ z=0):
    ∃C≥0,(∀z:E₂,|partialDeriv 1 ψ z|≤C)∧∀z:E₂,0≤z 1→|ψ z|≤C*z 1:=by
  obtain ⟨M,hM⟩:=hψ.2.1.exists_bound_of_continuousOn (hψ.continuous_partialDeriv 1).continuousOn
  let C:=|M|
  have HC(z:E₂):|partialDeriv 1 ψ z|≤C:=by
    by_cases hz:z∈tsupport ψ
    · exact (show |partialDeriv 1 ψ z|≤M by simpa only [Real.norm_eq_abs] using hM z hz).trans (le_abs_self _)
    · rw [image_eq_zero_of_notMem_tsupport (fun h=>hz (IsSmoothTestOn.tsupport_partialDeriv_subset_tsupport ψ 1 h)),abs_zero]
      exact abs_nonneg _
  refine ⟨C,abs_nonneg _,HC,?_⟩
  intro z hz
  let f:=ψ∘cornerProductChart 0
  have hf:ContDiff ℝ ∞ f:=hψ.1.comp (cornerProductChart_smooth 0)
  let g:=fun d:ℝ=>f (z 0,d)
  have hD(d:ℝ):HasDerivAt g (partialDeriv 1 ψ (cornerProductChart 0 (z 0,d))) d:=by
    have H:=sliceY_hasDeriv hf (z 0) d
    rw [cornerProductChart_orbD 0 (hψ.1.differentiable (by simp) _) 1] at H
    exact H
  have J:‖g (z 1)-g 0‖≤C*‖z 1-0‖:=
    (convex_Icc (0:ℝ) (z 1)).norm_image_sub_le_of_norm_deriv_le
      (fun d _=>(hD d).differentiableAt)
      (fun d _=>by rw [(hD d).deriv,Real.norm_eq_abs];exact HC _)
      ⟨le_rfl,hz⟩ ⟨hz,le_rfl⟩
  have e:cornerProductChart 0 (z 0,z 1)=z:=by
    ext i
    fin_cases i
    · exact (cornerProductChart_coords 0 _).1
    · change (cornerProductChart 0 (z 0,z 1)) 1=z 1
      rw [(cornerProductChart_coords 0 _).2,zero_add]
  have e0:ψ (cornerProductChart 0 (z 0,0))=0:=h0 _ (by rw [(cornerProductChart_coords 0 _).2,zero_add])
  simpa only [g,f,Function.comp_apply,e,e0,sub_zero,Real.norm_eq_abs,abs_of_nonneg hz] using J

private theorem half_test_pair_integrable {r:ℝ}{u w:E₂→ℝ}
    (hi:∀a b:ℝ,a≤b→IntegrableOn u (cornerPackedRect a b 0 r))
    (hw:Continuous w)(hK:HasCompactSupport w):
    Integrable (fun z=>(nativeCornerStrip 0 r).indicator u z*w z):=by
  let U:=nativeCornerStrip 0 r
  let K:=U∩tsupport w
  have hU:IsOpen U:=nativeCornerStrip_open _ _
  have hk:MeasurableSet K:=hU.measurableSet.inter isClosed_closure.measurableSet
  obtain ⟨L,hL⟩:=hK.exists_bound_of_continuousOn
    (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).continuous.continuousOn
  let M:=|L|+1
  have hM:0≤M:=by dsimp [M];positivity
  have hsub:K⊆cornerPackedRect (-M) M 0 r:=by
    intro z hz
    have hZ:=hL z hz.2
    change ‖z 0‖≤L at hZ
    have hX:|z 0|≤M:=(show |z 0|≤L by simpa only [Real.norm_eq_abs] using hZ).trans (by dsimp [M];linarith [le_abs_self L])
    exact ⟨abs_le.mp hX,⟨hz.1.1.le,hz.1.2.le⟩⟩
  have hu:IntegrableOn u K:=(hi (-M) M (by linarith)).mono_set hsub
  have hW:IntegrableOn (fun z=>u z*w z) K:=
    by
      change Integrable (u*w) (volume.restrict K)
      rw [mul_comm]
      exact hu.mul_of_top_right (hw.memLp_top_of_hasCompactSupport hK (volume.restrict K))
  have e:K.indicator (fun z=>u z*w z)=fun z=>U.indicator u z*w z:=by
    funext z
    by_cases hz:z∈K
    · rw [indicator_of_mem hz,indicator_of_mem hz.1]
    · rw [indicator_of_notMem hz]
      by_cases h:z∈U
      · rw [indicator_of_mem h,image_eq_zero_of_notMem_tsupport (fun hz'=>hz ⟨h,hz'⟩),mul_zero]
      · rw [indicator_of_notMem h,zero_mul]
  rw [←e]
  exact (integrable_indicator_iff hk).2 hW

private theorem cutoff_pair_tends {r:ℝ}{A:E₂→ℝ}(hi:Integrable A)
    (hz:∀z∉nativeCornerStrip 0 r,A z=0):
    Tendsto (fun n=>∫z,cornerEdgeCutoff n (z 1)*A z) atTop (𝓝 (∫z,A z)):=by
  apply tendsto_integral_of_dominated_convergence (fun z=>‖A z‖)
  · intro n
    exact (normal_comp_smooth _ (cornerEdgeCutoff_smooth n)).continuous.measurable.aestronglyMeasurable.mul hi.aestronglyMeasurable
  · exact hi.norm
  · intro n
    filter_upwards with z
    rw [norm_mul,Real.norm_eq_abs,show cornerEdgeCutoff n (z 1)=Real.smoothTransition (cornerAngularScale n*z 1-1) from rfl,
      abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
  · filter_upwards with z
    by_cases h:z∈nativeCornerStrip 0 r
    · apply tendsto_const_nhds.congr'
      filter_upwards [cornerEdgeCutoff_eventually h.1] with n hn
      rw [hn.1,one_mul]
    · simp [hz z h]

private theorem cutoff_pair_integrable {A:E₂→ℝ}(hi:Integrable A)(n:ℕ):
    Integrable (fun z=>cornerEdgeCutoff n (z 1)*A z):=by
  apply hi.norm.mono' ((normal_comp_smooth _ (cornerEdgeCutoff_smooth n)).continuous.measurable.aestronglyMeasurable.mul hi.aestronglyMeasurable)
  filter_upwards with z
  change ‖cornerEdgeCutoff n (z 1)*A z‖≤‖A z‖
  rw [norm_mul,Real.norm_eq_abs,show cornerEdgeCutoff n (z 1)=Real.smoothTransition (cornerAngularScale n*z 1-1) from rfl,
    abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)

/-- The zero ordinary trace justifies testing the true half-strip
Poisson equation against compact tests which vanish on the edge. -/
theorem zeroLineL1Trace_half_poisson {r:ℝ}(hr:0<r){u F ψ:E₂→ℝ}
    (hu:ContDiffOn ℝ ∞ u (nativeCornerStrip 0 r))
    (hP:∀z∈nativeCornerStrip 0 r,Δ u z=F z)
    (hi:∀a b:ℝ,a≤b→IntegrableOn u (cornerPackedRect a b 0 r))
    (hFi:∀a b:ℝ,a≤b→IntegrableOn F (cornerPackedRect a b 0 r))
    (ht:ZeroLineL1Trace r u)
    (hψ:IsSmoothTestOn (nativeCornerStrip (-r) r) ψ)
    (h0:∀z:E₂,z 1=0→ψ z=0):
    let U:=nativeCornerStrip 0 r
    (∫z,U.indicator u z*Δ ψ z)=∫z,U.indicator F z*ψ z:=by
  let U:=nativeCornerStrip 0 r
  let uP:=U.indicator u
  let FP:=U.indicator F
  let A:=fun z=>uP z*Δ ψ z
  let B:=fun z=>FP z*ψ z
  let W (n:ℕ)(z:E₂):ℝ:=2*deriv (cornerEdgeCutoff n) (z 1)*partialDeriv 1 ψ z+
      deriv (deriv (cornerEdgeCutoff n)) (z 1)*ψ z
  let E (n:ℕ)(z:E₂):ℝ:=uP z*W n z
  have hU:IsOpen U:=nativeCornerStrip_open _ _
  have hAi:Integrable A:=half_test_pair_integrable hi (weakSchauder_laplacian_continuous (hψ.1.of_le (by simp)))
    (weakSchauder_laplacian_compact hψ.2.1)
  have hBi:Integrable B:=half_test_pair_integrable hFi hψ.continuous hψ.2.1
  have hWc(n:ℕ):Continuous (W n):=by
    have hk:=cornerEdgeCutoff_smooth n
    have hk':ContDiff ℝ ∞ (deriv (cornerEdgeCutoff n)):=(contDiff_infty_iff_deriv.mp hk).2
    have hk'':ContDiff ℝ ∞ (deriv (deriv (cornerEdgeCutoff n))):=(contDiff_infty_iff_deriv.mp hk').2
    exact ((continuous_const.mul (normal_comp_smooth _ hk').continuous).mul
      (hψ.continuous_partialDeriv 1)).add ((normal_comp_smooth _ hk'').continuous.mul hψ.continuous)
  have hWz(n:ℕ)(z:E₂)(hz:z∉tsupport ψ):W n z=0:=by
    unfold W
    rw [image_eq_zero_of_notMem_tsupport hz,image_eq_zero_of_notMem_tsupport
      (fun h=>hz (IsSmoothTestOn.tsupport_partialDeriv_subset_tsupport ψ 1 h)),mul_zero,mul_zero,add_zero]
  have hWk(n:ℕ):HasCompactSupport (W n):=by
    apply hψ.2.1.of_isClosed_subset isClosed_closure
    apply closure_minimal
    · intro z hz
      by_contra h
      exact hz (hWz n z h)
    · exact isClosed_closure
  have hEi(n:ℕ):Integrable (E n):=half_test_pair_integrable hi (hWc n) (hWk n)
  obtain ⟨C,hC,Cder,Cval⟩:=zero_test_linear_bound hψ h0
  obtain ⟨M,hM,HD⟩:=cutoff_derivatives_bound
  let D:=4*M*C
  have hD:0≤D:=by dsimp [D];positivity
  obtain ⟨L,hL⟩:=hψ.2.1.exists_bound_of_continuousOn
    (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).continuous.continuousOn
  let T:=|L|+1
  have hT:0≤T:=by dsimp [T];positivity
  have hTbound(z:E₂)(hz:z∈tsupport ψ):z 0∈Icc (-T) T:=by
    apply abs_le.mp
    have hZ:=hL z hz
    change ‖z 0‖≤L at hZ
    exact (show |z 0|≤L by simpa only [Real.norm_eq_abs] using hZ).trans (by dsimp [T];linarith [le_abs_self L])
  have hErrorBound(n:ℕ)(hn:2/cornerAngularScale n≤r):
      ‖∫z,E n z‖≤cornerAngularScale n*D*(∫z in cornerPackedRect (-T) T 0 (2/cornerAngularScale n),|u z|):=by
    let k:=cornerAngularScale n
    let K:=cornerPackedRect (-T) T 0 (2/k)
    have hk:0<k:=cornerAngularScale_pos n
    have hK:MeasurableSet K:=(cornerPackedRect_compact ..).measurableSet
    have hsub:K⊆cornerPackedRect (-T) T 0 r:=fun z hz=>⟨hz.1,hz.2.1,hz.2.2.trans hn⟩
    have hI:IntegrableOn (fun z=>|u z|) K:=((hi (-T) T (by linarith)).mono_set hsub).abs
    have hJ:Integrable (fun z=>k*D*K.indicator (fun z=>|u z|) z):=
      ((integrable_indicator_iff hK).2 hI).const_mul _
    have hpoint(z:E₂):|E n z|≤k*D*K.indicator (fun z=>|u z|) z:=by
      by_cases hz:z∈U
      · by_cases ht':z∈tsupport ψ
        · by_cases hd:z 1≤2/k
          · have hmem:z∈K:=⟨hTbound z ht',hz.1.le,hd⟩
            have H:=HD n (z 1)
            have H1:|2*deriv (cornerEdgeCutoff n) (z 1)*partialDeriv 1 ψ z|≤2*(k*M)*C:=by
              rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
              exact mul_le_mul (mul_le_mul_of_nonneg_left H.1 (by norm_num)) (Cder z) (abs_nonneg _) (by positivity)
            have H2:|deriv (deriv (cornerEdgeCutoff n)) (z 1)*ψ z|≤(k^2*M)*(C*(2/k)):=by
              rw [abs_mul]
              exact mul_le_mul H.2.1 ((Cval z hz.1.le).trans (mul_le_mul_of_nonneg_left hd hC)) (abs_nonneg _) (by positivity)
            have hW:|W n z|≤k*D:=by
              calc
                _≤|2*deriv (cornerEdgeCutoff n) (z 1)*partialDeriv 1 ψ z|+
                  |deriv (deriv (cornerEdgeCutoff n)) (z 1)*ψ z|:=abs_add_le _ _
                _≤2*(k*M)*C+(k^2*M)*(C*(2/k)):=add_le_add H1 H2
                _=k*D:=by dsimp [D];field_simp [hk.ne'];ring
            change |U.indicator u z*W n z|≤_
            rw [indicator_of_mem hz,indicator_of_mem hmem,abs_mul,mul_comm (k*D)]
            exact mul_le_mul_of_nonneg_left hW (abs_nonneg _)
          · have H:deriv (cornerEdgeCutoff n) (z 1)=0∧deriv (deriv (cornerEdgeCutoff n)) (z 1)=0:=
              (HD n _).2.2 (lt_of_not_ge hd)
            have e:W n z=0:=by unfold W;rw [H.1,H.2];ring
            change |U.indicator u z*W n z|≤_
            rw [e,mul_zero,abs_zero]
            exact mul_nonneg (by positivity) (indicator_nonneg (fun _ _=>abs_nonneg _) _)
        · change |U.indicator u z*W n z|≤_
          rw [hWz n z ht',mul_zero,abs_zero]
          exact mul_nonneg (by positivity) (indicator_nonneg (fun _ _=>abs_nonneg _) _)
      · change |U.indicator u z*W n z|≤_
        rw [indicator_of_notMem hz,zero_mul,abs_zero]
        exact mul_nonneg (by positivity) (indicator_nonneg (fun _ _=>abs_nonneg _) _)
    calc
      _≤∫z,|E n z|:=by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (E n)
      _≤∫z,k*D*K.indicator (fun z=>|u z|) z:=integral_mono ((hEi n).abs) hJ hpoint
      _=_:=by rw [integral_const_mul,integral_indicator hK]
  have hElim:Tendsto (fun n=>∫z,E n z) atTop (𝓝 0):=by
    apply Metric.tendsto_atTop.2
    intro ε hε
    let ε':=ε/(2*D+1)
    have hp:0<ε':=by dsimp [ε'];positivity
    obtain ⟨δ,hδ,hδr,H⟩:=zeroLineL1Trace_thin_mass hr ht (a:= -T) (b:=T) (by linarith)
      (hi (-T) T (by linarith)) hp
    have he:∀ᶠ n in atTop,0<2/cornerAngularScale n∧2/cornerAngularScale n<δ:=by
      filter_upwards [cornerAngularScale_tendsto.eventually (eventually_gt_atTop (2/δ))] with n hn
      have hk:=cornerAngularScale_pos n
      exact ⟨div_pos (by norm_num) hk,(div_lt_iff₀ hk).mpr (by
        have J:2<cornerAngularScale n*δ:=by
          have J:2<cornerAngularScale n*δ:=(div_lt_iff₀ hδ).mp hn
          exact J
        linarith [mul_comm δ (cornerAngularScale n)])⟩
    obtain ⟨N,hN⟩:=eventually_atTop.1 he
    refine ⟨N,?_⟩
    intro n hn
    have Hn:=hN n hn
    have hbound:=hErrorBound n (Hn.2.le.trans hδr)
    have hmass:=H (2/cornerAngularScale n) Hn
    have hk:=cornerAngularScale_pos n
    rw [dist_zero_right]
    calc
      _≤cornerAngularScale n*D*((2/cornerAngularScale n)*ε'):=hbound.trans
        (mul_le_mul_of_nonneg_left hmass (mul_nonneg hk.le hD))
      _=2*D*ε':=by field_simp [hk.ne']
      _<ε:=by
        dsimp [ε']
        rw [←mul_div_assoc]
        apply (div_lt_iff₀ (by positivity : 0<2*D+1)).mpr
        nlinarith
  have hAlim:=cutoff_pair_tends (r:=r) hAi (fun z hz=>by
    change U.indicator u z*Δ ψ z=0
    rw [indicator_of_notMem hz,zero_mul])
  have hBlim:=cutoff_pair_tends (r:=r) hBi (fun z hz=>by
    change U.indicator F z*ψ z=0
    rw [indicator_of_notMem hz,zero_mul])
  have H(n:ℕ):
      (∫z,cornerEdgeCutoff n (z 1)*A z)+(∫z,E n z)=∫z,cornerEdgeCutoff n (z 1)*B z:=by
    let φ:=edgeTest n ψ
    have hφ:=edgeTest_isSmoothTest hψ n
    have G:=(compact_green_open hU (fun z hz=>hu.contDiffAt (hU.mem_nhds hz)) hφ).second
    have e1(z:E₂):u z*Δ φ z=uP z*Δ φ z:=by
      by_cases hz:z∈U
      · rw [show uP z=u z from indicator_of_mem hz u]
      · have h:z∉tsupport (Δ φ):=fun h=>hz (hφ.2.2 (weakSchauder_laplacian_tsupport_subset φ h))
        rw [image_eq_zero_of_notMem_tsupport h,mul_zero,mul_zero]
    have e2(z:E₂):Δ u z*φ z=FP z*φ z:=by
      by_cases hz:z∈U
      · rw [hP z hz,show FP z=F z from indicator_of_mem hz F]
      · have h:z∉tsupport φ:=fun h=>hz (hφ.2.2 h)
        rw [image_eq_zero_of_notMem_tsupport h,mul_zero,mul_zero]
    rw [integral_congr_ae (Eventually.of_forall e1),integral_congr_ae (Eventually.of_forall e2)] at G
    have e3(z:E₂):uP z*Δ φ z=cornerEdgeCutoff n (z 1)*A z+E n z:=by
      rw [edgeTest_lap hψ.1 n z]
      dsimp [A,E,W];ring
    have e4(z:E₂):FP z*φ z=cornerEdgeCutoff n (z 1)*B z:=by
      dsimp [φ,edgeTest,B];ring
    rw [integral_congr_ae (Eventually.of_forall e3),integral_congr_ae (Eventually.of_forall e4),
      integral_add (cutoff_pair_integrable hAi n) (hEi n)] at G
    exact G
  have Tlim:=hAlim.add hElim
  rw [add_zero] at Tlim
  exact tendsto_nhds_unique (Tlim.congr' (Eventually.of_forall H)) hBlim

/-- The literal odd extension, zero outside the signed strip. -/
def zeroTraceOddExtension (r:ℝ)(u:E₂→ℝ)(z:E₂):ℝ:=
  (nativeCornerStrip 0 r).indicator u z-
    (nativeCornerStrip 0 r).indicator u (angularReflect 0 z)

private theorem reflect_involutive (z:E₂):angularReflect 0 (angularReflect 0 z)=z:=by
  rw [←angularReflect_symm]
  exact (angularReflect 0).symm_apply_apply z

/-- The literal odd extension is genuinely locally integrable across
the edge, with unchanged values on the original positive strip. -/
theorem zeroTraceOddExtension_integrableOn_rect {r:ℝ}(u:E₂→ℝ)
    {a b:ℝ}(hi:IntegrableOn u (cornerPackedRect a b 0 r)):
    IntegrableOn (zeroTraceOddExtension r u) (cornerPackedRect a b (-r) r):=by
  let U:=nativeCornerStrip 0 r
  let K:=cornerPackedRect a b (-r) r
  let H:=angularReflect 0
  have hUm:MeasurableSet U:=(nativeCornerStrip_open ..).measurableSet
  have hP:IntegrableOn (U.indicator u) K:=by
    apply (integrable_indicator_iff hUm).2
    change Integrable u ((volume.restrict K).restrict U)
    rw [Measure.restrict_restrict hUm]
    exact hi.mono_set (fun z hz=>⟨hz.2.1,hz.1.1.le,hz.1.2.le⟩)
  have he:H⁻¹'K=K:=by
    ext z
    change H z 0∈Icc a b∧H z 1∈Icc (-r) r ↔ z 0∈Icc a b∧z 1∈Icc (-r) r
    change (angularReflect 0 z) 0∈Icc a b∧(angularReflect 0 z) 1∈Icc (-r) r ↔ _
    rw [(angularReflect_coords 0 z).1,(angularReflect_coords 0 z).2,mul_zero,zero_sub]
    constructor <;> rintro ⟨hx,hy⟩ <;> exact ⟨hx,⟨by linarith [hy.2],by linarith [hy.1]⟩⟩
  have hQ:=((angularReflect_preserving 0).integrableOn_comp_preimage H.measurableEmbedding).2 hP
  change IntegrableOn ((U.indicator u)∘H) (H⁻¹'K) at hQ
  rw [he] at hQ
  exact hP.sub hQ

theorem zeroTraceOddExtension_positive {r:ℝ}(u:E₂→ℝ){z:E₂}
    (hz:z∈nativeCornerStrip 0 r):zeroTraceOddExtension r u z=u z:=by
  have h:angularReflect 0 z∉nativeCornerStrip 0 r:=by
    intro h
    have J:=h.1
    rw [(angularReflect_coords 0 z).2,mul_zero,zero_sub] at J
    linarith [hz.1]
  rw [zeroTraceOddExtension,indicator_of_mem hz,indicator_of_notMem h,sub_zero]

private theorem reflect_support {w:E₂→ℝ}(h:HasCompactSupport w):
    HasCompactSupport (w∘angularReflect 0):=by
  have hs:tsupport (w∘angularReflect 0)⊆(angularReflect 0)⁻¹' tsupport w:=
    tsupport_comp_subset_preimage w (angularReflect_smooth 0).continuous
  have e:(angularReflect 0)⁻¹' tsupport w=(angularReflect 0) '' tsupport w:=by
    ext z
    constructor
    · intro hz
      exact ⟨angularReflect 0 z,hz,reflect_involutive z⟩
    · rintro ⟨q,hq,rfl⟩
      change angularReflect 0 (angularReflect 0 q)∈tsupport w
      rwa [reflect_involutive]
  rw [e] at hs
  exact (h.image (angularReflect_smooth 0).continuous).of_isClosed_subset isClosed_closure hs

private theorem odd_pair {r:ℝ}{u w:E₂→ℝ}
    (hi:∀a b:ℝ,a≤b→IntegrableOn u (cornerPackedRect a b 0 r))
    (hw:Continuous w)(hK:HasCompactSupport w):
    Integrable (fun z=>zeroTraceOddExtension r u z*w z)∧
      (∫z,zeroTraceOddExtension r u z*w z)=
        ∫z,(nativeCornerStrip 0 r).indicator u z*(w z-w (angularReflect 0 z)):=by
  let U:=nativeCornerStrip 0 r
  let H:=angularReflect 0
  let a:=fun z=>U.indicator u z*w z
  let b:=fun z=>U.indicator u z*w (H z)
  have ha:Integrable a:=half_test_pair_integrable hi hw hK
  have hb:Integrable b:=half_test_pair_integrable hi (hw.comp (angularReflect_smooth 0).continuous) (reflect_support hK)
  have hc:Integrable (b∘H):=(angularReflect_preserving 0).integrable_comp_emb H.measurableEmbedding |>.2 hb
  have e:(fun z=>zeroTraceOddExtension r u z*w z)=fun z=>a z-(b∘H) z:=by
    funext z
    unfold zeroTraceOddExtension a b;rw [Function.comp_apply,show H (H z)=z from reflect_involutive z];ring
  have e':(fun z=>U.indicator u z*(w z-w (H z)))=fun z=>a z-b z:=by funext z;unfold a b;ring
  rw [e,e']
  refine ⟨ha.sub hc,?_⟩
  rw [integral_sub ha hc,integral_sub ha hb]
  have J:(∫z,(b∘H) z)=∫z,b z:=(angularReflect_preserving 0).integral_comp H.measurableEmbedding b
  rw [J]

/-- Genuine distributional odd Poisson reflection of a smooth interior
solution with a true zero ordinary L¹ trace and finite local strip
moments. The extended solution is not presumed continuous at the edge. -/
theorem zeroLineL1Trace_odd_poisson {r:ℝ}(hr:0<r){u F:E₂→ℝ}
    (hu:ContDiffOn ℝ ∞ u (nativeCornerStrip 0 r))
    (hP:∀z∈nativeCornerStrip 0 r,Δ u z=F z)
    (hi:∀a b:ℝ,a≤b→IntegrableOn u (cornerPackedRect a b 0 r))
    (hFi:∀a b:ℝ,a≤b→IntegrableOn F (cornerPackedRect a b 0 r))
    (ht:ZeroLineL1Trace r u):
    ∀φ:E₂→ℝ,IsSmoothTestOn (nativeCornerStrip (-r) r) φ→
      Integrable (fun z=>zeroTraceOddExtension r u z*Δ φ z)∧
      Integrable (fun z=>zeroTraceOddExtension r F z*φ z)∧
      (∫z,zeroTraceOddExtension r u z*Δ φ z)=∫z,zeroTraceOddExtension r F z*φ z:=by
  intro φ hφ
  let H:=angularReflect 0
  let ψ:=φ-φ∘H
  have hs:ContDiff ℝ ∞ ψ:=hφ.1.sub (hφ.1.comp (angularReflect_smooth 0))
  have hsub:tsupport (φ∘H)⊆H⁻¹' tsupport φ:=tsupport_comp_subset_preimage _ (angularReflect_smooth 0).continuous
  have hψk:HasCompactSupport ψ:=hφ.2.1.sub (reflect_support hφ.2.1)
  have hψ:IsSmoothTestOn (nativeCornerStrip (-r) r) ψ:=by
    refine ⟨hs,hψk,?_⟩
    intro z hz
    have hS:tsupport ψ⊆tsupport φ∪tsupport (φ∘H):=by
      apply closure_minimal
      · intro z hz
        by_contra h
        have h1:z∉tsupport φ:=fun h1=>h (Or.inl h1)
        have h2:z∉tsupport (φ∘H):=fun h2=>h (Or.inr h2)
        exact hz (by unfold ψ;rw [Pi.sub_apply,image_eq_zero_of_notMem_tsupport h1,image_eq_zero_of_notMem_tsupport h2,sub_zero])
      · exact isClosed_closure.union isClosed_closure
    rcases hS hz with h|h
    · exact hφ.2.2 h
    · have hz':H z∈tsupport φ:=hsub h
      have h:=hφ.2.2 hz'
      change -r< H z 1∧H z 1<r at h
      change -r< (angularReflect 0 z) 1∧(angularReflect 0 z) 1<r at h
      rw [(angularReflect_coords 0 z).2,mul_zero,zero_sub] at h
      exact ⟨by linarith [h.2],by linarith [h.1]⟩
  have h0(z:E₂)(hz:z 1=0):ψ z=0:=by
    have e:H z=z:=by
      ext i
      fin_cases i
      · exact (angularReflect_coords 0 z).1
      · change H z 1=z 1
        change (angularReflect 0 z) 1=z 1
        rw [(angularReflect_coords 0 z).2,hz];ring
    dsimp [ψ];rw [e];ring
  have hL(z:E₂):Δ ψ z=Δ φ z-Δ φ (H z):=by
    rw [show ψ=φ-φ∘H from rfl,
      (hφ.1.contDiffAt.of_le (by simp)).laplacian_sub ((hφ.1.comp (angularReflect_smooth 0)).contDiffAt.of_le (by simp))]
    change Δ φ z-Δ (φ∘H) z=_
    rw [angularReflect_laplacian 0 hφ.1 z]
  have L:=odd_pair hi (weakSchauder_laplacian_continuous (hφ.1.of_le (by simp))) (weakSchauder_laplacian_compact hφ.2.1)
  have R:=odd_pair hFi hφ.continuous hφ.2.1
  refine ⟨L.1,R.1,?_⟩
  rw [L.2,R.2]
  simpa only [hL,show ∀z,ψ z=φ z-φ (H z) from fun _=>rfl] using
    (zeroLineL1Trace_half_poisson hr hu hP hi hFi ht hψ h0)

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
