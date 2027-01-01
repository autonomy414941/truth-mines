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

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
