/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerScalarProductGeometry
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerCompactMoments
import Mathlib.Tactic

/-! # Scalar strong L¹ convergence of the common normalized field

The actual common-gradient subsequence gives Cauchy coordinate
derivatives on every expanded rectangle, via the two true compact
reflected patches. One fixed positive rectangle is used for the
scalar reference mean. The native scalar exhaustion then glues
a measurable scalar limit on all compact subsets of the expanded
strip. No trace value or weak equation is asserted here.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter Function
open scoped Topology ContDiff
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem nonneg_integral_union_bound {U V:Set E₂}{f:E₂→ℝ}
    (hU:MeasurableSet U)(hV:MeasurableSet V)
    (hI:IntegrableOn f U)(hJ:IntegrableOn f V)(hf:∀z,0≤f z):
    IntegrableOn f (U∪V) ∧ (∫z in U∪V,f z)≤(∫z in U,f z)+(∫z in V,f z):=by
  refine ⟨hI.union hJ,?_⟩
  have he:U∪V=U∪(V\U):=by ext z;simp only [Set.mem_union,Set.mem_sdiff];tauto
  have hd:Disjoint U (V\U):=disjoint_left.mpr fun _ hz h=>h.2 hz
  rw [he,setIntegral_union hd (hV.diff hU) hI (hJ.mono_set sdiff_subset)]
  exact add_le_add le_rfl (setIntegral_mono_set hJ (Eventually.of_forall hf) sdiff_subset.eventuallySubset)

theorem cornerCommonGradient_expanded_rect
    (A:NativeCornerStripDiskCover (-(5*Real.pi/12)) (5*Real.pi/12))
    (H:NativeCornerStripDiskCover (Real.pi/12) (11*Real.pi/12))
    (q w sigma:ℕ→E₂→ℝ)(ψ:ℕ→ℕ)(g:E₂→E₂)
    (hA:∀j,CommonGradientDiskLimit q sigma ψ g (A.center j) (A.radius j))
    (hH:∀j,CommonGradientDiskLimit w sigma ψ g (H.center j) (H.radius j))
    (a b:ℝ):
    let K:=cornerPackedRect a b (-(Real.pi/6)) (2*Real.pi/3)
    let f:=fun n z=>‖planarGradient (sigma (ψ n)) z-g z‖
    (∀ᶠ n in atTop,IntegrableOn (f n) K)∧
      Tendsto (fun n=>∫z in K,f n z) atTop (𝓝 0):=by
  let U:=cornerPackedRect a b (-(Real.pi/6)) (Real.pi/4)
  let V:=cornerPackedRect a b (Real.pi/4) (2*Real.pi/3)
  let f:=fun n z=>‖planarGradient (sigma (ψ n)) z-g z‖
  obtain ⟨hUi,hUL⟩:=cornerCommonGradient_compact A q sigma ψ g hA
    (cornerPackedRect_compact a b (-(Real.pi/6)) (Real.pi/4)) (cornerExpandedRect_axis_subset a b)
  obtain ⟨hVi,hVL⟩:=cornerCommonGradient_compact H w sigma ψ g hH
    (cornerPackedRect_compact a b (Real.pi/4) (2*Real.pi/3)) (cornerExpandedRect_horizon_subset a b)
  have hU:MeasurableSet U:=(cornerPackedRect_compact _ _ _ _).measurableSet
  have hV:MeasurableSet V:=(cornerPackedRect_compact _ _ _ _).measurableSet
  have hb:∀ᶠ n in atTop, IntegrableOn (f n) (U∪V) ∧
      (∫z in U∪V,f n z)≤(∫z in U,f n z)+(∫z in V,f n z):=by
    filter_upwards [hUi,hVi] with n hn hm
    exact nonneg_integral_union_bound hU hV hn hm (fun _=>norm_nonneg _)
  dsimp only
  rw [cornerExpandedRect_union]
  refine ⟨hb.mono fun _ h=>h.1,?_⟩
  have hL:Tendsto (fun n=>(∫z in U,f n z)+(∫z in V,f n z)) atTop (𝓝 0):=by
    simpa only [add_zero] using hUL.add hVL
  exact squeeze_zero' (Eventually.of_forall fun n=>integral_nonneg (fun _=>norm_nonneg _))
    (hb.mono fun _ h=>h.2) hL

def cornerExpandedLower:ℝ:=-(Real.pi/6)
def cornerExpandedLength:ℝ:=5*Real.pi/6

theorem cornerExpandedLower_add_length:
    cornerExpandedLower+cornerExpandedLength=2*Real.pi/3:=by
  unfold cornerExpandedLower cornerExpandedLength;ring

def cornerExpandedReference:Set OrbitPlane:=NativeStrip.rect (-1) 1 cornerExpandedLength

def cornerSigmaReference (sigma:E₂→ℝ):ℝ:=
  NativeStrip.referenceMean cornerExpandedReference (sigma∘cornerProductChart cornerExpandedLower)

def cornerCenteredSigma (sigma:E₂→ℝ):E₂→ℝ:=fun z=>sigma z-cornerSigmaReference sigma

theorem cornerCenteredSigma_smooth {sigma:E₂→ℝ}(hs:ContDiff ℝ ∞ sigma):
    ContDiff ℝ ∞ (cornerCenteredSigma sigma):=hs.sub contDiff_const

private theorem product_derivative_difference_le
    {sigma tau:E₂→ℝ}(hs:Differentiable ℝ sigma)(ht:Differentiable ℝ tau)
    (l:ℝ)(p:OrbitPlane)(i:Fin 2):
    |orbD i (sigma∘cornerProductChart l) p-orbD i (tau∘cornerProductChart l) p|≤
      ‖planarGradient sigma (cornerProductChart l p)-planarGradient tau (cornerProductChart l p)‖:=by
  rw [cornerProductChart_orbD l (hs _) i,cornerProductChart_orbD l (ht _) i]
  simpa [planarGradient] using microscopic_coordinate_abs_le
    (planarGradient sigma (cornerProductChart l p)-planarGradient tau (cornerProductChart l p)) i

theorem cornerCommonGradient_coordinate_cauchy
    (A:NativeCornerStripDiskCover (-(5*Real.pi/12)) (5*Real.pi/12))
    (H:NativeCornerStripDiskCover (Real.pi/12) (11*Real.pi/12))
    (q w sigma:ℕ→E₂→ℝ)(ψ:ℕ→ℕ)(g:E₂→E₂)
    (hs:∀n,ContDiff ℝ ∞ (sigma n))
    (hA:∀j,CommonGradientDiskLimit q sigma ψ g (A.center j) (A.radius j))
    (hH:∀j,CommonGradientDiskLimit w sigma ψ g (H.center j) (H.radius j))
    (a b:ℝ)(i:Fin 2):
    let u:=fun n=>sigma (ψ n)∘cornerProductChart cornerExpandedLower
    ∀eps:ℝ,0<eps→∃N:ℕ,∀n m,N≤n→N≤m→
      (∫p in NativeStrip.rect a b cornerExpandedLength,|orbD i (u n) p-orbD i (u m) p|)<eps:=by
  let l:=cornerExpandedLower
  let ell:=cornerExpandedLength
  let K:=cornerPackedRect a b l (l+ell)
  let R:=NativeStrip.rect a b ell
  let u:=fun n=>sigma (ψ n)∘cornerProductChart l
  let F:=fun n z=>‖planarGradient (sigma (ψ n)) z-g z‖
  have hKl:K=cornerPackedRect a b (-(Real.pi/6)) (2*Real.pi/3):=by
    dsimp only [K,l,ell];rw [cornerExpandedLower_add_length];rfl
  obtain ⟨hi,hL⟩:=cornerCommonGradient_expanded_rect A H q w sigma ψ g hA hH a b
  have hi':∀ᶠ n in atTop,IntegrableOn (F n) K:=by rw [hKl];exact hi
  have hL':Tendsto (fun n=>∫z in K,F n z) atTop (𝓝 0):=by simp only [hKl];exact hL
  have hu(n:ℕ):ContDiff ℝ ∞ (u n):=(hs (ψ n)).comp (cornerProductChart_smooth l)
  have hR:MeasurableSet R:=measurableSet_Icc.prod measurableSet_Icc
  dsimp only
  intro eps heps
  obtain ⟨N,hN⟩:=eventually_atTop.1 (hi'.and (hL'.eventually (Iio_mem_nhds (by linarith:0<eps/2))))
  refine ⟨N,?_⟩
  intro n m hn hm
  obtain ⟨hnI,hnL⟩:=hN n hn
  obtain ⟨hmI,hmL⟩:=hN m hm
  have hnI':IntegrableOn (F n∘cornerProductChart l) R:=(cornerPackedRect_integrableOn _ _ _ _ _).mp hnI
  have hmI':IntegrableOn (F m∘cornerProductChart l) R:=(cornerPackedRect_integrableOn _ _ _ _ _).mp hmI
  have hdi:IntegrableOn (fun p=>|orbD i (u n) p-orbD i (u m) p|) R volume:=
    (((orbD_smooth (hu n) i).continuous.sub (orbD_smooth (hu m) i).continuous).abs.continuousOn).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hB(p:OrbitPlane):|orbD i (u n) p-orbD i (u m) p|≤F n (cornerProductChart l p)+F m (cornerProductChart l p):=by
    apply (product_derivative_difference_le ((hs (ψ n)).differentiable (by simp))
      ((hs (ψ m)).differentiable (by simp)) l p i).trans
    simpa only [F,dist_eq_norm,norm_sub_rev (g (cornerProductChart l p)) (planarGradient (sigma (ψ m)) (cornerProductChart l p))]
      using dist_triangle (planarGradient (sigma (ψ n)) (cornerProductChart l p)) (g (cornerProductChart l p))
        (planarGradient (sigma (ψ m)) (cornerProductChart l p))
  calc
    (∫p in R,|orbD i (u n) p-orbD i (u m) p|)≤
        ∫p in R,F n (cornerProductChart l p)+F m (cornerProductChart l p):=
      setIntegral_mono_on hdi (hnI'.add hmI') hR (fun p _=>hB p)
    _=(∫p in R,F n (cornerProductChart l p))+(∫p in R,F m (cornerProductChart l p)):=
      integral_add hnI' hmI'
    _=(∫z in K,F n z)+(∫z in K,F m z):=
      congrArg₂ (·+·) (cornerPackedRect_integral (F n) a b l ell).symm
        (cornerPackedRect_integral (F m) a b l ell).symm
    _<eps:=by change (∫z in K,F n z)<eps/2 at hnL;change (∫z in K,F m z)<eps/2 at hmL;linarith

/-- Scalar strong L¹ convergence on each actual compact subset of the
expanded strip, with the same subsequence and common normalization. -/
theorem cornerCommonGradient_scalar_limit
    (A:NativeCornerStripDiskCover (-(5*Real.pi/12)) (5*Real.pi/12))
    (H:NativeCornerStripDiskCover (Real.pi/12) (11*Real.pi/12))
    (q w sigma:ℕ→E₂→ℝ)(ψ:ℕ→ℕ)(g:E₂→E₂)
    (hs:∀n,ContDiff ℝ ∞ (sigma n))
    (hA:∀j,CommonGradientDiskLimit q sigma ψ g (A.center j) (A.radius j))
    (hH:∀j,CommonGradientDiskLimit w sigma ψ g (H.center j) (H.radius j)):
    ∃v:E₂→ℝ,Measurable v∧∀K:Set E₂,IsCompact K→
      K⊆nativeCornerStrip cornerExpandedLower (2*Real.pi/3)→
      IntegrableOn v K ∧ Tendsto (fun n=>∫z in K,|cornerCenteredSigma (sigma (ψ n)) z-v z|) atTop (𝓝 0):=by
  let l:=cornerExpandedLower
  let ell:=cornerExpandedLength
  let E:=cornerExpandedReference
  let u:=fun n=>sigma (ψ n)∘cornerProductChart l
  let c:=fun n=>cornerSigmaReference (sigma (ψ n))
  have hell:0<ell:=by dsimp [ell,cornerExpandedLength];positivity
  have hu(n:ℕ):ContDiff ℝ ∞ (u n):=(hs (ψ n)).comp (cornerProductChart_smooth l)
  have hE:0<volume.real E:=by
    change 0<volume.real (NativeStrip.rect (-1) 1 ell)
    rw [NativeStrip.volume_rect (by norm_num: (-1:ℝ)≤1) hell.le]
    positivity
  have hx(k:ℕ):=cornerCommonGradient_coordinate_cauchy A H q w sigma ψ g hs hA hH (-(k:ℝ)-1) ((k:ℝ)+1) 0
  have hy(k:ℕ):=cornerCommonGradient_coordinate_cauchy A H q w sigma ψ g hs hA hH (-(k:ℝ)-1) ((k:ℝ)+1) 1
  obtain ⟨v,hvm,hv⟩:=NativeStrip.reference_normalized_strong_exhaustion u hu hell
    (measurableSet_Icc.prod measurableSet_Icc) (Subset.refl E) hE hx hy
  let V:=v∘(cornerProductChart l).symm
  let Q:=fun n=>cornerCenteredSigma (sigma (ψ n))
  refine ⟨V,hvm.comp (cornerProductChart l).symm.measurable,?_⟩
  have hVal(k:ℕ):
      let K:=cornerPackedRect (-(k:ℝ)-1) ((k:ℝ)+1) l (l+ell)
      IntegrableOn V K∧(∀n,IntegrableOn (fun z=>|Q n z-V z|) K)∧
        Tendsto (fun n=>∫z in K,|Q n z-V z|) atTop (𝓝 0):=by
    dsimp only
    have eV:V∘cornerProductChart l=v:=funext fun p=>by simp [V,Function.comp_def]
    have eQ(n:ℕ):(fun z=>|Q n z-V z|)∘cornerProductChart l=
        fun p=>|u n p-NativeStrip.referenceMean E (u n)-v p|:=by
      funext p
      simp [Q,cornerCenteredSigma,cornerSigmaReference,u,E,V,l,Function.comp_def]
    obtain ⟨hi,huI,hL⟩:=hv k
    refine ⟨(cornerPackedRect_integrableOn _ _ _ _ _).mpr (by rw [eV];exact hi),?_,?_⟩
    · intro n
      apply (cornerPackedRect_integrableOn _ _ _ _ _).mpr
      rw [eQ n]
      exact ((huI n).sub hi).abs
    · apply hL.congr fun n=>?_
      rw [cornerPackedRect_integral]
      exact setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc)
        (fun p _=> (congrFun (eQ n) p).symm)
  intro K hK hKU
  obtain ⟨r,hr⟩:=(Metric.isBounded_iff_subset_closedBall (0:E₂)).mp hK.isBounded
  obtain ⟨k,hk⟩:=exists_nat_gt r
  have hSub:K⊆cornerPackedRect (-(k:ℝ)-1) ((k:ℝ)+1) l (l+ell):=by
    intro z hz
    have hn:‖z‖≤r:=by simpa only [mem_closedBall,dist_zero_right] using hr hz
    have h0:|z 0|≤r:=(microscopic_coordinate_abs_le z 0).trans hn
    have h1:=hKU hz
    rw [cornerExpandedLower_add_length]
    exact ⟨⟨by linarith [(abs_le.mp h0).1],by linarith [(abs_le.mp h0).2]⟩,h1.1.le,h1.2.le⟩
  obtain ⟨hVi,hI,hL⟩:=hVal k
  exact ⟨hVi.mono_set hSub,l1_integral_tendsto_subset hK.measurableSet hSub
    (Eventually.of_forall hI) hL⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
