/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEscapingWeakExtension
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerSigmaUnitGradient
public import TruthMines.Results.KerrDeSitterUniqueness.NativeStripWindowBound
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskEvenExtensionWindowBound
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskWeakCylinderLiouville
import Mathlib.Tactic

/-! # The actual escaping scalar limit is constant once its trace is

The uniform true normalized transverse derivative mass and the
strong constant axis trace bound the scalar limit on every
principal unit window. The genuine even-periodic extension
doubles this bound; the weak cylinder Liouville theorem then
forces the scalar limit to be constant almost everywhere.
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

private theorem cornerProductChart_zero (p:OrbitPlane):
    cornerProductChart 0 p=microscopicEuclidean p:=by
  ext i
  fin_cases i
  · exact (cornerProductChart_coords 0 p).1
  · change (cornerProductChart 0 p) 1=p.2
    simpa only [zero_add] using (cornerProductChart_coords 0 p).2

theorem nativeCornerEscaping_scalar_constant_of_trace
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(left north:Bool)
    {r0 δ B d:ℝ}(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)
    (hB:0≤B)(hd:0<d)
    (hparam:∀n,r0≤(S n).μ*Real.pi/2 ∧
      ∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)
    (t:ℕ→ℝ)(ht:Tendsto t atTop atTop)
    (hM:Tendsto (nativeCornerSequenceNormalization S T r0 δ B d) atTop atTop)
    (A:NativeCornerStripDiskCover (-(5*Real.pi/12)) (5*Real.pi/12))
    (H:NativeCornerStripDiskCover (Real.pi/12) (11*Real.pi/12))
    (ψ:ℕ→ℕ)(hψ:StrictMono ψ)(v:E₂→ℝ)(hvm:Measurable v)
    (hv:∀K:Set E₂,IsCompact K→K⊆nativeCornerStrip cornerExpandedLower (2*Real.pi/3)→
      IntegrableOn v K∧Tendsto (fun n=>∫z in K,|cornerCenteredSigma
        (nativeCornerNormalizedSigmaFamily S T left north r0 δ B d t (ψ n)) z-v z|) atTop (𝓝 0))
    (C0:ℝ)(hTrace:∀s:ℝ,Tendsto (fun n=>∫x in Icc s (s+1),
      |cornerCenteredSigma (nativeCornerNormalizedSigmaFamily S T left north r0 δ B d t (ψ n))
        (microscopicEuclidean (x,0))-C0|) atTop (𝓝 0)):
    ∃C:ℝ,v=ᵐ[volume.restrict (nativeCornerStrip cornerExpandedLower (2*Real.pi/3))]fun _=>C:=by
  let sigma:=nativeCornerNormalizedSigmaFamily S T left north r0 δ B d t
  let c:=fun n=>cornerSigmaReference (sigma n)
  let u:=fun n=>cornerCenteredSigma (sigma (ψ n))∘cornerProductChart 0
  let vp:=v∘cornerProductChart 0
  let ell:=Real.pi/2
  have hs:∀n,ContDiff ℝ ∞ (sigma n):=nativeCornerNormalizedSigmaFamily_smooth S T left north hr δ B d t
  have hu(n:ℕ):ContDiff ℝ ∞ (u n):=(cornerCenteredSigma_smooth (hs (ψ n))).comp (cornerProductChart_smooth 0)
  have hell:0<ell:=by dsimp [ell];positivity
  have hlocal(s:ℝ):IntegrableOn vp (NativeStrip.rect s (s+1) ell)∧
      Tendsto (fun n=>∫p in NativeStrip.rect s (s+1) ell,|u n p-vp p|) atTop (𝓝 0):=by
    let K:=cornerPackedRect s (s+1) 0 (0+ell)
    have hKsub:K⊆nativeCornerStrip cornerExpandedLower (2*Real.pi/3):=by
      intro z hz
      have h:z 1∈Icc 0 (0+ell):=hz.2
      change -(Real.pi/6)<z 1∧z 1<2*Real.pi/3
      dsimp [ell] at h
      exact ⟨by linarith [h.1,Real.pi_pos],by linarith [h.2,Real.pi_pos]⟩
    obtain ⟨hi,hL⟩:=hv K (cornerPackedRect_compact _ _ _ _) hKsub
    refine ⟨(cornerPackedRect_integrableOn _ _ _ _ _).mp hi,?_⟩
    apply hL.congr fun n=>?_
    exact cornerPackedRect_integral _ s (s+1) 0 ell
  have hgrad(s:ℝ):∀ᶠ n in atTop,(∫p in NativeStrip.rect s (s+1) ell,|orbD 1 (u n) p|)≤2:=
    hψ.tendsto_atTop.eventually (nativeCornerEscaping_sigmaUnitGradient S T left north
      hr hry hrδ hδ hδπ hB hd hparam t ht c s)
  have htrace(s:ℝ):Tendsto (fun n=>∫x in Icc s (s+1),|u n (x,0)-C0|) atTop (𝓝 0):=by
    simpa only [u,Function.comp_apply,cornerProductChart_zero] using hTrace s
  have hBnd:=NativeStrip.unitWindow_abs_limit_bound_of_constant_trace hell u vp hu C0 hlocal hgrad htrace
  have hp(s:ℝ):IntegrableOn (fun p:OrbitPlane=>v (microscopicEuclidean p)) (NativeStrip.rect s (s+1) ell) volume ∧
      (∫p in NativeStrip.rect s (s+1) ell,|v (microscopicEuclidean p)|)≤ell*(|C0|+2):=by
    have E:vp=(fun p=>v (microscopicEuclidean p)):=by
      funext p
      change v (cornerProductChart 0 p)=_
      rw [cornerProductChart_zero]
    refine ⟨by rw [←E];exact (hlocal s).1,?_⟩
    simpa only [vp,Function.comp_apply,cornerProductChart_zero] using hBnd s
  obtain ⟨V,_,hVi,hW,hAgree,hPer,hSecond⟩:=nativeCornerEscaping_weak_periodic_extension S T left north
    hr hry hrδ hδ hδπ hB hd hparam t ht hM A H ψ hψ v hvm hv
  have hw:=cylinderWindowBound_of_even_extension hell (by positivity:0<Real.pi/6) v V hVi hAgree hSecond hp
  obtain ⟨C,hC⟩:=weak_superharmonic_cylinder_constant hVi (by positivity:0<2*ell)
    (Eventually.of_forall hPer) hW hw
  refine ⟨C,?_⟩
  rw [←cornerExpandedStrip_eq]
  exact hAgree.symm.trans (hC.filter_mono ae_restrict_le)

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
