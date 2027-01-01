/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerCenteredGradient
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerScalarEven
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEscapingCompactSmoothSign
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskCommonGradientWeakLimit
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskWeakEvenStripExtension
import Mathlib.Tactic

/-! # The actual weak superharmonic limit and its periodic extension

The actual normalized potentials have signed Laplacians on the
two compact reflected patches. Their common vanishing gradient
defect transfers the weak sign to the scalar limit. Actual scalar
even symmetry and true nonnegative test localization then give
the global even-periodic superharmonic extension.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter Function
open scoped Topology ContDiff Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem cornerExpandedStrip_eq:
    evenExpandedStrip (Real.pi/2) (Real.pi/6)=nativeCornerStrip cornerExpandedLower (2*Real.pi/3):=by
  ext z
  change (-(Real.pi/6)<z 1∧z 1<Real.pi/2+Real.pi/6)↔
    -(Real.pi/6)<z 1∧z 1<2*Real.pi/3
  rw [show Real.pi/2+Real.pi/6=2*Real.pi/3 by ring]

private theorem corner_patch_weak {l u:ℝ}(D:NativeCornerStripDiskCover l u)
    (q sigma:ℕ→E₂→ℝ)(ψ:ℕ→ℕ)(hψ:StrictMono ψ)(v:E₂→ℝ)
    (hs:∀n,ContDiff ℝ ∞ (sigma n))
    (hl:∀j,NativeCornerLocalDiskInputs q sigma (D.center j) (D.radius j))
    (hq:∀K:Set E₂,IsCompact K→K⊆nativeCornerStrip l u→∀ᶠ n in atTop,
      ∀z∈K,ContDiffAt ℝ ∞ (q n) z∧Laplacian.laplacian (q n) z≤0)
    (hv:∀K:Set E₂,IsCompact K→K⊆nativeCornerStrip cornerExpandedLower (2*Real.pi/3)→
      IntegrableOn v K∧Tendsto (fun n=>∫z in K,|cornerCenteredSigma (sigma (ψ n)) z-v z|) atTop (𝓝 0)):
    WeaklySuperharmonicOn v (nativeCornerStrip cornerExpandedLower (2*Real.pi/3)∩nativeCornerStrip l u):=by
  let U:=nativeCornerStrip cornerExpandedLower (2*Real.pi/3)∩nativeCornerStrip l u
  let s:=fun n=>cornerCenteredSigma (sigma (ψ n))
  let p:=fun n=>q (ψ n)
  have hU:IsOpen U:=(nativeCornerStrip_open _ _).inter (nativeCornerStrip_open _ _)
  have hsign(K:Set E₂)(hK:IsCompact K)(hKU:K⊆U):
      ∀ᶠ n in atTop,∀z∈K,ContDiffAt ℝ ∞ (p n) z∧Laplacian.laplacian (p n) z≤0:=
    hψ.tendsto_atTop.eventually (hq K hK (hKU.trans inter_subset_right))
  have hD(K:Set E₂)(hK:IsCompact K)(hKU:K⊆U):
      (∀ᶠ n in atTop,IntegrableOn
        (fun z=>‖planarGradient (p n) z-planarGradient (s n) z‖) K)∧
      Tendsto (fun n=>∫z in K,‖planarGradient (p n) z-planarGradient (s n) z‖) atTop (𝓝 0):=by
    obtain ⟨⟨hI,hL⟩,_⟩:=cornerLocalDiskInputs_compact_defect D q sigma hl hK (hKU.trans inter_subset_right)
    simp only [s,cornerCenteredSigma_gradient,p]
    exact ⟨hψ.tendsto_atTop.eventually hI,hL.comp hψ.tendsto_atTop⟩
  exact weak_superharmonic_of_common_gradient_L1 hU s p v
    (fun n=>cornerCenteredSigma_smooth (hs (ψ n))) hsign
    (fun K hK hKU=>(hv K hK (hKU.trans inter_subset_left)).1)
    (fun K hK hKU=>(hv K hK (hKU.trans inter_subset_left)).2)
    (fun K hK hKU=>(hD K hK hKU).1) (fun K hK hKU=>(hD K hK hKU).2)

theorem nativeCornerEscaping_weak_periodic_extension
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
        (nativeCornerNormalizedSigmaFamily S T left north r0 δ B d t (ψ n)) z-v z|) atTop (𝓝 0)):
    ∃V:E₂→ℝ,Measurable V ∧ LocallyIntegrable V volume ∧ WeaklySuperharmonic V ∧
      V=ᵐ[volume.restrict (evenExpandedStrip (Real.pi/2) (Real.pi/6))]v ∧
      (∀z,V (z+(2*(Real.pi/2))•stdBasis 1)=V z) ∧
      (∀z,z 1∈Icc (Real.pi/2) (2*(Real.pi/2))→V z=v (angularReflect (Real.pi/2) z)):=by
  let q:=nativeCornerNormalizedAxisFamily S T left north r0 δ B d t
  let w:=nativeCornerNormalizedHorizonFamily S T left north r0 δ B d t
  let sigma:=nativeCornerNormalizedSigmaFamily S T left north r0 δ B d t
  let U:=nativeCornerStrip cornerExpandedLower (2*Real.pi/3)
  let U0:=U∩nativeCornerStrip (-(5*Real.pi/12)) (5*Real.pi/12)
  let U1:=U∩nativeCornerStrip (Real.pi/12) (11*Real.pi/12)
  let s:=fun n=>cornerCenteredSigma (sigma (ψ n))
  have hs:∀n,ContDiff ℝ ∞ (sigma n):=nativeCornerNormalizedSigmaFamily_smooth S T left north hr δ B d t
  have hsc:∀n,Continuous (s n):=fun n=>(cornerCenteredSigma_smooth (hs (ψ n))).continuous
  obtain ⟨hA,hH⟩:=nativeCornerEscaping_local_disk_inputs S T left north hr hry hrδ hδ hδπ hB hd hparam t ht hM A H
  have hq(K:Set E₂)(hK:IsCompact K)(hKD:K⊆nativeCornerStrip (-(5*Real.pi/12)) (5*Real.pi/12)):
      ∀ᶠ n in atTop,∀z∈K,ContDiffAt ℝ ∞ (q n) z∧Laplacian.laplacian (q n) z≤0:=
    nativeCornerEscaping_compact_smooth_sign S T left north false hr hry hrδ hδ hδπ hB hd hparam t ht hK hKD
  have hw(K:Set E₂)(hK:IsCompact K)(hKD:K⊆nativeCornerStrip (Real.pi/12) (11*Real.pi/12)):
      ∀ᶠ n in atTop,∀z∈K,ContDiffAt ℝ ∞ (w n) z∧Laplacian.laplacian (w n) z≤0:=
    nativeCornerEscaping_compact_smooth_sign S T left north true hr hry hrδ hδ hδπ hB hd hparam t ht hK hKD
  have hW0:WeaklySuperharmonicOn v U0:=corner_patch_weak A q sigma ψ hψ v hs hA hq hv
  have hW1:WeaklySuperharmonicOn v U1:=corner_patch_weak H w sigma ψ hψ v hs hH hw hv
  have hu:U0∪U1=U:=by
    ext z
    constructor
    · rintro (hz|hz)<;>exact hz.1
    · intro hz
      have h0:-(Real.pi/6)<z 1:=hz.1
      have h1:z 1<2*Real.pi/3:=hz.2
      by_cases h:z 1≤Real.pi/4
      · exact Or.inl ⟨hz,by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
      · exact Or.inr ⟨hz,by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  have hU:IsOpen U:=nativeCornerStrip_open _ _
  have hW:WeaklySuperharmonicOn v U:=by
    rw [←hu]
    exact weak_superharmonic_on_union
      (fun K hK hKU=>(hv K hK (by rwa [hu] at hKU)).1)
      (hU.inter (nativeCornerStrip_open _ _)) (hU.inter (nativeCornerStrip_open _ _)) hW0 hW1
  have hr0(n:ℕ)(z:E₂):s n (angularReflect 0 z)=s n z:=by
    unfold s cornerCenteredSigma
    rw [show angularReflect 0 z=microscopicEuclidean (z 0,2*0-z 1) from rfl]
    have E:sigma (ψ n) (microscopicEuclidean (z 0,2*0-z 1))=sigma (ψ n) z:=
      (nativeCornerNormalizedSigmaFamily_even S T left north r0 δ B d t (ψ n) z).1
    rw [E]
  have hr1(n:ℕ)(z:E₂):s n (angularReflect (Real.pi/2) z)=s n z:=by
    unfold s cornerCenteredSigma
    rw [show angularReflect (Real.pi/2) z=microscopicEuclidean (z 0,2*(Real.pi/2)-z 1) from rfl]
    have E:sigma (ψ n) (microscopicEuclidean (z 0,2*(Real.pi/2)-z 1))=sigma (ψ n) z:=
      (nativeCornerNormalizedSigmaFamily_even S T left north r0 δ B d t (ψ n) z).2
    rw [E]
  have h0:nativeCornerStrip (0-Real.pi/6) (0+Real.pi/6)⊆U:=by
    intro z hz
    have h:0-Real.pi/6<z 1∧z 1<0+Real.pi/6:=hz
    exact ⟨by change -(Real.pi/6)<z 1;linarith [h.1],by linarith [h.2,Real.pi_pos]⟩
  have h1:nativeCornerStrip (Real.pi/2-Real.pi/6) (Real.pi/2+Real.pi/6)⊆U:=by
    intro z hz
    have h:Real.pi/2-Real.pi/6<z 1∧z 1<Real.pi/2+Real.pi/6:=hz
    exact ⟨by change -(Real.pi/6)<z 1;linarith [h.1,Real.pi_pos],by linarith [h.2]⟩
  have he:0<Real.pi/6:=by positivity
  have hSmall:Real.pi/6<(Real.pi/2)/2:=by linarith [Real.pi_pos]
  have he0:=cornerScalar_even_limit 0 (Real.pi/6) he s v hsc hr0 h0 hv
  have he1:=cornerScalar_even_limit (Real.pi/2) (Real.pi/6) he s v hsc hr1 h1 hv
  apply weak_superharmonic_strip_even_periodic_extension he hSmall v hvm
  · intro K hK hKD
    exact (hv K hK (by rwa [cornerExpandedStrip_eq] at hKD)).1
  · rw [cornerExpandedStrip_eq]
    exact hW
  · simpa only [sub_zero] using he0
  · exact he1

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
