/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEscapingWeakExtension
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskConstantGradientIdentification
import Mathlib.Tactic

/-! # Vanishing normalized energy of a constant scalar limit

The real source masses vanish on their appropriate compact patches.
The true common conformal gradient vanishes as well, by uniqueness of
the weak gradient of the constant scalar limit. The selected raw
window divided by its actual normalization equals exactly the
sum of these three normalized integrals.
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

private theorem cornerShift_preimage_unit_rect (t l u:ℝ):
    cornerShiftEquiv t ⁻¹' (Icc t (t+1)×ˢ Icc l u)=cornerPackedRect 0 1 l u:=by
  ext z
  change cornerShiftEquiv t z∈Icc t (t+1)×ˢ Icc l u ↔ z 0∈Icc 0 1∧z 1∈Icc l u
  rw [cornerShiftEquiv_apply]
  constructor <;> rintro ⟨h0,h1⟩ <;> exact ⟨⟨by linarith [h0.1],by linarith [h0.2]⟩,h1⟩

private theorem cornerNormalized_gradient_unit_integral {M:ℝ}(hM:0<M)(t l u:ℝ)
    (f:OrbitPlane→ℝ)(hf:ContDiff ℝ ∞ f):
    (∫z in cornerPackedRect 0 1 l u,‖planarGradient (cornerNormalizedPull M t f) z‖)=
      (∫p in Icc t (t+1)×ˢ Icc l u,Real.sqrt (conformalDot 1 f f p))/M:=by
  rw [←cornerShift_preimage_unit_rect]
  calc
    _=∫z in cornerShiftEquiv t ⁻¹' (Icc t (t+1)×ˢ Icc l u),
      Real.sqrt (conformalDot 1 f f (cornerShiftEquiv t z))/M:=by
      apply setIntegral_congr_fun ((measurableSet_Icc.prod measurableSet_Icc).preimage (cornerShiftEquiv t).measurable)
      intro z _
      exact cornerNormalizedPull_planarGradient_norm hM t ((hf.differentiable (by simp)) _)
    _=_:=by
      rw [integral_div]
      exact congrArg (fun x:ℝ=>x/M) (cornerShift_integral t
        (fun p=>Real.sqrt (conformalDot 1 f f p)) (Icc t (t+1)×ˢ Icc l u))

private theorem cornerNormalized_source_unit_integral (M t l u:ℝ)
    (f:OrbitPlane→ℝ)(hf:∀p∈Icc t (t+1)×ˢ Icc l u,ContDiffAt ℝ ∞ f p):
    (∫z in cornerPackedRect 0 1 l u,-Laplacian.laplacian (cornerNormalizedPull M t f) z)=
      (∫p in Icc t (t+1)×ˢ Icc l u,-conformalLaplacian 1 f p)/M:=by
  rw [←cornerShift_preimage_unit_rect]
  calc
    _=∫z in cornerShiftEquiv t ⁻¹' (Icc t (t+1)×ˢ Icc l u),
      (-conformalLaplacian 1 f (cornerShiftEquiv t z))/M:=by
      apply setIntegral_congr_fun ((measurableSet_Icc.prod measurableSet_Icc).preimage (cornerShiftEquiv t).measurable)
      intro z hz
      change -Laplacian.laplacian (cornerNormalizedPull M t f) z=
        (-conformalLaplacian 1 f (cornerShiftEquiv t z))/M
      rw [cornerNormalizedPull_laplacian M t (hf _ hz),neg_div]
    _=_:=by
      rw [integral_div]
      exact congrArg (fun x:ℝ=>x/M) (cornerShift_integral t
        (fun p=>-conformalLaplacian 1 f p) (Icc t (t+1)×ˢ Icc l u))

theorem nativeCorner_normalized_energy_integral (S:Space)(T:GlobalTwist S)(left north:Bool)
    {r0 δ B d t:ℝ}(hr:0<r0)(hrx:r0<S.μ*Real.pi)(hry:r0<Real.pi)(ht:0≤t):
    let M:=nativePolarNormalization S T r0 δ B d
    let sigma:=cornerNormalizedPull M t (logCornerSigma S left north r0)
    let q:=cornerNormalizedPull M t (logCornerW S T left north r0 (axisSquareEta B))
    let w:=cornerNormalizedPull M t (logCornerw S T left north r0)
    nativePolarWindowEnergy S T r0 δ B (.corner left north t)/M=
      (∫z in cornerPackedRect 0 1 0 (Real.pi/2),‖planarGradient sigma z‖)+
      (∫z in cornerPackedRect 0 1 0 (Real.pi/3),-Laplacian.laplacian q z)+
      (∫z in cornerPackedRect 0 1 (Real.pi/6) (Real.pi/2),-Laplacian.laplacian w z):=by
  let M:=nativePolarNormalization S T r0 δ B d
  have hM:0<M:=(by norm_num:(0:ℝ)<1).trans_le (nativePolarNormalization_pos S T r0 δ B d)
  have hq(p:OrbitPlane)(hp:p∈Icc t (t+1)×ˢ Icc 0 (Real.pi/3)):
      ContDiffAt ℝ ∞ (logCornerW S T left north r0 (axisSquareEta B)) p:=
    logCornerW_reflected_smoothAt S T left north hr hrx hry _ (ht.trans hp.1.1)
      ⟨by linarith [hp.2.1,Real.pi_pos],by linarith [hp.2.2,Real.pi_pos]⟩
  have hw(p:OrbitPlane)(hp:p∈Icc t (t+1)×ˢ Icc (Real.pi/6) (Real.pi/2)):
      ContDiffAt ℝ ∞ (logCornerw S T left north r0) p:=
    logCornerw_reflected_smoothAt S T left north hr hrx hry (ht.trans hp.1.1)
      ⟨by linarith [hp.2.1,Real.pi_pos],by linarith [hp.2.2,Real.pi_pos]⟩
  have G:=cornerNormalized_gradient_unit_integral hM t 0 (Real.pi/2) _
    (logCornerSigma_smooth_reflected S left north hr)
  have Q:=cornerNormalized_source_unit_integral M t 0 (Real.pi/3) _ hq
  have W:=cornerNormalized_source_unit_integral M t (Real.pi/6) (Real.pi/2) _ hw
  dsimp only [nativePolarWindowEnergy]
  rw [add_div,add_div]
  exact congrArg₂ (·+·) (congrArg₂ (·+·) G.symm Q.symm) W.symm

private theorem corner_patch_source_zero {l u:ℝ}(D:NativeCornerStripDiskCover l u)
    (q sigma:ℕ→E₂→ℝ)(ψ:ℕ→ℕ)(hψ:StrictMono ψ)(v:E₂→ℝ)
    (hs:∀n,ContDiff ℝ ∞ (sigma n))
    (hl:∀j,NativeCornerLocalDiskInputs q sigma (D.center j) (D.radius j))
    (hq:∀K:Set E₂,IsCompact K→K⊆nativeCornerStrip l u→∀ᶠ n in atTop,
      ∀z∈K,ContDiffAt ℝ ∞ (q n) z∧Laplacian.laplacian (q n) z≤0)
    (hv:∀K:Set E₂,IsCompact K→K⊆nativeCornerStrip cornerExpandedLower (2*Real.pi/3)→
      IntegrableOn v K∧Tendsto (fun n=>∫z in K,|cornerCenteredSigma (sigma (ψ n)) z-v z|) atTop (𝓝 0))
    {C:ℝ}(hc:v=ᵐ[volume.restrict (nativeCornerStrip cornerExpandedLower (2*Real.pi/3))]fun _=>C)
    {K:Set E₂}(hK:IsCompact K)(hKU:K⊆nativeCornerStrip cornerExpandedLower (2*Real.pi/3)∩nativeCornerStrip l u):
    Tendsto (fun n=>∫z in K,-Laplacian.laplacian (q (ψ n)) z) atTop (𝓝 0):=by
  let U:=nativeCornerStrip cornerExpandedLower (2*Real.pi/3)∩nativeCornerStrip l u
  let s:=fun n=>cornerCenteredSigma (sigma (ψ n))
  let p:=fun n=>q (ψ n)
  have hU:IsOpen U:=(nativeCornerStrip_open _ _).inter (nativeCornerStrip_open _ _)
  have hsign(L:Set E₂)(hL:IsCompact L)(hLU:L⊆U):
      ∀ᶠ n in atTop,∀z∈L,ContDiffAt ℝ ∞ (p n) z∧Laplacian.laplacian (p n) z≤0:=
    hψ.tendsto_atTop.eventually (hq L hL (hLU.trans inter_subset_right))
  have hD(L:Set E₂)(hL:IsCompact L)(hLU:L⊆U):
      (∀ᶠ n in atTop,IntegrableOn
        (fun z=>‖planarGradient (p n) z-planarGradient (s n) z‖) L)∧
      Tendsto (fun n=>∫z in L,‖planarGradient (p n) z-planarGradient (s n) z‖) atTop (𝓝 0):=by
    obtain ⟨⟨hI,hL'⟩,_⟩:=cornerLocalDiskInputs_compact_defect D q sigma hl hL (hLU.trans inter_subset_right)
    simp only [s,cornerCenteredSigma_gradient,p]
    exact ⟨hψ.tendsto_atTop.eventually hI,hL'.comp hψ.tendsto_atTop⟩
  exact compact_source_mass_vanish_of_common_gradient_L1 hU s p v
    (fun n=>cornerCenteredSigma_smooth (hs (ψ n))) hsign
    (fun L hL hLU=>(hv L hL (hLU.trans inter_subset_left)).1)
    (fun L hL hLU=>(hv L hL (hLU.trans inter_subset_left)).2)
    (fun L hL hLU=>(hD L hL hLU).1) (fun L hL hLU=>(hD L hL hLU).2)
    (ae_restrict_of_ae_restrict_of_subset inter_subset_left hc) hK hKU

theorem nativeCornerEscaping_normalized_energy_zero_of_constant
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(left north:Bool)
    {r0 δ B d:ℝ}(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)
    (hB:0≤B)(hd:0<d)
    (hparam:∀n,r0≤(S n).μ*Real.pi/2 ∧
      ∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)
    (t:ℕ→ℝ)(ht:Tendsto t atTop atTop)
    (hM:Tendsto (nativeCornerSequenceNormalization S T r0 δ B d) atTop atTop)
    (A:NativeCornerStripDiskCover (-(5*Real.pi/12)) (5*Real.pi/12))
    (H:NativeCornerStripDiskCover (Real.pi/12) (11*Real.pi/12))
    (ψ:ℕ→ℕ)(hψ:StrictMono ψ)(v:E₂→ℝ)(g:E₂→E₂)
    (hA:∀j,CommonGradientDiskLimit (nativeCornerNormalizedAxisFamily S T left north r0 δ B d t)
      (nativeCornerNormalizedSigmaFamily S T left north r0 δ B d t) ψ g (A.center j) (A.radius j))
    (hH:∀j,CommonGradientDiskLimit (nativeCornerNormalizedHorizonFamily S T left north r0 δ B d t)
      (nativeCornerNormalizedSigmaFamily S T left north r0 δ B d t) ψ g (H.center j) (H.radius j))
    (hv:∀K:Set E₂,IsCompact K→K⊆nativeCornerStrip cornerExpandedLower (2*Real.pi/3)→
      IntegrableOn v K∧Tendsto (fun n=>∫z in K,|cornerCenteredSigma
        (nativeCornerNormalizedSigmaFamily S T left north r0 δ B d t (ψ n)) z-v z|) atTop (𝓝 0))
    {C:ℝ}(hc:v=ᵐ[volume.restrict (nativeCornerStrip cornerExpandedLower (2*Real.pi/3))]fun _=>C):
    Tendsto (fun n=>nativePolarWindowEnergy (S (ψ n)) (T (ψ n)) r0 δ B
      (.corner left north (t (ψ n)))/nativeCornerSequenceNormalization S T r0 δ B d (ψ n)) atTop (𝓝 0):=by
  let sigma:=nativeCornerNormalizedSigmaFamily S T left north r0 δ B d t
  let q:=nativeCornerNormalizedAxisFamily S T left north r0 δ B d t
  let w:=nativeCornerNormalizedHorizonFamily S T left north r0 δ B d t
  let U:=nativeCornerStrip cornerExpandedLower (2*Real.pi/3)
  let K0:=cornerPackedRect 0 1 0 (Real.pi/2)
  let KA:=cornerPackedRect 0 1 0 (Real.pi/3)
  let KH:=cornerPackedRect 0 1 (Real.pi/6) (Real.pi/2)
  have hs:∀n,ContDiff ℝ ∞ (sigma n):=nativeCornerNormalizedSigmaFamily_smooth S T left north hr δ B d t
  have hG(K:Set E₂)(hK:IsCompact K)(hKU:K⊆U):=
    cornerCommonGradient_centered_compact A H q w sigma ψ g hA hH hK hKU
  obtain ⟨_,hGL⟩:=strong_gradient_zero_of_constant_scalar_limit (nativeCornerStrip_open _ _)
    (fun n=>cornerCenteredSigma (sigma (ψ n))) v g
    (fun n=>cornerCenteredSigma_smooth (hs (ψ n))) (fun K hK hKU=>(hv K hK hKU).1)
    (fun K hK hKU=>(hG K hK hKU).1) C hc
    (fun K hK hKU=>(hv K hK hKU).2) (fun K hK hKU=>(hG K hK hKU).2)
  have hk0:K0⊆U:=by
    intro z hz
    have h:z 1∈Icc 0 (Real.pi/2):=hz.2
    exact ⟨by change -(Real.pi/6)<z 1;linarith [h.1,Real.pi_pos],by linarith [h.2,Real.pi_pos]⟩
  have hSig:Tendsto (fun n=>∫z in K0,‖planarGradient (sigma (ψ n)) z‖) atTop (𝓝 0):=by
    simpa only [cornerCenteredSigma_gradient] using hGL K0 (cornerPackedRect_compact _ _ _ _) hk0
  obtain ⟨hlA,hlH⟩:=nativeCornerEscaping_local_disk_inputs S T left north hr hry hrδ hδ hδπ hB hd hparam t ht hM A H
  have hq(K:Set E₂)(hK:IsCompact K)(hKD:K⊆nativeCornerStrip (-(5*Real.pi/12)) (5*Real.pi/12)):
      ∀ᶠ n in atTop,∀z∈K,ContDiffAt ℝ ∞ (q n) z∧Laplacian.laplacian (q n) z≤0:=
    nativeCornerEscaping_compact_smooth_sign S T left north false hr hry hrδ hδ hδπ hB hd hparam t ht hK hKD
  have hw(K:Set E₂)(hK:IsCompact K)(hKD:K⊆nativeCornerStrip (Real.pi/12) (11*Real.pi/12)):
      ∀ᶠ n in atTop,∀z∈K,ContDiffAt ℝ ∞ (w n) z∧Laplacian.laplacian (w n) z≤0:=
    nativeCornerEscaping_compact_smooth_sign S T left north true hr hry hrδ hδ hδπ hB hd hparam t ht hK hKD
  have hkA:KA⊆U∩nativeCornerStrip (-(5*Real.pi/12)) (5*Real.pi/12):=by
    intro z hz
    have hp:z 1∈Icc 0 (Real.pi/3):=hz.2
    refine ⟨hk0 ⟨hz.1,hp.1,by linarith [hp.2,Real.pi_pos]⟩,?_⟩
    exact ⟨by linarith [hp.1,Real.pi_pos],by linarith [hp.2,Real.pi_pos]⟩
  have hkH:KH⊆U∩nativeCornerStrip (Real.pi/12) (11*Real.pi/12):=by
    intro z hz
    have hp:z 1∈Icc (Real.pi/6) (Real.pi/2):=hz.2
    refine ⟨hk0 ⟨hz.1,by linarith [hp.1,Real.pi_pos],hp.2⟩,?_⟩
    exact ⟨by linarith [hp.1,Real.pi_pos],by linarith [hp.2,Real.pi_pos]⟩
  have hQA:=corner_patch_source_zero A q sigma ψ hψ v hs hlA hq hv hc (cornerPackedRect_compact _ _ _ _) hkA
  have hWH:=corner_patch_source_zero H w sigma ψ hψ v hs hlH hw hv hc (cornerPackedRect_compact _ _ _ _) hkH
  have hLim:Tendsto (fun n=>(∫z in K0,‖planarGradient (sigma (ψ n)) z‖)+
      (∫z in KA,-Laplacian.laplacian (q (ψ n)) z)+(∫z in KH,-Laplacian.laplacian (w (ψ n)) z)) atTop (𝓝 0):=by
    simpa only [add_zero] using (hSig.add hQA).add hWH
  apply hLim.congr'
  filter_upwards [hψ.tendsto_atTop.eventually (tendsto_atTop.1 ht 0)] with n hn
  exact (nativeCorner_normalized_energy_integral (S (ψ n)) (T (ψ n)) left north hr
    ((hparam (ψ n)).1.trans_lt (half_lt_self (mul_pos (S (ψ n)).μ_pos Real.pi_pos)))
    (by linarith [Real.pi_pos]) hn).symm

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
