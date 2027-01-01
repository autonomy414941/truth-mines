/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerScalarLimit
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEscapingTraceGeometry
import Mathlib.Tactic

/-! # The true even symmetries pass to the scalar limit

A compact subset of an available reflection neighbourhood and its
reflected image both lie in the expanded strip. Measure preservation
transfers the strong L¹ errors. The fixed countable disk cover gives
the resulting almost-everywhere equality on the whole neighbourhood.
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

def cornerPackedReflection (e:ℝ):E₂≃ᵐ E₂:=
  (microscopicMeasureEquiv.symm.trans (cornerThetaReflectEquiv e)).trans microscopicMeasureEquiv

theorem cornerPackedReflection_apply (e:ℝ)(z:E₂):
    cornerPackedReflection e z=microscopicEuclidean (z 0,2*e-z 1):=rfl

theorem cornerPackedReflection_preserving (e:ℝ):
    MeasurePreserving (cornerPackedReflection e) volume volume:=
  microscopicMeasureEquiv_preserving.comp
    ((cornerThetaReflect_preserving e).comp microscopicMeasureEquiv_preserving.symm)

theorem cornerPackedReflection_continuous (e:ℝ):Continuous (cornerPackedReflection e):=by
  rw [show (cornerPackedReflection e:E₂→E₂)=microscopicEuclidean∘cornerThetaReflect e∘euclideanPlane from rfl]
  exact microscopicEuclidean_smooth.continuous.comp ((cornerThetaReflect_smooth e).continuous.comp euclideanPlane.continuous)

private theorem scalar_compact_reflection_ae (e:ℝ)(s:ℕ→E₂→ℝ)(v:E₂→ℝ)
    (hs:∀n,Continuous (s n))(he:∀n z,s n (cornerPackedReflection e z)=s n z)
    {K:Set E₂}(hK:IsCompact K)
    (hv:IntegrableOn v K)(hvr:IntegrableOn v ((cornerPackedReflection e) '' K))
    (hL:Tendsto (fun n=>∫z in K,|s n z-v z|) atTop (𝓝 0))
    (hR:Tendsto (fun n=>∫z in (cornerPackedReflection e) '' K,|s n z-v z|) atTop (𝓝 0)):
    (fun z=>v (cornerPackedReflection e z))=ᵐ[volume.restrict K] v:=by
  let r:=cornerPackedReflection e
  let J:=r '' K
  let f:=fun z=>|v (r z)-v z|
  have hJ:IsCompact J:=hK.image (cornerPackedReflection_continuous e)
  have hpre:r ⁻¹' J=K:=r.injective.preimage_image K
  have htr(a:E₂→ℝ)(ha:IntegrableOn a J):
      IntegrableOn (a∘r) K∧(∫z in K,a (r z))=∫z in J,a z:=by
    rw [←hpre]
    exact ⟨((cornerPackedReflection_preserving e).integrableOn_comp_preimage r.measurableEmbedding).mpr ha,
      (cornerPackedReflection_preserving e).setIntegral_preimage_emb r.measurableEmbedding a J⟩
  have hf:IntegrableOn f K volume:=((htr v hvr).1.sub hv).abs
  have hB(n:ℕ):(∫z in K,f z)≤(∫z in K,|s n z-v z|)+(∫z in J,|s n z-v z|):=by
    have hA:IntegrableOn (fun z=>|s n z-v z|) K:=(((hs n).continuousOn.integrableOn_compact hK).sub hv).abs
    have hBr:IntegrableOn (fun z=>|s n z-v z|) J:=(((hs n).continuousOn.integrableOn_compact hJ).sub hvr).abs
    obtain ⟨hC,hCi⟩:=htr _ hBr
    calc
      (∫z in K,f z)≤∫z in K,|s n (r z)-v (r z)|+|s n z-v z|:=by
        apply setIntegral_mono_on hf (hC.add hA) hK.measurableSet
        intro z _
        change |v (r z)-v z|≤|s n (r z)-v (r z)|+|s n z-v z|
        have H:=abs_sub_le (v (r z)) (s n (r z)) (v z)
        rw [abs_sub_comm (v (r z)) (s n (r z))] at H
        have E:s n (r z)=s n z:=he n z
        rw [←E]
        exact H
      _=(∫z in K,|s n (r z)-v (r z)|)+(∫z in K,|s n z-v z|):=integral_add hC hA
      _=_:=by rw [hCi,add_comm]
  have hS:Tendsto (fun n=>(∫z in K,|s n z-v z|)+(∫z in J,|s n z-v z|)) atTop (𝓝 0):=by
    simpa only [add_zero] using hL.add hR
  have hzero:(∫z in K,f z)=0:=le_antisymm
    (le_of_tendsto hS (Eventually.of_forall hB)) (integral_nonneg fun _=>abs_nonneg _)
  have ha:∀ᵐ z ∂volume.restrict K,f z=0:=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _=>abs_nonneg _) hf).mp hzero
  exact ha.mono fun z hz=>sub_eq_zero.mp (abs_eq_zero.mp hz)

/-- The limit agrees with its reflection on an entire available seam
neighbourhood. The actual local scalar convergence is the only
analytic premise. -/
theorem cornerScalar_even_limit (e eps:ℝ)(heps:0<eps)(s:ℕ→E₂→ℝ)(v:E₂→ℝ)
    (hs:∀n,Continuous (s n))(he:∀n z,s n (cornerPackedReflection e z)=s n z)
    (hU:nativeCornerStrip (e-eps) (e+eps)⊆nativeCornerStrip cornerExpandedLower (2*Real.pi/3))
    (hL:∀K:Set E₂,IsCompact K→K⊆nativeCornerStrip cornerExpandedLower (2*Real.pi/3)→
      IntegrableOn v K∧Tendsto (fun n=>∫z in K,|s n z-v z|) atTop (𝓝 0)):
    ∀ᵐ z ∂volume,|z 1-e|<eps→v (cornerPackedReflection e z)=v z:=by
  let U:=nativeCornerStrip (e-eps) (e+eps)
  obtain ⟨D⟩:=exists_nativeCornerStripDiskCover (show e-eps<e+eps by linarith)
  have hmaps:MapsTo (cornerPackedReflection e) U U:=by
    intro z hz
    have H:(e-eps<z 1)∧z 1<e+eps:=hz
    rw [cornerPackedReflection_apply]
    change e-eps<2*e-z 1∧2*e-z 1<e+eps
    exact ⟨by linarith [H.2],by linarith [H.1]⟩
  have hlocal(j:ℕ):(fun z=>v (cornerPackedReflection e z))=ᵐ[volume.restrict (ball (D.center j) (D.radius j))] v:=by
    let K:=closedBall (D.center j) (D.radius j)
    have hK:IsCompact K:=isCompact_closedBall _ _
    have hKsub:K⊆U:=(closedBall_subset_closedBall (by linarith [D.positive j]:
      D.radius j≤4*D.radius j)).trans (D.closedBall_four_subset j)
    have hR:IsCompact (cornerPackedReflection e '' K):=hK.image (cornerPackedReflection_continuous e)
    have hRsub:cornerPackedReflection e '' K⊆U:=by
      rintro _ ⟨z,hz,rfl⟩;exact hmaps (hKsub hz)
    obtain ⟨hI,hLimit⟩:=hL K hK (hKsub.trans hU)
    obtain ⟨hIR,hLimitR⟩:=hL _ hR (hRsub.trans hU)
    exact ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall
      (scalar_compact_reflection_ae e s v hs he hK hI hIR hLimit hLimitR)
  have hAll:(fun z=>v (cornerPackedReflection e z))=ᵐ[volume.restrict (⋃j,ball (D.center j) (D.radius j))] v:=
    (ae_eq_restrict_iUnion_iff _ _ _).mpr hlocal
  have hRestr:(fun z=>v (cornerPackedReflection e z))=ᵐ[volume.restrict U] v:=
    ae_restrict_of_ae_restrict_of_subset D.cover hAll
  have hAE:∀ᵐ z ∂volume,z∈U→v (cornerPackedReflection e z)=v z:=
    (ae_restrict_iff' (nativeCornerStrip_open _ _).measurableSet).mp hRestr
  exact hAE.mono fun z hz h=>hz (by obtain ⟨h1,h2⟩:=abs_lt.mp h;exact ⟨by linarith,by linarith⟩)

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
