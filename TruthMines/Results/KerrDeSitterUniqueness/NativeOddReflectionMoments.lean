/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeZeroTraceOddPoisson
import Mathlib.Tactic

/-! # Actual moments of the zero-trace odd extension

The two literal indicator pieces have disjoint support and the
reflection preserves Lebesgue measure. This gives the ordinary
factor-two moment bound on the signed rectangle and its interior
balls. No weak equation or continuous representative is assumed.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff ENNReal NNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- Actual reflected moments on a genuine signed rectangle are
at most twice the original positive rectangle moment. -/
theorem zeroTraceOddExtension_rect_moment {r a b k:ℝ}(hk:0<k)
    (u:E₂→ℝ)(hi:IntegrableOn (fun z=>|u z|^k) (cornerPackedRect a b 0 r)):
    IntegrableOn (fun z=>|zeroTraceOddExtension r u z|^k) (cornerPackedRect a b (-r) r)∧
      (∫z in cornerPackedRect a b (-r) r,|zeroTraceOddExtension r u z|^k)≤
        2*(∫z in cornerPackedRect a b 0 r,|u z|^k):=by
  let U:=nativeCornerStrip 0 r
  let K:=cornerPackedRect a b (-r) r
  let A:=cornerPackedRect a b 0 r
  let R:=angularReflect 0
  let V:=fun z=>|u z|^k
  let P:=U.indicator V
  have hUm:MeasurableSet U:=(nativeCornerStrip_open ..).measurableSet
  have he:R⁻¹'K=K:=by
    ext z
    change R z 0∈Icc a b∧R z 1∈Icc (-r) r ↔ z 0∈Icc a b∧z 1∈Icc (-r) r
    change (angularReflect 0 z) 0∈Icc a b∧(angularReflect 0 z) 1∈Icc (-r) r ↔ _
    rw [(angularReflect_coords 0 z).1,(angularReflect_coords 0 z).2,mul_zero,zero_sub]
    constructor <;> rintro ⟨hx,hy⟩ <;> exact ⟨hx,⟨by linarith [hy.2],by linarith [hy.1]⟩⟩
  have hdis(z:E₂)(hz:z∈U):R z∉U:=by
    intro h
    have J:=h.1
    change 0<(angularReflect 0 z) 1 at J
    rw [(angularReflect_coords 0 z).2,mul_zero,zero_sub] at J
    linarith [hz.1]
  have hp:IntegrableOn P K:=by
    apply (integrable_indicator_iff hUm).2
    change Integrable V ((volume.restrict K).restrict U)
    rw [Measure.restrict_restrict hUm]
    exact hi.mono_set (fun z hz=>⟨hz.2.1,hz.1.1.le,hz.1.2.le⟩)
  have hR:=((angularReflect_preserving 0).integrableOn_comp_preimage R.measurableEmbedding).2 hp
  change IntegrableOn (P∘R) (R⁻¹'K) at hR
  rw [he] at hR
  have e:(fun z=>|zeroTraceOddExtension r u z|^k)=fun z=>P z+P (R z):=by
    funext z
    unfold zeroTraceOddExtension
    change |U.indicator u z-U.indicator u (R z)|^k=P z+P (R z)
    by_cases hz:z∈U
    · have h:=hdis z hz
      rw [indicator_of_mem hz,indicator_of_notMem h,sub_zero,show P z=V z from indicator_of_mem hz _,
        show P (R z)=0 from indicator_of_notMem h _,add_zero]
    · by_cases h:R z∈U
      · rw [indicator_of_notMem hz,indicator_of_mem h,zero_sub,abs_neg,show P z=0 from indicator_of_notMem hz _,
          show P (R z)=V (R z) from indicator_of_mem h _,zero_add]
      · rw [indicator_of_notMem hz,indicator_of_notMem h,sub_zero,abs_zero,Real.zero_rpow hk.ne',
          show P z=0 from indicator_of_notMem hz _,show P (R z)=0 from indicator_of_notMem h _,add_zero]
  rw [e]
  refine ⟨hp.add hR,?_⟩
  have hCV:(∫z in K,P (R z))=∫z in K,P z:=by
    conv_lhs => rw [←he]
    exact (angularReflect_preserving 0).setIntegral_preimage_emb R.measurableEmbedding P K
  have hSub:U∩K⊆A:=fun z hz=>⟨hz.2.1,hz.1.1.le,hz.1.2.le⟩
  have hMass:(∫z in K,P z)≤∫z in A,V z:=by
    change (∫z,U.indicator V z ∂(volume.restrict K))≤_
    rw [integral_indicator hUm,Measure.restrict_restrict hUm]
    exact setIntegral_mono_set hi (Eventually.of_forall fun z=>Real.rpow_nonneg (abs_nonneg _) _) hSub.eventuallySubset
  change (∫z in K,P z+(P∘R) z)≤2*(∫z in A,V z)
  rw [integral_add hp hR]
  change (∫z in K,P z)+(∫z in K,P (R z))≤2*(∫z in A,V z)
  rw [hCV]
  linarith

/-- In a true fixed-width signed strip, the interior ball is
contained in a signed unit rectangle. The reflected function has
actual ordinary moments and MemLp there, from the given positive
unit rectangle integrability. -/
theorem zeroTraceOddExtension_ball_moment {r R k N:ℝ}
    (_hR:0<R)(hRr:8*R≤r)(hR1:16*R≤1)(hk:0<k)
    (u:E₂→ℝ)(t:ℝ)
    (hiu:IntegrableOn u (cornerPackedRect (t-8*R) (t-8*R+1) 0 r))
    (hi:IntegrableOn (fun z=>|u z|^k) (cornerPackedRect (t-8*R) (t-8*R+1) 0 r))
    (hN:(∫z in cornerPackedRect (t-8*R) (t-8*R+1) 0 r,|u z|^k)≤N):
    let w:=zeroTraceOddExtension r u
    let B:=ball (microscopicEuclidean (t,0)) (8*R)
    IntegrableOn w B∧IntegrableOn (fun z=>|w z|^k) B∧
      (∫z in B,|w z|^k)≤2*N∧MemLp w (ENNReal.ofReal k) (volume.restrict B):=by
  intro w B
  let K:=cornerPackedRect (t-8*R) (t-8*R+1) (-r) r
  have hsub:B⊆K:=by
    intro z hz
    have hd:‖z-microscopicEuclidean (t,0)‖<8*R:=hz
    have H0:=microscopic_coordinate_abs_le (z-microscopicEuclidean (t,0)) 0
    have H1:=microscopic_coordinate_abs_le (z-microscopicEuclidean (t,0)) 1
    change |z 0-t|≤‖z-microscopicEuclidean (t,0)‖ at H0
    change |z 1-0|≤‖z-microscopicEuclidean (t,0)‖ at H1
    rw [sub_zero] at H1
    have J0:=abs_le.mp (H0.trans hd.le)
    have J1:=abs_le.mp (H1.trans hd.le)
    exact ⟨⟨by linarith [J0.1],by linarith [J0.2]⟩,
      ⟨by linarith [J1.1],by linarith [J1.2]⟩⟩
  have hw:IntegrableOn w K:=zeroTraceOddExtension_integrableOn_rect u hiu
  have H:=zeroTraceOddExtension_rect_moment hk u hi
  have hIB:IntegrableOn (fun z=>|w z|^k) B:=H.1.mono_set hsub
  refine ⟨hw.mono_set hsub,hIB,?_,?_⟩
  · exact (setIntegral_mono_set H.1 (Eventually.of_forall fun z=>Real.rpow_nonneg (abs_nonneg _) _) hsub.eventuallySubset).trans
      (H.2.trans (mul_le_mul_of_nonneg_left hN (by norm_num)))
  · have hm:(AEStronglyMeasurable w (volume.restrict B)):=(hw.mono_set hsub).aestronglyMeasurable
    apply (integrable_norm_rpow_iff hm (by simp [hk]) ENNReal.ofReal_ne_top).mp
    simpa [IntegrableOn,Real.norm_eq_abs,ENNReal.toReal_ofReal hk.le] using hIB

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
