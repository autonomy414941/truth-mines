/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogOverlapTail
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLocalizedEquations

/-!
# Compact actual tail integration

The compact spatial band of a localized test is exactly the
finite logarithmic band over its true compact angular support.
Every integral of a continuous localized expression is therefore
an integral over a compact actual chart, and agrees with its
nonnegative Lebesgue integral when the expression is nonnegative.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix MeasureTheory
open scoped ContDiff Topology ENNReal

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
open NormalChart4

namespace HorizonShell4.AngularPartition.PreparedPiece
variable {S:HorizonShell4} {p:S.AngularPartition} {Ω:ℝ} {g:MetricField} {i:Fin p.n}
    (A:p.PreparedPiece (g:=g) Ω i)

def bandRegion (T N:ℝ):Set E:=A.tailRegion T∩{z:E|z 1≤N}

lemma bandRegion_eq (T N:ℝ):
    A.bandRegion T N=(fun x:E×(ℝ×ℝ)=>x.1+x.2.1 • e 0+x.2.2 • e 1) ''
      (p.baseSpacetime i×ˢ (Icc (0:ℝ) (HorizonShell4.period Ω)×ˢ Icc T N)):=by
  ext z
  constructor
  · rintro ⟨⟨hb,hv,ht⟩,hN⟩
    exact ⟨(A.logBase z,z 0,z 1),⟨hb,hv,⟨ht,hN⟩⟩,A.logBase_reconstruct z⟩
  · rintro ⟨⟨b,v,t⟩,⟨hb,hv,ht⟩,rfl⟩
    have hh:b 0=0∧b 1=0:=p.baseSpacetime_zero i hb
    obtain ⟨h0,h1⟩:=hh
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · rwa [A.logBase_reconstruct_coordinates hb]
    · change (b+v • e 0+t • e 1) 0∈Icc 0 (HorizonShell4.period Ω)
      rw [show (b+v • e 0+t • e 1) 0=v by simp [h0,e]]
      exact hv
    · change T≤(b+v • e 0+t • e 1) 1
      rw [show (b+v • e 0+t • e 1) 1=t by simp [h1,e]]
      exact ht.1
    · change (b+v • e 0+t • e 1) 1≤N
      rw [show (b+v • e 0+t • e 1) 1=t by simp [h1,e]]
      exact ht.2

lemma bandRegion_compact (T N:ℝ):IsCompact (A.bandRegion T N):=by
  rw [A.bandRegion_eq]
  exact ((p.baseSpacetime_compact i).prod (isCompact_Icc.prod isCompact_Icc)).image
    ((continuous_fst.add ((continuous_fst.comp continuous_snd).smul continuous_const)).add
      ((continuous_snd.comp continuous_snd).smul continuous_const))

lemma spatialBand_iff (T N:ℝ) (z:E):
    proj4 z∈A.spatialBand T N ↔ A.logBase z∈p.baseSpacetime i∧z 1∈Icc T N:=by
  constructor
  · rintro ⟨⟨b,t⟩,⟨hb,ht⟩,he⟩
    have hb0:b 0=0∧b 1=0:=p.baseSpacetime_zero i hb
    have hz: z=b+z 0 • e 0+t • e 1:=by
      funext a
      refine Fin.cases ?_ (fun j=>?_) a
      · simp [hb0.1,e]
      · have h:=congrFun he j
        change (b+t • e 1) j.succ=z j.succ at h
        simpa [e,Fin.succ_ne_zero] using h.symm
    have ht':z 1=t:=by rw [hz];simp [hb0.2,e]
    refine ⟨?_,ht' ▸ ht⟩
    rw [hz,A.logBase_reconstruct_coordinates hb]
    exact hb
  · rintro ⟨hb,ht⟩
    refine ⟨(A.logBase z,z 1),⟨hb,ht⟩,?_⟩
    funext j
    have h:=congrFun (A.logBase_reconstruct z) j.succ
    simpa [e,Fin.succ_ne_zero,proj4] using h

lemma bandRegion_strip (T N:ℝ):
    A.bandRegion T N=cylStrip (HorizonShell4.period Ω)∩(proj4 ⁻¹' A.spatialBand T N):=by
  ext z
  simp only [bandRegion,tailRegion,Set.mem_inter_iff,Set.mem_ofPred_eq,Set.mem_preimage,A.spatialBand_iff,Set.mem_Icc]
  tauto

lemma finiteBand_integrable {T N:ℝ} {f:E→ℝ}
    (hf:ContinuousOn f (A.bandRegion T N))
    (hzero:∀ z∈A.tailRegion T,z∉A.bandRegion T N→f z=0):
    IntegrableOn f (A.tailRegion T) volume:=by
  have hK:=A.bandRegion_compact T N
  have hi:IntegrableOn f (A.bandRegion T N) volume:=hf.integrableOn_compact hK
  have hfi:Integrable ((A.bandRegion T N).indicator f) (volume.restrict (A.tailRegion T)):=by
    have h:=hi.integrable_indicator hK.measurableSet
    exact h.mono_measure Measure.restrict_le_self
  refine hfi.congr ?_
  filter_upwards [ae_restrict_mem (μ:=volume) (A.tailRegion_measurable T)] with z hz
  by_cases hb:z∈A.bandRegion T N
  · rw [Set.indicator_of_mem hb]
  · rw [Set.indicator_of_notMem hb,hzero z hz hb]

lemma cylIntegral_eq_band {T N:ℝ} {f:E→ℝ}
    (_hf:ContinuousOn f (A.bandRegion T N))
    (hzero:∀ z∈cylStrip (HorizonShell4.period Ω),z∉A.bandRegion T N→f z=0):
    cylIntegral (HorizonShell4.period Ω) f=∫ z in A.bandRegion T N,f z:=by
  rw [cylIntegral_eq_strip]
  have hK:=A.bandRegion_compact T N
  have hsubset:A.bandRegion T N⊆cylStrip (HorizonShell4.period Ω):=by
    rw [A.bandRegion_strip];exact inter_subset_left
  have he:(A.bandRegion T N).indicator f=ᵐ[volume.restrict (cylStrip (HorizonShell4.period Ω))] f:=by
    filter_upwards [ae_restrict_mem (μ:=volume) (cylStrip_measurable _)] with z hz
    by_cases hb:z∈A.bandRegion T N
    · rw [Set.indicator_of_mem hb]
    · rw [Set.indicator_of_notMem hb,hzero z hz hb]
  rw [←integral_congr_ae he,integral_indicator hK.measurableSet,
    Measure.restrict_restrict hK.measurableSet,inter_eq_left.mpr hsubset]

lemma tailIntegral_eq_band {T N:ℝ} {f:E→ℝ}
    (hzero:∀ z∈A.tailRegion T,z∉A.bandRegion T N→f z=0):
    (∫ z in A.tailRegion T,f z)=(∫ z in A.bandRegion T N,f z):=by
  have hK:=A.bandRegion_compact T N
  have he:(A.bandRegion T N).indicator f=ᵐ[volume.restrict (A.tailRegion T)] f:=by
    filter_upwards [ae_restrict_mem (μ:=volume) (A.tailRegion_measurable T)] with z hz
    by_cases hb:z∈A.bandRegion T N
    · rw [Set.indicator_of_mem hb]
    · rw [Set.indicator_of_notMem hb,hzero z hz hb]
  rw [←integral_congr_ae he,integral_indicator hK.measurableSet,
    Measure.restrict_restrict hK.measurableSet,inter_eq_left.mpr (show A.bandRegion T N⊆A.tailRegion T from inter_subset_left)]

lemma finiteBand_lintegral_ofReal {T N:ℝ} {f:E→ℝ}
    (hf:ContinuousOn f (A.bandRegion T N))
    (hzero:∀ z∈A.tailRegion T,z∉A.bandRegion T N→f z=0)
    (hpos:∀ z∈A.tailRegion T,0≤f z):
    (∫⁻ z in A.tailRegion T,ENNReal.ofReal (f z))=
      ENNReal.ofReal (∫ z in A.tailRegion T,f z):=by
  have hi:=A.finiteBand_integrable hf hzero
  have hp:0≤ᵐ[volume.restrict (A.tailRegion T)] f:=by
    filter_upwards [ae_restrict_mem (μ:=volume) (A.tailRegion_measurable T)] with z hz
    exact hpos z hz
  exact (ofReal_integral_eq_lintegral_ofReal hi hp).symm

end HorizonShell4.AngularPartition.PreparedPiece
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
