/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicTailIntegral

/-!
# Transferring finite component estimates to the actual radial band

All localized test expressions have support in the same compact
spatial band. Their cylinder-integral sums are ordinary integrals
of the component sums there. The two radial boundary indicators
are integrated over the actual lower and upper annuli; these
identities preserve the exact measure used in the cutoff limit.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset MeasureTheory
open scoped Topology ENNReal

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

namespace HorizonShell4.AngularPartition.PreparedPiece
variable {S:HorizonShell4} {p:S.AngularPartition} {Ω:ℝ} {g:MetricField} {i:Fin p.n}
    (A:p.PreparedPiece (g:=g) Ω i)

theorem cylIntegral_sum_band {ι:Type*} [Fintype ι] {T N:ℝ} (F:ι→E→ℝ)
    (hF:∀ q,ContinuousOn (F q) (A.bandRegion T N))
    (hz:∀ q z,z∈cylStrip (HorizonShell4.period Ω)→z∉A.bandRegion T N→F q z=0):
    (∑ q:ι,cylIntegral (HorizonShell4.period Ω) (F q))=
      ∫ z in A.bandRegion T N,∑ q:ι,F q z:=by
  simp_rw [A.cylIntegral_eq_band (hF _) (hz _)]
  rw [integral_finsetSum _ (fun q _=>(hF q).integrableOn_compact (A.bandRegion_compact T N))]

def radialBoundarySet (T N:ℝ):Set E:={z:E|z 1∈Icc T (T+1)∪Icc (N-1) N}

noncomputable def boundaryIndicator (T N:ℝ) (z:E):ℝ:=
  (radialBoundarySet T N).indicator (fun _=>1) z

lemma boundaryIndicator_nonneg (T N:ℝ) (z:E):0≤boundaryIndicator T N z:=by
  unfold boundaryIndicator
  by_cases h:z∈radialBoundarySet T N
  · simp [h]
  · simp [h]

lemma boundaryIndicator_square (T N:ℝ) (z:E):(boundaryIndicator T N z)^2=boundaryIndicator T N z:=by
  unfold boundaryIndicator
  by_cases h:z∈radialBoundarySet T N <;> simp [h]

lemma radialBoundarySet_measurable (T N:ℝ):MeasurableSet (radialBoundarySet T N):=
  (measurableSet_Icc.union measurableSet_Icc).preimage (measurable_pi_apply _)

lemma boundaryIndicator_mul_integrable {T N:ℝ} {F:E→ℝ}
    (hF:ContinuousOn F (A.bandRegion T N)):
    IntegrableOn (fun z=>boundaryIndicator T N z*F z) (A.bandRegion T N) volume:=by
  have hi:IntegrableOn F (A.bandRegion T N∩radialBoundarySet T N) volume:=
    (hF.integrableOn_compact (A.bandRegion_compact T N)).mono_set inter_subset_left
  have h:Integrable ((radialBoundarySet T N).indicator F) (volume.restrict (A.bandRegion T N)):=by
    apply IntegrableOn.integrable_indicator _ (radialBoundarySet_measurable _ _)
    rw [IntegrableOn,Measure.restrict_restrict (radialBoundarySet_measurable _ _),inter_comm]
    exact hi
  exact h.congr (ae_of_all _ fun z=>by
    unfold boundaryIndicator
    by_cases hz:z∈radialBoundarySet T N <;> simp [hz])

theorem boundaryIntegral_le_two_annuli {T N:ℝ} (hN:T+1≤N-1) {F:E→ℝ}
    (hF:ContinuousOn F (A.bandRegion T N)) (hpos:∀ z∈A.bandRegion T N,0≤F z):
    (∫ z in A.bandRegion T N,boundaryIndicator T N z*F z)≤
      (∫ z in (A.tailRegion T∩{z:E|z 1≤T+1}),F z)+
      (∫ z in (A.tailRegion T∩{z:E|z 1∈Icc (N-1) N}),F z):=by
  have hB:MeasurableSet (A.bandRegion T N):=(A.bandRegion_compact T N).measurableSet
  let L:={z:E|z 1≤T+1}
  let U:={z:E|z 1∈Icc (N-1) N}
  have hL:MeasurableSet L:=measurableSet_le (measurable_pi_apply _) measurable_const
  have hU:MeasurableSet U:=measurableSet_Icc.preimage (measurable_pi_apply _)
  have hLsub:A.tailRegion T∩L⊆A.bandRegion T N:=fun _ h=>
    ⟨h.1,(show _≤T+1 from h.2).trans (by linarith)⟩
  have hUsub:A.tailRegion T∩U⊆A.bandRegion T N:=fun _ h=>⟨h.1,h.2.2⟩
  have hLeq:A.bandRegion T N∩L=A.tailRegion T∩L:=by
    ext z;constructor
    · exact fun h=>⟨h.1.1,h.2⟩
    · exact fun h=>⟨hLsub h,h.2⟩
  have hUeq:A.bandRegion T N∩U=A.tailRegion T∩U:=by
    ext z;constructor
    · exact fun h=>⟨h.1.1,h.2⟩
    · exact fun h=>⟨hUsub h,h.2⟩
  have hi:IntegrableOn F (A.bandRegion T N) volume:=hF.integrableOn_compact (A.bandRegion_compact T N)
  have hiL:Integrable (L.indicator F) (volume.restrict (A.bandRegion T N)):=by
    apply IntegrableOn.integrable_indicator _ hL
    exact Integrable.integrableOn hi
  have hiU:Integrable (U.indicator F) (volume.restrict (A.bandRegion T N)):=by
    apply IntegrableOn.integrable_indicator _ hU
    exact Integrable.integrableOn hi
  have hmon:∀ᵐ z∂volume.restrict (A.bandRegion T N),
      boundaryIndicator T N z*F z≤L.indicator F z+U.indicator F z:=by
    filter_upwards [ae_restrict_mem (μ:=volume) hB] with z hz
    have hzF:=hpos z hz
    by_cases hl:z∈L <;> by_cases hu:z∈U
    · by_cases h:z∈radialBoundarySet T N <;> simp [boundaryIndicator,hl,hu,h,hzF]
    · by_cases h:z∈radialBoundarySet T N <;> simp [boundaryIndicator,hl,hu,h,hzF]
    · by_cases h:z∈radialBoundarySet T N <;> simp [boundaryIndicator,hl,hu,h,hzF]
    · have h:z∉radialBoundarySet T N:=by
        intro h
        rcases h with h|h
        · exact hl h.2
        · exact hu h
      simp [boundaryIndicator,hl,hu,h]
  have h:=integral_mono_ae (A.boundaryIndicator_mul_integrable hF) (hiL.add hiU) hmon
  change (∫ z in A.bandRegion T N,boundaryIndicator T N z*F z)≤
    (∫ z in A.bandRegion T N,L.indicator F z+U.indicator F z) at h
  rw [integral_add hiL hiU,integral_indicator hL,integral_indicator hU,
    Measure.restrict_restrict hL,Measure.restrict_restrict hU,inter_comm L,inter_comm U,
    hLeq,hUeq] at h
  exact h

end HorizonShell4.AngularPartition.PreparedPiece
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
