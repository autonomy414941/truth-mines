/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicTailMomentMeasure
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicCutoffLimitClosure

/-!
# A single measure for the finite family of actual chart energies

The energy estimate is summed over the genuine angular supports.
The disjoint union measure keeps exactly that same sum during
the regulator limit. Finiteness at a bootstrap stage is therefore
finiteness of the entire family, not an assumption on one chart
that might fail to control the other overlap terms.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset MeasureTheory
open scoped ContDiff Topology ENNReal

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

namespace HorizonShell4.AngularPartition
variable {S:HorizonShell4} (p:S.AngularPartition) {Ω:ℝ} {g:MetricField}
    (A:∀ i:Fin p.n,p.PreparedPiece (g:=g) Ω i)

def totalTailMeasure (T:ℝ):Measure (Fin p.n×E):=
  Measure.sum fun i=>(volume.restrict ((A i).tailRegion T)).map (Prod.mk i)

def totalTailEnergy (Γ:E4→ℝ) (sgn T:ℝ) (x:Fin p.n×E):ℝ≥0∞:=
  ((A x.1).tailRegion T).indicator (fun z=>ENNReal.ofReal ((A x.1).P.logFieldEnergy Γ sgn z)) x.2

lemma totalTail_lintegral (T:ℝ) (F:Fin p.n×E→ℝ≥0∞):
    (∫⁻ x,F x ∂p.totalTailMeasure A T)=
      ∑ i:Fin p.n,∫⁻ z in (A i).tailRegion T,F (i,z):=by
  rw [totalTailMeasure,lintegral_sum_measure,tsum_fintype]
  exact Finset.sum_congr rfl fun i _=>
    (measurableEmbedding_prodMk_left i).lintegral_map _

lemma totalTail_setLIntegral (T:ℝ) (s:Set (Fin p.n×E)) (hs:MeasurableSet s) (F:Fin p.n×E→ℝ≥0∞):
    (∫⁻ x in s,F x ∂p.totalTailMeasure A T)=
      ∑ i:Fin p.n,∫⁻ z in ((A i).tailRegion T∩(Prod.mk i) ⁻¹' s),F (i,z):=by
  rw [←lintegral_indicator hs,p.totalTail_lintegral]
  exact Finset.sum_congr rfl fun i _=>by
    have hi:MeasurableSet ((Prod.mk i) ⁻¹' s):=hs.preimage measurable_prodMk_left
    rw [show (fun z:E=>s.indicator F (i,z))=
      ((Prod.mk i) ⁻¹' s).indicator (fun z=>F (i,z)) by
        funext z
        by_cases hz:(i,z)∈s
        · rw [Set.indicator_of_mem hz,Set.indicator_of_mem (show z∈(Prod.mk i) ⁻¹' s from hz)]
        · rw [Set.indicator_of_notMem hz,Set.indicator_of_notMem (show z∉(Prod.mk i) ⁻¹' s from hz)],
      lintegral_indicator hi,Measure.restrict_restrict hi,inter_comm]

lemma totalTailEnergy_measurable {δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) (T:ℝ)
    (hd:∀ i:Fin p.n,(A i).tailRegion T⊆(A i).P.logDomain Γ):
    Measurable (p.totalTailEnergy A Γ sgn T):=by
  classical
  apply measurable_from_prod_countable_right
  intro i
  have h:ContinuousOn (fun z=>ENNReal.ofReal ((A i).P.logFieldEnergy Γ sgn z)) ((A i).tailRegion T):=
    ENNReal.continuous_ofReal.comp_continuousOn (((A i).logFieldEnergy_continuousOn hg hΩ hs).mono (hd i))
  exact h.measurable_piecewise continuous_zero.continuousOn ((A i).tailRegion_measurable T)

lemma totalTailEnergy_on {Γ:E4→ℝ} (sgn T:ℝ) (i:Fin p.n) {z:E}
    (hz:z∈(A i).tailRegion T):
    p.totalTailEnergy A Γ sgn T (i,z)=ENNReal.ofReal ((A i).P.logFieldEnergy Γ sgn z):=
  Set.indicator_of_mem hz _

lemma totalTailEnergy_ae_zero {Γ:E4→ℝ} {sgn T:ℝ}
    (h:∀ᵐ x∂p.totalTailMeasure A T,T+1<x.2 1→p.totalTailEnergy A Γ sgn T x=0):
    ∀ i:Fin p.n,∀ᵐ z∂(volume.restrict ((A i).tailRegion T)),T+1<z 1→(A i).P.logFieldEnergy Γ sgn z=0:=by
  intro i
  have hi:∀ᵐ x∂(volume.restrict ((A i).tailRegion T)).map (Prod.mk i),
      T+1<x.2 1→p.totalTailEnergy A Γ sgn T x=0:=
    Measure.ae_sum_iff.mp h i
  have he:∀ᵐ z∂(volume.restrict ((A i).tailRegion T)),
      T+1<z 1→p.totalTailEnergy A Γ sgn T (i,z)=0:=
    (measurableEmbedding_prodMk_left i).ae_map_iff.mp hi
  filter_upwards [he,ae_restrict_mem (μ:=volume) ((A i).tailRegion_measurable T)] with z hz hzT ht
  have hzero:=hz ht
  rw [p.totalTailEnergy_on A sgn T i hzT,ENNReal.ofReal_eq_zero] at hzero
  exact le_antisymm hzero ((A i).P.logFieldEnergy_nonneg Γ sgn z)

end HorizonShell4.AngularPartition
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
