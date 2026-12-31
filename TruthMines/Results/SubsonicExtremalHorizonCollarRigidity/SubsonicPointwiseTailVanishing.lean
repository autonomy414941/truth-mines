/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicTailTotalMeasure
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicPeriodicPointwise
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogVanishingToMetric

/-!
# Pointwise vanishing on the actual complete angular cover

Where a partition weight is nonzero, the corresponding transverse
chart subset is open and has the true full-support volume.
Continuity and periodicity upgrade the almost-everywhere result
there to all generator times. At an arbitrary point of a compact
support another chart has positive partition weight; the exact
overlap comparison transfers zero to the original chart as well.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset MeasureTheory
open scoped ContDiff Topology ENNReal

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

namespace HorizonShell4.AngularPartition.PreparedPiece
variable {S:HorizonShell4} {p:S.AngularPartition} {Ω:ℝ} {g:MetricField} {i:Fin p.n}
    (A:p.PreparedPiece (g:=g) Ω i)

def activeSpatialTail (Γ:E4→ℝ) (T:ℝ):Set E4:=
  A.P.logSpatialDomain Γ∩{y:E4|A.angularWeight (embed4 0 y)≠0}∩{y:E4|T<y 0}

lemma activeSpatialTail_open {δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (T:ℝ):IsOpen (A.activeSpatialTail Γ T):=by
  have hc:ContinuousOn (fun y:E4=>A.angularWeight (embed4 0 y)) (A.P.logSpatialDomain Γ):=
    (A.angularWeight_smooth Γ).continuousOn.comp
      (contDiff_embed4.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun y hy=>hy)
  exact (hc.isOpen_inter_preimage (A.P.logSpatialDomain_open hg) isOpen_ne).inter
    (isOpen_lt continuous_const (continuous_apply (0:I4)))

lemma activeSpatialTail_strip_subset {Γ:E4→ℝ} {T:ℝ} {z:E}
    (hz:proj4 z∈A.activeSpatialTail Γ (T+1)) (hv:z∈cylStrip (HorizonShell4.period Ω)):
    z∈A.tailRegion T:=by
  have hd:z∈A.P.logDomain Γ:=by
    rw [A.P.logDomain_eq_preimage A.periodic Γ]
    exact hz.1.1
  have he:A.angularWeight z=A.angularWeight (embed4 0 (proj4 z)):=by
    have h:=A.angularWeight_time (embed4 0 (proj4 z)) (z 0)
    rw [←congrFun (HorizonShell4.vTranslationFlow_eq_add (z 0)) (embed4 0 (proj4 z)),
      HorizonShell4.vTranslationFlow,proj4_embed4,embed4_zero_coord,zero_add,embed4_proj4] at h
    exact h
  exact ⟨A.angularWeight_active Γ hd (he.symm ▸ hz.1.2),hv,by
    have ht:T+1<z 1:=hz.2
    linarith⟩

lemma logField_periodic {δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) {y:E4} (hy:y∈A.P.logSpatialDomain Γ):
    Function.Periodic (fun v=>A.P.logFieldEnergy Γ sgn (embed4 v y)) (HorizonShell4.period Ω):=by
  intro v
  have hz:embed4 v y∈A.P.logDomain Γ:=by
    rw [A.P.logDomain_eq_preimage A.periodic Γ];simpa only [Set.mem_preimage,proj4_embed4] using hy
  have he:embed4 (v+HorizonShell4.period Ω) y=embed4 v y+HorizonShell4.period Ω • e 0:=by
    rw [←congrFun (HorizonShell4.vTranslationFlow_eq_add _) (embed4 v y),
      HorizonShell4.vTranslationFlow,embed4_zero_coord,proj4_embed4]
  unfold PreparedRadialFrame.logFieldEnergy
  dsimp only
  rw [he]
  exact Finset.sum_congr rfl fun q _=>by rw [A.P.logVariation_periodic hg hΩ A.periodic hs hz]

theorem activeTail_field_zero {δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) (T:ℝ)
    (hae:∀ᵐ z∂(volume.restrict (A.tailRegion T)),T+1<z 1→A.P.logFieldEnergy Γ sgn z=0):
    ∀ z:E,proj4 z∈A.activeSpatialTail Γ (T+1)→A.P.logFieldEnergy Γ sgn z=0:=by
  let P:=HorizonShell4.period Ω
  let O:=A.activeSpatialTail Γ (T+1)
  let K:=cylStrip P∩proj4 ⁻¹' O
  have hO:IsOpen O:=A.activeSpatialTail_open hg _
  have hK:MeasurableSet K:=(cylStrip_measurable _).inter (hO.measurableSet.preimage continuous_proj4.measurable)
  have hKsub:K⊆A.tailRegion T:=fun _ h=>A.activeSpatialTail_strip_subset h.2 h.1
  have hKae:∀ᵐ z∂volume.restrict K,A.P.logFieldEnergy Γ sgn z=0:=by
    filter_upwards [hae.filter_mono (ae_mono (Measure.restrict_mono hKsub le_rfl)),
      ae_restrict_mem (μ:=volume) hK] with z hz hzK
    exact hz hzK.2.2
  have hepre:embed4Equiv ⁻¹' K=Icc 0 P×ˢ O:=by
    ext x
    simp [K,cylStrip,embed4Equiv_apply]
  have hMP:=embed4Equiv_preserving.restrict_preimage_emb embed4Equiv.measurableEmbedding K
  have heq:((volume.restrict (Icc 0 P)).prod (volume.restrict O)).map embed4Equiv=volume.restrict K:=by
    rw [Measure.prod_restrict,←hepre,←Measure.volume_eq_prod]
    exact hMP.map_eq
  have hae':(fun x:ℝ×E4=>A.P.logFieldEnergy Γ sgn (embed4 x.1 x.2))=ᵐ[
      (volume.restrict (Icc 0 P)).prod (volume.restrict O)] (fun _=>0):=by
    have hh:∀ᵐ z∂((volume.restrict (Icc 0 P)).prod (volume.restrict O)).map embed4Equiv,
        A.P.logFieldEnergy Γ sgn z=0:=heq.symm ▸ hKae
    have h:=embed4Equiv.measurableEmbedding.ae_map_iff.mp hh
    filter_upwards [h] with x hx
    rw [embed4Equiv_apply] at hx
    exact hx
  exact periodic_cylinder_eq_zero (HorizonShell4.period_pos hΩ) hO
    ((A.logFieldEnergy_continuousOn hg hΩ hs).mono (fun z hz=>by
      rw [A.P.logDomain_eq_preimage A.periodic Γ]
      exact hz.1.1))
    (fun v y hy=>A.logField_periodic hg hΩ hs hy.1.1 v) hae'

end HorizonShell4.AngularPartition.PreparedPiece

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
