/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicActualOverlapComparison
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicPreparedHelicalTube

/-!
# Compact overlap tubes between distinct normal charts

At radius zero the common compact angular support lies in both
prepared chart domains. The actual chart transition is
continuous, and all domains are independent of generator time.
The compact tube lemma gives a single strictly positive radius
and an open generator-saturated neighborhood of the entire
overlap on which the genuine chart transition maps between the
two prepared cylinders. This supplies the geometric premises of
the actual overlap comparison without an extra collar assumption.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

namespace NormalChart4
variable {S:HorizonShell4} (c d:NormalChart4 S)

lemma helicalOverlap_time_cross (Ω s t:ℝ) (z:E):
    z∈c.helicalOverlap d Ω s↔z+t • e 0∈c.helicalOverlap d Ω s:=by
  rw [←congrFun (HorizonShell4.vTranslationFlow_eq_add t) z]
  simp [helicalOverlap,spacetimeDomain,helicalSpatial,HorizonShell4.vTranslationFlow]

lemma helicalChartMap_time_cross (Ω s t:ℝ) (z:E):
    c.helicalChartMap d Ω s (HorizonShell4.vTranslationFlow t z)=
      HorizonShell4.vTranslationFlow t (c.helicalChartMap d Ω s z):=by
  simp only [helicalChartMap,HorizonShell4.vTranslationFlow,proj4_embed4,embed4_zero_coord]
  congr 1
  ring

end NormalChart4

namespace PreparedRadialFrame
variable {S:HorizonShell4} {c d:NormalChart4 S} {g:MetricField}
    (P:PreparedRadialFrame c g) (Q:PreparedRadialFrame d g)

theorem exists_crossChart_tube {Ω:ℝ} (hP:P.Periodic Ω) (hQ:Q.Periodic Ω)
    {K:Set E} (hK:IsCompact K) (hK0:∀ z∈K,z 0=0)
    (hKP:K⊆P.W) (hKov:K⊆c.helicalOverlap d Ω 0)
    (hKQ:MapsTo (c.helicalChartMap d Ω 0) K Q.W):
    ∃ U:Set E,IsOpen U ∧ K⊆U ∧ ∃ R:ℝ,0<R ∧ R≤P.R ∧ R≤Q.R ∧
      radialCylinder U R⊆P.W ∧ radialCylinder U R⊆c.helicalOverlap d Ω 0 ∧
      MapsTo (c.helicalChartMap d Ω 0) (radialCylinder U R) Q.W ∧
      (∀ z:E,∀ v:ℝ,z∈U↔z+v • e 0∈U) :=by
  let F:=c.helicalChartMap d Ω 0
  let A:=c.helicalOverlap d Ω 0∩F ⁻¹' Q.W
  let B:=A∩P.W
  have hA:IsOpen A:=(c.helicalChartMap_smooth d Ω 0).continuousOn.isOpen_inter_preimage
    (c.helicalOverlap_open d Ω 0) Q.W_open
  have hB:IsOpen B:=hA.inter P.W_open
  have hKB:K⊆B:=fun y hy=>⟨⟨hKov hy,hKQ hy⟩,hKP hy⟩
  let L:=fun p:ℝ×E=>p.2+p.1 • e 1
  let C:=L ⁻¹' B
  have hC:IsOpen C:=hB.preimage (continuous_snd.add (continuous_fst.smul continuous_const))
  have hC0:({0}:Set ℝ)×ˢ K⊆C:=by
    rintro ⟨t,z⟩ ⟨ht,hz⟩
    change t=0 at ht
    subst t
    simpa [C,L] using hKB hz
  obtain ⟨T,V,hT,hV,h0,hKV,hTV⟩:=generalized_tube_lemma isCompact_singleton hK hC hC0
  obtain ⟨r,hr,hrsub⟩:=Metric.isOpen_iff.mp hT 0 (h0 (mem_singleton 0))
  let R:=min r (min P.R Q.R)
  have hR:0<R:=lt_min hr (lt_min P.pos_R Q.pos_R)
  let U:=(fun z:E=>embed4 0 (proj4 z)) ⁻¹' V
  have hU:IsOpen U:=hV.preimage (contDiff_embed4.continuous.comp
    (continuous_const.prodMk continuous_proj4))
  have hKU:K⊆U:=by
    intro z hz
    change embed4 0 (proj4 z)∈V
    rw [←hK0 z hz,embed4_proj4]
    exact hKV hz
  have hball:∀ t,|t|<R→t∈T:=by
    intro t ht
    apply hrsub
    change dist t 0<r
    rw [Real.dist_eq,sub_zero]
    exact ht.trans_le (min_le_left _ _)
  have htime(z:E):embed4 0 (proj4 z)+z 0 • e 0=z:=by
    funext a
    refine Fin.cases ?_ (fun b=>?_) a
    · simp [e]
    · simp [e,Fin.succ_ne_zero,proj4]
  have hspatial(z:E)(hz:z∈radialCylinder U R):embed4 0 (proj4 z)∈B:=by
    let z₀:=embed4 0 (proj4 (radialScale 0 z))
    have hz₀:z₀∈V:=hz.1
    have h:=hTV (show (z 1,z₀)∈T×ˢ V from ⟨hball _ hz.2,hz₀⟩)
    change z₀+z 1 • e 1∈B at h
    have he:z₀+z 1 • e 1=embed4 0 (proj4 z):=by
      funext a
      refine Fin.cases ?_ (fun b =>?_) a
      · simp [z₀,e]
      · refine Fin.cases ?_ (fun j=>?_) b
        · rw [show (0:I4).succ=(1:I) by decide]
          simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,z₀,embed4_succ_coord,proj4]
          rw [show (0:I4).succ=(1:I) by decide,radialScale_radial]
          simp [e]
        · change radialScale 0 z j.succ.succ+z 1 • e 1 j.succ.succ=z j.succ.succ
          rw [radialScale_other 0 _ (by fin_cases j <;> decide)]
          simp [e,show j.succ.succ≠(1:I) by fin_cases j <;> decide]
    rwa [he] at h
  have hfinal(z:E)(hz:z∈radialCylinder U R):z∈B:=by
    let w:=embed4 0 (proj4 z)
    have hw:w∈B:=hspatial z hz
    have h1:w∈c.helicalOverlap d Ω 0:=hw.1.1
    have h2:F w∈Q.W:=hw.1.2
    have h3:w∈P.W:=hw.2
    refine ⟨⟨?_,?_⟩,?_⟩
    · exact htime z ▸ (c.helicalOverlap_time_cross d Ω 0 (z 0) w).mp h1
    · change F z∈Q.W
      have he:F z=F w+z 0 • e 0:=by
        rw [←congrFun (HorizonShell4.vTranslationFlow_eq_add (z 0)) (F w)]
        unfold F
        rw [←c.helicalChartMap_time_cross d,congrFun (HorizonShell4.vTranslationFlow_eq_add (z 0)) w]
        change c.helicalChartMap d Ω 0 z=c.helicalChartMap d Ω 0 (w+z 0 • e 0)
        rw [show w+z 0 • e 0=z from htime z]
      rw [he]
      exact (Q.W_time hQ _ _).mp h2
    · exact htime z ▸ (P.W_time hP w (z 0)).mp h3
  exact ⟨U,hU,hKU,R,hR,(min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _),fun z hz=>(hfinal z hz).2,
    fun z hz=>(hfinal z hz).1.1,fun z hz=>(hfinal z hz).1.2,?_⟩
  intro z v
  rw [←congrFun (HorizonShell4.vTranslationFlow_eq_add v) z]
  simp [U,HorizonShell4.vTranslationFlow]

end PreparedRadialFrame
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
