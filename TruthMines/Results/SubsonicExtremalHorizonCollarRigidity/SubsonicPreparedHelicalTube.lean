/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicActualNormalStrip
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicPreparedHelicalCurvature

/-!
# Compact normal tube for the actual infinitesimal helical action

A compact radius-zero chart piece admits a single positive
normal width and a single positive time parameter for small
helical motions. This follows from joint continuity of the
actual helical map and the compact tube lemma. The generator
coordinate is unrestricted because the spatial chart domains
and the prepared periodic frame's domain are time invariant.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
open NormalChart4

namespace NormalChart4
variable {S:HorizonShell4} (c:NormalChart4 S)

lemma helicalJoint_overlap_open (Ω:ℝ):
    IsOpen {p:ℝ×E|p.2∈c.helicalOverlap c Ω p.1} :=by
  let A:={p:ℝ×E|p.2∈c.spacetimeDomain}
  have hA:IsOpen A:=c.spacetimeDomain_open.preimage continuous_snd
  have hsp:ContinuousOn (fun p:ℝ×E=>c.helicalSpatial Ω p.1 p.2) A:=by
    unfold helicalSpatial
    exact S.smooth_rot.continuousOn.comp
      ((continuous_fst.mul continuous_const).continuousOn.prodMk
        (c.smooth_inv.continuousOn.comp (continuous_proj4.comp continuous_snd).continuousOn
          (fun _ hp=>hp))) (fun p hp=>⟨mem_univ _,c.inverse_mem_shell hp⟩)
  exact hsp.isOpen_inter_preimage hA c.coord.open_source

lemma helicalJoint_continuous (Ω:ℝ):
    ContinuousOn (fun p:ℝ×E=>c.helicalChartMap c Ω p.1 p.2)
      {p:ℝ×E|p.2∈c.helicalOverlap c Ω p.1} :=by
  let A:={p:ℝ×E|p.2∈c.spacetimeDomain}
  let H:={p:ℝ×E|p.2∈c.helicalOverlap c Ω p.1}
  have hsp:ContinuousOn (fun p:ℝ×E=>c.helicalSpatial Ω p.1 p.2) A:=by
    unfold helicalSpatial
    exact S.smooth_rot.continuousOn.comp
      ((continuous_fst.mul continuous_const).continuousOn.prodMk
        (c.smooth_inv.continuousOn.comp (continuous_proj4.comp continuous_snd).continuousOn
          (fun _ hp=>hp))) (fun p hp=>⟨mem_univ _,c.inverse_mem_shell hp⟩)
  have hC:ContinuousOn (fun p:ℝ×E=>c.coord (c.helicalSpatial Ω p.1 p.2)) H:=
    c.smooth.continuousOn.comp (hsp.mono fun _ hp=>hp.1) (fun _ hp=>hp.2)
  have htime:Continuous (fun p:ℝ×E=>p.2 0+p.1):=
    ((continuous_apply (0:I)).comp continuous_snd).add continuous_fst
  have hpair:ContinuousOn (fun p:ℝ×E=>(p.2 0+p.1,c.coord (c.helicalSpatial Ω p.1 p.2))) H:=
    htime.continuousOn.prodMk hC
  change ContinuousOn (fun p:ℝ×E=>embed4 (p.2 0+p.1) (c.coord (c.helicalSpatial Ω p.1 p.2))) H
  exact contDiff_embed4.continuous.comp_continuousOn hpair

lemma helicalOverlap_time (Ω s t:ℝ) (z:E):
    z∈c.helicalOverlap c Ω s↔z+t • e 0∈c.helicalOverlap c Ω s :=by
  rw [←congrFun (HorizonShell4.vTranslationFlow_eq_add t) z]
  simp [helicalOverlap,spacetimeDomain,helicalSpatial,HorizonShell4.vTranslationFlow]

end NormalChart4

namespace PreparedRadialFrame
variable {S:HorizonShell4} {c:NormalChart4 S} {g:MetricField} (P:PreparedRadialFrame c g)

theorem exists_compact_helical_tube {Ω:ℝ} (hP:P.Periodic Ω)
    {K:Set E} (hK:IsCompact K) (hKW:K⊆P.W) (hK0:∀ z∈K,z 0=0) :
    ∃ U:Set E,IsOpen U ∧ K⊆U ∧ ∃ R η:ℝ,0<R ∧ R≤P.R ∧ 0<η ∧
      radialCylinder U R⊆P.W ∧
      (∀ s∈Ioo (-η) η,radialCylinder U R⊆c.helicalOverlap c Ω s) ∧
      (∀ s∈Ioo (-η) η,MapsTo (c.helicalChartMap c Ω s) (radialCylinder U R) P.W) ∧
      (∀ z:E,∀ v:ℝ,z∈U↔z+v • e 0∈U) :=by
  let D:={p:ℝ×E|p.2∈c.helicalOverlap c Ω p.1}
  let F:=fun p:ℝ×E=>c.helicalChartMap c Ω p.1 p.2
  let A:=D∩F ⁻¹' P.W
  have hA:IsOpen A:=(c.helicalJoint_continuous Ω).isOpen_inter_preimage
    (c.helicalJoint_overlap_open Ω) P.W_open
  have hsub:({0}:Set ℝ)×ˢ K⊆A:=by
    rintro ⟨s,z⟩ ⟨hs,hz⟩
    change s=0 at hs
    subst s
    have hd:=P.W_sub (hKW hz)
    refine ⟨⟨hd,?_⟩,?_⟩
    · change c.helicalSpatial Ω 0 z∈c.coord.source
      simpa [helicalSpatial,zero_mul,S.rot_zero _ (c.inverse_mem_shell hd)] using c.coord.map_target hd
    · change c.helicalChartMap c Ω 0 z∈P.W
      rw [c.helicalChartMap_zero_self Ω hd]
      exact hKW hz
  obtain ⟨A₁,B,hA₁,hB,h0,hKB,hAB⟩:=generalized_tube_lemma isCompact_singleton hK hA hsub
  obtain ⟨η,hη,hηsub⟩:=Metric.isOpen_iff.mp hA₁ 0 (h0 (mem_singleton 0))
  have hηI:Ioo (-η) η⊆A₁:=by
    intro s hs
    apply hηsub
    change dist s 0<η
    rw [Real.dist_eq,sub_zero]
    exact abs_lt.mpr hs
  let L:=fun p:ℝ×E=>p.2+p.1 • e 1
  let C:=L ⁻¹' (B∩P.W)
  have hL:Continuous L:=continuous_snd.add (continuous_fst.smul continuous_const)
  have hC:IsOpen C:=(hB.inter P.W_open).preimage hL
  have hC0:({0}:Set ℝ)×ˢ K⊆C:=by
    rintro ⟨t,z⟩ ⟨ht,hz⟩
    change t=0 at ht
    subst t
    simpa [C,L] using (show z∈B∩P.W from ⟨hKB hz,hKW hz⟩)
  obtain ⟨A₂,B₂,hA₂,hB₂,h00,hKB₂,hA₂B₂⟩:=generalized_tube_lemma isCompact_singleton hK hC hC0
  obtain ⟨r,hr,hrsub⟩:=Metric.isOpen_iff.mp hA₂ 0 (h00 (mem_singleton 0))
  let R:=min r P.R
  have hR:0<R:=lt_min hr P.pos_R
  let U:=(fun z:E=>embed4 0 (proj4 z)) ⁻¹' B₂
  have hU:IsOpen U:=hB₂.preimage (contDiff_embed4.continuous.comp
    (continuous_const.prodMk continuous_proj4))
  have hKU:K⊆U:=by
    intro z hz
    change embed4 0 (proj4 z)∈B₂
    rw [←hK0 z hz,embed4_proj4]
    exact hKB₂ hz
  have hball:∀ t,|t|<R→t∈A₂:=by
    intro t ht
    apply hrsub
    change dist t 0<r
    rw [Real.dist_eq,sub_zero]
    exact ht.trans_le (min_le_left _ _)
  have hspatial(z:E)(hz:z∈radialCylinder U R):
      embed4 0 (proj4 z)∈B∩P.W :=by
    let z₀:=embed4 0 (proj4 (radialScale 0 z))
    have hz₀:z₀∈B₂:=hz.1
    have h:=hA₂B₂ (show (z 1,z₀)∈A₂×ˢ B₂ from ⟨hball _ hz.2,hz₀⟩)
    change z₀+z 1 • e 1∈B∩P.W at h
    have he:z₀+z 1 • e 1=embed4 0 (proj4 z):=by
      funext i
      refine Fin.cases ?_ (fun a=>?_) i
      · simp [z₀,e]
      · refine Fin.cases ?_ (fun b=>?_) a
        · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,z₀,embed4_succ_coord,proj4]
          rw [show (0:I4).succ=(1:I) by decide,radialScale_radial]
          simp [e]
        · change radialScale 0 z b.succ.succ+z 1 • e 1 b.succ.succ=z b.succ.succ
          rw [radialScale_other 0 _ (by fin_cases b <;> decide)]
          simp [e,show b.succ.succ≠(1:I) by fin_cases b <;> decide]
    rwa [he] at h
  have htime(z:E):embed4 0 (proj4 z)+z 0 • e 0=z:=by
    funext i
    refine Fin.cases ?_ (fun a=>?_) i
    · simp [e]
    · simp [e,proj4,Fin.succ_ne_zero]
  have hWP:radialCylinder U R⊆P.W:=by
    intro z hz
    have h:embed4 0 (proj4 z)∈P.W:=(hspatial z hz).2
    exact htime z ▸ (P.W_time hP _ (z 0)).mp h
  have hmov(s:ℝ)(hs:s∈Ioo (-η) η)(z:E)(hz:z∈radialCylinder U R):
      z∈c.helicalOverlap c Ω s ∧ c.helicalChartMap c Ω s z∈P.W:=by
    let z':=embed4 0 (proj4 z)
    have hl:=hAB (show (s,z')∈A₁×ˢ B from ⟨hηI hs,(hspatial z hz).1⟩)
    have ho:z'∈c.helicalOverlap c Ω s:=hl.1
    have hW:c.helicalChartMap c Ω s z'∈P.W:=hl.2
    constructor
    · exact htime z ▸ (c.helicalOverlap_time Ω s (z 0) z').mp ho
    · have he:c.helicalChartMap c Ω s z=
          c.helicalChartMap c Ω s z'+z 0 • e 0:=by
        rw [←congrFun (HorizonShell4.vTranslationFlow_eq_add (z 0))
          (c.helicalChartMap c Ω s z'),←c.helicalChartMap_time_translate,
          HorizonShell4.vTranslationFlow_eq_add]
        change c.helicalChartMap c Ω s z=c.helicalChartMap c Ω s (z'+z 0 • e 0)
        rw [show z'+z 0 • e 0=z from htime z]
      rw [he]
      exact (P.W_time hP _ (z 0)).mp hW
  refine ⟨U,hU,hKU,R,η,hR,min_le_right _ _,hη,hWP,
    fun s hs z hz=>(hmov s hs z hz).1,fun s hs z hz=>(hmov s hs z hz).2,?_⟩
  intro z v
  change embed4 0 (proj4 z)∈B₂↔embed4 0 (proj4 (z+v • e 0))∈B₂
  rw [←congrFun (HorizonShell4.vTranslationFlow_eq_add v) z]
  simp [HorizonShell4.vTranslationFlow]

end PreparedRadialFrame
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
