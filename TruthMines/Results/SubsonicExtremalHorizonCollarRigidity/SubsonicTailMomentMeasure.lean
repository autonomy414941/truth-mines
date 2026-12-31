/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogOverlapTail
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicPartitionTailEnergy
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicExponentialMoments

/-!
# Polynomial moments on the exact Euclidean tail measure

Splitting the radial coordinate gives a product of the actual
half-line and the compact transverse strip. The genuine
polynomial moment theorem for the flat variation extensions
then applies to this exact measure, rather than to a different
coordinate proxy.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset MeasureTheory
open scoped ContDiff Topology ENNReal

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

def radialInsertEquiv : (ℝ×E4) ≃ᵐ E :=
  (MeasurableEquiv.piFinSuccAbove (fun _:I=>ℝ) 1).symm

lemma radialInsertEquiv_preserving:MeasurePreserving radialInsertEquiv (volume:Measure (ℝ×E4)) (volume:Measure E):=
  (volume_preserving_piFinSuccAbove (fun _:I=>ℝ) 1).symm _

lemma radialInsertEquiv_apply_radial (t:ℝ) (a:E4):radialInsertEquiv (t,a) 1=t:=by
  change Fin.insertNth (α:=fun _:I=>ℝ) (1:I) t a 1=t
  exact Fin.insertNth_apply_same (α:=fun _:I=>ℝ) (1:I) t a

lemma radialInsertEquiv_apply_others (t:ℝ) (a:E4) (j:I4):
    radialInsertEquiv (t,a) ((1:I).succAbove j)=a j:=by
  change Fin.insertNth (α:=fun _:I=>ℝ) (1:I) t a ((1:I).succAbove j)=a j
  exact Fin.insertNth_apply_succAbove (α:=fun _:I=>ℝ) (1:I) t a j

lemma radialInsertEquiv_add (t:ℝ) (a:E4):
    radialInsertEquiv (t,a)=radialInsertEquiv (0,a)+t • e 1:=by
  funext j
  have h:∀ j:I,radialInsertEquiv (t,a) j=(radialInsertEquiv (0,a)+t • e 1) j:=by
    rw [Fin.forall_iff_succAbove (1:I)]
    refine ⟨?_,?_⟩
    · simp [radialInsertEquiv_apply_radial,e]
    · intro b
      simp [radialInsertEquiv_apply_others,e,Fin.succAbove_ne]
  exact h j

lemma radialInsertEquiv_symm_radial (z:E):(radialInsertEquiv.symm z).1=z 1:=by
  have h:=radialInsertEquiv_apply_radial (radialInsertEquiv.symm z).1 (radialInsertEquiv.symm z).2
  simpa only [Prod.mk.eta,MeasurableEquiv.apply_symm_apply] using h.symm

lemma radialInsertEquiv_zero_of_radial_zero {z:E} (hz:z 1=0):
    radialInsertEquiv (0,(radialInsertEquiv.symm z).2)=z:=by
  rw [←hz,←radialInsertEquiv_symm_radial z]
  exact radialInsertEquiv.apply_symm_apply z

namespace HorizonShell4.AngularPartition.PreparedPiece
variable {S:HorizonShell4} {p:S.AngularPartition} {Ω:ℝ} {g:MetricField} {i:Fin p.n}
    (A:p.PreparedPiece (g:=g) Ω i)

def transverseStrip (_A:p.PreparedPiece (g:=g) Ω i):Set E:=
  (fun y:E×ℝ=>y.1+y.2 • e 0) '' (p.baseSpacetime i×ˢ Icc 0 (HorizonShell4.period Ω))

lemma transverseStrip_compact:IsCompact A.transverseStrip:=
  ((p.baseSpacetime_compact i).prod isCompact_Icc).image (continuous_fst.add
    (continuous_snd.smul continuous_const))

lemma transverseStrip_radial {z:E} (hz:z∈A.transverseStrip):z 1=0:=by
  rcases hz with ⟨⟨b,v⟩,⟨hb,_⟩,rfl⟩
  have h:b 1=0:=(p.baseSpacetime_zero i hb).2
  simp [h,e]

lemma transverseStrip_in_regular:A.transverseStrip⊆A.P.W:=by
  rintro z ⟨⟨b,v⟩,⟨hb,_⟩,rfl⟩
  exact (A.P.W_time A.periodic b v).mp (A.base_in_regular hb)

def transverseCoords:Set E4:=(fun z:E=>(radialInsertEquiv.symm z).2) '' A.transverseStrip

lemma transverseCoords_compact:IsCompact A.transverseCoords:=by
  have hc:Continuous (fun z:E=>(radialInsertEquiv.symm z).2):=by
    apply continuous_pi
    intro a
    change Continuous (fun z:E=>z ((1:I).succAbove a))
    exact continuous_apply _
  exact A.transverseStrip_compact.image hc

lemma transverseCoords_inverse {y:E4} (hy:y∈A.transverseCoords):
    radialInsertEquiv (0,y)∈A.transverseStrip:=by
  rcases hy with ⟨z,hz,rfl⟩
  rwa [radialInsertEquiv_zero_of_radial_zero (A.transverseStrip_radial hz)]

lemma tailRegion_preimage_radial (T:ℝ):
    radialInsertEquiv ⁻¹' A.tailRegion T=Ici T×ˢ A.transverseCoords:=by
  ext x
  rcases x with ⟨t,y⟩
  let b:=radialInsertEquiv (0,y)
  let z:=radialInsertEquiv (t,y)
  have hz:z=b+t • e 1:=radialInsertEquiv_add t y
  have hb1:b 1=0:=radialInsertEquiv_apply_radial 0 y
  constructor
  · intro h
    change z∈A.tailRegion T at h
    have hb:b=A.logBase z+z 0 • e 0:=by
      have hh:=A.logBase_reconstruct z
      have hzr:z 1=t:=radialInsertEquiv_apply_radial t y
      rw [hzr] at hh
      exact (add_right_cancel (hh.trans hz)).symm
    refine ⟨?_,?_⟩
    · exact (radialInsertEquiv_apply_radial t y) ▸ h.2.2
    · have hB:b∈A.transverseStrip:=by
        rw [hb];exact ⟨(A.logBase z,z 0),⟨h.1,h.2.1⟩,rfl⟩
      exact ⟨b,hB,by simp [b]⟩
  · rintro ⟨ht,hy⟩
    have hb:b∈A.transverseStrip:=A.transverseCoords_inverse hy
    rcases hb with ⟨⟨b₀,v⟩,⟨hb₀,hv⟩,he⟩
    have hzz:z=b₀+v • e 0+t • e 1:=by rw [hz,←he]
    change z∈A.tailRegion T
    rw [hzz]
    refine ⟨?_,?_,?_⟩
    · rwa [A.logBase_reconstruct_coordinates hb₀]
    · have h:b₀ 0=0:=(p.baseSpacetime_zero i hb₀).1
      simpa [cylStrip,h,e] using hv
    · have h:b₀ 1=0:=(p.baseSpacetime_zero i hb₀).2
      simpa [h,e] using ht

theorem tailRegion_polynomial_moments {δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0):
    ∃ T≥0,∀ T'≥T,∀ sgn:ℝ,sgn=1∨sgn= -1→∀ n:ℕ,
      (∫⁻ z in A.tailRegion T',ENNReal.ofReal ((1+Real.exp (z 1))^n)*
        ENNReal.ofReal (A.P.logFieldEnergy Γ sgn z))<⊤:=by
  classical
  obtain ⟨T,hT,htail⟩:=A.exists_logTail hg
  refine ⟨T,hT,?_⟩
  intro T' hT' sgn hs n
  let C:=A.transverseCoords
  let K₀:=A.transverseStrip
  let ν:Measure E4:=volume.restrict C
  let _ : IsFiniteMeasure ν:=⟨by unfold ν;rw [Measure.restrict_apply MeasurableSet.univ,univ_inter];exact A.transverseCoords_compact.measure_lt_top⟩
  by_cases hne:K₀.Nonempty
  · obtain ⟨b₀,hb₀⟩:=hne
    let b:E4→E:=C.piecewise (fun y=>radialInsertEquiv (0,y)) (fun _=>b₀)
    have hb:Measurable b:=Measurable.piecewise A.transverseCoords_compact.measurableSet
      (radialInsertEquiv.measurable.comp (measurable_const.prodMk measurable_id)) measurable_const
    have hbK(y:E4):b y∈K₀:=by
      by_cases hy:y∈C
      · rw [show b y=radialInsertEquiv (0,y) from by simp [b,hy]]
        exact A.transverseCoords_inverse hy
      · rw [show b y=b₀ from by simp [b,hy]];exact hb₀
    have hbR(y:E4):b y 1=0:=A.transverseStrip_radial (hbK y)
    have hφ(t:ℝ)(ht:T'≤t)(a:E4):
        (p.chart i).chartAffineFromLog Γ sgn (b a+t • e 1)∈A.compactTube:=by
      obtain ⟨⟨b',v⟩,⟨hb',hv⟩,he⟩:=hbK a
      rw [←he]
      exact (htail b' hb' v ⟨by linarith [hv.1,HorizonShell4.period_pos hΩ],hv.2⟩ t
        (hT'.trans ht) sgn hs).2
    have hsgn:|sgn|=1:=by rcases hs with rfl|rfl <;> norm_num
    have hfinite(q:SubsonicVariationIndex):
        (∫⁻ z in A.tailRegion T',ENNReal.ofReal ((1+Real.exp (z 1))^n)*
          ENNReal.ofReal ((A.P.logVariation Γ sgn q z)^2))<⊤:=by
      rw [←radialInsertEquiv_preserving.setLIntegral_comp_preimage_emb
        radialInsertEquiv.measurableEmbedding _, A.tailRegion_preimage_radial,Measure.volume_eq_prod,
        ←Measure.prod_restrict]
      have he:(fun x:ℝ×E4=>ENNReal.ofReal ((1+Real.exp (radialInsertEquiv x 1))^n)*
        ENNReal.ofReal ((A.P.logVariation Γ sgn q (radialInsertEquiv x))^2))=ᵐ[
          (volume.restrict (Ici T')).prod ν]
        (fun x:ℝ×E4=>ENNReal.ofReal ((1+Real.exp x.1)^n)*
          ENNReal.ofReal ((A.P.logVariation Γ sgn q (b x.2+x.1 • e 1))^2)):=by
        have hAE:∀ᵐ x∂(volume.restrict (Ici T')).prod ν,x.2∈C:=by
          apply (Measure.ae_prod_iff_ae_ae (A.transverseCoords_compact.measurableSet.preimage measurable_snd)).2
          exact ae_of_all _ fun _=>ae_restrict_mem (μ:=volume) A.transverseCoords_compact.measurableSet
        filter_upwards [hAE] with x hx
        have hbe:b x.2=radialInsertEquiv (0,x.2):=by simp [b,hx]
        rw [show radialInsertEquiv x 1=x.1 from radialInsertEquiv_apply_radial x.1 x.2,
          hbe,←radialInsertEquiv_add x.1 x.2]
      rw [lintegral_congr_ae he]
      exact A.P.logVariation_polynomial_moments hg hΩ ν (hT.trans hT')
        A.transverseStrip_compact A.transverseStrip_in_regular b hb hbK hbR hsgn
        A.compactTube_compact A.compactTube_sub hφ q n
    have hdom:A.tailRegion T'⊆A.P.logDomain Γ:=by
      intro z hz
      have hv:z 0∈Icc (-HorizonShell4.period Ω) (HorizonShell4.period Ω):=
        ⟨by linarith [(show z 0∈Icc (0:ℝ) (HorizonShell4.period Ω) from hz.2.1).1,
          HorizonShell4.period_pos hΩ],hz.2.1.2⟩
      simpa only [A.logBase_reconstruct z] using
        (htail (A.logBase z) hz.1 (z 0) hv (z 1) (hT'.trans hz.2.2) sgn hs).1
    have hmeas(q:SubsonicVariationIndex):AEMeasurable
        (fun z:E=>ENNReal.ofReal ((1+Real.exp (z 1))^n)*ENNReal.ofReal ((A.P.logVariation Γ sgn q z)^2))
        (volume.restrict (A.tailRegion T')):=by
      let f:=fun z:E=>ENNReal.ofReal ((1+Real.exp (z 1))^n)*ENNReal.ofReal ((A.P.logVariation Γ sgn q z)^2)
      have hc:ContinuousOn f (A.tailRegion T'):=by
        have hr:ContinuousOn (fun z:E=>((1+Real.exp (z 1))^n)*
          ((A.P.logVariation Γ sgn q z)^2)) (A.tailRegion T'):=
          ((continuous_const.add (Real.continuous_exp.comp ((ContinuousLinearMap.proj (1:I):E→L[ℝ]ℝ).continuous))).pow n).continuousOn.mul
            (((A.P.logVariation_smooth hg hΩ A.periodic hs q).continuousOn.mono hdom).pow 2)
        refine (ENNReal.continuous_ofReal.comp_continuousOn hr).congr fun z _=>?_
        exact (ENNReal.ofReal_mul (show 0≤(1+Real.exp (z 1))^n by positivity)).symm
      have hm:Measurable ((A.tailRegion T').indicator f):=
        hc.measurable_piecewise continuous_zero.continuousOn (A.tailRegion_measurable T')
      exact hm.aemeasurable.congr (by
        filter_upwards [ae_restrict_mem (μ:=volume) (A.tailRegion_measurable T')] with z hz
        exact Set.indicator_of_mem hz f)
    unfold PreparedRadialFrame.logFieldEnergy
    simp_rw [ENNReal.ofReal_sum_of_nonneg (fun q _=>sq_nonneg (A.P.logVariation Γ sgn q _)),Finset.mul_sum]
    rw [lintegral_finsetSum' _ (fun q _=>hmeas q)]
    exact ENNReal.sum_lt_top.mpr (fun q _=>hfinite q)
  · have he:A.tailRegion T'=∅:=by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact hne ⟨A.logBase z+z 0 • e 0,⟨(A.logBase z,z 0),⟨hz.1,hz.2.1⟩,rfl⟩⟩
    simp [he]

end HorizonShell4.AngularPartition.PreparedPiece
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
