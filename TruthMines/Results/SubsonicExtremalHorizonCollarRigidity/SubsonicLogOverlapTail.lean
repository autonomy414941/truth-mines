/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogOverlapMap
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicCylinderVolume
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogSourceEnergy

/-!
# Uniform comparison on the actual signed logarithmic overlaps

The regular affine overlap tube is constructed from the compact
intersection of the section supports, then the true radius
`sgn Γ exp(-t)` is uniformly small on the logarithmic tail.
The Euclidean Jacobian bound comes from the actual invertible
radius-zero transition, not from a singular logarithmic metric.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix MeasureTheory
open scoped ContDiff Topology ENNReal

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
open NormalChart4

namespace HorizonShell4.AngularPartition.PreparedPiece
variable {S:HorizonShell4} {p:S.AngularPartition} {Ω:ℝ} {g:MetricField} {i j:Fin p.n}
    (A:p.PreparedPiece (g:=g) Ω i) (B:p.PreparedPiece (g:=g) Ω j)

def tailRegion (T:ℝ):Set E:=
  {z|A.logBase z∈p.baseSpacetime i∧z∈cylStrip (HorizonShell4.period Ω) ∧ T≤z 1}

def overlapRegion (T:ℝ):Set E:=
  {z|A.logBase z∈p.commonBase i j∧z∈cylStrip (HorizonShell4.period Ω) ∧ T≤z 1}

lemma logBase_continuous:Continuous A.logBase:=by
  unfold logBase
  exact contDiff_embed4.continuous.comp (continuous_const.prodMk
    (continuous_proj4.comp (radialScale_smooth.continuous.comp (continuous_id.prodMk continuous_const))))

lemma tailRegion_measurable (T:ℝ):MeasurableSet (A.tailRegion T):=
  ((p.baseSpacetime_compact i).isClosed.measurableSet.preimage A.logBase_continuous.measurable).inter
    ((cylStrip_measurable _).inter (measurableSet_Ici.preimage (measurable_pi_apply _)))

lemma overlapRegion_measurable (T:ℝ):MeasurableSet (A.overlapRegion (j:=j) T):=
  ((p.commonBase_compact i j).isClosed.measurableSet.preimage A.logBase_continuous.measurable).inter
    ((cylStrip_measurable _).inter (measurableSet_Ici.preimage (measurable_pi_apply _)))

lemma overlapRegion_subset (T:ℝ):A.overlapRegion (j:=j) T⊆A.tailRegion T:=
  fun _ h=>⟨p.commonBase_sub i j h.1,h.2⟩

lemma tailRegion_logTail {δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0):
    ∃ T≥0,∀ z∈A.tailRegion T,∀ sgn:ℝ,sgn=1∨sgn= -1→
      z∈A.P.logDomain Γ ∧ (p.chart i).chartAffineFromLog Γ sgn z∈A.compactTube:=by
  obtain ⟨T,hT,h⟩:=A.exists_logTail hg
  refine ⟨T,hT,fun z hz sgn hs=>?_⟩
  have hv:z 0∈Icc (-HorizonShell4.period Ω) (HorizonShell4.period Ω):=
    ⟨by linarith [(show z 0∈Icc (0:ℝ) (HorizonShell4.period Ω) from hz.2.1).1,
      HorizonShell4.period_pos hΩ],hz.2.1.2⟩
  simpa only [A.logBase_reconstruct z] using h (A.logBase z) hz.1 (z 0) hv (z 1) hz.2.2 sgn hs

lemma overlapRegion_maps {δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (T:ℝ):
    MapsTo ((p.chart i).helicalBlockMap (p.chart j) Ω 0)
      (A.overlapRegion (j:=j) T) (B.overlapRegion (j:=i) T):=by
  intro z hz
  refine ⟨?_,?_,?_⟩
  · rw [A.logOverlap_base B hg hz.1]
    exact p.commonBase_chartMap i j Ω hz.1
  · simpa [cylStrip,helicalBlockMap] using hz.2.1
  · exact hz.2.2

include B in
lemma overlapRegion_injective {δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (T:ℝ):
    InjOn ((p.chart i).helicalBlockMap (p.chart j) Ω 0) (A.overlapRegion (j:=j) T):=by
  intro y hy z hz he
  have hbase:=congrArg B.logBase he
  rw [A.logOverlap_base B hg hy.1,A.logOverlap_base B hg hz.1] at hbase
  obtain ⟨q,hq,hqy⟩:=hy.1
  obtain ⟨q',hq',hqz⟩:=hz.1
  rw [←hqy,←hqz,p.basePoint_chartMap i j Ω hq,p.basePoint_chartMap i j Ω hq'] at hbase
  have hqeq:q=q':=by
    have h:=congrArg ((p.chart j).coord.symm ∘ proj4) hbase
    simpa only [Function.comp_apply,proj4_embed4,
      (p.chart j).coord.left_inv (p.supportSection_in_source j hq.2),
      (p.chart j).coord.left_inv (p.supportSection_in_source j hq'.2)] using h
  have hby:A.logBase y=A.logBase z:=by rw [←hqy,←hqz,hqeq]
  have hv:y 0=z 0:=by simpa [helicalBlockMap] using congrFun he 0
  have ht:y 1=z 1:=congrFun he 1
  rw [←A.logBase_reconstruct y,hby,hv,ht,A.logBase_reconstruct z]

lemma overlapRegion_hasFDerivAt {T:ℝ} {z:E} (hz:z∈A.overlapRegion (j:=j) T):
    HasFDerivAt ((p.chart i).helicalBlockMap (p.chart j) Ω 0)
      ((p.chart i).helicalBlockDerivative (p.chart j) Ω 0 (angularProjectionCLM z)) z:=by
  let b:=A.logBase z
  have hb:b∈p.baseSpacetime i:=p.commonBase_sub i j hz.1
  have hstrip:=(p.chart i).radialCylinder_is_helicalStrip A.P.pos_R A.P.W_sub (A.base_in_regular hb)
  apply (p.chart i).helicalBlockMap_hasFDerivAt
  simpa only [←A.angularProjection_base z] using hstrip.1

theorem overlapRegion_det_lower {δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ):
    ∃ d₀>0,∀ T:ℝ,∀ z∈A.overlapRegion (j:=j) T,
      d₀≤|((p.chart i).helicalBlockDerivative (p.chart j) Ω 0 (angularProjectionCLM z)).det|:=by
  let c:=p.chart i
  let d:=p.chart j
  let K:=p.commonBase i j
  let J:=c.helicalJacobian d Ω 0
  have hK:p.commonBase i j⊆A.P.W:=fun _ hb=>A.base_in_regular (p.commonBase_sub i j hb)
  have hF(b:E)(hb:b∈K):
      J b=LinearMap.toMatrix' ((c.helicalBlockDerivative d Ω 0 (angularProjectionCLM b)):E→ₗ[ℝ]E):=by
    ext a l
    change c.helicalJacobian d Ω 0 b a l=_
    rw [LinearMap.toMatrix'_apply,c.helicalJacobian_entry d Ω 0 (p.commonBase_overlap i j Ω hb),
      c.helicalChartMap_fderiv d hg.toGaussianNullVacuumData4 0 A.P.W_open
        (fun _ hy=>c.radialCylinder_is_helicalStrip A.P.pos_R A.P.W_sub hy) (hK hb)]
    rfl
  have hdet(b:E)(hb:b∈K):
      (J b).det=(c.helicalBlockDerivative d Ω 0 (angularProjectionCLM b)).det:=by
    rw [hF b hb,LinearMap.det_toMatrix']
  have hs:ContinuousOn (fun b=>|(J b).det|) K:=by
    have hf:=((c.helicalChartMap_smooth d Ω 0).fderiv_of_isOpen
      (c.helicalOverlap_open d Ω 0) (m:=∞) (by simp)).continuousOn
    refine (continuous_abs.comp_continuousOn
      (ContinuousLinearMap.continuous_det.comp_continuousOn
        (hf.mono (p.commonBase_overlap i j Ω)))).congr fun b hb=>?_
    change |(J b).det|=|(fderiv ℝ (c.helicalChartMap d Ω 0) b).det|
    rw [hdet b hb,c.helicalChartMap_fderiv d hg.toGaussianNullVacuumData4 0 A.P.W_open
      (fun _ hy=>c.radialCylinder_is_helicalStrip A.P.pos_R A.P.W_sub hy) (hK hb)]
  by_cases hn:K.Nonempty
  · obtain ⟨b,hb,hmin⟩:=(p.commonBase_compact i j).exists_isMinOn hn hs
    refine ⟨|(J b).det|,abs_pos.mpr (c.helicalJacobian_det_ne_zero d hg.toGaussianNullVacuumData4 0
      (p.commonBase_overlap i j Ω hb)),fun T z hz=>?_⟩
    rw [←A.angularProjection_base z,←hdet _ hz.1]
    exact hmin hz.1
  · exact ⟨1,zero_lt_one,fun T z hz=>False.elim (hn ⟨A.logBase z,hz.1⟩)⟩

end HorizonShell4.AngularPartition.PreparedPiece
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
