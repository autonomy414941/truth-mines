/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.HorizonPartialCalculus
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicGeneratorPoincare
public import TruthMines.Core.Analysis.CompactTests
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integration on a generator-period cylinder

The integration space is the actual product of the real generator
interval and all four remaining coordinates (logarithmic radius and
three angular coordinates). A compact angular/radial test has no
boundary contribution in those four directions; the two generator
endpoints cancel by genuine periodicity. This yields the ordinary
coordinate divergence theorem without an unbounded operator domain
or a compact time-support assumption on the periodic test.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set Finset
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian

def cylMeasure (P:ℝ) : Measure (ℝ×E4) :=
  (volume.restrict (Icc 0 P)).prod volume

def cylIntegral (P:ℝ) (f:E→ℝ) : ℝ :=
  ∫ z, f (embed4 z.1 z.2) ∂cylMeasure P

structure CylCoeff (P:ℝ) (f:E→ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  periodic : ∀ v:ℝ,∀ y:E4,f (embed4 (v+P) y)=f (embed4 v y)

structure CylTest (P:ℝ) (f:E→ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  periodic : ∀ v:ℝ,∀ y:E4,f (embed4 (v+P) y)=f (embed4 v y)
  compactSpatial : ∃ K:Set E4,IsCompact K ∧ ∀ z:E,proj4 z∉K→f z=0

lemma cylIntegrable_of_compactSpatial (P:ℝ) {f:E→ℝ} (hf:Continuous f)
    (hK:∃ K:Set E4,IsCompact K ∧ ∀ z:E,proj4 z∉K→f z=0) :
    Integrable (fun z:ℝ×E4=>f (embed4 z.1 z.2)) (cylMeasure P) := by
  obtain ⟨K,hKc,hKz⟩:=hK
  let μ:=cylMeasure P
  let T:=Icc (0:ℝ) P ×ˢ K
  let F:=fun z:ℝ×E4=>f (embed4 z.1 z.2)
  have hT:IsCompact T := isCompact_Icc.prod hKc
  have hF:Continuous F := hf.comp contDiff_embed4.continuous
  letI : IsFiniteMeasureOnCompacts μ := by unfold μ cylMeasure; infer_instance
  have hI : Integrable (T.indicator F) μ :=
    (hF.continuousOn.integrableOn_compact hT).integrable_indicator hT.measurableSet
  have hae : ∀ᵐ z∂μ,z.1∈Icc (0:ℝ) P := by
    unfold μ cylMeasure
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_fst)).2
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with v hv
    exact ae_of_all _ fun _=>hv
  refine hI.congr ?_
  filter_upwards [hae] with z hz
  by_cases hk:z.2∈K
  · exact Set.indicator_of_mem (show z∈T from ⟨hz,hk⟩) F
  · rw [Set.indicator_of_notMem (show z∉T from fun h=>hk h.2)]
    exact (hKz _ (by simpa only [proj4_embed4] using hk)).symm

lemma CylCoeff.coordinateDerivative {P:ℝ} {f:E→ℝ} (hf:CylCoeff P f) (i:I) :
    CylCoeff P (D i f) := by
  have hsm : ContDiff ℝ ∞ (D i f) :=
    contDiffOn_univ.mp (D_smooth isOpen_univ hf.smooth.contDiffOn i)
  refine ⟨hsm,?_⟩
  intro v y
  let b:=P • e 0
  have he : f ∘ (fun z:E=>z+b)=f := by
    funext z
    change f (z+P • e 0)=f z
    rw [←congrFun (HorizonShell4.vTranslationFlow_eq_add P) z]
    simpa only [HorizonShell4.vTranslationFlow,embed4_proj4] using hf.periodic (z 0) (proj4 z)
  have ht:DifferentiableAt ℝ (fun z:E=>z+b) (embed4 v y) :=
    differentiableAt_id.add (differentiableAt_const b)
  have hG:=fderiv_comp (embed4 v y) (hf.smooth.contDiffAt.differentiableAt (by simp)) ht
  have htrans : fderiv ℝ (fun z:E=>z+b) (embed4 v y)=ContinuousLinearMap.id ℝ E := by
    change fderiv ℝ (fun z:E=>id z+b) (embed4 v y)=_
    rw [fderiv_add_const,fderiv_id]
  rw [he,htrans,ContinuousLinearMap.comp_id] at hG
  have h:=congrArg (fun L:E→L[ℝ]ℝ=>L (e i)) hG
  have hshift : embed4 v y+b=embed4 (v+P) y := by
    unfold b
    rw [←congrFun (HorizonShell4.vTranslationFlow_eq_add P) (embed4 v y)]
    simp [HorizonShell4.vTranslationFlow,embed4,proj4_embed4]
  simpa only [D,Coordinate.partialAlong,hshift] using h.symm

lemma CylTest.coeff {P:ℝ} {f:E→ℝ} (hf:CylTest P f) : CylCoeff P f :=
  ⟨hf.smooth,hf.periodic⟩

lemma CylTest.coordinateDerivative {P:ℝ} {f:E→ℝ} (hf:CylTest P f) (i:I) :
    CylTest P (D i f) := by
  have he:=hf.coeff.coordinateDerivative i
  refine ⟨he.smooth,he.periodic,?_⟩
  obtain ⟨K,hK,hz⟩:=hf.compactSpatial
  refine ⟨K,hK,fun z hz' =>?_⟩
  exact D_const_on_open (hK.isClosed.isOpen_compl.preimage continuous_proj4)
    (fun z hz'=>hz z hz') hz' i

lemma CylTest.integrable {P:ℝ} {f:E→ℝ} (hf:CylTest P f) :
    Integrable (fun z:ℝ×E4=>f (embed4 z.1 z.2)) (cylMeasure P) :=
  cylIntegrable_of_compactSpatial P hf.smooth.continuous hf.compactSpatial

lemma CylTest.mul_smooth {P:ℝ} {f g:E→ℝ} (hf:CylTest P f)
    (hg:ContDiff ℝ ∞ g) (hper:∀ v:ℝ,∀ y:E4,g (embed4 (v+P) y)=g (embed4 v y)) :
    CylTest P (fun z=>f z*g z) := by
  obtain ⟨K,hK,hz⟩:=hf.compactSpatial
  exact ⟨hf.smooth.mul hg,fun v y=>by rw [hf.periodic,hper],
    ⟨K,hK,fun z hz'=>by rw [hz z hz',zero_mul]⟩⟩

private lemma D_embed4_time_eq (f:E→ℝ) (hf:ContDiff ℝ ∞ f) (v:ℝ) (y:E4) :
    HasDerivAt (fun s=>f (embed4 s y)) (D 0 f (embed4 v y)) v := by
  exact (hf.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt v
    (NormalChart4.generatorLine_hasDerivAt y v)

private lemma D_embed4_spatial_eq (f:E→ℝ) (hf:ContDiff ℝ ∞ f) (v:ℝ) (y:E4) (i:I4) :
    fderiv ℝ (fun w=>f (embed4 v w)) y (e4 i)=D i.succ f (embed4 v y) := by
  have hp : HasFDerivAt (fun w:E4=>(v,w)) (ContinuousLinearMap.inr ℝ ℝ E4) y := by
    simpa only [ContinuousLinearMap.inr,id_eq] using
      ((hasFDerivAt_const v y).prodMk (hasFDerivAt_id y))
  have he : HasFDerivAt (fun w=>embed4 v w)
      (embed4CLM.comp (ContinuousLinearMap.inr ℝ ℝ E4)) y :=
    by simpa only [Function.comp_def,embed4CLM_apply] using embed4CLM.hasFDerivAt.comp y hp
  have h: DifferentiableAt ℝ f (embed4 v y) := hf.contDiffAt.differentiableAt (by simp)
  have hh: DifferentiableAt ℝ (fun w=>embed4 v w) y := he.differentiableAt
  unfold D Coordinate.partialAlong
  change fderiv ℝ (f∘embed4 v) y (e4 i)=_
  rw [fderiv_comp y h hh,he.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
  congr 1
  funext j
  refine Fin.cases ?_ (fun k=>?_) j
  · simp [embed4CLM_apply,embed4,e,e4]
  · simp [embed4CLM_apply,embed4,e,e4,Pi.single_apply,Fin.succ_inj]

/-- The integral of each genuine coordinate derivative of a
smooth spatially compact generator-periodic test is zero. -/
theorem cylIntegral_D_zero {P:ℝ} (hP:0<P) {f:E→ℝ} (hf:CylTest P f) (i:I) :
    cylIntegral P (D i f)=0 := by
  refine Fin.cases ?_ (fun j=>?_) i
  · have hI:Integrable (fun z:ℝ×E4=>D 0 f (embed4 z.1 z.2)) (cylMeasure P) :=
      (hf.coordinateDerivative 0).integrable
    change (∫ z:ℝ×E4,D 0 f (embed4 z.1 z.2) ∂cylMeasure P)=0
    rw [cylMeasure,←integral_prod_swap]
    have hint : Integrable (fun z:E4×ℝ=>D 0 f (embed4 z.2 z.1))
        (volume.prod (volume.restrict (Icc (0:ℝ) P))) := hI.swap
    change (∫ z:E4×ℝ,D 0 f (embed4 z.2 z.1) ∂volume.prod (volume.restrict (Icc (0:ℝ) P)))=0
    rw [integral_prod _ hint]
    have hzero (y:E4) : ∫ v in Icc (0:ℝ) P,D 0 f (embed4 v y)=0 := by
      rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hP.le]
      apply generatorDerivative_mean_zero hP
      · exact fun v=>D_embed4_time_eq f hf.smooth v y
      · exact ((hf.coordinateDerivative 0).smooth.continuous).comp
          (contDiff_embed4.continuous.comp (continuous_id.prodMk continuous_const))
      · exact fun v=>hf.periodic v y
    simp only [hzero,integral_zero]
  · have hI : Integrable (fun z:ℝ×E4=>D j.succ f (embed4 z.1 z.2)) (cylMeasure P) :=
      (hf.coordinateDerivative j.succ).integrable
    change (∫ z:ℝ×E4,D j.succ f (embed4 z.1 z.2) ∂cylMeasure P)=0
    rw [cylMeasure,integral_prod _ hI]
    obtain ⟨K,hK,hKz⟩:=hf.compactSpatial
    have hzero (v:ℝ) : ∫ y:E4,D j.succ f (embed4 v y)=0 := by
      let g:=fun y:E4=>f (embed4 v y)
      have hg:ContDiff ℝ ∞ g := hf.smooth.comp (contDiff_embed4.comp
        (contDiff_const.prodMk contDiff_id))
      have hsupp : Function.support g⊆K := by
        intro y hy
        by_contra hny
        exact hy (hKz _ (by simpa only [proj4_embed4] using hny))
      have hK' : HasCompactSupport g := hK.of_isClosed_subset isClosed_closure
        (closure_minimal hsupp hK.isClosed)
      have ht : TruthMines.Core.Analysis.IsC1TestOn univ g :=
        ⟨hg.of_le (by simp),hK',subset_univ _⟩
      have hh:=ht.integral_fderiv_eq_zero (μ:=volume) (e4 j)
      simpa only [g,D_embed4_spatial_eq f hf.smooth] using hh
    simp only [hzero,integral_zero]

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

