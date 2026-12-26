/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.CentralHaar
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.AllRankWhittakerUnfolding

/-! # Integration in the full adelic Whittaker quotient -/

@[expose] public noncomputable section
set_option autoImplicit false
open Matrix NumberField Set Topology _root_.MeasureTheory _root_.MeasureTheory.Measure
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.MeasureTheory.Weil
open scoped Classical ENNReal

namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "G" => AdelicGL n K
local notation "G₁" => normOneGL n K
local notation "U" => Pattern.grp (Pattern.full n) (Adele K)
local notation "U₁" => adelicUnipotentNormOne n K
local notation "Q" => (G₁ ⧸ U₁)

/-- A left-unipotent-invariant full-group function in the norm-one
quotient and logarithmic split-central coordinate. -/
def fullGroupLineFunction (F : G→ℂ) (p : Q×ℝ) : ℂ :=
  F (p.1.out⁻¹.val*splitCenter n p.2)

theorem fullGroupLineFunction_rep {F : G→ℂ}
    (hi : ∀ u : U,∀ g,F (u.val*g)=F g) (a : G₁) (s : ℝ) :
    fullGroupLineFunction F (inverseCoset U₁ a,s)=F (a.val*splitCenter n s) := by
  let q:=inverseCoset U₁ a
  obtain ⟨u,hu⟩ := (inverseCoset_eq_iff U₁ a q.out⁻¹).mp (by simp [q])
  let z : U := ⟨u.val.val,(mem_radicalNormOne_range (Pattern.full n) u.val).mp u.property⟩
  change F (q.out⁻¹.val*splitCenter n s)=_
  rw [hu]
  change F ((z.val*a.val)*splitCenter n s)=_
  rw [mul_assoc,hi]

theorem continuous_fullGroupLineFunction {F : G→ℂ} (hF : Continuous F)
    (hi : ∀ u : U,∀ g,F (u.val*g)=F g) :
    Continuous (fullGroupLineFunction F) := by
  have hc : IsOpenQuotientMap (inverseCoset U₁ : G₁→Q) :=
    ⟨inverseCoset_surj U₁,continuous_inverseCoset U₁,isOpenMap_inverseCoset U₁⟩
  apply (hc.prodMap (IsOpenQuotientMap.id (X:=ℝ))).isQuotientMap.continuous_iff.mpr
  change Continuous (fun p : G₁×ℝ=>fullGroupLineFunction F (inverseCoset U₁ p.1,p.2))
  simp only [fullGroupLineFunction_rep hi]
  exact hF.comp ((continuous_subtype_val.comp continuous_fst).mul
    ((continuous_splitCenter n).comp continuous_snd))

section CutoffTransport

variable {A : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [LocallyCompactSpace A] [T2Space A] [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]

/-- Compare normalized Weil cutoffs for the same measure, allowing a
propositionally equal Borel measurable-space dictionary on the subgroup. -/
private theorem compare_cutoff_integral (H : Subgroup A)
    (μ : Measure A) [μ.IsHaarMeasure] (hH : IsClosed (H : Set A))
    (m : MeasurableSpace H) (hm : m = MeasurableSpace.comap (Subtype.val : H→A) (inferInstance : MeasurableSpace A))
    (η : @Measure H m)
    (hη : letI : MeasurableSpace H := m; η.IsHaarMeasure)
    (hηr : letI : MeasurableSpace H := m; IsMulRightInvariant η)
    {c d : A→ℝ≥0∞} (hc : Measurable c) (hd : Measurable d)
    (hcf : ∀ g,c g<∞) (hdf : ∀ g,d g<∞)
    (hc1 : ∀ g,@lintegral H m η (fun u=>c (u.val*g))=1)
    (hd1 : ∀ g,@lintegral H m η (fun u=>d (u.val*g))=1)
    {F : A→ℂ} (hF : Measurable F) (hi : ∀ u : H,∀ g,F (u.val*g)=F g) :
    (Integrable (fun g=>(d g).toReal • F g) μ ↔ Integrable (fun g=>(c g).toReal • F g) μ) ∧
    (∫ g,(d g).toReal • F g ∂μ)=(∫ g,(c g).toReal • F g ∂μ) := by
  subst m
  letI : η.IsHaarMeasure := hη
  letI : IsMulRightInvariant η := hηr
  have hdesc := measurable_descend H hF hi
  have a := quotientMeasureLCSC_cutoff_integral H μ η hH hc hcf hc1 (descend H F hi) hdesc
  have b := quotientMeasureLCSC_cutoff_integral H μ η hH hd hdf hd1 (descend H F hi) hdesc
  simp only [descend_inverseCoset] at a b
  exact ⟨b.1.symm.trans a.1,b.2.symm.trans a.2⟩

end CutoffTransport

set_option maxHeartbeats 800000 in
/-- The norm-one quotient times the logarithmic line and the full
restricted-product Weil cutoff give exactly the same integral at the
same Haar normalization. Absolute integrability is equivalent. -/
theorem fullGroupLineFunction_integral (hn : 0<n) (μ : Measure G₁)
    [μ.IsHaarMeasure] {F : G→ℂ} (hF : Continuous F)
    (hi : ∀ u : U,∀ g,F (u.val*g)=F g) :
    (Integrable (fullGroupLineFunction F) ((unipotentQuotientMeasure μ).prod volume) ↔
      Integrable (fun g=>(adelicGLWeilCutoff n g).toReal • F g) (normOneCenterHaar hn μ)) ∧
    (∫ p,fullGroupLineFunction F p ∂(unipotentQuotientMeasure μ).prod volume) =
      ∫ g,(adelicGLWeilCutoff n g).toReal • F g ∂normOneCenterHaar hn μ := by
  let P := Pattern.full n
  let η := PatternUnipotent.adelicHaar P K
  let η₁ := radicalNormOneHaar (K:=K) P
  have hU : IsClosed (U : Set G) := isClosed_patternGrp _
  have hU₁ : IsClosed (U₁ : Set G₁) := isClosed_radicalNormOne_range P
  let : IsClosed (U₁ : Set G₁) := hU₁
  let : PolishSpace G₁ := polish_of_lcsc_group G₁
  let : BorelSpace Q := CosetSpace.borelSpace
  let V := normOneCenterHaar hn μ
  letI : V.IsHaarMeasure := normOneCenterHaar_isHaar hn μ
  obtain ⟨c,hc,hcf,hc1⟩ := exists_finite_normalizedCutoff U₁ η₁ hU₁
  let d (g : G) := c (normOneProjection hn g)
  have hd : Measurable d := hc.comp (continuous_normOneProjection hn).measurable
  have hdf (g : G) : d g<∞ := hcf _
  have hd1 (g : G) : (∫⁻ u : U,d (u.val*g) ∂η)=1 := by
    let e := radicalNormOneEquiv (K:=K) P
    have he : MeasurePreserving e η η₁ := ⟨e.continuous.measurable,rfl⟩
    let b : U₁→ℝ≥0∞ := fun z=>c (z.val*normOneProjection hn g)
    have hb : Measurable b := hc.comp (measurable_subtype_coe.mul measurable_const)
    have hpoint (u : U) : d (u.val*g)=b (e u) := by
      change c (normOneProjection hn (u.val*g))=c ((e u).val*normOneProjection hn g)
      rw [map_mul,show u.val=(radicalNormOne P u).val from rfl,
        normOneProjection_normOne]
      rfl
    exact (lintegral_congr hpoint).trans ((he.lintegral_comp hb).trans (hc1 _))
  have hm : (borel U : MeasurableSpace U) =
      MeasurableSpace.comap (Subtype.val : U→G) (borel G) := borel_comap
  have hcut := compare_cutoff_integral U V hU (borel U) hm η
    (by infer_instance) (by infer_instance) (measurable_adelicGLWeilCutoff n) hd
    (adelicGLWeilCutoff_lt_top n) hdf (lintegral_adelicGLWeilCutoff n) hd1 hF.measurable hi
  have hcutQ := quotientMeasureLCSC_eq_cutoff U₁ μ η₁ hU₁ hc hc1
  change (μ.withDensity c).map (inverseCoset U₁)=unipotentQuotientMeasure μ at hcutQ
  have hq : MeasurePreserving (inverseCoset U₁) (μ.withDensity c)
      (unipotentQuotientMeasure μ) := ⟨measurable_inverseCoset _,hcutQ⟩
  let Z := fullGroupLineFunction F
  have hZ : Continuous Z := continuous_fullGroupLineFunction hF hi
  have hDm : Measurable (fun p : G₁×ℝ=>c p.1) := hc.comp measurable_fst
  have hDf : ∀ᵐ p : G₁×ℝ ∂μ.prod volume,c p.1<∞ :=
    Filter.Eventually.of_forall fun p=>hcf p.1
  let e := (normOneCenterHomeomorph (K:=K) hn).symm
  have he : MeasurePreserving e (μ.prod volume) V := measurePreserving_normOneCenterHomeomorph_symm hn μ
  have hpoint (p : G₁×ℝ) : (d (e p)).toReal • F (e p) =
      (c p.1).toReal • Z (inverseCoset U₁ p.1,p.2) := by
    have hp : normOneProjection hn (e p)=p.1 :=
      congrArg Prod.fst ((normOneCenterHomeomorph (K:=K) hn).apply_symm_apply p)
    rw [show d (e p)=c p.1 from congrArg c hp]
    exact congrArg ((c p.1).toReal • ·) (fullGroupLineFunction_rep hi p.1 p.2).symm
  have hZF : Measurable (fun p : G₁×ℝ=>Z (inverseCoset U₁ p.1,p.2)) :=
    hZ.measurable.comp (((measurable_inverseCoset _).comp measurable_fst).prodMk measurable_snd)
  have hmD : Measurable (fun g=>(d g).toReal • F g) := hd.ennreal_toReal.smul hF.measurable
  have hprod : MeasurePreserving (fun p : G₁×ℝ=>(inverseCoset U₁ p.1,p.2))
      ((μ.withDensity c).prod volume) ((unipotentQuotientMeasure μ).prod volume) :=
    hq.prod (MeasurePreserving.id (volume : Measure ℝ))
  have hden : (μ.withDensity c).prod (volume : Measure ℝ)=
      (μ.prod volume).withDensity (fun p : G₁×ℝ=>c p.1) := prod_withDensity_left hc
  have hI : Integrable Z ((unipotentQuotientMeasure μ).prod volume) ↔
      Integrable (fun g=>(d g).toReal • F g) V := by
    rw [←hprod.map_eq]
    rw [integrable_map_measure hZ.measurable.aestronglyMeasurable hprod.measurable.aemeasurable,
      hden,integrable_withDensity_iff_integrable_smul' hDm hDf]
    rw [←he.map_eq,integrable_map_measure hmD.aestronglyMeasurable he.measurable.aemeasurable]
    exact integrable_congr (Filter.Eventually.of_forall fun p=>(hpoint p).symm)
  have hInt : (∫ p,Z p ∂(unipotentQuotientMeasure μ).prod volume)=
      ∫ g,(d g).toReal • F g ∂V := by
    rw [←hprod.map_eq,integral_map hprod.measurable.aemeasurable hZ.measurable.aestronglyMeasurable,
      hden,integral_withDensity_eq_integral_toReal_smul hDm hDf]
    rw [←he.map_eq,integral_map he.measurable.aemeasurable hmD.aestronglyMeasurable]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p=>(hpoint p).symm)
  exact ⟨hI.trans hcut.1,hInt.trans hcut.2⟩

end TruthMines.Core.NumberTheory.Automorphic.Global
end
