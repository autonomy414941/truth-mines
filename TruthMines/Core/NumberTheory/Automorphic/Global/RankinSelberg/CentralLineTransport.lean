/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.FullGroupTransport
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.FullCenterCharacter

/-! # The central Mellin direction of the full adelic Rankin--Selberg integral -/

@[expose] public noncomputable section
set_option autoImplicit false
open Matrix NumberField Set Topology _root_.MeasureTheory _root_.MeasureTheory.Measure
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.NumberTheory.Automorphic.Global.Reduction
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.MeasureTheory.Weil
open TruthMines.Core.MeasureTheory.CompactOpenWeil
open scoped Classical ENNReal
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "G" => AdelicGL n K
local notation "G₁" => normOneGL n K
local notation "U" => Pattern.grp (Pattern.full n) (Adele K)
local notation "U₁" => adelicUnipotentNormOne n K
local notation "Q" => (G₁ ⧸ U₁)

private theorem unipotentQuotientMeasure_translate (μ : Measure G₁)
    [μ.IsHaarMeasure] (a : G₁) :
    (unipotentQuotientMeasure μ).map (a⁻¹ • ·)=unipotentQuotientMeasure μ := by
  let η := radicalNormOneHaar (K:=K) (Pattern.full n)
  let hU := isClosed_radicalNormOne_range (K:=K) (Pattern.full n)
  let : IsClosed (U₁ : Set G₁) := hU
  let : PolishSpace G₁ := polish_of_lcsc_group G₁
  let : BorelSpace Q := CosetSpace.borelSpace
  let : LocallyCompactSpace U₁ := hU.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let : SecondCountableTopology U₁ :=
    (Topology.IsInducing.subtypeVal : Topology.IsInducing (Subtype.val : U₁→G₁)).secondCountableTopology
  exact rightTranslation_of_weil_leftAverage (H:=U₁) μ η _
    (fun hf=>lintegral_quotientMeasureLCSC U₁ μ η hU hf)
    (quotientMeasureLCSC_unique U₁ μ η hU) a

/-- The true scalar center agrees with the norm-one split coordinate
after multiplication of the logarithmic variable by the degree. -/
theorem scalarAdelicGL_moduleCenter (hn : 0<n) (s : ℝ) :
    scalarAdelicGL n (moduleCenter K s)=splitCenter n ((n:ℝ)*s) := by
  change GeneralLinearGroup.scalar (Fin n) (Idele.unitsEquiv
    (realCenterIdele (s / Module.finrank ℚ K))) =
    GeneralLinearGroup.scalar (Fin n) (Idele.unitsEquiv
    (realCenterIdele (((n:ℝ)*s)/(Module.finrank ℚ K*n))))
  congr 3
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have hK : (Module.finrank ℚ K : ℝ)≠0 := by
    exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=K)).ne'
  field_simp

/-- The actual norm-one scalar adjustment and logarithmic degree
change in the central idele coordinate. -/
def centralLineMap (p : Q×Idele K) : Q×ℝ :=
  ((unitIdeleScalar n (ideleNormOnePart p.2))⁻¹ • p.1,
    (n:ℝ)*Real.log (Idele.moduleCharacter p.2))

theorem continuous_centralLineMap : Continuous (centralLineMap (K:=K) (n:=n)) := by
  have ha : Continuous (fun t : Idele K=>unitIdeleScalar n (ideleNormOnePart t)) :=
    (continuous_unitIdeleScalar K n).comp
      (continuous_fst.comp (ideleCenterHomeomorph K).continuous)
  exact ((ha.comp continuous_snd).inv.smul continuous_fst).prodMk
    (continuous_const.mul ((continuous_snd.comp
      (ideleCenterHomeomorph K).continuous).comp continuous_snd))

set_option maxHeartbeats 500000 in
/-- Haar on the norm-one Whittaker quotient times genuine idele class
measure is carried by the central-line map to a positive finite
constant times Haar times Lebesgue measure. -/
theorem exists_centralLineMap_measure (hn : 0<n) (μ : Measure G₁)
    [μ.IsHaarMeasure] :
    ∃ C : ℝ≥0∞, C≠0 ∧ C<∞ ∧
      ((unipotentQuotientMeasure μ).prod (Idele.classSlice K)).map
        (centralLineMap (n:=n)) =
          C • (unipotentQuotientMeasure μ).prod volume := by
  let : IsClosed (U₁ : Set G₁) := isClosed_radicalNormOne_range (Pattern.full n)
  let : PolishSpace G₁ := polish_of_lcsc_group G₁
  let : BorelSpace Q := CosetSpace.borelSpace
  let ν := unipotentQuotientMeasure μ
  let σ := Idele.classSlice K
  let a (t : Idele K) := unitIdeleScalar n (ideleNormOnePart t)
  have ha : Continuous a := (continuous_unitIdeleScalar K n).comp
    (continuous_fst.comp (ideleCenterHomeomorph K).continuous)
  let R (p : Q×Idele K) := ((a p.2)⁻¹ • p.1,p.2)
  have hR : MeasurePreserving R (ν.prod σ) (ν.prod σ) := by
    have hgm : Measurable (Function.uncurry fun (t : Idele K) (q : Q)=>(a t)⁻¹ • q) :=
      ((ha.comp continuous_fst).inv.smul continuous_snd).measurable
    have hsk := (MeasurePreserving.id σ).skew_product hgm
      (Filter.Eventually.of_forall fun t=>unipotentQuotientMeasure_translate μ (a t))
    exact measurePreserving_swap.comp (hsk.comp measurePreserving_swap)
  let L (t : Idele K) := Real.log (Idele.moduleCharacter t)
  let m (x : ℝ) := (n:ℝ)*x
  have hL : Measurable L :=
    (continuous_snd.comp (ideleCenterHomeomorph K).continuous).measurable
  have hm : Measurable m := (continuous_const.mul continuous_id).measurable
  obtain ⟨c,hc,hcf,hlog⟩ := exists_ideleClassSlice_logMap K
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  let C := c*ENNReal.ofReal |(n:ℝ)⁻¹|
  have hC : C≠0 := mul_ne_zero hc (ENNReal.ofReal_ne_zero_iff.mpr
    (abs_pos.mpr (inv_ne_zero hn')))
  have hCf : C<∞ := ENNReal.mul_lt_top hcf ENNReal.ofReal_lt_top
  have hs : σ.map (m ∘ L)=C • (volume : Measure ℝ) := by
    rw [←Measure.map_map hm hL,show σ.map L=c • volume from hlog,
      Measure.map_smul _ hm.aemeasurable,Real.map_volume_mul_left hn',smul_smul]
  let S (p : Q×Idele K) := (p.1,m (L p.2))
  have hS : Measurable S := measurable_fst.prodMk ((hm.comp hL).comp measurable_snd)
  refine ⟨C,hC,hCf,?_⟩
  change (ν.prod σ).map (S ∘ R)=_
  rw [←Measure.map_map hS hR.measurable,hR.map_eq]
  change (ν.prod σ).map (Prod.map id (m ∘ L))=_
  rw [←Measure.map_prod_map ν σ measurable_id (hm.comp hL),Measure.map_id,hs,Measure.prod_smul_right]

/-- Scalar covariance removes the unit-modulus idele coordinate from
a genuine full-group left-unipotent-invariant integrand. -/
theorem fullGroupLineFunction_centralLineMap (hn : 0<n) {F : G→ℂ}
    (hi : ∀ u : U,∀ g,F (u.val*g)=F g) (p : Q×Idele K) :
    fullGroupLineFunction F (centralLineMap p)=F (scalarAdelicGL n p.2*p.1.out⁻¹.val) := by
  let a := unitIdeleScalar n (ideleNormOnePart p.2)
  let s := Real.log (Idele.moduleCharacter p.2)
  have hrep : (centralLineMap p).1=inverseCoset U₁ (p.1.out⁻¹*a) := by
    change a⁻¹ • p.1=_
    rw [inverseCoset_mul,inverseCoset_out_inv]
  have ht : p.2=(ideleNormOnePart p.2).val*moduleCenter K s :=
    ((ideleCenterHomeomorph K).symm_apply_apply p.2).symm
  change fullGroupLineFunction F ((centralLineMap p).1,(n:ℝ)*s)=_
  rw [hrep,fullGroupLineFunction_rep hi,ht,map_mul,scalarAdelicGL_moduleCenter hn]
  congr 1
  change (p.1.out⁻¹.val * a.val)*splitCenter n ((n:ℝ)*s)=_
  have ha : a.val=scalarAdelicGL n (ideleNormOnePart p.2).val := rfl
  rw [ha]
  let x := p.1.out⁻¹.val
  let y := scalarAdelicGL n (ideleNormOnePart p.2).val
  let z := splitCenter (K:=K) n ((n:ℝ)*s)
  change (x*y)*z=(y*z)*x
  have hy : x*y=y*x := (GeneralLinearGroup.scalar_commute _ _).symm
  have hz : x*z=z*x := (splitCenter_central n ((n:ℝ)*s) x).symm
  rw [hy,mul_assoc,hz,←mul_assoc]

/-- Full adelic Haar integration is equivalent to the actual
unipotent quotient and idele class integral, up to its single
positive finite normalization scalar. -/
theorem exists_fullGroup_centralIntegral (hn : 0<n) (μ : Measure G₁)
    [μ.IsHaarMeasure] :
    ∃ C : ℝ≥0∞,C≠0 ∧ C<∞ ∧ ∀ (F : G→ℂ), Continuous F →
      (∀ u : U,∀ g,F (u.val*g)=F g) →
      (Integrable (fun p : Q×Idele K=>F (scalarAdelicGL n p.2*p.1.out⁻¹.val))
          ((unipotentQuotientMeasure μ).prod (Idele.classSlice K)) ↔
       Integrable (fun g=>(adelicGLWeilCutoff n g).toReal • F g) (normOneCenterHaar hn μ)) ∧
      (∫ p : Q×Idele K,F (scalarAdelicGL n p.2*p.1.out⁻¹.val)
          ∂(unipotentQuotientMeasure μ).prod (Idele.classSlice K)) =
        C.toReal • (∫ g,(adelicGLWeilCutoff n g).toReal • F g ∂normOneCenterHaar hn μ) := by
  let : IsClosed (U₁ : Set G₁) := isClosed_radicalNormOne_range (Pattern.full n)
  let : PolishSpace G₁ := polish_of_lcsc_group G₁
  let : BorelSpace Q := CosetSpace.borelSpace
  obtain ⟨C,hC,hCf,hmap⟩ := exists_centralLineMap_measure hn μ
  refine ⟨C,hC,hCf,?_⟩
  intro F hF hi
  have hZ := (continuous_fullGroupLineFunction hF hi).measurable
  have hR := (continuous_centralLineMap (K:=K) (n:=n)).measurable
  have hI := fullGroupLineFunction_integral hn μ hF hi
  simp_rw [←fullGroupLineFunction_centralLineMap hn hi]
  constructor
  · change Integrable (fullGroupLineFunction F ∘ centralLineMap)
      ((unipotentQuotientMeasure μ).prod (Idele.classSlice K)) ↔ _
    rw [←integrable_map_measure hZ.aestronglyMeasurable hR.aemeasurable,hmap,
      integrable_smul_measure hC hCf.ne]
    exact hI.1
  · rw [←integral_map hR.aemeasurable hZ.aestronglyMeasurable,hmap,integral_smul_measure,hI.2]

end TruthMines.Core.NumberTheory.Automorphic.Global
end
