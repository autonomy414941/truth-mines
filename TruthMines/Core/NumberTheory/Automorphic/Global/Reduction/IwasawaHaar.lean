/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.Reduction.BorelHaar
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Set MeasureTheory MeasureTheory.Measure NumberField Topology Filter
open scoped Classical BigOperators ENNReal
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Global
open TruthMines.Core.NumberTheory.Automorphic.PatternUnipotent
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.MeasureTheory.HaarFactorization
namespace TruthMines.Core.NumberTheory.Automorphic.Global.Reduction

variable {K : Type*} [Field K] [NumberField K] {r : ℕ}
local notation "D" => normOneTorus (r+1) K
local notation "N" => Pattern.grp (Pattern.full (r+1)) (Adele K)
local notation "L" => compactNormOne (r+1) K
local notation "B" => normOneBorel (r+1) K
local notation "G" => normOneGL (r+1) K
local notation "Q" => (D×N)×L
local notation "μN" => adelicHaar (Pattern.full (r+1)) K

local instance : SecondCountableTopology N :=
  (homeomorphCoords (Pattern.full (r+1)) K).secondCountableTopology

local instance : SecondCountableTopology L := Topology.IsEmbedding.subtypeVal.secondCountableTopology

def iwasawaCoordinates (z : Q) : G := (borelElement z.1.1 z.1.2).val*z.2.val

theorem continuous_iwasawaCoordinates : Continuous (iwasawaCoordinates (K:=K) (r:=r)) := by
  have h : Continuous (fun z : Q=>borelElement z.1.1 z.1.2) :=
    normOneBorelHomeomorph.continuous.comp continuous_fst
  exact (continuous_subtype_val.comp h).mul (continuous_subtype_val.comp continuous_snd)

def iwasawaBase (μD : Measure D) (μL : Measure L) : Measure Q :=
  (μD.prod μN).prod μL

def iwasawaWeight (z : Q) : ℝ≥0∞ := borelWeight z.1.1.val

theorem measurable_iwasawaWeight : Measurable (iwasawaWeight (K:=K) (r:=r)) :=
  continuous_borelWeight.measurable.comp (measurable_subtype_coe.comp (measurable_fst.comp measurable_fst))

theorem iwasawaWeight_ne_top (z : Q) : iwasawaWeight z≠⊤ := ENNReal.ofReal_ne_top

def iwasawaWeighted (μD : Measure D) (μL : Measure L) : Measure Q :=
  (iwasawaBase μD μL).withDensity iwasawaWeight

/-- Full adelic Iwasawa integration on the actual determinant-module-one
group, with the positive normalization left explicit; compact overlap is
handled by the genuine compact-factorization Haar theorem. -/
theorem normOne_iwasawa_measure
    (μ : Measure G) [μ.IsHaarMeasure]
    (μD : Measure D) [μD.IsHaarMeasure]
    (μL : Measure L) [μL.IsHaarMeasure] :
    ∃ c : ℝ≥0∞,c≠0 ∧ c≠⊤ ∧
      μ=c • Measure.map iwasawaCoordinates (iwasawaWeighted μD μL) := by
  let : CompactSpace L := isCompact_iff_compactSpace.mp (isCompact_compactNormOne _)
  let : LocallyCompactSpace L := (isCompact_compactNormOne _).isClosed.locallyCompactSpace
  let : SigmaFinite μL := IsHaarMeasure.sigmaFinite μL
  let : SigmaFinite μD := IsHaarMeasure.sigmaFinite μD
  let : IsMulRightInvariant μL := ⟨fun k=>
    map_compactSubgroup_mul_right μL (⊤ : Subgroup L)
      (by simpa using (isCompact_univ : IsCompact (univ : Set L)))
      (Classical.choice inferInstance) ⟨k,trivial⟩⟩
  let : IsInvInvariant μL := invInvariant_of_left_right μL (Classical.choice inferInstance)
  let μB := normOneBorelHaar μD
  let : μB.IsHaarMeasure := normOneBorelHaar_isHaar μD
  let Ψ (z : B×L) : G := z.1.val*z.2.val⁻¹
  have hΨ : Continuous Ψ :=
    (continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd).inv
  have hs : Function.Surjective Ψ := by
    intro g
    obtain ⟨b,k,hg⟩ := normOne_borel_factorization r g
    exact ⟨(b,k⁻¹),by simpa [Ψ] using hg.symm⟩
  obtain ⟨c,hc,hct,hμ⟩ := compactFactorization_measure_eq_smul
    (normOneBorel (r+1) K) (compactNormOne (r+1) K) isClosed_normOneBorel
    (isCompact_compactNormOne _) hs μ μB μL
  let e := normOneBorelHomeomorph (K:=K) (n:=r+1)
  have hmap : (μB.prod μL)=Measure.map (Prod.map e Inv.inv) ((borelCoordinateMeasure μD).prod μL) := by
    change (Measure.map e (borelCoordinateMeasure μD)).prod μL=_
    nth_rw 1 [←(measurePreserving_inv μL).map_eq]
    exact Measure.map_prod_map _ _ e.continuous.measurable measurable_inv
  have hcomp : Ψ ∘ Prod.map e Inv.inv=iwasawaCoordinates := by
    funext z
    change (e z.1).val*(z.2⁻¹).val⁻¹=(e z.1).val*z.2.val
    simp
  have hw : Measurable (fun z : D×N=>borelWeight z.1.val) :=
    continuous_borelWeight.measurable.comp (measurable_subtype_coe.comp measurable_fst)
  have hprod : (borelCoordinateMeasure μD).prod μL=iwasawaWeighted μD μL :=
    prod_withDensity_left hw
  refine ⟨c,hc,hct,?_⟩
  rw [hμ,hmap,Measure.map_map hΨ.measurable (e.continuous.measurable.prodMap measurable_inv),hcomp,hprod]

theorem iwasawa_integrable_iff
    (μ : Measure G) (μD : Measure D) (μL : Measure L)
    {c : ℝ≥0∞} (hc : c≠0) (hct : c≠⊤)
    (hμ : μ=c • Measure.map iwasawaCoordinates (iwasawaWeighted μD μL))
    {f : G→ℂ} (hf : Measurable f) :
    Integrable f μ ↔
      Integrable (fun z : Q=>(iwasawaWeight z).toReal • f (iwasawaCoordinates z)) (iwasawaBase μD μL) := by
  rw [hμ,integrable_smul_measure hc hct,integrable_map_measure hf.aestronglyMeasurable
    continuous_iwasawaCoordinates.measurable.aemeasurable]
  exact integrable_withDensity_iff_integrable_smul' measurable_iwasawaWeight
    (ae_of_all _ (fun z=>lt_top_iff_ne_top.mpr (iwasawaWeight_ne_top z)))

theorem iwasawa_integrable
    (μ : Measure G) (μD : Measure D) (μL : Measure L)
    {c : ℝ≥0∞} (hc : c≠0) (hct : c≠⊤)
    (hμ : μ=c • Measure.map iwasawaCoordinates (iwasawaWeighted μD μL))
    {f : G→ℂ} (hf : Measurable f) (hi : Integrable f μ) :
    Integrable (fun z : Q=>(iwasawaWeight z).toReal • f (iwasawaCoordinates z)) (iwasawaBase μD μL) :=
  (iwasawa_integrable_iff μ μD μL hc hct hμ hf).mp hi

theorem iwasawa_integral
    (μ : Measure G) (μD : Measure D) (μL : Measure L)
    {c : ℝ≥0∞} (hμ : μ=c • Measure.map iwasawaCoordinates (iwasawaWeighted μD μL))
    {f : G→ℂ} (hf : Measurable f) :
    (∫ g,f g ∂μ) = c.toReal • ∫ z : Q,(iwasawaWeight z).toReal • f (iwasawaCoordinates z) ∂iwasawaBase μD μL := by
  rw [hμ,integral_smul_measure,integral_map continuous_iwasawaCoordinates.measurable.aemeasurable hf.aestronglyMeasurable]
  congr 1
  exact integral_withDensity_eq_integral_toReal_smul measurable_iwasawaWeight
    (ae_of_all _ (fun z=>lt_top_iff_ne_top.mpr (iwasawaWeight_ne_top z))) _

theorem iwasawa_lintegral
    (μ : Measure G) (μD : Measure D) (μL : Measure L)
    {c : ℝ≥0∞}
    (hμ : μ=c • Measure.map iwasawaCoordinates (iwasawaWeighted μD μL))
    {f : G→ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ g,f g ∂μ)=c * ∫⁻ z : Q,iwasawaWeight z*f (iwasawaCoordinates z) ∂iwasawaBase μD μL := by
  rw [hμ,lintegral_smul_measure,lintegral_map hf continuous_iwasawaCoordinates.measurable]
  congr 1
  exact lintegral_withDensity_eq_lintegral_mul _ measurable_iwasawaWeight
    (hf.comp continuous_iwasawaCoordinates.measurable)

/-- Iterated Tonelli formula for the standard actual Borel Iwasawa product. -/
theorem iwasawa_lintegral_iterated
    (μ : Measure G) (μD : Measure D) (μL : Measure L)
    [SigmaFinite μD] [SigmaFinite μL] {c : ℝ≥0∞}
    (hμ : μ=c • Measure.map iwasawaCoordinates (iwasawaWeighted μD μL))
    {f : G→ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ g,f g ∂μ)=c * ∫⁻ t,∫⁻ u,∫⁻ k,
       borelWeight t.val * f ((borelElement t u).val*k.val) ∂μL ∂μN ∂μD := by
  let F (z : Q) := iwasawaWeight z*f (iwasawaCoordinates z)
  have hF : Measurable F := measurable_iwasawaWeight.mul
    (hf.comp continuous_iwasawaCoordinates.measurable)
  rw [iwasawa_lintegral μ μD μL hμ hf]
  congr 1
  change (∫⁻ z,F z ∂(μD.prod μN).prod μL)=_
  rw [lintegral_prod _ hF.aemeasurable,lintegral_prod _ hF.lintegral_prod_right'.aemeasurable]
  rfl

/-- Iterated Fubini formula for integrable measurable complex functions,
with the ordinary textbook compact-factor convention. -/
theorem iwasawa_integral_iterated
    (μ : Measure G) (μD : Measure D) (μL : Measure L)
    [SigmaFinite μD] [SigmaFinite μL] {c : ℝ≥0∞}
    (hc : c≠0) (hct : c≠⊤)
    (hμ : μ=c • Measure.map iwasawaCoordinates (iwasawaWeighted μD μL))
    {f : G→ℂ} (hf : Measurable f) (hi : Integrable f μ) :
    (∫ g,f g ∂μ)=c.toReal • ∫ t,∫ u,∫ k,
       (borelWeight t.val).toReal • f ((borelElement t u).val*k.val) ∂μL ∂μN ∂μD := by
  let F (z : Q) := (iwasawaWeight z).toReal • f (iwasawaCoordinates z)
  have hF : Integrable F (iwasawaBase μD μL) := iwasawa_integrable μ μD μL hc hct hμ hf hi
  rw [iwasawa_integral μ μD μL hμ hf]
  congr 1
  change (∫ z,F z ∂(μD.prod μN).prod μL)=_
  rw [integral_prod F hF,integral_prod _ hF.integral_prod_left]
  rfl


end TruthMines.Core.NumberTheory.Automorphic.Global.Reduction

end
end
