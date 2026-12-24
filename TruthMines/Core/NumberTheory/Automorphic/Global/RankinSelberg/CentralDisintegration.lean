/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.CentralQuotient

/-! # Probability-normalized disintegration over the norm-one idele classes
Central translations preserve the pre-existing Petersson measure. Their orbits are exactly
the full-center fibers, and averaging against the probability Haar disintegrates the integral.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open NumberField Matrix Topology MeasureTheory Set
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.MeasureTheory.InverseCoset

namespace TruthMines.Core.NumberTheory.Automorphic.Global
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem continuous_unitIdeleScalar (n : ℕ) : Continuous (unitIdeleScalar (K := K) n) :=
  ((continuous_scalar_units n).comp
    (Idele.continuous_unitsEquiv.comp continuous_subtype_val)).subtype_mk _

instance principalNormOne_closed :
    IsClosed ((principalNormOneIdele K).range : Set (Idele.moduleCharacter (K := K)).ker) := by
  have e : ((principalNormOneIdele K).range : Set (Idele.moduleCharacter (K := K)).ker) =
      (unitIdeleScalar 1) ⁻¹' ((rationalNormOneGL 1 K).range : Set _) := by
    ext t
    change t ∈ (principalNormOneIdele K).range ↔ unitIdeleScalar 1 t ∈ (rationalNormOneGL 1 K).range
    rw [unitIdeleScalar_mem_rational_iff (by decide : 0 < 1)]
    exact ⟨fun ⟨a,ha⟩ => ⟨a,congrArg Subtype.val ha⟩,fun ⟨a,ha⟩ => ⟨a,Subtype.ext ha⟩⟩
  rw [e]
  exact (rationalNormOneClosed 1).preimage (continuous_unitIdeleScalar 1)

instance normOneIdeles_secondCountable : SecondCountableTopology (Idele.moduleCharacter (K := K)).ker :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

instance normOneIdeleClassBorel : BorelSpace (normOneIdeleClass K) := by
  have hclosed : IsClosed (((Idele.moduleCharacter (K := K)).ker : Subgroup _) : Set (Idele K)) :=
    isClosed_eq Idele.continuous_moduleCharacter continuous_const
  let : LocallyCompactSpace ((Idele.moduleCharacter (K := K)).ker) := hclosed.locallyCompactSpace
  let : PolishSpace ((Idele.moduleCharacter (K := K)).ker) := polish_of_lcsc_group _
  exact CosetSpace.borelSpace

/-- Scalar action parameters are actual norm-one idele classes. -/
def compactCenterTranslate (n : ℕ) (c : normOneIdeleClass K)
    (x : normOneAutomorphicQuotient n K) : normOneAutomorphicQuotient n K :=
  Quotient.liftOn' c (fun t => unitIdeleScalar n t • x) (fun u v h => by
    have hp := QuotientGroup.leftRel_apply.mp h
    obtain ⟨a,ha⟩ := hp
    have hpr : unitIdeleScalar n (principalNormOneIdele K a) ∈
        (rationalNormOneGL n K).range := by
      refine ⟨Gn.scalar n a,Subtype.ext ?_⟩
      change Gn.map (algebraMap K (Adele K)) (Gn.scalar n a) =
        Gn.scalar n (Idele.unitsEquiv (Idele.diag a))
      rw [Gn.map_scalar]; rfl
    have hfix (q : normOneAutomorphicQuotient n K) :
        unitIdeleScalar n (principalNormOneIdele K a) • q = q := by
      induction q using Quotient.ind' with | _ g =>
        let z := unitIdeleScalar n (principalNormOneIdele K a)
        change QuotientGroup.mk (z * g) = QuotientGroup.mk g
        apply QuotientGroup.eq.mpr
        have hc : Commute z g := Subtype.ext (GeneralLinearGroup.scalar_commute _ _)
        rw [hc.eq,_root_.mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]
        exact (rationalNormOneGL n K).range.inv_mem hpr
    have hv : v = u * principalNormOneIdele K a := by rw [ha,mul_inv_cancel_left]
    rw [hv,map_mul,mul_smul,hfix])

@[simp] theorem compactCenterTranslate_mk (t : (Idele.moduleCharacter (K := K)).ker)
    (q : normOneAutomorphicQuotient n K) :
    compactCenterTranslate n (QuotientGroup.mk t) q = unitIdeleScalar n t • q := rfl

theorem continuous_compactCenterTranslate :
    Continuous (fun p : normOneIdeleClass K × normOneAutomorphicQuotient n K =>
      compactCenterTranslate n p.1 p.2) := by
  let P := (principalNormOneIdele K).range
  have hc := QuotientGroup.isOpenQuotientMap_mk (N := P)
  apply (hc.prodMap IsOpenQuotientMap.id).isQuotientMap.continuous_iff.mpr
  exact ((continuous_unitIdeleScalar n).comp continuous_fst).smul continuous_snd

theorem measurePreserving_compactCenterTranslate (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure]
    (c : normOneIdeleClass K) :
    MeasurePreserving (compactCenterTranslate n c) (normOneAutomorphicMeasure n μ)
      (normOneAutomorphicMeasure n μ) := by
  induction c using Quotient.ind' with | _ t =>
    change MeasurePreserving (fun q : normOneAutomorphicQuotient n K => unitIdeleScalar n t • q) _ _
    exact measurePreserving_smul (unitIdeleScalar n t) (normOneAutomorphicMeasure n μ)

theorem compactCenterTranslate_mul (c d : normOneIdeleClass K)
    (q : normOneAutomorphicQuotient n K) :
    compactCenterTranslate n (c*d) q = compactCenterTranslate n c (compactCenterTranslate n d q) := by
  induction c using Quotient.ind' with | _ t =>
    induction d using Quotient.ind' with | _ u =>
      change unitIdeleScalar n (t*u) • q = unitIdeleScalar n t • (unitIdeleScalar n u • q)
      rw [map_mul,mul_smul]

theorem compactCenterTranslate_inverseCoset (t : (Idele.moduleCharacter (K := K)).ker) (x : normOneGL n K) :
    compactCenterTranslate n (QuotientGroup.mk t) (inverseCoset (rationalNormOneGL n K).range x) =
      inverseCoset (rationalNormOneGL n K).range (unitIdeleScalar n t⁻¹ * x) := by
  have he : Commute (unitIdeleScalar n t⁻¹) x := Subtype.ext (GeneralLinearGroup.scalar_commute _ _)
  rw [he.eq,inverseCoset_mul,map_inv,inv_inv]; rfl

theorem centerFiber_eq_iff_translate (hn : 0 < n) (x y : normOneAutomorphicQuotient n K) :
    normOneToFullCenter hn x = normOneToFullCenter hn y ↔
      ∃ c : normOneIdeleClass K, compactCenterTranslate n c x = y := by
  obtain ⟨g,rfl⟩ := inverseCoset_surj _ x
  obtain ⟨h,rfl⟩ := inverseCoset_surj _ y
  rw [normOneToFullCenter_eq_iff]
  constructor
  · rintro ⟨t,ht⟩; exact ⟨QuotientGroup.mk t⁻¹,by rwa [compactCenterTranslate_inverseCoset,inv_inv]⟩
  · rintro ⟨c,hc⟩
    induction c using Quotient.ind' with | _ t =>
      exact ⟨t⁻¹,(compactCenterTranslate_inverseCoset t g).symm.trans hc⟩

instance compactCenterSecond : SecondCountableTopology (normOneIdeleClass K) :=
  QuotientGroup.isOpenQuotientMap_mk.secondCountableTopology

section HaarDisintegration
variable [CompactSpace (normOneIdeleClass K)]

/-- On the compact norm-one idele class fiber the averaging Haar has mass exactly one. -/
def compactCenterHaar : Measure (normOneIdeleClass K) :=
  Measure.haarMeasure (⟨⟨Set.univ,isCompact_univ⟩,by simp⟩ : TopologicalSpace.PositiveCompacts (normOneIdeleClass K))

instance compactCenterHaar_isHaar : (compactCenterHaar (K := K)).IsHaarMeasure := by
  unfold compactCenterHaar; infer_instance
instance compactCenterHaar_prob : IsProbabilityMeasure (compactCenterHaar (K := K)) :=
  ⟨Measure.haarMeasure_self⟩

def centerOrbitAverage (f : normOneAutomorphicQuotient n K → ℂ)
    (q : normOneAutomorphicQuotient n K) : ℂ :=
  ∫ c, f (compactCenterTranslate n c q) ∂compactCenterHaar

theorem centerOrbitAverage_on_fiber (hn : 0 < n) (f : normOneAutomorphicQuotient n K → ℂ)
    {x y : normOneAutomorphicQuotient n K} (hxy : normOneToFullCenter hn x = normOneToFullCenter hn y) :
    centerOrbitAverage f x = centerOrbitAverage f y := by
  obtain ⟨d,rfl⟩ := (centerFiber_eq_iff_translate hn x y).mp hxy
  unfold centerOrbitAverage
  simp_rw [← compactCenterTranslate_mul]
  simp_rw [mul_comm _ d]
  exact (integral_mul_left_eq_self (μ := compactCenterHaar)
    (fun c => f (compactCenterTranslate n c x)) d).symm

/-- Genuine integration over the norm-one idele class orbits leaves the Petersson integral
unchanged. Integrability of the kernel in both variables follows, not assumed. -/
theorem integral_centerOrbitAverage (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure]
    {f : normOneAutomorphicQuotient n K → ℂ} (hf : Measurable f)
    (hi : Integrable f (normOneAutomorphicMeasure n μ)) :
    (∫ q, centerOrbitAverage f q ∂normOneAutomorphicMeasure n μ) =
      ∫ q, f q ∂normOneAutomorphicMeasure n μ := by
  let ν := normOneAutomorphicMeasure n μ
  let κ : Measure (normOneIdeleClass K) := compactCenterHaar
  let F := fun p : normOneIdeleClass K × normOneAutomorphicQuotient n K =>
    f (compactCenterTranslate n p.1 p.2)
  have hm : Measurable F := hf.comp continuous_compactCenterTranslate.measurable
  have hI : Integrable F (κ.prod ν) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    constructor
    · exact Filter.Eventually.of_forall fun c => (measurePreserving_compactCenterTranslate μ c).integrable_comp_of_integrable hi
    · have eq (c : normOneIdeleClass K) : (∫ q, ‖F (c,q)‖ ∂ν) = ∫ q, ‖f q‖ ∂ν := by
        induction c using Quotient.ind' with | _ t =>
          exact integral_smul_eq_self (G := normOneGL n K) (fun q => ‖f q‖)
      simp_rw [eq]; exact integrable_const _
  change (∫ q, ∫ c, F (c,q) ∂κ ∂ν) = _
  rw [← integral_prod_symm F hI, integral_prod F hI]
  have eq (c : normOneIdeleClass K) : (∫ q, F (c,q) ∂ν) = ∫ q, f q ∂ν := by
    induction c using Quotient.ind' with | _ t =>
      exact integral_smul_eq_self (G := normOneGL n K) f
  simp_rw [eq]; simp [κ,ν]

/-- The measure on the full center quotient for which the compact idele class has mass one. -/
def fullCenterAutomorphicMeasure (hn : 0 < n) (μ : Measure (normOneGL n K)) :
    Measure (fullCenterQuotient n K) := (normOneAutomorphicMeasure n μ).map (normOneToFullCenter hn)

/-- The rational norm-one class of the split-normalized representative. -/
def centerRepr (hn : 0 < n) (g : AdelicGL n K) : normOneAutomorphicQuotient n K :=
  inverseCoset (rationalNormOneGL n K).range (normOneProjection hn g⁻¹)

def fullCenterAverage (hn : 0 < n) (f : normOneAutomorphicQuotient n K → ℂ)
    (z : fullCenterQuotient n K) : ℂ :=
  Quotient.liftOn' z (fun g => centerOrbitAverage f (centerRepr hn g)) (fun x y h => by
    apply centerOrbitAverage_on_fiber hn
    change normOneToFullCenter hn (inverseCoset _ (normOneProjection hn x⁻¹)) = _
    rw [normOneToFullCenter_projection]
    change inverseCoset _ x⁻¹ = normOneToFullCenter hn (inverseCoset _ (normOneProjection hn y⁻¹))
    rw [normOneToFullCenter_projection]
    simpa only [inverseCoset,inv_inv] using (Quotient.sound' h :
      (QuotientGroup.mk x : fullCenterQuotient n K) = QuotientGroup.mk y))

theorem fullCenterAverage_on_normOne (hn : 0 < n) (f : normOneAutomorphicQuotient n K → ℂ)
    (x : normOneAutomorphicQuotient n K) :
    fullCenterAverage hn f (normOneToFullCenter hn x) = centerOrbitAverage f x := by
  obtain ⟨g,rfl⟩ := inverseCoset_surj _ x
  rw [normOneToFullCenter_inverseCoset]
  change centerOrbitAverage f (inverseCoset _ (normOneProjection hn ((g.val)⁻¹)⁻¹)) = _
  rw [inv_inv,normOneProjection_normOne]

theorem measurable_fullCenterAverage (hn : 0 < n)
    {f : normOneAutomorphicQuotient n K → ℂ} (hf : Measurable f) :
    Measurable (fullCenterAverage hn f) := by
  have hm : Measurable (fun p : normOneIdeleClass K × normOneAutomorphicQuotient n K =>
      f (compactCenterTranslate n p.1 p.2)) := hf.comp continuous_compactCenterTranslate.measurable
  have hAvg : Measurable (centerOrbitAverage f) :=
    (hm.stronglyMeasurable.integral_prod_left' (μ := compactCenterHaar)).measurable
  exact QuotientGroup.measurable_from_quotient.mpr
    (hAvg.comp ((measurable_inverseCoset _).comp ((continuous_normOneProjection hn).measurable.comp measurable_inv)))

/-- The probability-normalized Weil disintegration of the genuine Petersson integral
over the full adelic center and rational quotient, with the norm-one idele class
fiber proved, not postulated. -/
theorem integral_fullCenterAverage (hn : 0 < n) (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure]
    {f : normOneAutomorphicQuotient n K → ℂ} (hf : Measurable f)
    (hi : Integrable f (normOneAutomorphicMeasure n μ)) :
    (∫ z, fullCenterAverage hn f z ∂fullCenterAutomorphicMeasure hn μ) =
      ∫ q, f q ∂normOneAutomorphicMeasure n μ := by
  change (∫ z, fullCenterAverage hn f z ∂(normOneAutomorphicMeasure n μ).map (normOneToFullCenter hn)) = _
  rw [integral_map (measurable_normOneToFullCenter hn).aemeasurable
    (measurable_fullCenterAverage hn hf).aestronglyMeasurable]
  simpa only [fullCenterAverage_on_normOne] using integral_centerOrbitAverage μ hf hi

end HaarDisintegration

end TruthMines.Core.NumberTheory.Automorphic.Global
