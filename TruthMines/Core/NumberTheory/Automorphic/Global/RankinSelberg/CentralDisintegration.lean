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

instance principalNormOne_closed :
    IsClosed ((principalNormOne K) : Set (Idele.moduleCharacter (K := K)).ker) := by
  have e : ((principalNormOne K) : Set (Idele.moduleCharacter (K := K)).ker) =
      (unitIdeleScalar 1) ⁻¹' ((rationalNormOneGL 1 K).range : Set _) := by
    ext t
    change t ∈ (principalNormOne K) ↔ unitIdeleScalar 1 t ∈ (rationalNormOneGL 1 K).range
    rw [unitIdeleScalar_mem_rational_iff (by decide : 0 < 1)]
    exact ⟨fun ⟨a,ha⟩ => ⟨a,congrArg Subtype.val ha⟩,fun ⟨a,ha⟩ => ⟨a,Subtype.ext ha⟩⟩
  rw [e]
  exact (rationalNormOneClosed 1).preimage (continuous_unitIdeleScalar K 1)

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
    have hpr : unitIdeleScalar n (diagNormOne K a) ∈
        (rationalNormOneGL n K).range := by
      refine ⟨Gn.scalar n a,Subtype.ext ?_⟩
      change Gn.map (algebraMap K (Adele K)) (Gn.scalar n a) =
        Gn.scalar n (Idele.unitsEquiv (Idele.diag a))
      rw [Gn.map_scalar]; rfl
    have hfix (q : normOneAutomorphicQuotient n K) :
        unitIdeleScalar n (diagNormOne K a) • q = q := by
      induction q using Quotient.ind' with | _ g =>
        let z := unitIdeleScalar n (diagNormOne K a)
        change QuotientGroup.mk (z * g) = QuotientGroup.mk g
        apply QuotientGroup.eq.mpr
        have hc : Commute z g := Subtype.ext (GeneralLinearGroup.scalar_commute _ _)
        rw [hc.eq,_root_.mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]
        exact (rationalNormOneGL n K).range.inv_mem hpr
    have hv : v = u * diagNormOne K a := by rw [ha,mul_inv_cancel_left]
    rw [hv,map_mul,mul_smul,hfix])

@[simp] theorem compactCenterTranslate_mk (t : (Idele.moduleCharacter (K := K)).ker)
    (q : normOneAutomorphicQuotient n K) :
    compactCenterTranslate n (QuotientGroup.mk t) q = unitIdeleScalar n t • q := rfl

theorem continuous_compactCenterTranslate :
    Continuous (fun p : normOneIdeleClass K × normOneAutomorphicQuotient n K =>
      compactCenterTranslate n p.1 p.2) := by
  let P := (principalNormOne K)
  have hc := QuotientGroup.isOpenQuotientMap_mk (N := P)
  apply (hc.prodMap IsOpenQuotientMap.id).isQuotientMap.continuous_iff.mpr
  exact ((continuous_unitIdeleScalar K n).comp continuous_fst).smul continuous_snd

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

instance fullCenter_measurableConstSMul : MeasurableConstSMul (AdelicGL n K) (fullCenterQuotient n K) where
  measurable_const_smul g := QuotientGroup.measurable_from_quotient.mpr
    (QuotientGroup.measurable_coe.comp ((measurable_const (a := g)).mul measurable_id))

instance fullCenterAutomorphicMeasure_openPos (hn : 0 < n) (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure] :
    (fullCenterAutomorphicMeasure hn μ).IsOpenPosMeasure := by
  constructor
  intro U ho hne
  have hm : MeasurableSet U := by
    change MeasurableSet (QuotientGroup.mk (s := rationalFullCenter n K) ⁻¹' U)
    exact (ho.preimage QuotientGroup.continuous_mk).measurableSet
  rw [fullCenterAutomorphicMeasure,Measure.map_apply (measurable_normOneToFullCenter hn) hm]
  have hc : Continuous (normOneToFullCenter (K := K) hn) :=
    (fullCenterQuotientHomeomorph hn).continuous.comp (continuous_mapCosets _ _ _ _ continuous_id)
  apply (ho.preimage hc).measure_ne_zero _
  obtain ⟨y,hy⟩ := hne
  obtain ⟨g,rfl⟩ := inverseCoset_surj (rationalFullCenter n K) y
  exact ⟨_,(normOneToFullCenter_projection hn g).symm ▸ hy⟩

/-- Right translation by every adelic general linear matrix preserves the full
central quotient measure. Its split central part acts trivially. -/
theorem fullCenterAutomorphicMeasure_smul (hn : 0 < n) (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure]
    (g : AdelicGL n K) :
    (fullCenterAutomorphicMeasure hn μ).map (g • ·) = fullCenterAutomorphicMeasure hn μ := by
  let g₁ := normOneProjection hn g
  have he : (fun y : fullCenterQuotient n K => g • y) ∘ normOneToFullCenter hn =
      normOneToFullCenter hn ∘ (fun x : normOneAutomorphicQuotient n K => g₁ • x) := by
    funext q
    obtain ⟨x,rfl⟩ := inverseCoset_surj (rationalNormOneGL n K).range q
    have h := normOneToFullCenter_projection hn (x.val * g⁻¹)
    rw [map_mul,normOneProjection_normOne,map_inv] at h
    simpa only [Function.comp_apply,normOneToFullCenter_inverseCoset,inverseCoset_mul,inv_inv,g₁] using h.symm
  unfold fullCenterAutomorphicMeasure
  rw [Measure.map_map (measurable_const_smul g) (measurable_normOneToFullCenter hn),he,
    ← Measure.map_map (measurable_normOneToFullCenter hn) (measurable_const_smul g₁),
    normOneAutomorphicMeasure_smul]

instance fullCenterAutomorphicMeasure_invariant (hn : 0 < n) (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure] :
    SMulInvariantMeasure (AdelicGL n K) (fullCenterQuotient n K) (fullCenterAutomorphicMeasure hn μ) :=
  ⟨fun g _ h => Measure.measure_preimage_of_map_eq_self (fullCenterAutomorphicMeasure_smul hn μ g)
    (measurable_const_smul g).aemeasurable h.nullMeasurableSet⟩

private theorem isOpenMap_normOneToFullCenter (hn : 0 < n) :
    IsOpenMap (normOneToFullCenter (K := K) hn) := by
  apply (fullCenterQuotientHomeomorph hn).isOpenMap.comp
  apply (QuotientGroup.isOpenQuotientMap_mk (N := (rationalNormOneGL n K).range)).isOpenMap_iff.mpr
  exact QuotientGroup.isOpenMap_coe

/-- Local finiteness of the invariant full-center measure: the inverse image of
a neighborhood can be bounded by the translates of one compact set by the actual
compact norm-one idele class group. No finite total volume assumption is used. -/
instance fullCenterAutomorphicMeasure_locallyFinite (hn : 0 < n) (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure] :
    IsLocallyFiniteMeasure (fullCenterAutomorphicMeasure hn μ) := by
  classical
  let p := normOneToFullCenter (K := K) hn
  let ν := normOneAutomorphicMeasure n μ
  constructor
  intro y
  obtain ⟨g,rfl⟩ := inverseCoset_surj (rationalFullCenter n K) y
  let x := inverseCoset (rationalNormOneGL n K).range (normOneProjection hn g)
  have hx : p x = inverseCoset (rationalFullCenter n K) g := normOneToFullCenter_projection hn g
  obtain ⟨C,hC,hxC⟩ := exists_compact_mem_nhds x
  let U := p '' interior C
  have ho : IsOpen U := isOpenMap_normOneToFullCenter hn _ isOpen_interior
  have hm : MeasurableSet U := by
    change MeasurableSet (QuotientGroup.mk (s := rationalFullCenter n K) ⁻¹' U)
    exact (ho.preimage QuotientGroup.continuous_mk).measurableSet
  have hy : inverseCoset (rationalFullCenter n K) g ∈ U := hx ▸ mem_image_of_mem p (mem_interior_iff_mem_nhds.mpr hxC)
  refine ⟨U,ho.mem_nhds hy,?_⟩
  change ν.map p U < ⊤
  rw [Measure.map_apply (measurable_normOneToFullCenter hn) hm]
  let A : Set (normOneAutomorphicQuotient n K) :=
    (fun v : normOneIdeleClass K × normOneAutomorphicQuotient n K => compactCenterTranslate n v.1 v.2) ''
      (Set.univ ×ˢ C)
  have hA : IsCompact A := (isCompact_univ.prod hC).image continuous_compactCenterTranslate
  apply lt_of_le_of_lt (measure_mono (t := A) ?_) hA.measure_lt_top
  rintro z ⟨z₀,hz₀,he⟩
  obtain ⟨c,hc⟩ := (centerFiber_eq_iff_translate hn z₀ z).mp he
  exact ⟨(c,z₀),⟨Set.mem_univ _,interior_subset hz₀⟩,hc⟩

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
