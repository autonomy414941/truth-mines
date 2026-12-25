module

public import TruthMines.Core.NumberTheory.Arith.Thesis.AdditiveCovolume

/-!
# Arbitrary additive Haar choices on the adeles

Compatible local Haar families give projective Haar measures on the native
restricted product, with counting-compatible quotient measures on the
principal-adele quotient (Conrad, §6).
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory MeasureTheory.Measure NumberField TopologicalSpace
open scoped Classical ENNReal BigOperators RestrictedProduct

namespace TruthMines.Core.NumberTheory.Arith

/-- A nonzero Haar with positive compact sets determines a scaling uniquely. -/
theorem adelic_scalar_eq_of_smul_eq {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [Nonempty X] [MeasurableSpace X] {μ : Measure X} [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts μ] {a b : ℝ≥0∞} (h : a • μ = b • μ) : a = b := by
  obtain ⟨P⟩ := PositiveCompacts.nonempty' (α := X)
  have hp : μ (P : Set X) ≠ 0 :=
    (measure_pos_of_nonempty_interior μ P.interior_nonempty).ne'
  have hP : μ (P : Set X) ≠ ⊤ := P.isCompact.measure_lt_top.ne
  have he := congrArg (fun ρ : Measure X ↦ ρ (P : Set X)) h
  simp only [Measure.smul_apply, smul_eq_mul] at he
  exact (ENNReal.mul_right_inj hp hP).mp (by simpa only [mul_comm (μ (P : Set X))] using he)

namespace Adele

variable {K : Type*} [Field K] [NumberField K]

/-- Standard local normalizations at all but finitely many finite places. -/
def UnitAtAlmostAll (σ : ∀ v : Place K, Measure v.Completion) : Prop :=
  ∀ᶠ v : FinPlace K in cofinite, σ (.fin v) (Place.fin v).subring = 1

variable (σ : ∀ v : Place K, Measure v.Completion)
variable [∀ v : Place K, (σ v).IsAddHaarMeasure]

/-- The true local Haar comparison with the integral normalization. -/
def localAdditiveScale (v : Place K) : ℝ≥0∞ :=
  Measure.addHaarScalarFactor (σ v) (integralNormalizedLocalHaar v)

theorem localAdditiveScale_pos_finite (v : Place K) :
    0 < localAdditiveScale σ v ∧ localAdditiveScale σ v < ⊤ := by
  unfold localAdditiveScale
  exact ⟨by exact_mod_cast
    (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure (σ v) (integralNormalizedLocalHaar v)),
    ENNReal.coe_lt_top⟩

theorem localHaar_eq_smul (v : Place K) :
    σ v = localAdditiveScale σ v • integralNormalizedLocalHaar v :=
  Measure.isAddLeftInvariant_eq_smul (σ v) (integralNormalizedLocalHaar v)

/-- No finite-support scalar assumption is needed: the usual integral
normalization of the actual local Haar measures gives it. -/
theorem localAdditiveScale_eventually_one (h : UnitAtAlmostAll σ) :
    ∀ᶠ v : Place K in cofinite, localAdditiveScale σ v = 1 := by
  refine Place.eventually_iff_fin.mpr (h.mono fun v hv ↦ ?_)
  simpa only [localHaar_eq_smul σ (.fin v), Measure.smul_apply, smul_eq_mul,
    integralNormalizedLocalHaar, unitAdditiveHaar_integers, mul_one] using hv

/-- Product of the genuine local comparison factors. -/
def additiveFamilyScale : ℝ≥0∞ := ∏ᶠ v : Place K, localAdditiveScale σ v

theorem additiveFamilyScale_pos_finite : 0 < additiveFamilyScale σ ∧ additiveFamilyScale σ < ⊤ := by
  unfold additiveFamilyScale
  refine ⟨pos_iff_ne_zero.mpr ?_, lt_top_iff_ne_top.mpr ?_⟩
  · exact finprod_induction (· ≠ 0) one_ne_zero (fun _ _ ↦ mul_ne_zero)
      (fun v ↦ (localAdditiveScale_pos_finite σ v).1.ne')
  · exact finprod_induction (· ≠ ⊤) ENNReal.one_ne_top (fun _ _ ↦ ENNReal.mul_ne_top)
      (fun v ↦ (localAdditiveScale_pos_finite σ v).2.ne)

/-- The specified local Haar family has a genuine projective additive Haar
product on the actual adeles. -/
theorem exists_additiveHaar_projective (h : UnitAtAlmostAll σ) :
    ∃ μ : Measure (Adele K), μ.IsAddHaarMeasure ∧ RProd.Projective μ σ := by
  let A (v : Place K) := v.subring.toAddSubgroup
  have hv : ∀ᶠ v : Place K in cofinite, σ v (v.subring : Set v.Completion) = 1 :=
    Place.eventually_iff_fin.mpr h
  obtain ⟨μ, hμ, hproj⟩ := RProd.exists_normalized_addHaar (A := A)
    (Place.eventually_not_isInf.mono fun v h ↦ v.isCompact_subring h) σ
  let _ := hμ
  exact ⟨μ, hμ, RProd.projective_of_addHaar (A := A) μ σ hv hproj⟩

/-- An arbitrary additive adelic Haar with the specified projective
marginals must be the corresponding multiple of the standard one.
The scalar is determined on a sufficiently large finite-coordinate slice. -/
theorem additiveHaar_eq_familyScale_smul (h : UnitAtAlmostAll σ)
    (μ : Measure (Adele K)) [μ.IsAddHaarMeasure] (hμ : RProd.Projective μ σ) :
    μ = additiveFamilyScale σ • integralNormalizedHaar K := by
  let a : ℝ≥0∞ := Measure.addHaarScalarFactor μ (integralNormalizedHaar K)
  have ha : μ = a • integralNormalizedHaar K :=
    Measure.isAddLeftInvariant_eq_smul μ (integralNormalizedHaar K)
  obtain ⟨S, ⟨hS, hS₀⟩, hOut⟩ := ((hμ.eventually.and
    (integralNormalizedHaar_projective K).eventually).and
    (RProd.eventually_outside (localAdditiveScale_eventually_one σ h))).exists
  let ρ := Measure.pi (fun i : S ↦ integralNormalizedLocalHaar (i : Place K))
  have hρ : ρ.IsAddHaarMeasure := inferInstance
  have hScale : additiveFamilyScale σ = ∏ i : S, localAdditiveScale σ (i : Place K) := by
    rw [additiveFamilyScale, Finset.prod_coe_sort]
    exact finprod_eq_prod_of_mulSupport_subset _ fun i hi ↦ by
      by_contra ho
      exact hi (hOut i ho)
  have hπ : Measure.pi (fun i : S ↦ σ i) = additiveFamilyScale σ • ρ := by
    refine Measure.pi_eq (μ := fun i : S ↦ σ i) fun t _ ↦ ?_
    rw [hScale, Measure.smul_apply, smul_eq_mul, show ρ = Measure.pi _ from rfl, Measure.pi_pi,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [localHaar_eq_smul σ, Measure.smul_apply, smul_eq_mul]
  have hπ' : Measure.pi (fun i : S ↦ σ i) = a • ρ := by
    rw [← hS.map_eq, ha, Measure.restrict_smul, Measure.map_smul _ hS₀.measurable.aemeasurable, hS₀.map_eq]
  rw [ha, adelic_scalar_eq_of_smul_eq (hπ'.symm.trans hπ)]

/-- The quotient covolume cancels exactly the product of the changes of
local Haar; the assertion uses Mathlib's actual counting quotient. -/
theorem inverseCovolume_mul_familyScale (h : UnitAtAlmostAll σ)
    (μ : Measure (Adele K)) [μ.IsAddHaarMeasure] (hμ : RProd.Projective μ σ)
    (ν : Measure (Adele K ⧸ principal K)) [AddQuotientMeasureEqMeasurePreimage μ ν] :
    (ν univ)⁻¹ * additiveFamilyScale σ = (integralNormalizedQuotientHaar K univ)⁻¹ := by
  let _ := integralNormalizedQuotientHaar_quotientMeasure K
  have hj := (inverseCovolume_smul_eq_selfDual μ ν).1
  have hj₀ := (inverseCovolume_smul_eq_selfDual (integralNormalizedHaar K)
    (integralNormalizedQuotientHaar K)).1
  have H : ((ν univ)⁻¹ * additiveFamilyScale σ) • integralNormalizedHaar K =
      (integralNormalizedQuotientHaar K univ)⁻¹ • integralNormalizedHaar K := by
    rw [← smul_smul, ← additiveHaar_eq_familyScale_smul σ h μ hμ, hj, hj₀]
  exact adelic_scalar_eq_of_smul_eq H

end Adele

end TruthMines.Core.NumberTheory.Arith

namespace TruthMines.Core.NumberTheory.Arith.Adele

variable {K : Type*} [Field K] [NumberField K]

/-- Positive finite rescaling preserves the actual counting quotient
construction, not just the total covolume. -/
theorem countingQuotient_smul (μ : Measure (Adele K))
    (ν : Measure (Adele K ⧸ principal K)) [AddQuotientMeasureEqMeasurePreimage μ ν]
    {c : ℝ≥0∞} (h0 : c ≠ 0) (hTop : c ≠ ⊤) :
    AddQuotientMeasureEqMeasurePreimage (c • μ) (c • ν) := by
  constructor
  intro s hs
  have hac : μ ≪ c • μ := by
    have hμ : c⁻¹ • (c • μ) = μ := by
      rw [smul_smul, ENNReal.inv_mul_cancel h0 hTop, one_smul]
    have ha : c⁻¹ • (c • μ) ≪ c • μ := Measure.smul_absolutelyContinuous
    rwa [hμ] at ha
  have hs₀ : IsAddFundamentalDomain (principal K).op s μ :=
    ⟨hs.nullMeasurableSet.mono_ac hac, hac.ae_le hs.ae_covers, hs.pairwise_aedisjoint_of_ac hac⟩
  let q : Adele K → Adele K ⧸ principal K := QuotientAddGroup.mk
  have hq : Measurable q := QuotientAddGroup.measurable_coe
  have hv : ν = Measure.map q (μ.restrict s) := hs₀.addProjection_respects_measure ν
  change c • ν = Measure.map q ((c • μ).restrict s)
  rw [hv, Measure.restrict_smul, Measure.map_smul _ hq.aemeasurable]

/-- The compatible additive adele and quotient Haar measures both exist
for any standard-outside-finitely-many local Haar family. -/
theorem exists_projectiveHaar_and_countingQuotient
    (σ : ∀ v : Place K, Measure v.Completion) [∀ v : Place K, (σ v).IsAddHaarMeasure]
    (h : UnitAtAlmostAll σ) :
    ∃ (μ : Measure (Adele K)) (ν : Measure (Adele K ⧸ principal K)),
      μ.IsAddHaarMeasure ∧ RProd.Projective μ σ ∧
      ν.IsAddHaarMeasure ∧ AddQuotientMeasureEqMeasurePreimage μ ν := by
  let _ : PolishSpace (Adele K) := polishSpace K
  obtain ⟨μ, hμ, hproj⟩ := exists_additiveHaar_projective σ h
  let _ := hμ
  let c := additiveFamilyScale σ
  have hpos := additiveFamilyScale_pos_finite σ
  have he : μ = c • integralNormalizedHaar K := additiveHaar_eq_familyScale_smul σ h μ hproj
  let ν := c • integralNormalizedQuotientHaar K
  have hν : ν.IsAddHaarMeasure := Measure.IsAddHaarMeasure.smul _ hpos.1.ne' hpos.2.ne
  refine ⟨μ, ν, hμ, hproj, hν, ?_⟩
  let _ := integralNormalizedQuotientHaar_quotientMeasure K
  rw [he]
  exact countingQuotient_smul (integralNormalizedHaar K) (integralNormalizedQuotientHaar K)
    hpos.1.ne' hpos.2.ne

end TruthMines.Core.NumberTheory.Arith.Adele

namespace TruthMines.Core.NumberTheory.Arith.Adele

variable {K : Type*} [Field K] [NumberField K]

/-- Every additive Haar on the actual adeles is a restricted product of
local Haar measures, even with each finite integer ring of mass one. -/
theorem exists_localHaar_decomposition_of_additiveHaar
    (μ : Measure (Adele K)) [μ.IsAddHaarMeasure] :
    ∃ (σ : ∀ v : Place K, Measure v.Completion) (_ : ∀ v : Place K, (σ v).IsAddHaarMeasure),
      (∀ v : FinPlace K, σ (.fin v) (Place.fin v).subring = 1) ∧ RProd.Projective μ σ := by
  let v₀ : InfinitePlace K := Classical.ofNonempty
  let c : ℝ≥0∞ := Measure.addHaarScalarFactor μ (integralNormalizedHaar K)
  have hμ : μ = c • integralNormalizedHaar K :=
    Measure.isAddLeftInvariant_eq_smul μ (integralNormalizedHaar K)
  have hc₀ : c ≠ 0 := ENNReal.coe_ne_zero.mpr
    (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ (integralNormalizedHaar K)).ne'
  have hc₁ : c ≠ ⊤ := ENNReal.coe_ne_top
  let f : Place K → ℝ≥0∞ := fun v ↦ if v = .inf v₀ then c else 1
  let σ : ∀ v : Place K, Measure v.Completion := fun v ↦ f v • integralNormalizedLocalHaar v
  let hHaar : ∀ v : Place K, (σ v).IsAddHaarMeasure := fun v ↦ by
    change (f v • integralNormalizedLocalHaar v).IsAddHaarMeasure
    apply Measure.IsAddHaarMeasure.smul
    · simp only [f]; split_ifs <;> simp [hc₀]
    · simp only [f]; split_ifs <;> simp [hc₁]
  have hFin (v : FinPlace K) : σ (.fin v) (Place.fin v).subring = 1 := by
    simp [σ, f, integralNormalizedLocalHaar]
  have hU : UnitAtAlmostAll σ := Filter.Eventually.of_forall hFin
  have hAt (v : Place K) : localAdditiveScale σ v = f v :=
    adelic_scalar_eq_of_smul_eq
      ((localHaar_eq_smul σ v).symm.trans (show σ v = f v • integralNormalizedLocalHaar v from rfl))
  have hf : additiveFamilyScale σ = c := by
    unfold additiveFamilyScale
    simp_rw [hAt]
    rw [finprod_eq_single f (.inf v₀) (fun v hv ↦ ite_eq_right hv)]
    simp [f]
  obtain ⟨μ', hμ', hProj⟩ := exists_additiveHaar_projective σ hU
  let := hμ'
  have hEq := additiveHaar_eq_familyScale_smul σ hU μ' hProj
  rw [hf, ← hμ] at hEq
  exact ⟨σ, hHaar, hFin, hEq ▸ hProj⟩

-- Non-unit covolume on the native rational adele quotient.
example :
    let μ := (3 : ℝ≥0∞) • integralNormalizedHaar ℚ
    let ν := (3 : ℝ≥0∞) • integralNormalizedQuotientHaar ℚ
    AddQuotientMeasureEqMeasurePreimage μ ν ∧ ν univ = 3 := by
  let := integralNormalizedQuotientHaar_quotientMeasure ℚ
  constructor
  · exact countingQuotient_smul (integralNormalizedHaar ℚ) (integralNormalizedQuotientHaar ℚ)
      (by norm_num) (by norm_num)
  · rw [Measure.smul_apply, smul_eq_mul, integralNormalizedQuotientHaar_univ, Rat.numberField_discr]
    norm_num

end TruthMines.Core.NumberTheory.Arith.Adele
