module

public import TruthMines.Core.NumberTheory.Arith.Thesis.CodifferentHaar
public import TruthMines.Core.NumberTheory.Arith.Thesis.SelfDualCovolume
public import TruthMines.Core.NumberTheory.Arith.Thesis.LocalUnitHaar
public import Mathlib.MeasureTheory.Measure.Haar.Quotient
import Mathlib.Topology.Algebra.IsUniformGroup.Basic

/-! The self-dual adelic Haar measure gives the principal adeles covolume one.

Tate 1950, Theorem 4.1.3 (PDF pp. 38–39), and Conrad, (6.2), are
the primary normalization references. The shared self-dual theorem
and the local codifferent give the actual counting quotient and its volume. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory NumberField Set TopologicalSpace
open scoped Classical ENNReal

namespace TruthMines.Core.NumberTheory.Arith

variable {K : Type*} [Field K] [NumberField K]

namespace Adele

open TruthMines.Core.NumberTheory.Automorphic (adele_dx_domain_eq_one)

/-- The finite contribution of the self-dual local measures to the
measure of the integral finite adeles. -/
def finiteSelfDualMass (K : Type*) [Field K] [NumberField K] : ℝ≥0∞ :=
  ∏ᶠ w : FinPlace K, (Place.fin w).dx (Place.fin w).subring

theorem finiteSelfDualMass_pos_finite (K : Type*) [Field K] [NumberField K] :
    0 < finiteSelfDualMass K ∧ finiteSelfDualMass K < ∞ := by
  unfold finiteSelfDualMass
  refine ⟨pos_iff_ne_zero.mpr ?_, lt_top_iff_ne_top.mpr ?_⟩
  · exact finprod_induction (· ≠ 0) one_ne_zero (fun _ _ => mul_ne_zero)
      (fun i => finitePlace_dx_integers_ne_zero i)
  · exact finprod_induction (· ≠ ∞) ENNReal.one_ne_top (fun _ _ => ENNReal.mul_ne_top)
      (fun i => finitePlace_dx_integers_ne_top i)

/-- Equivalent real and nonnegative-real expressions for the discriminant square root. -/
theorem discriminantSqrt_coeENNReal (K : Type*) [Field K] [NumberField K] :
    (NNReal.sqrt ‖discr K‖₊ : ℝ≥0∞) = ENNReal.ofReal (Real.sqrt |(discr K : ℝ)|) := by
  rw [← ENNReal.ofReal_coe_nnreal, Real.coe_sqrt]
  exact congrArg (ENNReal.ofReal ∘ Real.sqrt) (Int.norm_eq_abs (discr K))

/-- The global finite self-dual scalar is the reciprocal square root
of the absolute field discriminant. -/
theorem finiteSelfDualMass_mul_discriminant_sqrt (K : Type*) [Field K] [NumberField K] :
    finiteSelfDualMass K * (NNReal.sqrt ‖discr K‖₊ : ℝ≥0∞) = 1 := by
  let f (v : FinPlace K) := (Place.fin v).dx (Place.fin v).subring
  have hf : Function.HasFiniteMulSupport f :=
    eventually_cofinite.mp (Place.eventually_iff_fin.mp (Place.eventually_dx_subring (K := K)))
  have hprod : (finiteSelfDualMass K).toReal =
      ∏ᶠ v : FinPlace K, (Place.fin v).dx.real (Place.fin v).subring := by
    change ENNReal.toRealHom (∏ᶠ v : FinPlace K, f v) = _
    exact map_finprod ENNReal.toRealHom hf
  have hsq : (finiteSelfDualMass K).toReal ^ 2 = |(discr K : ℝ)|⁻¹ :=
    congrArg (fun m : ℝ => m ^ 2) hprod |>.trans
      (finiteLocalSelfDualProduct_square_eq_inv_discriminant K)
  have hR : 0 < Real.sqrt |(discr K : ℝ)| :=
    Real.sqrt_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))
  have hm : (finiteSelfDualMass K).toReal = (Real.sqrt |(discr K : ℝ)|)⁻¹ := by
    apply (sq_eq_sq₀ ENNReal.toReal_nonneg (inv_nonneg.mpr hR.le)).1
    rw [inv_pow, Real.sq_sqrt (abs_nonneg _), hsq]
  have hmass := (ENNReal.ofReal_toReal (finiteSelfDualMass_pos_finite K).2.ne).symm.trans
    (congrArg ENNReal.ofReal hm)
  rw [hmass, discriminantSqrt_coeENNReal, ← ENNReal.ofReal_mul (inv_nonneg.mpr hR.le),
    inv_mul_cancel₀ hR.ne', ENNReal.ofReal_one]

/-- Dividing out the finite unit-ball volumes replaces the self-dual
covolume one by the square root of the absolute number-field discriminant. -/
theorem integralNormalized_volume_fundamentalDomain {s : Set (Adele K)}
    (hs : IsAddFundamentalDomain (principal K) s (dx K)) :
    ((finiteSelfDualMass K)⁻¹ • dx K) s = (NNReal.sqrt ‖discr K‖₊ : ℝ≥0∞) := by
  have h := congrArg (fun v : ℝ≥0∞ => (finiteSelfDualMass K)⁻¹ * v)
    (finiteSelfDualMass_mul_discriminant_sqrt K)
  have hfin := finiteSelfDualMass_pos_finite K
  simp only [← mul_assoc, ENNReal.inv_mul_cancel hfin.1.ne' hfin.2.ne, one_mul, mul_one] at h
  rw [Measure.smul_apply, smul_eq_mul, adele_dx_domain_eq_one hs, mul_one]
  exact h.symm

/-- The archimedean measure remains self-dual and finite Haar is normalized
to unit mass on the completed integer ring. -/
def integralNormalizedLocalHaar (v : Place K) : Measure v.Completion :=
  match v with
  | .inf w => (Place.inf w).dx
  | .fin z => unitAdditiveHaar z

instance (v : Place K) : (integralNormalizedLocalHaar v).IsAddHaarMeasure := by
  cases v <;> dsimp [integralNormalizedLocalHaar] <;> infer_instance

private def finiteUnitScale (v : Place K) : ℝ≥0∞ :=
  match v with
  | .inf _ => 1
  | .fin z => ((Place.fin z).dx (Place.fin z).subring)⁻¹

private theorem integralNormalizedLocalHaar_eq (v : Place K) :
    integralNormalizedLocalHaar v = finiteUnitScale v • v.dx := by
  cases v <;> simp [integralNormalizedLocalHaar, finiteUnitScale, unitAdditiveHaar]

private theorem eventually_finiteUnitScale_eq_one (K : Type*) [Field K] [NumberField K] :
    ∀ᶠ v : Place K in cofinite, finiteUnitScale v = 1 := by
  filter_upwards [Place.eventually_dx_subring (K := K)] with v hv
  cases v <;> simp [finiteUnitScale, hv]

private theorem finprod_finiteUnitScale (K : Type*) [Field K] [NumberField K] :
    (∏ᶠ v : Place K, finiteUnitScale v) = (finiteSelfDualMass K)⁻¹ := by
  rw [Place.finprod_split (eventually_cofinite.mp (eventually_finiteUnitScale_eq_one K))]
  simp only [finiteUnitScale, Finset.prod_const_one, one_mul]
  let m (z : FinPlace K) := (Place.fin z).dx (Place.fin z).subring
  have he : ∀ᶠ z : FinPlace K in cofinite, m z = 1 :=
    Place.eventually_iff_fin.mp (Place.eventually_dx_subring (K := K))
  have hm : Function.HasFiniteMulSupport m := eventually_cofinite.mp he
  have hmi : Function.HasFiniteMulSupport (fun z ↦ (m z)⁻¹) :=
    eventually_cofinite.mp (he.mono fun z hz ↦ by
      change (m z)⁻¹ = 1
      rw [hz, inv_one])
  have hmul : (∏ᶠ z : FinPlace K, (m z)⁻¹) * finiteSelfDualMass K = 1 := by
    change (∏ᶠ z : FinPlace K, (m z)⁻¹) * (∏ᶠ z : FinPlace K, m z) = 1
    rw [← finprod_mul_distrib hmi hm]
    calc
      _ = ∏ᶠ _ : FinPlace K, (1 : ℝ≥0∞) := finprod_congr fun z ↦
        ENNReal.inv_mul_cancel (finitePlace_dx_integers_ne_zero z) (finitePlace_dx_integers_ne_top z)
      _ = 1 := finprod_one
  let M := finiteSelfDualMass K
  have h := congrArg (fun a : ℝ≥0∞ ↦ a * M⁻¹) hmul
  have hM := finiteSelfDualMass_pos_finite K
  rwa [mul_assoc, ENNReal.mul_inv_cancel hM.1.ne' hM.2.ne, mul_one, one_mul] at h

/-- Additive Haar on the adeles with the true product of integer-normalized
finite measures and the unchanged self-dual infinite ones. -/
def integralNormalizedHaar (K : Type*) [Field K] [NumberField K] : Measure (Adele K) :=
  (finiteSelfDualMass K)⁻¹ • dx K

instance (K : Type*) [Field K] [NumberField K] : (integralNormalizedHaar K).IsAddHaarMeasure := by
  have h := finiteSelfDualMass_pos_finite K
  exact Measure.IsAddHaarMeasure.smul _ ((ENNReal.inv_pos.mpr h.2.ne).ne')
    (ENNReal.inv_ne_top.mpr h.1.ne')

/-- The global normalization is the genuine product normalization on the
restricted-product adeles, not merely an agreement of quotient volumes. -/
theorem integralNormalizedHaar_projective (K : Type*) [Field K] [NumberField K] :
    RProd.Projective (integralNormalizedHaar K) integralNormalizedLocalHaar where
  slice := (projective K).slice
  eventually := by
    filter_upwards [(projective K).eventually,
      RProd.eventually_outside (eventually_finiteUnitScale_eq_one K)] with S hS hU
    let A (v : Place K) : Set v.Completion := v.subring
    have hsc : (finiteSelfDualMass K)⁻¹ = ∏ i : S, finiteUnitScale (i : Place K) := by
      rw [← finprod_finiteUnitScale K, Finset.prod_coe_sort]
      exact finprod_eq_prod_of_mulSupport_subset _ fun i hi ↦ by
        by_contra h
        exact hi (hU i h)
    refine ⟨hS.measurable, ?_⟩
    change Measure.map (RProd.block S (A := A)) ((integralNormalizedHaar K).restrict (RProd.slice S)) = _
    rw [integralNormalizedHaar, Measure.restrict_smul, Measure.map_smul _ hS.measurable.aemeasurable,
      hS.map_eq, hsc]
    symm
    refine Measure.pi_eq (μ := fun i : S ↦ integralNormalizedLocalHaar (i : Place K)) fun s _ ↦ ?_
    rw [Measure.smul_apply, smul_eq_mul, Measure.pi_pi, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [integralNormalizedLocalHaar_eq, Measure.smul_apply, smul_eq_mul]

open scoped Uniformity

/-- The native additive adeles are Polish, using the complete locally compact group uniformity. -/
theorem polishSpace (K : Type*) [Field K] [NumberField K] : PolishSpace (Adele K) := by
  let _ : UniformSpace (Adele K) := IsTopologicalAddGroup.rightUniformSpace (Adele K)
  let _ : IsUniformAddGroup (Adele K) := isUniformAddGroup_of_addCommGroup
  let _ : CompleteSpace (Adele K) :=
    IsRightUniformAddGroup.completeSpace_of_weaklyLocallyCompactSpace (Adele K)
  let _ : (𝓤 (Adele K)).IsCountablyGenerated := by
    rw [IsRightUniformAddGroup.uniformity_eq]
    infer_instance
  let _ : IsCompletelyMetrizableSpace (Adele K) := inferInstance
  exact PolishSpace.mk

private theorem fundamentalDomain_op {μ : Measure (Adele K)} {s : Set (Adele K)}
    (hs : IsAddFundamentalDomain (principal K) s μ) :
    IsAddFundamentalDomain (principal K).op s μ :=
  hs.preimage_of_equiv (QuasiMeasurePreserving.id μ) (AddSubgroup.equivOp _).bijective
    (fun g x ↦ add_comm x g.val)

private theorem fundamentalDomain_of_ac {μ ν : Measure (Adele K)} {s : Set (Adele K)}
    (hs : IsAddFundamentalDomain (principal K) s μ) (h : ν ≪ μ) :
    IsAddFundamentalDomain (principal K) s ν :=
  ⟨hs.nullMeasurableSet.mono_ac h, h.ae_le hs.ae_covers, hs.pairwise_aedisjoint_of_ac h⟩

/-- Probability Haar on the native compact additive quotient by the principal
adeles. The compatibility theorem identifies it with the self-dual quotient measure. -/
def selfDualQuotientHaar (K : Type*) [Field K] [NumberField K] :
    Measure (Adele K ⧸ principal K) := by
  letI : PolishSpace (Adele K) := polishSpace K
  letI : CompactSpace (Adele K ⧸ principal K) := compact_quotient K
  exact Measure.addHaarMeasure ⊤

@[simp]
theorem selfDualQuotientHaar_univ (K : Type*) [Field K] [NumberField K] :
    selfDualQuotientHaar K univ = 1 := by
  let _ : PolishSpace (Adele K) := polishSpace K
  let _ : CompactSpace (Adele K ⧸ principal K) := compact_quotient K
  change Measure.addHaarMeasure (⊤ : PositiveCompacts (Adele K ⧸ principal K)) univ = 1
  rw [← PositiveCompacts.coe_top, Measure.addHaarMeasure_self]

instance selfDualQuotientHaar_isAddHaar (K : Type*) [Field K] [NumberField K] :
    (selfDualQuotientHaar K).IsAddHaarMeasure := by
  let _ : PolishSpace (Adele K) := polishSpace K
  let _ : CompactSpace (Adele K ⧸ principal K) := compact_quotient K
  unfold selfDualQuotientHaar
  infer_instance

instance selfDualQuotientHaar_isProbability (K : Type*) [Field K] [NumberField K] :
    IsProbabilityMeasure (selfDualQuotientHaar K) :=
  ⟨selfDualQuotientHaar_univ K⟩

/-- The actual probability Haar on the additive quotient is induced by the
self-dual measure using counting measure on the principal subgroup. -/
theorem selfDualQuotientHaar_quotientMeasure (K : Type*) [Field K] [NumberField K] :
    AddQuotientMeasureEqMeasurePreimage (dx K) (selfDualQuotientHaar K) := by
  let _ : PolishSpace (Adele K) := polishSpace K
  obtain ⟨s, hs, _⟩ := exists_domain K
  have hsop := fundamentalDomain_op hs
  let _ := hsop.hasAddFundamentalDomain (dx K)
  apply leftInvariantIsAddQuotientMeasureEqMeasurePreimage (Γ := principal K)
  rw [hsop.covolume_eq_volume, selfDualQuotientHaar_univ]
  exact adele_dx_domain_eq_one hs

/-- Dividing an arbitrary additive adelic Haar and its
counting-normalized quotient by the quotient total mass recovers the
two canonical self-dual normalizations, as equalities of measures. -/
theorem inverseCovolume_smul_eq_selfDual (μ : Measure (Adele K)) [μ.IsAddHaarMeasure]
    (ν : Measure (Adele K ⧸ principal K)) [AddQuotientMeasureEqMeasurePreimage μ ν] :
    (ν univ)⁻¹ • μ = dx K ∧ (ν univ)⁻¹ • ν = selfDualQuotientHaar K := by
  let c : NNReal := Measure.addHaarScalarFactor μ (dx K)
  have hμ : μ = (c : ℝ≥0∞) • dx K := Measure.isAddLeftInvariant_eq_smul μ (dx K)
  have hμac : μ ≪ dx K := by
    rw [hμ]
    exact Measure.smul_absolutelyContinuous
  have hc : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr
    (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ (dx K)).ne'
  obtain ⟨s, hs, _⟩ := exists_domain K
  let q : Adele K → Adele K ⧸ principal K := QuotientAddGroup.mk
  have hq : Measurable q := QuotientAddGroup.measurable_coe
  have hv : ν = Measure.map q (μ.restrict s) :=
    (fundamentalDomain_op (fundamentalDomain_of_ac hs hμac)).addProjection_respects_measure ν
  let _ := selfDualQuotientHaar_quotientMeasure K
  have hsd : selfDualQuotientHaar K = Measure.map q ((dx K).restrict s) :=
    (fundamentalDomain_op hs).addProjection_respects_measure (selfDualQuotientHaar K)
  have hν : ν = (c : ℝ≥0∞) • selfDualQuotientHaar K := by
    rw [hv, hμ, hsd, Measure.restrict_smul, Measure.map_smul _ hq.aemeasurable]
  have hcovol : ν univ = (c : ℝ≥0∞) := by
    rw [hν, Measure.smul_apply, smul_eq_mul, selfDualQuotientHaar_univ, mul_one]
  constructor
  · rw [hcovol, hμ, smul_smul, ENNReal.inv_mul_cancel hc ENNReal.coe_ne_top, one_smul]
  · rw [hcovol, hν, smul_smul, ENNReal.inv_mul_cancel hc ENNReal.coe_ne_top, one_smul]

/-- Quotient Haar induced by the restricted product with unit finite integer-ring mass. -/
def integralNormalizedQuotientHaar (K : Type*) [Field K] [NumberField K] :
    Measure (Adele K ⧸ principal K) :=
  (finiteSelfDualMass K)⁻¹ • selfDualQuotientHaar K

@[simp]
theorem integralNormalizedQuotientHaar_univ (K : Type*) [Field K] [NumberField K] :
    integralNormalizedQuotientHaar K univ = (NNReal.sqrt ‖discr K‖₊ : ℝ≥0∞) := by
  obtain ⟨s, hs, _⟩ := exists_domain K
  rw [integralNormalizedQuotientHaar, Measure.smul_apply, smul_eq_mul, selfDualQuotientHaar_univ,
    mul_one]
  simpa only [Measure.smul_apply, smul_eq_mul, adele_dx_domain_eq_one hs, mul_one]
    using integralNormalized_volume_fundamentalDomain hs

instance integralNormalizedQuotientHaar_isAddHaar (K : Type*) [Field K] [NumberField K] :
    (integralNormalizedQuotientHaar K).IsAddHaarMeasure := by
  let _ : PolishSpace (Adele K) := polishSpace K
  have h := finiteSelfDualMass_pos_finite K
  exact Measure.IsAddHaarMeasure.smul _ ((ENNReal.inv_pos.mpr h.2.ne).ne')
    (ENNReal.inv_ne_top.mpr h.1.ne')

/-- The unit-normalized quotient measure is exactly the counting-normalized
quotient of the restricted product, rather than a Haar with accidentally
matching total mass. -/
theorem integralNormalizedQuotientHaar_quotientMeasure (K : Type*) [Field K] [NumberField K] :
    AddQuotientMeasureEqMeasurePreimage (integralNormalizedHaar K)
      (integralNormalizedQuotientHaar K) := by
  let _ : PolishSpace (Adele K) := polishSpace K
  let _ : IsFiniteMeasure (integralNormalizedQuotientHaar K) :=
    ⟨by rw [integralNormalizedQuotientHaar_univ]; exact ENNReal.coe_lt_top⟩
  obtain ⟨s, hs, _⟩ := exists_domain K
  have hac : integralNormalizedHaar K ≪ dx K := Measure.smul_absolutelyContinuous
  have hsop := fundamentalDomain_op (fundamentalDomain_of_ac hs hac)
  let _ := hsop.hasAddFundamentalDomain (integralNormalizedHaar K)
  apply leftInvariantIsAddQuotientMeasureEqMeasurePreimage (Γ := principal K)
  rw [hsop.covolume_eq_volume, integralNormalizedQuotientHaar_univ]
  exact integralNormalized_volume_fundamentalDomain hs



example : integralNormalizedQuotientHaar ℚ univ = 1 := by
  rw [integralNormalizedQuotientHaar_univ, Rat.numberField_discr]
  norm_num

end Adele

end TruthMines.Core.NumberTheory.Arith
