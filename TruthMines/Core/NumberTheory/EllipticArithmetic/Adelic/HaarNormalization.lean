module

public import TruthMines.Core.NumberTheory.Arith.Thesis.AdditiveHaarChoice
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic.ProductGauge

/-!
# Additive covolume normalization of elliptic Tamagawa measure

Conrad, *Néron models, Tamagawa factors, and Tate-Shafarevich*, equation (6.2)
in dimension one. Specialize the genuine additive quotient Haar measure to
the measure whose finite local factors give their integer rings unit mass.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory MeasureTheory.Measure NumberField TopologicalSpace WeierstrassCurve
open scoped Classical ENNReal BigOperators RestrictedProduct

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic

open TruthMines.Core.NumberTheory.Arith

variable {K : Type*} [Field K] [NumberField K]

/-- The discriminant normalization of the elliptic Tamagawa measure is the
same scalar as the finite self-dual integral mass in Tate's additive adeles. -/
theorem adelicDiscriminantFactor_eq_finiteSelfDualMass (K : Type*) [Field K] [NumberField K] :
    adelicDiscriminantFactor K = Adele.finiteSelfDualMass K := by
  have h := Adele.finiteSelfDualMass_mul_discriminant_sqrt K
  have hD :
      (NNReal.sqrt ‖discr K‖₊ : ℝ≥0∞) = ENNReal.ofReal (Real.sqrt |(discr K : ℝ)|) := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_sqrt]
    exact congrArg (ENNReal.ofReal ∘ Real.sqrt) (Int.norm_eq_abs (discr K))
  rw [hD] at h
  have hs : ENNReal.ofReal (Real.sqrt |(discr K : ℝ)|) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.sqrt_pos_of_pos (abs_pos.mpr
      (Int.cast_ne_zero.mpr (discr_ne_zero K))))).ne'
  let D := ENNReal.ofReal (Real.sqrt |(discr K : ℝ)|)
  have hDinv := congrArg (fun m : ℝ≥0∞ ↦ m * D⁻¹) h
  change (Adele.finiteSelfDualMass K * D) * D⁻¹ = 1 * D⁻¹ at hDinv
  rw [mul_assoc, ENNReal.mul_inv_cancel hs ENNReal.ofReal_ne_top, mul_one, one_mul] at hDinv
  exact hDinv.symm


/-- Conrad (6.2) in dimension one: divide the existing elliptic adelic raw
gauge by the total mass of the actual counting-normalized additive quotient. -/
theorem adelicTamagawaMeasure_eq_inverseCovolume_smul (W : WeierstrassCurve K) [W.IsElliptic] :
    adelicTamagawaMeasure W =
      ((Adele.integralNormalizedQuotientHaar K) univ)⁻¹ • adelicRawGauge W := by
  rw [adelicTamagawaMeasure, adelicDiscriminantFactor_eq_finiteSelfDualMass,
    Adele.integralNormalizedQuotientHaar, Measure.smul_apply, smul_eq_mul,
    Adele.selfDualQuotientHaar_univ, mul_one, inv_inv]

end TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Adele

variable {K : Type*} [Field K] [NumberField K]
variable (W : WeierstrassCurve K) [W.IsElliptic]
variable (σ : ∀ v : Place K, Measure v.Completion)
variable [∀ v : Place K, (σ v).IsAddHaarMeasure]

/-- The same invariant differential and Euler factor, now integrated with
the supplied local additive Haar instead of the standard one. -/
def localGaugeForAdditiveHaar (v : Place K) : Measure (NativeCompletionPoint W v) :=
  localAdditiveScale σ v • adelicLocalFactor W v

theorem localGaugeForAdditiveHaar_univ (v : Place K) :
    localGaugeForAdditiveHaar W σ v univ = localAdditiveScale σ v * adelicLocalMass W v := by
  rw [localGaugeForAdditiveHaar, Measure.smul_apply, smul_eq_mul, adelicLocalMass]

/-- The canonical probability of this compact Haar factor. -/
def localProbabilityForAdditiveHaar (v : Place K) : Measure (NativeCompletionPoint W v) :=
  (localGaugeForAdditiveHaar W σ v univ)⁻¹ • localGaugeForAdditiveHaar W σ v

theorem localProbabilityForAdditiveHaar_eq (v : Place K) :
    localProbabilityForAdditiveHaar W σ v = adelicLocalProbability W v := by
  have hc := localAdditiveScale_pos_finite σ v
  have hm := adelicLocalMass_pos_finite W v
  let c := localAdditiveScale σ v
  let m := adelicLocalMass W v
  have he : ((c * m)⁻¹ * c) * m = m⁻¹ * m := by
    rw [mul_assoc, ENNReal.inv_mul_cancel (mul_ne_zero hc.1.ne' hm.1.ne')
      (ENNReal.mul_ne_top hc.2.ne hm.2.ne), ENNReal.inv_mul_cancel hm.1.ne' hm.2.ne]
  have hs : (c * m)⁻¹ * c = m⁻¹ := by
    apply (ENNReal.mul_right_inj hm.1.ne' hm.2.ne).mp
    change m * ((c * m)⁻¹ * c) = m * m⁻¹
    simpa only [mul_comm m] using he
  rw [localProbabilityForAdditiveHaar, localGaugeForAdditiveHaar_univ, localGaugeForAdditiveHaar,
    adelicLocalProbability, smul_smul]
  exact congrArg (fun r : ℝ≥0∞ ↦ r • adelicLocalFactor W v) hs

instance (v : Place K) : IsProbabilityMeasure (localProbabilityForAdditiveHaar W σ v) := by
  rw [localProbabilityForAdditiveHaar_eq]
  infer_instance

/-- The product of the actual local gauges relative to the supplied Haar
family, formed from their totals and normalized compact probabilities. -/
def rawGaugeForAdditiveHaar : Measure (NativeAdelicPoint W) :=
  (∏ᶠ v : Place K, localGaugeForAdditiveHaar W σ v univ) •
    Measure.infinitePi (localProbabilityForAdditiveHaar W σ)

theorem rawGaugeForAdditiveHaar_eq (h : UnitAtAlmostAll σ) :
    rawGaugeForAdditiveHaar W σ = additiveFamilyScale σ • adelicRawGauge W := by
  have hp : localProbabilityForAdditiveHaar W σ = adelicLocalProbability W :=
    funext (localProbabilityForAdditiveHaar_eq W σ)
  unfold rawGaugeForAdditiveHaar
  simp_rw [localGaugeForAdditiveHaar_univ, hp]
  rw [finprod_mul_distrib (eventually_cofinite.mp (localAdditiveScale_eventually_one σ h))
    (adelicLocalMass_finiteSupport W), adelicRawGauge, ← smul_smul, additiveFamilyScale]

/-- Conrad (6.2) for the actual elliptic adelic point group: every compatible
choice of local additive Haar and counting-normalized quotient gives the
same measure on all Borel sets, not just the same total volume. -/
theorem adelicTamagawaMeasure_eq_of_additiveHaar_choice (h : UnitAtAlmostAll σ)
    (μ : Measure (Adele K)) [μ.IsAddHaarMeasure] (hμ : RProd.Projective μ σ)
    (ν : Measure (Adele K ⧸ principal K)) [AddQuotientMeasureEqMeasurePreimage μ ν] :
    (ν univ)⁻¹ • rawGaugeForAdditiveHaar W σ = adelicTamagawaMeasure W := by
  rw [rawGaugeForAdditiveHaar_eq W σ h, smul_smul,
    inverseCovolume_mul_familyScale σ h μ hμ ν,
    adelicTamagawaMeasure_eq_inverseCovolume_smul]

end TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic


namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic

open WeierstrassCurve
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Adele

variable {K : Type*} [Field K] [NumberField K]

/-- The proposed raw adelic gauge has the specified arbitrary-Haar local
measures on every finite cylinder, not just the correct total mass. -/
theorem rawGaugeForAdditiveHaar_box (W : WeierstrassCurve K) [W.IsElliptic]
    (σ : ∀ v : Place K, Measure v.Completion) [∀ v : Place K, (σ v).IsAddHaarMeasure]
    (h : UnitAtAlmostAll σ) (s : Finset (Place K))
    (t : ∀ v, Set (NativeCompletionPoint W v)) (ht : ∀ v ∈ s, MeasurableSet (t v)) :
    rawGaugeForAdditiveHaar W σ (Set.pi s t) =
      (∏ᶠ v ∈ (↑s : Set (Place K))ᶜ, localGaugeForAdditiveHaar W σ v univ) *
        ∏ v ∈ s, localGaugeForAdditiveHaar W σ v (t v) := by
  let a := localAdditiveScale σ
  let m := adelicLocalMass W
  have ha := eventually_cofinite.mp (localAdditiveScale_eventually_one σ h)
  have hm := adelicLocalMass_finiteSupport W
  have hs : (∏ᶠ v, a v) = (∏ v ∈ s, a v) * ∏ᶠ v ∈ (↑s : Set (Place K))ᶜ, a v := by
    rw [← finprod_mem_univ a, ← union_compl_self (↑s : Set (Place K)),
      finprod_mem_union' disjoint_compl_right (ha.inter_of_right _) (ha.inter_of_right _),
      finprod_mem_coe_finset]
  rw [rawGaugeForAdditiveHaar_eq W σ h, Measure.smul_apply, smul_eq_mul,
    adelicRawGauge_box W s t ht]
  simp only [localGaugeForAdditiveHaar, Measure.smul_apply, smul_eq_mul]
  change (∏ᶠ v, a v) *
      ((∏ᶠ v ∈ (↑s : Set (Place K))ᶜ, m v) * ∏ v ∈ s, adelicLocalFactor W v (t v)) =
    (∏ᶠ v ∈ (↑s : Set (Place K))ᶜ, a v * m v) *
      ∏ v ∈ s, a v * adelicLocalFactor W v (t v)
  rw [hs, finprod_mem_mul_distrib' (ha.inter_of_right _) (hm.inter_of_right _), Finset.prod_mul_distrib]
  ac_rfl

/-- Even before division by the quotient covolume, the actual product
gauge depends only on the ambient additive Haar, not a particular local
decomposition of it. -/
theorem rawGaugeForAdditiveHaar_eq_of_common_ambient (W : WeierstrassCurve K) [W.IsElliptic]
    (σ τ : ∀ v : Place K, Measure v.Completion)
    [∀ v : Place K, (σ v).IsAddHaarMeasure] [∀ v : Place K, (τ v).IsAddHaarMeasure]
    (hσ : UnitAtAlmostAll σ) (hτ : UnitAtAlmostAll τ)
    (μ : Measure (Adele K)) [μ.IsAddHaarMeasure]
    (hPσ : RProd.Projective μ σ) (hPτ : RProd.Projective μ τ) :
    rawGaugeForAdditiveHaar W σ = rawGaugeForAdditiveHaar W τ := by
  have hScale : additiveFamilyScale σ = additiveFamilyScale τ :=
    adelic_scalar_eq_of_smul_eq
      ((additiveHaar_eq_familyScale_smul σ hσ μ hPσ).symm.trans
        (additiveHaar_eq_familyScale_smul τ hτ μ hPτ))
  rw [rawGaugeForAdditiveHaar_eq W σ hσ, rawGaugeForAdditiveHaar_eq W τ hτ, hScale]

/-- Given any additive Haar on the adeles, a local decomposition and its
counting-compatible quotient realize the existing elliptic Tamagawa
measure; no scalar or choice of fundamental domain is supplied. -/
theorem exists_adelicTamagawaMeasure_eq_of_ambientHaar (W : WeierstrassCurve K) [W.IsElliptic]
    (μ : Measure (Adele K)) [μ.IsAddHaarMeasure] :
    ∃ (σ : ∀ v : Place K, Measure v.Completion) (hHaar : ∀ v : Place K, (σ v).IsAddHaarMeasure)
      (ν : Measure (Adele K ⧸ principal K)),
      (∀ v : FinPlace K, σ (.fin v) (Place.fin v).subring = 1) ∧
      RProd.Projective μ σ ∧ ν.IsAddHaarMeasure ∧ AddQuotientMeasureEqMeasurePreimage μ ν ∧
      (ν univ)⁻¹ • @rawGaugeForAdditiveHaar K _ _ W _ σ hHaar = adelicTamagawaMeasure W := by
  obtain ⟨σ, hHaar, hFin, hP⟩ := exists_localHaar_decomposition_of_additiveHaar μ
  let := hHaar
  have hU : UnitAtAlmostAll σ := Filter.Eventually.of_forall hFin
  obtain ⟨μ', ν, hμ', hP', hν, hQuot⟩ := exists_projectiveHaar_and_countingQuotient σ hU
  let := hμ'
  have hEq : μ' = μ := (additiveHaar_eq_familyScale_smul σ hU μ' hP').trans
    (additiveHaar_eq_familyScale_smul σ hU μ hP).symm
  let : AddQuotientMeasureEqMeasurePreimage μ ν := hEq ▸ hQuot
  exact ⟨σ, hHaar, ν, hFin, hP, hν, inferInstance,
    adelicTamagawaMeasure_eq_of_additiveHaar_choice W σ hU μ hP ν⟩

/-- The Tate self-dual family gives the Tamagawa measure directly: the
counting-compatible quotient of the additive adeles has mass one. -/
theorem rawGaugeForAdditiveHaar_selfDual (W : WeierstrassCurve K) [W.IsElliptic] :
    rawGaugeForAdditiveHaar W (fun v : Place K ↦ v.dx) = adelicTamagawaMeasure W := by
  have h : UnitAtAlmostAll (fun v : Place K ↦ v.dx) :=
    Place.eventually_iff_fin.mp (Place.eventually_dx_subring (K := K))
  let := selfDualQuotientHaar_quotientMeasure K
  simpa only [selfDualQuotientHaar_univ, inv_one, one_smul] using
    adelicTamagawaMeasure_eq_of_additiveHaar_choice W _ h (dx K) (projective K)
      (selfDualQuotientHaar K)

end TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic
