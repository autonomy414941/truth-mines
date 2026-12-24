/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.QuotientHeight

/-! # Height-moment inputs to the actual Petersson integral -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory NumberField
open scoped InnerProductSpace ComplexConjugate
open TruthMines.Core.MeasureTheory.DiscreteQuotient TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.NumberTheory.Automorphic
namespace TruthMines.Core.NumberTheory.Automorphic.Global
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

/-- Square moments of functions on the existing automorphic norm-one quotient with all specified
height-square moments. This is additional analytic data, not a property inferred from L². -/
def HasQuotientHeightMoments (μ : Measure (normOneGL n K))
    (φ : AdelicGL n K → ℂ) : Prop :=
  ∀ N : ℕ, IntegrableOn (fun g : normOneGL n K => ‖φ g.val‖ ^ 2 * (quotientGLHeight g.val)^N)
    (exactDomain (rationalNormOneGL n K).range) μ

/-- If a square-integrable cusp form is supported in a compact part of the quotient,
all height moments follow. In particular on a compact quotient they are automatic for
*all* square-integrable cusp forms, not an extra input assumption. -/
theorem hasQuotientHeightMoments_of_compactSupport (μ : Measure (normOneGL n K))
    [μ.IsHaarMeasure] (f : squareIntegrableCusp μ)
    {S : Set (normOneAutomorphicQuotient n K)} (hS : IsCompact S)
    (hsupp : ∀ g : normOneGL n K, f.val.val g.val ≠ 0 →
      inverseCoset (rationalNormOneGL n K).range g ∈ S) :
    HasQuotientHeightMoments μ f.val.val := by
  let H := (rationalNormOneGL n K).range
  let F := fun q => ‖descentCusp f.val q‖ ^ 2
  have hmF : Measurable F := (continuous_descentCusp f.val).norm.measurable.pow_const 2
  have hiF : Integrable F (normOneAutomorphicMeasure n μ) := f.property.norm.integrable_sq
  change Integrable F ((μ.restrict (exactDomain H)).map (inverseCoset H)) at hiF
  have hup := (integrable_map_measure hmF.aestronglyMeasurable (measurable_inverseCoset H).aemeasurable).mp hiF
  have hI : IntegrableOn (fun g : normOneGL n K => ‖f.val.val g.val‖^2) (exactDomain H) μ := by
    simpa only [IntegrableOn, F, Function.comp_def, H, descentCusp_inverseCoset] using hup
  obtain ⟨C,hC,hb⟩ := quotientGLHeight_bounded_on_compact hS
  intro N
  have hm := ((f.val.property.continuous.comp continuous_subtype_val).norm.measurable.pow_const 2).mul
    ((measurable_quotientGLHeight_normOne (n := n) (K := K)).pow_const N)
  apply (hI.mul_const (C ^ N)).mono_nonneg hm.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun g => mul_nonneg (sq_nonneg _) (pow_nonneg (quotientGLHeight_pos g.val).le N)
  · apply Filter.Eventually.of_forall
    intro g
    by_cases hz : f.val.val g.val = 0
    · simp [hz]
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (quotientGLHeight_pos _).le (hb g (hsupp g hz)) N) (sq_nonneg _)

/-- Pointwise rapid decrease together with ordinary absolute integrability suffices
for every weighted square moment. The estimate is on the intrinsic quotient height. -/
theorem hasQuotientHeightMoments_of_pointwise_decay
    (μ : Measure (normOneGL n K)) (φ : AdelicGL n K → ℂ)
    (hc : Continuous (fun g : normOneGL n K => φ g.val))
    (hL1 : IntegrableOn (fun g : normOneGL n K => φ g.val)
      (exactDomain (rationalNormOneGL n K).range) μ)
    (hrapid : ∀ N : ℕ, ∃ C : ℝ, ∀ g : normOneGL n K,
      ‖φ g.val‖ * (quotientGLHeight g.val)^N ≤ C) :
    HasQuotientHeightMoments μ φ := by
  intro N
  obtain ⟨C,hC⟩ := hrapid N
  have hm := (hc.norm.measurable.pow_const 2).mul
    ((measurable_quotientGLHeight_normOne (n := n) (K := K)).pow_const N)
  apply (hL1.norm.mul_const C).mono_nonneg hm.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun g => mul_nonneg (sq_nonneg _) (pow_nonneg (quotientGLHeight_pos g.val).le N)
  · refine Filter.Eventually.of_forall fun g => ?_
    change ‖φ g.val‖ ^ 2 * (quotientGLHeight g.val) ^ N ≤ ‖φ g.val‖ * C
    simpa only [sq, mul_assoc] using mul_le_mul_of_nonneg_left (hC g) (norm_nonneg (φ g.val))

/-- The integral argument needs continuity only on norm one and rational left invariance.
Genuine cuspidal inputs can be injected without postulating any pairing identity. -/
structure GlobalRapidInput (μ : Measure (normOneGL n K)) where
  toFun : AdelicGL n K → ℂ
  continuous_on_norm_one : Continuous (fun g : normOneGL n K => toFun g.val)
  automorphic_left : ∀ (γ : Matrix.GeneralLinearGroup (Fin n) K) (g : AdelicGL n K),
    toFun (rationalGL n K γ * g) = toFun g
  height_moments : HasQuotientHeightMoments μ toFun

/-- Inject a true Petersson cusp form with its height moments into the pairing integral. -/
def GlobalRapidInput.ofCusp (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure]
    (φ : squareIntegrableCusp μ)
    (hm : HasQuotientHeightMoments μ φ.val.val) : GlobalRapidInput μ where
  toFun := φ.val.val
  continuous_on_norm_one := φ.val.property.continuous.comp continuous_subtype_val
  automorphic_left := φ.val.property.left_invariant
  height_moments := hm

/-- A pointwise rapidly decreasing, absolutely integrable genuine cusp form is
valid input at every spectral parameter, without providing weighted moments. -/
def GlobalRapidInput.ofPointwiseRapidCusp (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure]
    (f : squareIntegrableCusp μ)
    (hL1 : IntegrableOn (fun g : normOneGL n K => f.val.val g.val)
      (exactDomain (rationalNormOneGL n K).range) μ)
    (hdecay : ∀ N : ℕ, ∃ C : ℝ, ∀ g : normOneGL n K,
      ‖f.val.val g.val‖ * (quotientGLHeight g.val)^N ≤ C) : GlobalRapidInput μ :=
  ofCusp μ f (hasQuotientHeightMoments_of_pointwise_decay μ f.val.val
    (f.val.property.continuous.comp continuous_subtype_val) hL1 hdecay)

/-- On a compact genuine quotient no quantitative decay data is necessary. -/
def GlobalRapidInput.ofCompactQuotientCusp (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure]
    [CompactSpace (normOneAutomorphicQuotient n K)] (f : squareIntegrableCusp μ) :
    GlobalRapidInput μ :=
  ofCusp μ f (hasQuotientHeightMoments_of_compactSupport μ f (S := Set.univ) isCompact_univ
    (fun _ _ => Set.mem_univ _))

end TruthMines.Core.NumberTheory.Automorphic.Global
