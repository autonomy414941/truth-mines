/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.CentralQuotient
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.QuotientHeight

/-! # Height-moment inputs to the actual Petersson integral -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory NumberField Set
open scoped InnerProductSpace ComplexConjugate
open TruthMines.Core.MeasureTheory.DiscreteQuotient TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Arith
namespace TruthMines.Core.NumberTheory.Automorphic.Global
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

/-- Square moments of functions on the existing automorphic norm-one quotient with all specified
height-square moments. This is additional analytic data, not a property inferred from L². -/
def HasQuotientHeightMoments (μ : Measure (normOneGL n K))
    (φ : AdelicGL n K → ℂ) : Prop :=
  ∀ N : ℕ, IntegrableOn (fun g : normOneGL n K => ‖φ g.val‖ ^ 2 * (quotientGLHeight g.val)^N)
    (exactDomain (rationalNormOneGL n K).range) μ

/-- A square-integrable continuous function on the quotient supported on a compact set
has all intrinsic height moments. Its automorphic lift need not be cuspidal. -/
theorem hasQuotientHeightMoments_of_supportedLift (μ : Measure (normOneGL n K))
    (φ : AdelicGL n K → ℂ) (hφ : Continuous (fun g : normOneGL n K => φ g.val))
    (F : normOneAutomorphicQuotient n K → ℂ) (hF : Continuous F)
    (hrep : ∀ g : normOneGL n K, F (inverseCoset (rationalNormOneGL n K).range g) = φ g.val)
    (hL : Integrable (fun q => ‖F q‖ ^ 2) (normOneAutomorphicMeasure n μ))
    {S : Set (normOneAutomorphicQuotient n K)} (hS : IsCompact S)
    (hsupp : ∀ g : normOneGL n K, φ g.val ≠ 0 → inverseCoset (rationalNormOneGL n K).range g ∈ S) :
    HasQuotientHeightMoments μ φ := by
  let H := (rationalNormOneGL n K).range
  have hmF := hF.norm.measurable.pow_const 2
  change Integrable _ ((μ.restrict (exactDomain H)).map (inverseCoset H)) at hL
  have hup := (integrable_map_measure hmF.aestronglyMeasurable (measurable_inverseCoset H).aemeasurable).mp hL
  have hI : IntegrableOn (fun g : normOneGL n K => ‖φ g.val‖^2) (exactDomain H) μ := by
    simpa only [IntegrableOn,Function.comp_def,H,hrep] using hup
  obtain ⟨C,_,hb⟩ := quotientGLHeight_bounded_on_compact hS
  intro N
  have hm := (hφ.norm.measurable.pow_const 2).mul
    ((measurable_quotientGLHeight_normOne (n := n) (K := K)).pow_const N)
  apply (hI.mul_const (C^N)).mono_nonneg hm.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun g => mul_nonneg (sq_nonneg _) (pow_nonneg (quotientGLHeight_pos g.val).le N)
  · apply Filter.Eventually.of_forall
    intro g
    by_cases hz : φ g.val = 0
    · simp [hz]
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (quotientGLHeight_pos _).le
        (hb g (hsupp g hz)) N) (sq_nonneg _)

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

/-- In rank one, compactness of the norm-one idele class quotient makes
all height moments automatic for every square-integrable cuspidal input. -/
def GlobalRapidInput.ofRankOneCusp (μ : Measure (normOneGL 1 K)) [μ.IsHaarMeasure]
    (f : squareIntegrableCusp μ) :
    GlobalRapidInput μ :=
  ofCusp μ f (hasQuotientHeightMoments_of_supportedLift μ f.val.val
    (f.val.property.continuous.comp continuous_subtype_val) (descentCusp f.val)
    (continuous_descentCusp f.val) (descentCusp_inverseCoset f.val)
    f.property.norm.integrable_sq (S := Set.univ) isCompact_univ (fun _ _ => Set.mem_univ _))

/-- Lift a genuine continuous compactly supported quotient test to an automorphic
input with all moments, without reduction theory or a finite total volume assumption. -/
def GlobalRapidInput.ofQuotientTest (hn : 0 < n) (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure]
    (F : C(normOneAutomorphicQuotient n K, ℂ)) (hK : HasCompactSupport F) : GlobalRapidInput μ := by
  let H := (rationalNormOneGL n K).range
  let φ : AdelicGL n K → ℂ := fun g => F (inverseCoset H (normOneProjection hn g))
  have hp (g : normOneGL n K) : F (inverseCoset H g) = φ g.val := by
    dsimp only [φ]
    rw [normOneProjection_normOne]
  have hc : Continuous (fun g : normOneGL n K => φ g.val) := by
    simpa only [← hp, Function.comp_def] using F.continuous.comp (continuous_inverseCoset H)
  refine ⟨φ,hc,?_,?_⟩
  · intro γ g
    let u := rationalNormOneGL n K γ
    have hu : normOneProjection hn (rationalGL n K γ) = u := normOneProjection_normOne hn u
    dsimp only [φ]
    rw [map_mul,hu,inverseCoset_subgroup_mul H ⟨u,γ,rfl⟩]
  · have h2 : HasCompactSupport (fun x : normOneAutomorphicQuotient n K => ‖F x‖ ^ 2) :=
      HasCompactSupport.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) hK (by simp)
    have hI : Integrable (fun x : normOneAutomorphicQuotient n K => ‖F x‖ ^ 2)
        (normOneAutomorphicMeasure n μ) := (F.continuous.norm.pow 2).integrable_of_hasCompactSupport h2
    apply hasQuotientHeightMoments_of_supportedLift μ φ hc F F.continuous hp hI hK
    intro g hg
    exact subset_tsupport _ (by simpa only [Function.mem_support,hp] using hg)

@[simp] theorem GlobalRapidInput.ofQuotientTest_apply (hn : 0 < n)
    (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure]
    (F : C(normOneAutomorphicQuotient n K, ℂ)) (hK : HasCompactSupport F) (g : normOneGL n K) :
    (GlobalRapidInput.ofQuotientTest hn μ F hK).toFun g.val =
      F (inverseCoset (rationalNormOneGL n K).range g) := by
  change F (inverseCoset _ (normOneProjection hn g.val)) = _
  rw [normOneProjection_normOne]

end TruthMines.Core.NumberTheory.Automorphic.Global
