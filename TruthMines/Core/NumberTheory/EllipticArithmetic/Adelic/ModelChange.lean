module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic.DifferentialIdeal
import TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean.PeriodScaling

/-!
# Transport of the adelic Tamagawa measure under a change of equation

An admissible Weierstrass change induces a continuous additive equivalence
from the new equation to the original one at every completion. The native
local masses differ by the normalized modulus of the scaling coefficient.
At finite places one can use the same minimal equation on both sides; at
infinite places the squared division polynomial and the real or complex
Lebesgue Jacobian give the modulus. The number-field product formula then
cancels all these scalars. Uniqueness of compact additive Haar measure
identifies the actual local pushforwards. The resulting product is the
existing scalar change of differential, so its global mass and measure
are unchanged.

See Tate, *Algorithm for determining the type of a singular fiber in an
elliptic pencil*, §§2 and 5, and Conrad, *Néron models, Tamagawa factors,
and Tate-Shafarevich*, §6, equations (6.1) and (6.2).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
open WeierstrassCurve MeasureTheory Set
open scoped Classical ENNReal

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic

open TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean
open TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

private theorem realMass_change (W : WeierstrassCurve ℝ) [W.IsElliptic] (C : VariableChange ℝ) :
    (realGaugeMeasure (C • W) univ).toReal = |(C.u : ℝ)| * (realGaugeMeasure W univ).toReal := by
  have hInt (V : WeierstrassCurve ℝ) [V.IsElliptic] :
      (realGaugeMeasure V univ).toReal =
        ∫ x in {x : ℝ | 0 < V.Ψ₂Sq.eval x}, 2 / Real.sqrt (V.Ψ₂Sq.eval x) := by
    rw [realGaugeMeasure_univ, ENNReal.toReal_mul]
    norm_num only [ENNReal.toReal_ofNat]
    simp_rw [div_eq_mul_inv]
    rw [integral_const_mul]
    congr 1
    exact (integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun x ↦ inv_nonneg.mpr (Real.sqrt_nonneg (V.Ψ₂Sq.eval x)))
      V.Ψ₂Sq.continuous.sqrt.measurable.inv.aestronglyMeasurable).symm
  rw [hInt, hInt]
  exact realCompletedSquareIntegral_variableChange W C

private theorem complexMass_change (W : WeierstrassCurve ℂ) [W.IsElliptic] (C : VariableChange ℂ) :
    (complexGaugeMeasure (C • W) univ).toReal =
      ‖(C.u : ℂ)‖ ^ 2 * (complexGaugeMeasure W univ).toReal := by
  have hInt (V : WeierstrassCurve ℂ) [V.IsElliptic] :
      (complexGaugeMeasure V univ).toReal = ∫ x : ℂ, 4 / ‖V.Ψ₂Sq.eval x‖ := by
    rw [complexGaugeMeasure_univ_toReal]
    simp_rw [div_eq_mul_inv]
    rw [integral_const_mul]
  rw [hInt, hInt]
  exact complexCompletedSquareIntegral_variableChange W C

section ModelVolume

open NumberField
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local

variable {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]

private theorem infiniteMass_change (A : VariableChange K) (w : InfinitePlace K) :
    infiniteLocalGauge (A • W) w univ =
      differentialModulus A.u (.inf w) * infiniteLocalGauge W w univ := by
  by_cases hr : w.IsReal
  · let φ := w.embedding_of_isReal hr
    let C := A.map φ
    have h (Z : WeierstrassCurve K) [Z.IsElliptic] :
        infiniteLocalGauge Z w univ = realGaugeMeasure (Z.map φ) univ := by
      unfold infiniteLocalGauge
      rw [dite_eq_left hr, realInfiniteGauge_univ Z w hr]
      rfl
    have heq (U U' : WeierstrassCurve ℝ) [U.IsElliptic] [U'.IsElliptic]
        (hU : U = U') : realGaugeMeasure U univ = realGaugeMeasure U' univ := by
      subst U'
      rfl
    rw [h, h, heq ((A • W).map φ) (C • W.map φ) (W.map_variableChange A φ).symm]
    change realGaugeMeasure (C • W.map φ) univ =
      differentialModulus A.u (.inf w) * realGaugeMeasure (W.map φ) univ
    have hn := (realGaugeMeasure_finite (C • W.map φ)).ne
    rw [← ENNReal.ofReal_toReal hn, realMass_change, ENNReal.ofReal_mul (abs_nonneg _),
      ENNReal.ofReal_toReal (realGaugeMeasure_finite (W.map φ)).ne]
    have hu : |(C.u : ℝ)| = w (A.u : K) := by
      change |(w.embedding_of_isReal hr) (A.u : K)| = _
      rw [← Real.norm_eq_abs, InfinitePlace.norm_embedding_of_isReal hr]
    rw [hu, differentialModulus, Place.abv_inf, Place.deg_inf, hr.mult_eq_one, pow_one]
    rfl
  · have hc := InfinitePlace.not_isReal_iff_isComplex.mp hr
    let φ := w.embedding
    let C := A.map φ
    have h (Z : WeierstrassCurve K) [Z.IsElliptic] :
        infiniteLocalGauge Z w univ = complexGaugeMeasure (Z.map φ) univ := by
      unfold infiniteLocalGauge
      rw [dite_eq_right hr, complexInfiniteGauge_univ Z w hc]
      rfl
    have heq (U U' : WeierstrassCurve ℂ) [U.IsElliptic] [U'.IsElliptic]
        (hU : U = U') : complexGaugeMeasure U univ = complexGaugeMeasure U' univ := by
      subst U'
      rfl
    rw [h, h, heq ((A • W).map φ) (C • W.map φ) (W.map_variableChange A φ).symm]
    change complexGaugeMeasure (C • W.map φ) univ =
      differentialModulus A.u (.inf w) * complexGaugeMeasure (W.map φ) univ
    have hn := (complexGaugeMeasure_pos_finite (C • W.map φ)).2.ne
    rw [← ENNReal.ofReal_toReal hn, complexMass_change, ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.ofReal_toReal (complexGaugeMeasure_pos_finite (W.map φ)).2.ne]
    have hu : ‖(C.u : ℂ)‖ = w (A.u : K) := InfinitePlace.norm_embedding_eq w _
    rw [hu, differentialModulus, Place.abv_inf, Place.deg_inf, hc.mult_eq_two]
    rfl

private theorem localMass_change (A : VariableChange K) (v : Place K) :
    adelicLocalMass (A • W) v = differentialModulus A.u v * adelicLocalMass W v := by
  cases v with
  | inf w => exact infiniteMass_change W A w
  | fin z =>
    change finiteGaugeAt (A • W) z univ =
      differentialModulus A.u (.fin z) * finiteGaugeAt W z univ
    rw [finiteGaugeAt_univ_eq_index_mul_scale, finiteGaugeAt_univ_eq_index_mul_scale,
      finiteGaugeIndex_variableChange W A, finiteGaugeScale_variableChange W A]
    ac_rfl

open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction
open scoped TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic

/-- Coordinate transport as a continuous additive equivalence of genuine local elliptic points. -/
def pointCoordinateChange
    {F : Type*} [NormedField F] (V Z : WeierstrassCurve F) [V.IsElliptic] [Z.IsElliptic]
    (A : VariableChange F) (h : A • V = Z) :
    letI : TopologicalSpace V.toAffine.Point := nativePointAffineCompactificationTopology V
    letI : TopologicalSpace Z.toAffine.Point := nativePointAffineCompactificationTopology Z
    Z.toAffine.Point ≃ₜ+ V.toAffine.Point := by
  subst Z
  let : TopologicalSpace V.toAffine.Point := nativePointAffineCompactificationTopology V
  let : TopologicalSpace (A • V).toAffine.Point :=
    nativePointAffineCompactificationTopology (A • V)
  change (A • V).toAffine.Point ≃ₜ+ V.toAffine.Point
  exact { __ := pointChangeHomeomorph A V
          map_add' := fun P Q ↦ by
            change pointChangeHomeomorph A V (P + Q) =
              pointChangeHomeomorph A V P + pointChangeHomeomorph A V Q
            simp only [pointChangeHomeomorph_apply, map_add] }

/-- In affine coordinates the continuous additive equivalence is precisely
the usual Weierstrass variable substitution. -/
theorem pointCoordinateChange_some
    {F : Type*} [NormedField F] (V Z : WeierstrassCurve F) [V.IsElliptic] [Z.IsElliptic]
    (A : VariableChange F) (h : A • V = Z) (x y : F) (hP : Z.toAffine.Nonsingular x y) :
    ∃ hQ : V.toAffine.Nonsingular (variableChangeX A x) (variableChangeY A x y),
      pointCoordinateChange V Z A h (.some x y hP) =
        .some (variableChangeX A x) (variableChangeY A x y) hQ := by
  subst Z
  exact ⟨(variableChange_nonsingular_iff A V x y).1 hP, rfl⟩

/-- The usual coordinate change on the actual point group at a completion. -/
def localWeierstrassCoordinateChange (A : VariableChange K) (v : Place K) :
    NativeCompletionPoint (A • W) v ≃ₜ+ NativeCompletionPoint W v :=
  pointCoordinateChange (W.baseChange v.Completion) ((A • W).baseChange v.Completion)
    (A.map (algebraMap K v.Completion)) (W.map_variableChange A (algebraMap K v.Completion))

/-- The coordinate-change isomorphism on the product of the actual local point groups. -/
def adelicWeierstrassCoordinateChange (A : VariableChange K) :
    NativeAdelicPoint (A • W) ≃ₜ+ NativeAdelicPoint W := by
  refine { __ := Homeomorph.piCongrRight fun v ↦
    (localWeierstrassCoordinateChange W A v).toHomeomorph, map_add' := fun P Q ↦ ?_ }
  funext v
  exact (localWeierstrassCoordinateChange W A v).map_add (P v) (Q v)

/-- Componentwise description of the adelic coordinate change. -/
@[simp] theorem adelicWeierstrassCoordinateChange_apply (A : VariableChange K)
    (P : NativeAdelicPoint (A • W)) (v : Place K) :
    adelicWeierstrassCoordinateChange W A P v = localWeierstrassCoordinateChange W A v (P v) :=
  rfl

private theorem localProbability_map_weierstrassCoordinateChange (A : VariableChange K) (v : Place K) :
    Measure.map (localWeierstrassCoordinateChange W A v) (adelicLocalProbability (A • W) v) =
      adelicLocalProbability W v := by
  let e := localWeierstrassCoordinateChange W A v
  let μ := Measure.map e (adelicLocalProbability (A • W) v)
  have he : Measurable (e : NativeCompletionPoint (A • W) v → NativeCompletionPoint W v) :=
    e.continuous.measurable
  let : μ.IsAddHaarMeasure :=
    ContinuousAddEquiv.isAddHaarMeasure_map (adelicLocalProbability (A • W) v) e
  let : IsProbabilityMeasure μ := ⟨by
    change Measure.map e (adelicLocalProbability (A • W) v) univ = 1
    rw [Measure.map_apply he MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  exact Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure μ (adelicLocalProbability W v)

private theorem mass_smul_localProbability_eq_factor (V : WeierstrassCurve K) [V.IsElliptic]
    (v : Place K) : adelicLocalMass V v • adelicLocalProbability V v = adelicLocalFactor V v := by
  have h := adelicLocalMass_pos_finite V v
  rw [adelicLocalProbability, smul_smul, ENNReal.mul_inv_cancel h.1.ne' h.2.ne, one_smul]

/-- At every place the actual pushed-forward Euler-corrected gauge is
scaled by the differential modulus. -/
theorem adelicLocalFactor_map_weierstrassCoordinateChange (A : VariableChange K) (v : Place K) :
    Measure.map (localWeierstrassCoordinateChange W A v) (adelicLocalFactor (A • W) v) =
      scaledDifferentialLocalFactor W A.u v := by
  let e := localWeierstrassCoordinateChange W A v
  have he : Measurable (e : NativeCompletionPoint (A • W) v → NativeCompletionPoint W v) :=
    e.continuous.measurable
  calc
    _ = adelicLocalMass (A • W) v • adelicLocalProbability W v := by
      rw [← mass_smul_localProbability_eq_factor (A • W) v,
        Measure.map_smul _ he.aemeasurable, localProbability_map_weierstrassCoordinateChange]
    _ = _ := by
      rw [localMass_change W A v, ← smul_smul, mass_smul_localProbability_eq_factor,
        scaledDifferentialLocalFactor]

/-- The normalized adelic Tamagawa measure is preserved under the coordinate-change isomorphism. -/
theorem adelicTamagawaMeasure_map_weierstrassCoordinateChange (A : VariableChange K) :
    Measure.map (adelicWeierstrassCoordinateChange W A) (adelicTamagawaMeasure (A • W)) =
      adelicTamagawaMeasure W := by
  let e (v : Place K) := localWeierstrassCoordinateChange W A v
  have hm (v : Place K) : Measurable (e v : NativeCompletionPoint (A • W) v →
      NativeCompletionPoint W v) := (e v).continuous.measurable
  have hMass (v : Place K) :
      adelicLocalMass (A • W) v = scaledDifferentialLocalFactor W A.u v univ :=
    (localMass_change W A v).trans (scaledDifferentialLocalFactor_univ W A.u v).symm
  suffices heq :
      Measure.map (adelicWeierstrassCoordinateChange W A) (adelicTamagawaMeasure (A • W)) =
        scaledDifferentialAdelicMeasure W A.u from heq.trans (scaledDifferentialAdelicMeasure_eq W A.u)
  have hprob : (fun v ↦ Measure.map (e v) (adelicLocalProbability (A • W) v)) =
      fun v ↦ (scaledDifferentialLocalFactor W A.u v univ)⁻¹ •
        scaledDifferentialLocalFactor W A.u v :=
    funext fun v ↦ (localProbability_map_weierstrassCoordinateChange W A v).trans
      (scaledDifferentialNormalize W A.u v).symm
  have he : Measurable (adelicWeierstrassCoordinateChange W A :
      NativeAdelicPoint (A • W) → NativeAdelicPoint W) :=
    (adelicWeierstrassCoordinateChange W A).continuous.measurable
  unfold adelicTamagawaMeasure adelicRawGauge scaledDifferentialAdelicMeasure
  rw [Measure.map_smul _ he.aemeasurable, Measure.map_smul _ he.aemeasurable]
  change adelicDiscriminantFactor K • ((∏ᶠ v : Place K, adelicLocalMass (A • W) v) •
    Measure.map (fun P v ↦ e v (P v)) (Measure.infinitePi (adelicLocalProbability (A • W)))) = _
  rw [Measure.infinitePi_map_pi (adelicLocalProbability (A • W)) hm, finprod_congr hMass, hprob]

end ModelVolume

end TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic
