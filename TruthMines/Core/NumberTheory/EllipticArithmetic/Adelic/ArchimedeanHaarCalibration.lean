module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic.HaarNormalization

/-!
# Real and complex differential-gauge calibration

Transport the supplied additive Haar measures to the standard coordinate
charts. The trace self-dual complex Haar contains the factor two, so the
complex sheet density uses the reciprocal norm with no extra factor two.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory MeasureTheory.Measure TopologicalSpace NumberField WeierstrassCurve
open scoped Classical ENNReal

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Adele
open TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean
open TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

variable {K : Type*} [Field K] [NumberField K]

private theorem map_scaled_localGauge {F : Type*} [NontriviallyNormedField F]
    [SecondCountableTopology F] [Algebra K F]
    (W : WeierstrassCurve K) [W.IsElliptic] (v : Place K)
    (e : v.Completion ≃ₐ[K] F) (he : Isometry e)
    (ρ : @Measure (W.baseChange F).toAffine.Point (nativePointAmbientBorel (W.baseChange F)))
    (c : ℝ≥0∞) :
    letI : MeasurableSpace (W.baseChange F).toAffine.Point := nativePointAmbientBorel (W.baseChange F)
    Measure.map (completionPointHomeomorph W e he)
      (c • pullbackLocalGauge W v e he ρ) = c • ρ := by
  let V := W.baseChange F
  let : TopologicalSpace V.toAffine.Point := nativePointAffineCompactificationTopology V
  let : MeasurableSpace V.toAffine.Point := nativePointAmbientBorel V
  let : BorelSpace V.toAffine.Point := ⟨nativePointAmbientBorel_eq_borel_compactification V⟩
  let f := completionPointHomeomorph W e he
  change Measure.map f (c • Measure.map f.symm ρ) = c • ρ
  rw [Measure.map_smul _ f.continuous.measurable.aemeasurable]
  congr 1
  simpa only [Homeomorph.toMeasurableEquiv_coe, Homeomorph.toMeasurableEquiv_symm_coe] using
    (MeasurableEquiv.map_map_symm (ν := ρ) f.toMeasurableEquiv)

variable (σ : ∀ v : Place K, Measure v.Completion) [∀ v : Place K, (σ v).IsAddHaarMeasure]

private theorem realCoordinateHaar_eq (v : InfinitePlace K) (h : v.IsReal) :
    Measure.map (Place.Infinity.equivReal h) (σ (.inf v)) =
      localAdditiveScale σ (.inf v) • (volume : Measure ℝ) := by
  let e := (Place.Infinity.equivReal h).toLinearEquiv.toContinuousLinearEquiv.toHomeomorph
  rw [localHaar_eq_smul σ, integralNormalizedLocalHaar, Place.dx_real h]
  change Measure.map e (localAdditiveScale σ (.inf v) • Measure.map e.symm volume) = _
  rw [Measure.map_smul _ e.continuous.measurable.aemeasurable]
  congr 1
  simpa only [Homeomorph.toMeasurableEquiv_coe, Homeomorph.toMeasurableEquiv_symm_coe] using
    (MeasurableEquiv.map_map_symm (ν := (volume : Measure ℝ)) e.toMeasurableEquiv)

private theorem complexCoordinateHaar_eq (v : InfinitePlace K) (h : v.IsComplex) :
    Measure.map (Place.Infinity.equivComplex h) (σ (.inf v)) =
      localAdditiveScale σ (.inf v) • ((2 : ℝ≥0∞) • (volume : Measure ℂ)) := by
  let e := (Place.Infinity.equivComplex h).toLinearEquiv.toContinuousLinearEquiv.toHomeomorph
  rw [localHaar_eq_smul σ, integralNormalizedLocalHaar, Place.dx_complex h]
  change Measure.map e (localAdditiveScale σ (.inf v) • Measure.map e.symm ((2 : ℝ≥0∞) • volume)) = _
  rw [Measure.map_smul _ e.continuous.measurable.aemeasurable]
  congr 1
  simpa only [Homeomorph.toMeasurableEquiv_coe, Homeomorph.toMeasurableEquiv_symm_coe] using
    (MeasurableEquiv.map_map_symm (ν := ((2 : ℝ≥0∞) • (volume : Measure ℂ))) e.toMeasurableEquiv)

/-- A real affine sheet weighted by the actual transported additive Haar. -/
def realSheetMeasure (V : WeierstrassCurve ℝ) (v : InfinitePlace K) (h : v.IsReal) : Measure ℝ :=
  ((Measure.map (Place.Infinity.equivReal h) (σ (.inf v))).restrict
    (realGaugeAbscissas V)).withDensity (fun x ↦ ENNReal.ofReal (Real.sqrt (V.Ψ₂Sq.eval x))⁻¹)

theorem realSheetMeasure_eq (V : WeierstrassCurve ℝ) (v : InfinitePlace K) (h : v.IsReal) :
    realSheetMeasure σ V v h = localAdditiveScale σ (.inf v) • realGaugeXMeasure V := by
  rw [realSheetMeasure, realCoordinateHaar_eq σ v h, Measure.restrict_smul,
    withDensity_smul_measure, realGaugeXMeasure]

/-- The complex Haar already contains the factor two in the standard
normalization, so the differential supplies only the reciprocal norm. -/
def complexSheetMeasure (V : WeierstrassCurve ℂ) (v : InfinitePlace K) (h : v.IsComplex) : Measure ℂ :=
  (Measure.map (Place.Infinity.equivComplex h) (σ (.inf v))).withDensity
    (fun x ↦ ENNReal.ofReal (‖V.Ψ₂Sq.eval x‖⁻¹))

theorem complexSheetMeasure_eq (V : WeierstrassCurve ℂ) (v : InfinitePlace K) (h : v.IsComplex) :
    complexSheetMeasure σ V v h = localAdditiveScale σ (.inf v) • complexGaugeXMeasure V := by
  rw [complexSheetMeasure, complexCoordinateHaar_eq σ v h,
    withDensity_smul_measure, withDensity_smul_measure,
    ← withDensity_smul' (2 : ℝ≥0∞) _ (by norm_num), complexGaugeXMeasure]
  rfl

/-- Calibration of the real local Haar gauge on both actual affine sheets,
for every Borel set in the real Weierstrass point group. -/
theorem real_localGaugeForAdditiveHaar_apply (W : WeierstrassCurve K) [W.IsElliptic]
    (v : InfinitePlace K) (h : v.IsReal) :
    letI : Algebra K ℝ := (InfinitePlace.embedding_of_isReal h).toAlgebra
    let V := W.baseChange ℝ
    letI : MeasurableSpace V.toAffine.Point := nativePointAmbientBorel V
    ∀ {s : Set V.toAffine.Point}, MeasurableSet s →
      (Measure.map (completionPointHomeomorph W (archCompletionReal v h)
        (Place.Infinity.isometry_equivReal h)) (localGaugeForAdditiveHaar W σ (.inf v))) s =
        realSheetMeasure σ V v h (realGaugeBranchPoint V 1 (by norm_num) ⁻¹' s) +
        realSheetMeasure σ V v h (realGaugeBranchPoint V (-1) (by norm_num) ⁻¹' s) := by
  let : Algebra K ℝ := (InfinitePlace.embedding_of_isReal h).toAlgebra
  let V := W.baseChange ℝ
  let : MeasurableSpace V.toAffine.Point := nativePointAmbientBorel V
  dsimp only
  intro A hA
  let e := archCompletionReal v h
  have he : Isometry e := Place.Infinity.isometry_equivReal h
  let c := localAdditiveScale σ (.inf v)
  have hg : localGaugeForAdditiveHaar W σ (.inf v) = c •
    pullbackLocalGauge W (.inf v) e he (realGaugeMeasure V) := by
    rw [localGaugeForAdditiveHaar, adelicLocalFactor, infiniteLocalGauge, dite_eq_left h]
    rfl
  have hm : Measure.map (completionPointHomeomorph W e he) (localGaugeForAdditiveHaar W σ (.inf v))
    = c • realGaugeMeasure V := by
    rw [hg]
    exact map_scaled_localGauge W (.inf v) e he (realGaugeMeasure V) c
  rw [hm, Measure.smul_apply, smul_eq_mul, realGaugeMeasure_apply V hA, mul_add]
  simp only [realSheetMeasure_eq, Measure.smul_apply, smul_eq_mul, c]
  rfl

/-- Calibration of the complex local Haar gauge on both actual affine sheets,
for every Borel set in the complex Weierstrass point group. -/
theorem complex_localGaugeForAdditiveHaar_apply (W : WeierstrassCurve K) [W.IsElliptic]
    (v : InfinitePlace K) (h : v.IsComplex) :
    letI : Algebra K ℂ := v.embedding.toAlgebra
    let V := W.baseChange ℂ
    letI : MeasurableSpace V.toAffine.Point := nativePointAmbientBorel V
    ∀ {s : Set V.toAffine.Point}, MeasurableSet s →
      (Measure.map (completionPointHomeomorph W (archCompletionComplex v h)
        (Place.Infinity.isometry_equivComplex h)) (localGaugeForAdditiveHaar W σ (.inf v))) s =
        complexSheetMeasure σ V v h (complexGaugeBranch V 1 (by norm_num) ⁻¹' s) +
        complexSheetMeasure σ V v h (complexGaugeBranch V (-1) (by norm_num) ⁻¹' s) := by
  let : Algebra K ℂ := v.embedding.toAlgebra
  let V := W.baseChange ℂ
  let : MeasurableSpace V.toAffine.Point := nativePointAmbientBorel V
  dsimp only
  intro A hA
  let e := archCompletionComplex v h
  have he : Isometry e := Place.Infinity.isometry_equivComplex h
  let c := localAdditiveScale σ (.inf v)
  have hg : localGaugeForAdditiveHaar W σ (.inf v) = c •
    pullbackLocalGauge W (.inf v) e he (complexGaugeMeasure V) := by
    rw [localGaugeForAdditiveHaar, adelicLocalFactor, infiniteLocalGauge, dite_eq_right (InfinitePlace.not_isReal_iff_isComplex.mpr h)]
    rfl
  have hm : Measure.map (completionPointHomeomorph W e he) (localGaugeForAdditiveHaar W σ (.inf v))
    = c • complexGaugeMeasure V := by
    rw [hg]
    exact map_scaled_localGauge W (.inf v) e he (complexGaugeMeasure V) c
  rw [hm, Measure.smul_apply, smul_eq_mul, complexGaugeMeasure_apply V hA, mul_add]
  simp only [complexSheetMeasure_eq, Measure.smul_apply, smul_eq_mul, c]
  rfl

end TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic
