module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic.HaarNormalization

/-!
# Finite-place calibration of the arbitrary-Haar elliptic gauge

The given additive measure on the complete field is restricted to its
actual valuation ring. Its restriction supplies the chart measure in the
existing smooth-residue atlas, including at primes of bad reduction.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory TopologicalSpace WeierstrassCurve NumberField
open scoped Classical ENNReal
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Adele
open TruthMines.Core.NumberTheory.Arith.Local (integers)
open TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean
open TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic

variable {K : Type*} [Field K] [NumberField K]

private theorem comap_unitHaar_eq_integerHaar {p : ℕ} [Fact p.Prime] (v : PPlace K p) :
    let F := v.place.Completion
    let O := integers F
    letI : MeasurableSpace O := (borel F).comap Subtype.val
    Measure.comap (Subtype.val : O → F) (unitAdditiveHaar v.val) =
      valuationIntegerHaar (K := F) := by
  let F := v.place.Completion
  let O := integers F
  let : MeasurableSpace O := (borel F).comap Subtype.val
  let : BorelSpace O := ⟨borel_comap.symm⟩
  let e : O → F := Subtype.val
  let μ : Measure F := unitAdditiveHaar v.val
  let : μ.IsAddHaarMeasure := unitAdditiveHaar_isAddHaar v.val
  let τ := Measure.comap e μ
  let ν := valuationIntegerHaar (K := F)
  change τ = ν
  have hE : MeasurableEmbedding e :=
    MeasurableEmbedding.subtype_coe (Arith.Local.isOpen_integers F).measurableSet
  have hEval (s : Set O) : τ s = μ (e '' s) := hE.comap_apply μ s
  have hτ : τ univ = 1 := by
    have hO : e '' (univ : Set O) = (v.place.subring : Set F) := by
      change Subtype.val '' (univ : Set O) = _
      rw [Set.image_univ, Subtype.range_coe]
      rfl
    rw [hEval univ, hO]
    exact unitAdditiveHaar_integers v.val
  let : Measure.IsAddLeftInvariant τ := by
    refine ⟨fun a ↦ ?_⟩
    ext S hS
    have hA : Measurable (fun z : O ↦ a + z) := (continuous_const.add continuous_id).measurable
    rw [Measure.map_apply hA hS, hEval _, hEval S]
    have hImage : e '' ((fun z : O ↦ a + z) ⁻¹' S) =
        (fun x : F ↦ (a : F) + x) ⁻¹' (e '' S) := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨a + z, hz, rfl⟩
      · rintro ⟨z, hz, he⟩
        refine ⟨z - a, ?_, ?_⟩
        · change a + (z - a) ∈ S
          simpa only [add_comm a, sub_add_cancel] using hz
        · change (z : F) - (a : F) = x
          change (z : F) = (a : F) + x at he
          rw [he, add_comm (a : F), add_sub_cancel_right]
    rw [hImage, MeasureTheory.measure_preimage_add]
  let : IsFiniteMeasure τ := ⟨by rw [hτ]; exact ENNReal.one_lt_top⟩
  let : ν.IsAddHaarMeasure := by
    unfold ν valuationIntegerHaar
    infer_instance
  have hν : ν univ = 1 := valuationIntegerHaar_univ
  let c : NNReal := Measure.addHaarScalarFactor τ ν
  have hEq : τ = (c : ℝ≥0∞) • ν := Measure.isAddInvariant_eq_smul_of_compactSpace τ ν
  have hA : τ univ = (c : ℝ≥0∞) * ν univ := by
    rw [hEq, Measure.smul_apply, smul_eq_mul]
  rw [hτ, hν, mul_one] at hA
  rw [hEq, ← hA, one_smul]

private theorem comap_localHaar_eq_integerHaar {p : ℕ} [Fact p.Prime] (v : PPlace K p)
    (σ : ∀ z : Place K, Measure z.Completion) [∀ z : Place K, (σ z).IsAddHaarMeasure] :
    let F := v.place.Completion
    let O := integers F
    letI : MeasurableSpace O := (borel F).comap Subtype.val
    Measure.comap (Subtype.val : O → F) (σ v.place) =
      localAdditiveScale σ v.place • valuationIntegerHaar (K := F) := by
  let F := v.place.Completion
  let O := integers F
  let : MeasurableSpace O := (borel F).comap Subtype.val
  change Measure.comap (Subtype.val : O → F) (σ v.place) = _
  rw [localHaar_eq_smul σ v.place, Measure.comap_smul]
  congr 1
  exact comap_unitHaar_eq_integerHaar v

private theorem nativeSmoothGauge_smul {p : ℕ} [Fact p.Prime] (v : PPlace K p)
    (V : WeierstrassCurve v.place.Completion) [V.IsElliptic]
    [V.IsMinimal (integers v.place.Completion)] (c : ℝ≥0∞) :
    let F := v.place.Completion
    let O := integers F
    letI : MeasurableSpace O := (borel F).comap Subtype.val
    ∀ ρ : Measure O, nativeSmoothGaugeMeasure V (c • ρ) = c • nativeSmoothGaugeMeasure V ρ := by
  let F := v.place.Completion
  let O := integers F
  let : MeasurableSpace O := (borel F).comap Subtype.val
  change ∀ ρ : Measure O, _
  intro ρ
  ext S hS
  let A := (V.reduction O).toAffine.Point
  let f := fun q : A ↦ nativeSmoothResidueChart V q
  change
    Measure.sum (fun q : A ↦ Measure.map (f q) (Measure.comap Subtype.val (c • ρ))) S =
      (c • Measure.sum (fun q : A ↦ Measure.map (f q) (Measure.comap Subtype.val ρ))) S
  rw [Measure.smul_apply, smul_eq_mul, Measure.sum_apply _ hS,
    Measure.sum_apply _ hS, ← ENNReal.tsum_mul_left]
  congr 1
  funext q
  rw [Measure.comap_smul, Measure.map_smul, Measure.smul_apply, smul_eq_mul]
  exact (nativeSmoothResidueChart_measurableEmbedding V q).measurable.aemeasurable

/-- The minimal gauge relative to the supplied additive field Haar.
The restriction theorem identifies this measure with the smooth chart atlas. -/
def minimalGaugeForAdditiveHaar {p : ℕ} [Fact p.Prime] (v : PPlace K p)
    (V : WeierstrassCurve v.place.Completion) [V.IsElliptic]
    [V.IsMinimal (integers v.place.Completion)]
    (σ : ∀ z : Place K, Measure z.Completion) [∀ z : Place K, (σ z).IsAddHaarMeasure] :
    @Measure V.toAffine.Point (nativePointAmbientBorel V) :=
  localAdditiveScale σ v.place • minimalFiniteGauge v V

/-- On a minimal local equation the arbitrary additive Haar really
induces the smooth differential gauge. The chosen extension is Haar in
the actual compactification topology, including for bad reduction. -/
theorem minimalLocalGaugeForAdditiveHaar_restrict {p : ℕ} [Fact p.Prime] (v : PPlace K p)
    (V : WeierstrassCurve v.place.Completion) [V.IsElliptic]
    [V.IsMinimal (integers v.place.Completion)]
    (σ : ∀ z : Place K, Measure z.Completion) [∀ z : Place K, (σ z).IsAddHaarMeasure] :
    let F := v.place.Completion
    let O := integers F
    letI : MeasurableSpace O := (borel F).comap Subtype.val
    letI : MeasurableSpace V.toAffine.Point := nativePointAmbientBorel V
    (minimalGaugeForAdditiveHaar v V σ).restrict
      (placeNativeSmoothReductionSubgroup v V : Set V.toAffine.Point) =
      Measure.map (fun P : NativeSmoothDomain V ↦ P.val)
        (nativeSmoothGaugeMeasure V (Measure.comap (Subtype.val : O → F) (σ v.place))) := by
  let F := v.place.Completion
  let O := integers F
  let : MeasurableSpace O := (borel F).comap Subtype.val
  let : MeasurableSpace V.toAffine.Point := nativePointAmbientBorel V
  let c := localAdditiveScale σ v.place
  obtain ⟨_, _, _, _, hEmb, _, hRes, _⟩ :=
    (finitePlaceTamagawaHaarNormalization v V).choose_spec
  change (c • minimalFiniteGauge v V).restrict
      (placeNativeSmoothReductionSubgroup v V : Set V.toAffine.Point) = _
  have hRes' : (minimalFiniteGauge v V).restrict
      (placeNativeSmoothReductionSubgroup v V : Set V.toAffine.Point) =
      Measure.map (fun P : NativeSmoothDomain V ↦ P.val)
        (nativeSmoothGaugeMeasure V valuationIntegerHaar) := hRes
  rw [Measure.restrict_smul, hRes', comap_localHaar_eq_integerHaar v σ,
    nativeSmoothGauge_smul v V c, Measure.map_smul]
  exact hEmb.measurable.aemeasurable

end TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic

variable {K : Type*} [Field K] [NumberField K]

theorem minimalGaugeForAdditiveHaar_isAddHaar {p : ℕ} [Fact p.Prime] (v : PPlace K p)
    (T : WeierstrassCurve v.place.Completion) [T.IsElliptic]
    [T.IsMinimal (integers v.place.Completion)]
    (σ : ∀ z : Place K, Measure z.Completion) [∀ z : Place K, (σ z).IsAddHaarMeasure] :
    letI : TopologicalSpace T.toAffine.Point := nativePointAffineCompactificationTopology T
    letI : MeasurableSpace T.toAffine.Point := nativePointAmbientBorel T
    (minimalGaugeForAdditiveHaar v T σ).IsAddHaarMeasure := by
  let : TopologicalSpace T.toAffine.Point := nativePointAffineCompactificationTopology T
  let : MeasurableSpace T.toAffine.Point := nativePointAmbientBorel T
  let : BorelSpace T.toAffine.Point := ⟨nativePointAmbientBorel_eq_borel_compactification T⟩
  let : CompactSpace T.toAffine.Point := nativePointAffineCompactification_compactSpace T
  let : IsTopologicalAddGroup T.toAffine.Point := by
    change @IsTopologicalAddGroup T.toAffine.Point (nativePointAffineCompactificationTopology T) _
    rw [← finitePlacePointTopology_eq_affineCompactification v T]
    exact finitePlacePointMetric_topologicalGroup v T
  let : (minimalFiniteGauge v T).IsAddHaarMeasure := (minimalFiniteGauge_spec v T).1
  have hc := localAdditiveScale_pos_finite σ v.place
  unfold minimalGaugeForAdditiveHaar
  exact Measure.IsAddHaarMeasure.smul _ hc.1.ne' hc.2.ne

/-- The actual calibrated Haar on any minimal equation is transported
through the ordinary Weierstrass coordinate change and multiplied by the
differential scale and inverse Euler factor. The definition exposes the
calibrated minimal measure, whose smooth-reduction restriction is proved
by `minimalLocalGaugeForAdditiveHaar_restrict`. -/
def finiteGaugeWithAdditiveHaar {p : ℕ} [Fact p.Prime] (v : PPlace K p)
    (W : WeierstrassCurve K) [W.IsElliptic]
    (C : MinimalizingHeightChangeAtPPlace v W)
    (σ : ∀ u : Place K, Measure u.Completion) [∀ u : Place K, (σ u).IsAddHaarMeasure] :
    Measure (NativeCompletionPoint W v.place) := by
  let V := W.baseChange v.place.Completion
  let T := C.val • V
  let : T.IsMinimal (integers v.place.Completion) := C.property
  let : TopologicalSpace T.toAffine.Point := nativePointAffineCompactificationTopology T
  let : MeasurableSpace T.toAffine.Point := nativePointAmbientBorel T
  exact (finiteDifferentialScale v C.val * (finiteEulerMass v T)⁻¹) •
    Measure.map (pointChangeHomeomorph C.val V) (minimalGaugeForAdditiveHaar v T σ)

private theorem finiteGaugeWithAdditiveHaar_eq_smul {p : ℕ} [Fact p.Prime] (v : PPlace K p)
    (W : WeierstrassCurve K) [W.IsElliptic]
    (C : MinimalizingHeightChangeAtPPlace v W)
    (σ : ∀ u : Place K, Measure u.Completion) [∀ u : Place K, (σ u).IsAddHaarMeasure] :
    finiteGaugeWithAdditiveHaar v W C σ = localAdditiveScale σ v.place • finiteLocalGauge v W C := by
  let V := W.baseChange v.place.Completion
  let T := C.val • V
  let : T.IsMinimal (integers v.place.Completion) := C.property
  let : TopologicalSpace T.toAffine.Point := nativePointAffineCompactificationTopology T
  let : MeasurableSpace T.toAffine.Point := nativePointAmbientBorel T
  let : BorelSpace T.toAffine.Point := ⟨nativePointAmbientBorel_eq_borel_compactification T⟩
  have hm : Measurable (pointChangeHomeomorph C.val V) :=
    (pointChangeHomeomorph C.val V).continuous.measurable
  let c := localAdditiveScale σ v.place
  let b := finiteDifferentialScale v C.val * (finiteEulerMass v T)⁻¹
  let ρ := minimalFiniteGauge v T
  let f := pointChangeHomeomorph C.val V
  change b • Measure.map f (c • ρ) = c • (b • Measure.map f ρ)
  rw [Measure.map_smul _ hm.aemeasurable, smul_smul, smul_smul, mul_comm b]

/-- The finite-place factor is the actual coordinate pushforward of the
calibrated minimal gauge, for every local minimalizing choice. The
minimal gauge is Haar and its restriction is the smooth residue atlas
formed directly from the supplied additive Haar (the two preceding
calibration theorems). -/
theorem finite_localGaugeForAdditiveHaar_chart_transport (W : WeierstrassCurve K) [W.IsElliptic]
    (σ : ∀ u : Place K, Measure u.Completion) [∀ u : Place K, (σ u).IsAddHaarMeasure]
    (z : FinPlace K) :
    letI : Fact z.resPrime.val.Prime := ⟨z.resPrime.property⟩
    let v : PPlace K z.resPrime.val := ⟨z, rfl⟩
    ∀ C : MinimalizingHeightChangeAtPPlace v W,
      localGaugeForAdditiveHaar W σ (.fin z) = finiteGaugeWithAdditiveHaar v W C σ := by
  let : Fact z.resPrime.val.Prime := ⟨z.resPrime.property⟩
  let v : PPlace K z.resPrime.val := ⟨z, rfl⟩
  change ∀ C : MinimalizingHeightChangeAtPPlace v W, _
  intro C
  rw [localGaugeForAdditiveHaar, adelicLocalFactor_fin_eq_of_minimalizing W z C,
    finiteGaugeWithAdditiveHaar_eq_smul v W C σ]
  rfl

end TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic
