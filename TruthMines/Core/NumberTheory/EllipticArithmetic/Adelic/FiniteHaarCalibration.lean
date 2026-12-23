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
    (localAdditiveScale σ v.place • minimalFiniteGauge v V).restrict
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

private theorem finiteLocalScale_eq_integerMass (z : FinPlace K)
    (σ : ∀ v : Place K, Measure v.Completion) [∀ v : Place K, (σ v).IsAddHaarMeasure] :
    σ (.fin z) (Place.fin z).subring = localAdditiveScale σ (.fin z) := by
  rw [localHaar_eq_smul σ (.fin z), Measure.smul_apply, smul_eq_mul,
    integralNormalizedLocalHaar, unitAdditiveHaar_integers, mul_one]

/-- At any finite place, every minimalizing change gives the original
adelic gauge by applying the differential modulus and inverse Euler
factor to the actual push-forward of the minimal gauge, scaled by the
mass assigned by the given field Haar to its valuation ring. The
restriction theorem identifies the arbitrary-Haar minimal gauge itself
with the actual smooth residue atlas. -/
theorem finite_localGaugeForAdditiveHaar_chart_transport (W : WeierstrassCurve K) [W.IsElliptic]
    (σ : ∀ u : Place K, Measure u.Completion) [∀ u : Place K, (σ u).IsAddHaarMeasure]
    (z : FinPlace K) :
    letI : Fact z.resPrime.val.Prime := ⟨z.resPrime.property⟩
    let v : PPlace K z.resPrime.val := ⟨z, rfl⟩
    ∀ C : MinimalizingHeightChangeAtPPlace v W,
      localGaugeForAdditiveHaar W σ (.fin z) =
        (σ (.fin z) (Place.fin z).subring) • finiteLocalGauge v W C := by
  let : Fact z.resPrime.val.Prime := ⟨z.resPrime.property⟩
  let v : PPlace K z.resPrime.val := ⟨z, rfl⟩
  change ∀ C : MinimalizingHeightChangeAtPPlace v W, _
  intro C
  rw [finiteLocalScale_eq_integerMass z σ, localGaugeForAdditiveHaar,
    adelicLocalFactor_fin_eq_of_minimalizing W z C]
  rfl

end TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic
