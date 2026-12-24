module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic.NativePoints
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.TamagawaMeasureComparison
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.FinitePlacePointCharts
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.IntegralGoodModel

/-!
# Euler-normalized gauge at a finite completion

Transport the local Tamagawa Haar measure on a minimal equation to the
given equation. The modulus of the differential is measured with the
place's full local degree; the ordinary norm on the completion itself
extends the rational p-adic norm instead. The reciprocal Euler mass
cancels exactly, leaving the reduction index times the differential factor.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory WeierstrassCurve IsLocalRing NumberField
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local (integers)
open TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction
open TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean
open scoped Classical ENNReal

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic

variable {K : Type*} [Field K] [NumberField K]
variable {p : ℕ} [Fact p.Prime] (v : PPlace K p)

local notation "L" => v.place.Completion
local notation "O" => integers L
local notation "q" => Nat.card (ResidueField O)

/-- Compact Haar measure on a supplied minimal equation, normalized by the
existing invariant-differential chart theorem. -/
def minimalFiniteGauge (V : WeierstrassCurve L) [V.IsElliptic] [V.IsMinimal O] :
    @Measure V.toAffine.Point (nativePointAmbientBorel V) :=
  (finitePlaceTamagawaHaarNormalization v V).choose

/-- Euler mass E_v(q_v⁻¹) for the actual Weierstrass local Euler polynomial. -/
def finiteEulerMass (V : WeierstrassCurve L) : ℝ≥0∞ :=
  ENNReal.ofReal (((V.localPolynomial O).eval₂ (Int.castRingHom ℚ) ((q : ℚ)⁻¹) : ℚ) : ℝ)

/-- The minimal measure assigns mass 1/q_v to the actual formal disk, and
has total mass c_v times the Euler mass. Its topology is the ordinary one. -/
theorem minimalFiniteGauge_spec (V : WeierstrassCurve L) [V.IsElliptic] [V.IsMinimal O] :
    letI : TopologicalSpace V.toAffine.Point := nativePointAffineCompactificationTopology V
    letI : MeasurableSpace V.toAffine.Point := nativePointAmbientBorel V
    (minimalFiniteGauge v V).IsAddHaarMeasure ∧
      0 < (placeNativeSmoothReductionSubgroup v V).index ∧
      MeasurableSet (placeNativeFormalDisc v V : Set V.toAffine.Point) ∧
      minimalFiniteGauge v V (placeNativeFormalDisc v V : Set V.toAffine.Point) =
        ENNReal.ofReal ((q : ℝ)⁻¹) ∧
      minimalFiniteGauge v V univ =
        ((placeNativeSmoothReductionSubgroup v V).index : ℝ≥0∞) * finiteEulerMass v V := by
  let : TopologicalSpace V.toAffine.Point := nativePointAffineCompactificationTopology V
  let : MeasurableSpace V.toAffine.Point := nativePointAmbientBorel V
  obtain ⟨hHaar,hIndex,_,hDisk,_,hDiskMass,_,hMass⟩ :=
    (finitePlaceTamagawaHaarNormalization v V).choose_spec
  refine ⟨?_, hIndex, hDisk, hDiskMass, hMass⟩
  change @Measure.IsAddHaarMeasure _ _ (nativePointAffineCompactificationTopology V) _ _
  rw [← finitePlacePointTopology_eq_affineCompactification v V]
  exact hHaar

/-- Both endpoints of the local Euler mass are excluded. -/
theorem finiteEulerMass_pos_finite (V : WeierstrassCurve L) [V.IsElliptic] [V.IsMinimal O] :
    0 < finiteEulerMass v V ∧ finiteEulerMass v V < ∞ := by
  let : TopologicalSpace V.toAffine.Point := nativePointAffineCompactificationTopology V
  let : MeasurableSpace V.toAffine.Point := nativePointAmbientBorel V
  let : (minimalFiniteGauge v V).IsAddHaarMeasure := (minimalFiniteGauge_spec v V).1
  have hp : 0 < minimalFiniteGauge v V univ := isOpen_univ.measure_pos _ univ_nonempty
  refine ⟨pos_iff_ne_zero.mpr (fun h ↦ hp.ne' ?_), ENNReal.ofReal_lt_top⟩
  rw [(minimalFiniteGauge_spec v V).2.2.2.2, h, mul_zero]

/-- The positive scale of the original invariant differential when it is
expressed in minimal local Weierstrass coordinates. The change sends the
minimal equation to the original equation, so the scale is the inverse of
the modulus of its coefficient u. -/
def finiteDifferentialScale (C : VariableChange L) : ℝ≥0∞ :=
  (ENNReal.ofReal ‖(C.u : L)‖ ^ v.place.deg)⁻¹

omit [Fact p.Prime] in
lemma finiteDifferentialScale_pos_finite (C : VariableChange L) :
    0 < finiteDifferentialScale v C ∧ finiteDifferentialScale v C < ∞ := by
  have hp : 0 < ENNReal.ofReal ‖(C.u : L)‖ := ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr C.u.ne_zero)
  have hf : ENNReal.ofReal ‖(C.u : L)‖ < ∞ := ENNReal.ofReal_lt_top
  exact ⟨ENNReal.inv_pos.mpr (ENNReal.pow_lt_top hf).ne,
    ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr (pow_ne_zero _ hp.ne'))⟩

/-- Push the minimal gauge to the supplied equation before multiplying
by the differential and Euler factors. -/
def minimalGaugeOnOriginal (W : WeierstrassCurve K) [W.IsElliptic]
    (C : MinimalizingHeightChangeAtPPlace v W) :
    Measure (NativeCompletionPoint W v.place) := by
  let V := W.baseChange L
  let T := C.val • V
  let : T.IsMinimal O := C.property
  let : TopologicalSpace T.toAffine.Point := nativePointAffineCompactificationTopology T
  let : MeasurableSpace T.toAffine.Point := nativePointAmbientBorel T
  exact Measure.map (pointChangeHomeomorph C.val V) (minimalFiniteGauge v T)

/-- On the supplied equation, the finite local measure is the push-forward
of the ordinary minimal gauge corrected by the differential modulus and
the inverse Euler factor. -/
def finiteLocalGauge (W : WeierstrassCurve K) [W.IsElliptic]
    (C : MinimalizingHeightChangeAtPPlace v W) :
    Measure (NativeCompletionPoint W v.place) := by
  let V := W.baseChange L
  let T := C.val • V
  let : T.IsMinimal O := C.property
  exact (finiteDifferentialScale v C.val * (finiteEulerMass v T)⁻¹) •
    minimalGaugeOnOriginal v W C

/-- The total of the Euler-corrected measure is c_v times the actual
differential scale. No Euler factor remains. -/
theorem finiteLocalGauge_univ (W : WeierstrassCurve K) [W.IsElliptic]
    (C : MinimalizingHeightChangeAtPPlace v W) :
    letI : (C.val • W.baseChange L).IsMinimal O := C.property
    finiteLocalGauge v W C univ =
      ((placeNativeSmoothReductionSubgroup v (C.val • W.baseChange L)).index : ℝ≥0∞) *
        finiteDifferentialScale v C.val := by
  let V := W.baseChange L
  let T := C.val • V
  let : T.IsMinimal O := C.property
  let : TopologicalSpace T.toAffine.Point := nativePointAffineCompactificationTopology T
  let : MeasurableSpace T.toAffine.Point := nativePointAmbientBorel T
  let : BorelSpace T.toAffine.Point := ⟨nativePointAmbientBorel_eq_borel_compactification T⟩
  have hm : Measurable (pointChangeHomeomorph C.val V) :=
    (pointChangeHomeomorph C.val V).continuous.measurable
  unfold finiteLocalGauge minimalGaugeOnOriginal
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hm MeasurableSet.univ, preimage_univ,
    (minimalFiniteGauge_spec v T).2.2.2.2]
  have hE := finiteEulerMass_pos_finite v T
  rw [mul_mul_mul_comm, ENNReal.inv_mul_cancel hE.1.ne' hE.2.ne, mul_one, mul_comm]

/-- The pushed-forward minimal gauge is Haar before multiplying by the factors. -/
theorem minimalGaugeOnOriginal_isHaar (W : WeierstrassCurve K) [W.IsElliptic]
    (C : MinimalizingHeightChangeAtPPlace v W) :
    (minimalGaugeOnOriginal v W C).IsAddHaarMeasure := by
  let V := W.baseChange L
  let T := C.val • V
  let : T.IsMinimal O := C.property
  let : TopologicalSpace T.toAffine.Point := nativePointAffineCompactificationTopology T
  let : MeasurableSpace T.toAffine.Point := nativePointAmbientBorel T
  let : BorelSpace T.toAffine.Point := ⟨nativePointAmbientBorel_eq_borel_compactification T⟩
  let : CompactSpace T.toAffine.Point := nativePointAffineCompactification_compactSpace T
  let : IsTopologicalAddGroup T.toAffine.Point := by
    change @IsTopologicalAddGroup T.toAffine.Point (nativePointAffineCompactificationTopology T) _
    rw [← finitePlacePointTopology_eq_affineCompactification v T]
    exact finitePlacePointMetric_topologicalGroup v T
  let : (minimalFiniteGauge v T).IsAddHaarMeasure := (minimalFiniteGauge_spec v T).1
  let : IsFiniteMeasure (minimalFiniteGauge v T) := ⟨isCompact_univ.measure_lt_top⟩
  let f := pointChangeHomeomorph C.val V
  let e := variableChangePointEquiv C.val V
  have heq : (f : T.toAffine.Point → V.toAffine.Point) = e :=
    funext (pointChangeHomeomorph_apply C.val V)
  change (Measure.map f (minimalFiniteGauge v T)).IsAddHaarMeasure
  rw [heq]
  exact Measure.isAddHaarMeasure_map_of_isFiniteMeasure (minimalFiniteGauge v T)
    e.toAddMonoidHom (heq ▸ f.continuous) e.surjective

/-- The actual local corrected measure is Haar, not merely a scalar volume. -/
theorem finiteLocalGauge_isAddHaarMeasure (W : WeierstrassCurve K) [W.IsElliptic]
    (C : MinimalizingHeightChangeAtPPlace v W) :
    (finiteLocalGauge v W C).IsAddHaarMeasure := by
  let V := W.baseChange L
  let T := C.val • V
  let : T.IsMinimal O := C.property
  let : (minimalGaugeOnOriginal v W C).IsAddHaarMeasure := minimalGaugeOnOriginal_isHaar v W C
  have hC := finiteDifferentialScale_pos_finite v C.val
  have hE := finiteEulerMass_pos_finite v T
  exact Measure.IsAddHaarMeasure.smul _ (mul_ne_zero hC.1.ne' (ENNReal.inv_ne_zero.mpr hE.2.ne))
    (ENNReal.mul_ne_top hC.2.ne (ENNReal.inv_ne_top.mpr hE.1.ne'))

end TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic
