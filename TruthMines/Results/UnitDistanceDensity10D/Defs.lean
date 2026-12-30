module

public import TruthMines.Results.UnitDistanceDensity10D.Statement
public import TruthMines.Core.Geometry.EuclideanPeriodization

/-!
# Centered-Cube Upper Density and Measurable Colorings of Unit-Distance-Avoiding Sets in `ℝ¹⁰`

This module instantiates the dimension-generic unit-distance density and measurable coloring
framework from `TruthMines.Core.Geometry.EuclideanPeriodization` at dimension `d = 10`, exposing
`Space10 = ℝ¹⁰`, centered cubes `centeredCube L = [-L/2, L/2]¹⁰`, `IsUnitDistanceAvoiding`,
`upperCubeDensity`, `unitDistanceSupremeDensity` (`m₁(ℝ¹⁰)`), `IsMeasurableUnitDistanceColoring`,
and `measurableChromaticNumber` (`χ_m(ℝ¹⁰)`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity10D

open MeasureTheory Filter Topology Set
open TruthMines.Core.Geometry.EuclideanPeriodization

theorem isUnitDistanceAvoiding_empty : IsUnitDistanceAvoiding (∅ : Set Space10) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.isUnitDistanceAvoiding_empty 10

theorem IsUnitDistanceAvoiding.mono {A B : Set Space10} (hB : IsUnitDistanceAvoiding B)
    (hAB : A ⊆ B) : IsUnitDistanceAvoiding A :=
  TruthMines.Core.Geometry.EuclideanPeriodization.IsUnitDistanceAvoiding.mono hB hAB

theorem IsMeasurableUnitDistanceColoring.fiber_avoiding {k : ℕ} {c : Space10 → Fin k}
    (hc : IsMeasurableUnitDistanceColoring k c) (i : Fin k) :
    IsUnitDistanceAvoiding (c ⁻¹' {i}) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.IsMeasurableUnitDistanceColoring.fiber_avoiding hc i

theorem centeredCube_eq_preimage_Icc (L : ℝ) :
    centeredCube L =
      WithLp.ofLp ⁻¹' Set.Icc (fun _ : Fin 10 => -(L / 2)) (fun _ : Fin 10 => L / 2) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.centeredCube_eq_preimage_Icc 10 L

theorem isClosed_centeredCube (L : ℝ) : IsClosed (centeredCube L) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.isClosed_centeredCube 10 L

theorem measurableSet_centeredCube (L : ℝ) : MeasurableSet (centeredCube L) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.measurableSet_centeredCube 10 L

theorem volume_centeredCube {L : ℝ} (hL : 0 ≤ L) :
    volume (centeredCube L) = ENNReal.ofReal (L ^ 10) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.volume_centeredCube 10 hL

theorem volume_centeredCube_lt_top (L : ℝ) :
    volume (centeredCube L) < ⊤ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.volume_centeredCube_lt_top 10 L

theorem cubeDensityAt_nonneg (A : Set Space10) {L : ℝ} (hL : 0 ≤ L) :
    0 ≤ cubeDensityAt A L :=
  TruthMines.Core.Geometry.EuclideanPeriodization.cubeDensityAt_nonneg A hL

theorem cubeDensityAt_le_one (A : Set Space10) {L : ℝ} (hL : 0 < L) :
    cubeDensityAt A L ≤ 1 :=
  TruthMines.Core.Geometry.EuclideanPeriodization.cubeDensityAt_le_one A hL

theorem isBoundedUnder_cubeDensityAt (A : Set Space10) :
    IsBoundedUnder (· ≤ ·) Filter.atTop (cubeDensityAt A) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.isBoundedUnder_cubeDensityAt A

theorem isCoboundedUnder_cubeDensityAt (A : Set Space10) :
    IsCoboundedUnder (· ≤ ·) Filter.atTop (cubeDensityAt A) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.isCoboundedUnder_cubeDensityAt A

theorem upperCubeDensity_nonneg (A : Set Space10) :
    0 ≤ upperCubeDensity A :=
  TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity_nonneg A

theorem upperCubeDensity_le_one (A : Set Space10) :
    upperCubeDensity A ≤ 1 :=
  TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity_le_one A

theorem upperCubeDensity_empty : upperCubeDensity (∅ : Set Space10) = 0 :=
  TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity_empty 10

theorem nonempty_unitDistanceDensitySet : unitDistanceDensitySet.Nonempty :=
  TruthMines.Core.Geometry.EuclideanPeriodization.nonempty_unitDistanceDensitySet 10

theorem bddAbove_unitDistanceDensitySet : BddAbove unitDistanceDensitySet :=
  TruthMines.Core.Geometry.EuclideanPeriodization.bddAbove_unitDistanceDensitySet 10

theorem upperCubeDensity_le_unitDistanceSupremeDensity {A : Set Space10}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ unitDistanceSupremeDensity :=
  TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity_le_unitDistanceSupremeDensity
    hA_meas hA_avoid

/-- **Finite-Additivity Measurable Coloring Obstruction**:
If `unitDistanceSupremeDensity ≤ B` and `c : ℝ¹⁰ → Fin k` is a proper Lebesgue-measurable
unit-distance coloring, then `1 ≤ (k : ℝ) * B`. -/
theorem one_le_card_mul_of_measurable_coloring {k : ℕ} {c : Space10 → Fin k}
    (hc : IsMeasurableUnitDistanceColoring k c) {B : ℝ}
    (hB : unitDistanceSupremeDensity ≤ B) :
    (1 : ℝ) ≤ (k : ℝ) * B :=
  TruthMines.Core.Geometry.EuclideanPeriodization.one_le_card_mul_of_measurable_coloring hc hB

/-- No proper Lebesgue-measurable `k`-coloring of `ℝ¹⁰` exists whenever `(k : ℝ) * B < 1` and
`unitDistanceSupremeDensity ≤ B`. -/
theorem not_exists_measurable_coloring_of_lt {k : ℕ} {B : ℝ}
    (hB : unitDistanceSupremeDensity ≤ B) (hkB : (k : ℝ) * B < 1) :
    ¬ ∃ c : Space10 → Fin k, IsMeasurableUnitDistanceColoring k c :=
  TruthMines.Core.Geometry.EuclideanPeriodization.not_exists_measurable_coloring_of_lt hB hkB

/-- If `c : ℝ¹⁰ → Fin k` is a proper Lebesgue-measurable coloring and `(m : ℝ) * B < 1` for
`B ≥ m₁(ℝ¹⁰)` (`B ≥ 0`), then `m + 1 ≤ k`. -/
theorem card_ge_of_measurable_coloring {k m : ℕ} {c : Space10 → Fin k}
    (hc : IsMeasurableUnitDistanceColoring k c) {B : ℝ}
    (hB : unitDistanceSupremeDensity ≤ B) (hB_nonneg : 0 ≤ B)
    (hmB : (m : ℝ) * B < 1) :
    m + 1 ≤ k :=
  TruthMines.Core.Geometry.EuclideanPeriodization.card_ge_of_measurable_coloring hc hB hB_nonneg hmB

theorem volume_inter_centeredCube_congr_ae {A B : Set Space10}
    (hBA : (B : Set Space10) =ᵐ[volume] A) (L : ℝ) :
    volume (B ∩ centeredCube L) = volume (A ∩ centeredCube L) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.volume_inter_centeredCube_congr_ae hBA L

theorem cubeDensityAt_congr_ae {A B : Set Space10}
    (hBA : (B : Set Space10) =ᵐ[volume] A) (L : ℝ) :
    cubeDensityAt B L = cubeDensityAt A L :=
  TruthMines.Core.Geometry.EuclideanPeriodization.cubeDensityAt_congr_ae hBA L

theorem upperCubeDensity_congr_ae {A B : Set Space10}
    (hBA : (B : Set Space10) =ᵐ[volume] A) :
    upperCubeDensity B = upperCubeDensity A :=
  TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity_congr_ae hBA

theorem exists_measurable_subset_avoiding_eq_density {A : Set Space10}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    ∃ B : Set Space10,
      B ⊆ A ∧ MeasurableSet B ∧ IsUnitDistanceAvoiding B ∧
      (∀ L : ℝ, volume (B ∩ centeredCube L) = volume (A ∩ centeredCube L)) ∧
      upperCubeDensity B = upperCubeDensity A :=
  TruthMines.Core.Geometry.EuclideanPeriodization.exists_measurable_subset_avoiding_eq_density
    hA_meas hA_avoid

theorem upperCubeDensity_le_of_compact_volume_bound_of_measurableSet {B : ℝ}
    (hK_bound : ∀ {L : ℝ}, 0 < L → ∀ {K : Set Space10},
      IsCompact K → K ⊆ centeredCube L → IsUnitDistanceAvoiding K →
        (volume K).toReal ≤ B * (L + 2) ^ 10)
    {A : Set Space10} (hA_meas : MeasurableSet A) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ B :=
  TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity_le_of_compact_volume_bound_of_measurableSet
    hK_bound hA_meas hA_avoid

theorem upperCubeDensity_le_of_compact_volume_bound {B : ℝ}
    (hK_bound : ∀ {L : ℝ}, 0 < L → ∀ {K : Set Space10},
      IsCompact K → K ⊆ centeredCube L → IsUnitDistanceAvoiding K →
        (volume K).toReal ≤ B * (L + 2) ^ 10)
    {A : Set Space10} (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ B :=
  TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity_le_of_compact_volume_bound
    hK_bound hA_meas hA_avoid

theorem unitDistanceSupremeDensity_le_of_compact_volume_bound {B : ℝ}
    (hK_bound : ∀ {L : ℝ}, 0 < L → ∀ {K : Set Space10},
      IsCompact K → K ⊆ centeredCube L → IsUnitDistanceAvoiding K →
        (volume K).toReal ≤ B * (L + 2) ^ 10) :
    unitDistanceSupremeDensity ≤ B :=
  TruthMines.Core.Geometry.EuclideanPeriodization.unitDistanceSupremeDensity_le_of_compact_volume_bound
    hK_bound

/-- Explicit finite proper Borel coloring of `ℝ¹⁰` using a periodic grid of side `1 / 4` and
period `2` (`8` colors per coordinate, `8¹⁰ = 1073741824` colors total). -/
noncomputable abbrev boxColorCoord (x : ℝ) : Fin 8 :=
  TruthMines.Core.Geometry.EuclideanPeriodization.boxColorCoord 4 x

theorem measurable_boxColorCoord : Measurable boxColorCoord :=
  TruthMines.Core.Geometry.EuclideanPeriodization.measurable_boxColorCoord 4

theorem boxColorCoord_avoid_unit {x y : Space10}
    (heq : ∀ i : Fin 10, boxColorCoord (x i) = boxColorCoord (y i)) :
    dist x y ≠ 1 :=
  TruthMines.Core.Geometry.EuclideanPeriodization.boxColorCoord_avoid_unit (m := 4) (by decide) heq

theorem exists_measurableUnitDistanceColoring :
    ∃ k : ℕ, ∃ c : Space10 → Fin k, IsMeasurableUnitDistanceColoring k c :=
  TruthMines.Core.Geometry.EuclideanPeriodization.exists_measurableUnitDistanceColoring 10

/-- **Unconditional Lower Bound on `measurableChromaticNumber` (`χ_m(ℝ¹⁰) ≥ m + 1`)**:
Whenever `unitDistanceSupremeDensity ≤ B` (`B ≥ 0`) and `(m : ℝ) * B < 1`, the measurable
chromatic number `measurableChromaticNumber` of `ℝ¹⁰` is unconditionally at least `m + 1`. -/
theorem measurableChromaticNumber_ge_of_supreme_le {m : ℕ} {B : ℝ}
    (hB : unitDistanceSupremeDensity ≤ B) (hB_nonneg : 0 ≤ B)
    (hmB : (m : ℝ) * B < 1) :
    m + 1 ≤ measurableChromaticNumber :=
  TruthMines.Core.Geometry.EuclideanPeriodization.measurableChromaticNumber_ge_of_supreme_le hB hB_nonneg hmB

end TruthMines.UnitDistanceDensity10D
