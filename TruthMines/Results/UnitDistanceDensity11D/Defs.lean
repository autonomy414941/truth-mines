module

public import TruthMines.Results.UnitDistanceDensity11D.Statement
public import TruthMines.Core.Geometry.EuclideanPeriodization

/-!
# Centered-Cube Upper Density and Measurable Colorings of Unit-Distance-Avoiding Sets in `ℝ¹¹`

This module instantiates the dimension-generic unit-distance density and measurable coloring
framework from `TruthMines.Core.Geometry.EuclideanPeriodization` at dimension `d = 11`, exposing
`Space11 = ℝ¹¹`, centered cubes `centeredCube L = [-L/2, L/2]¹¹`, `IsUnitDistanceAvoiding`,
`upperCubeDensity`, `unitDistanceSupremeDensity` (`m₁(ℝ¹¹)`), `IsMeasurableUnitDistanceColoring`,
and `measurableChromaticNumber` (`χ_m(ℝ¹¹)`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity11D

open MeasureTheory Filter Topology Set
open TruthMines.Core.Geometry.EuclideanPeriodization

theorem isUnitDistanceAvoiding_empty : IsUnitDistanceAvoiding (∅ : Set Space11) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.isUnitDistanceAvoiding_empty 11

theorem IsUnitDistanceAvoiding.mono {A B : Set Space11} (hB : IsUnitDistanceAvoiding B)
    (hAB : A ⊆ B) : IsUnitDistanceAvoiding A :=
  TruthMines.Core.Geometry.EuclideanPeriodization.IsUnitDistanceAvoiding.mono hB hAB

theorem IsMeasurableUnitDistanceColoring.fiber_avoiding {k : ℕ} {c : Space11 → Fin k}
    (hc : IsMeasurableUnitDistanceColoring k c) (i : Fin k) :
    IsUnitDistanceAvoiding (c ⁻¹' {i}) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.IsMeasurableUnitDistanceColoring.fiber_avoiding hc i

theorem centeredCube_eq_preimage_Icc (L : ℝ) :
    centeredCube L =
      WithLp.ofLp ⁻¹' Set.Icc (fun _ : Fin 11 => -(L / 2)) (fun _ : Fin 11 => L / 2) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.centeredCube_eq_preimage_Icc 11 L

theorem isClosed_centeredCube (L : ℝ) : IsClosed (centeredCube L) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.isClosed_centeredCube 11 L

theorem measurableSet_centeredCube (L : ℝ) : MeasurableSet (centeredCube L) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.measurableSet_centeredCube 11 L

theorem volume_centeredCube {L : ℝ} (hL : 0 ≤ L) :
    volume (centeredCube L) = ENNReal.ofReal (L ^ 11) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.volume_centeredCube 11 hL

theorem volume_centeredCube_lt_top (L : ℝ) :
    volume (centeredCube L) < ⊤ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.volume_centeredCube_lt_top 11 L

theorem cubeDensityAt_nonneg (A : Set Space11) {L : ℝ} (hL : 0 ≤ L) :
    0 ≤ cubeDensityAt A L :=
  TruthMines.Core.Geometry.EuclideanPeriodization.cubeDensityAt_nonneg A hL

theorem cubeDensityAt_le_one (A : Set Space11) {L : ℝ} (hL : 0 < L) :
    cubeDensityAt A L ≤ 1 :=
  TruthMines.Core.Geometry.EuclideanPeriodization.cubeDensityAt_le_one A hL

theorem isBoundedUnder_cubeDensityAt (A : Set Space11) :
    IsBoundedUnder (· ≤ ·) Filter.atTop (cubeDensityAt A) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.isBoundedUnder_cubeDensityAt A

theorem isCoboundedUnder_cubeDensityAt (A : Set Space11) :
    IsCoboundedUnder (· ≤ ·) Filter.atTop (cubeDensityAt A) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.isCoboundedUnder_cubeDensityAt A

theorem upperCubeDensity_nonneg (A : Set Space11) :
    0 ≤ upperCubeDensity A :=
  TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity_nonneg A

theorem upperCubeDensity_le_one (A : Set Space11) :
    upperCubeDensity A ≤ 1 :=
  TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity_le_one A

theorem upperCubeDensity_empty : upperCubeDensity (∅ : Set Space11) = 0 :=
  TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity_empty 11

theorem nonempty_unitDistanceDensitySet : unitDistanceDensitySet.Nonempty :=
  TruthMines.Core.Geometry.EuclideanPeriodization.nonempty_unitDistanceDensitySet 11

theorem bddAbove_unitDistanceDensitySet : BddAbove unitDistanceDensitySet :=
  TruthMines.Core.Geometry.EuclideanPeriodization.bddAbove_unitDistanceDensitySet 11

theorem upperCubeDensity_le_unitDistanceSupremeDensity {A : Set Space11}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ unitDistanceSupremeDensity :=
  TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity_le_unitDistanceSupremeDensity
    hA_meas hA_avoid

/-- **Finite-Additivity Measurable Coloring Obstruction**:
If `unitDistanceSupremeDensity ≤ B` and `c : ℝ¹¹ → Fin k` is a proper Lebesgue-measurable
unit-distance coloring, then `1 ≤ (k : ℝ) * B`. -/
theorem one_le_card_mul_of_measurable_coloring {k : ℕ} {c : Space11 → Fin k}
    (hc : IsMeasurableUnitDistanceColoring k c) {B : ℝ}
    (hB : unitDistanceSupremeDensity ≤ B) :
    (1 : ℝ) ≤ (k : ℝ) * B :=
  TruthMines.Core.Geometry.EuclideanPeriodization.one_le_card_mul_of_measurable_coloring hc hB

/-- No proper Lebesgue-measurable `k`-coloring of `ℝ¹¹` exists whenever `(k : ℝ) * B < 1` and
`unitDistanceSupremeDensity ≤ B`. -/
theorem not_exists_measurable_coloring_of_lt {k : ℕ} {B : ℝ}
    (hB : unitDistanceSupremeDensity ≤ B) (hkB : (k : ℝ) * B < 1) :
    ¬ ∃ c : Space11 → Fin k, IsMeasurableUnitDistanceColoring k c :=
  TruthMines.Core.Geometry.EuclideanPeriodization.not_exists_measurable_coloring_of_lt hB hkB

/-- If `c : ℝ¹¹ → Fin k` is a proper Lebesgue-measurable coloring and `(m : ℝ) * B < 1` for
`B ≥ m₁(ℝ¹¹)` (`B ≥ 0`), then `m + 1 ≤ k`. -/
theorem card_ge_of_measurable_coloring {k m : ℕ} {c : Space11 → Fin k}
    (hc : IsMeasurableUnitDistanceColoring k c) {B : ℝ}
    (hB : unitDistanceSupremeDensity ≤ B) (hB_nonneg : 0 ≤ B)
    (hmB : (m : ℝ) * B < 1) :
    m + 1 ≤ k :=
  TruthMines.Core.Geometry.EuclideanPeriodization.card_ge_of_measurable_coloring hc hB hB_nonneg hmB

theorem volume_inter_centeredCube_congr_ae {A B : Set Space11}
    (hBA : (B : Set Space11) =ᵐ[volume] A) (L : ℝ) :
    volume (B ∩ centeredCube L) = volume (A ∩ centeredCube L) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.volume_inter_centeredCube_congr_ae hBA L

theorem cubeDensityAt_congr_ae {A B : Set Space11}
    (hBA : (B : Set Space11) =ᵐ[volume] A) (L : ℝ) :
    cubeDensityAt B L = cubeDensityAt A L :=
  TruthMines.Core.Geometry.EuclideanPeriodization.cubeDensityAt_congr_ae hBA L

theorem upperCubeDensity_congr_ae {A B : Set Space11}
    (hBA : (B : Set Space11) =ᵐ[volume] A) :
    upperCubeDensity B = upperCubeDensity A :=
  TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity_congr_ae hBA

theorem exists_measurable_subset_avoiding_eq_density {A : Set Space11}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    ∃ B : Set Space11,
      B ⊆ A ∧ MeasurableSet B ∧ IsUnitDistanceAvoiding B ∧
      (∀ L : ℝ, volume (B ∩ centeredCube L) = volume (A ∩ centeredCube L)) ∧
      upperCubeDensity B = upperCubeDensity A :=
  TruthMines.Core.Geometry.EuclideanPeriodization.exists_measurable_subset_avoiding_eq_density
    hA_meas hA_avoid

theorem upperCubeDensity_le_of_compact_volume_bound_of_measurableSet {B : ℝ}
    (hK_bound : ∀ {L : ℝ}, 0 < L → ∀ {K : Set Space11},
      IsCompact K → K ⊆ centeredCube L → IsUnitDistanceAvoiding K →
        (volume K).toReal ≤ B * (L + 2) ^ 11)
    {A : Set Space11} (hA_meas : MeasurableSet A) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ B :=
  TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity_le_of_compact_volume_bound_of_measurableSet
    hK_bound hA_meas hA_avoid

theorem upperCubeDensity_le_of_compact_volume_bound {B : ℝ}
    (hK_bound : ∀ {L : ℝ}, 0 < L → ∀ {K : Set Space11},
      IsCompact K → K ⊆ centeredCube L → IsUnitDistanceAvoiding K →
        (volume K).toReal ≤ B * (L + 2) ^ 11)
    {A : Set Space11} (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ B :=
  TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity_le_of_compact_volume_bound
    hK_bound hA_meas hA_avoid

theorem unitDistanceSupremeDensity_le_of_compact_volume_bound {B : ℝ}
    (hK_bound : ∀ {L : ℝ}, 0 < L → ∀ {K : Set Space11},
      IsCompact K → K ⊆ centeredCube L → IsUnitDistanceAvoiding K →
        (volume K).toReal ≤ B * (L + 2) ^ 11) :
    unitDistanceSupremeDensity ≤ B :=
  TruthMines.Core.Geometry.EuclideanPeriodization.unitDistanceSupremeDensity_le_of_compact_volume_bound
    hK_bound

/-- Explicit finite proper Borel coloring of `ℝ¹¹` using a periodic grid of side `1 / 8` and
period `2` (`16` colors per coordinate, `16¹¹` colors total). -/
abbrev intMod16Fin (n : ℤ) : Fin 16 :=
  intModFin 16 n

noncomputable abbrev boxColorCoord (x : ℝ) : Fin 16 :=
  TruthMines.Core.Geometry.EuclideanPeriodization.boxColorCoord 8 x

theorem measurable_boxColorCoord : Measurable boxColorCoord :=
  TruthMines.Core.Geometry.EuclideanPeriodization.measurable_boxColorCoord 8

theorem boxColorCoord_avoid_unit {x y : Space11}
    (heq : ∀ i : Fin 11, boxColorCoord (x i) = boxColorCoord (y i)) :
    dist x y ≠ 1 :=
  TruthMines.Core.Geometry.EuclideanPeriodization.boxColorCoord_avoid_unit (m := 8) (by decide) heq

theorem exists_measurableUnitDistanceColoring :
    ∃ k : ℕ, ∃ c : Space11 → Fin k, IsMeasurableUnitDistanceColoring k c :=
  TruthMines.Core.Geometry.EuclideanPeriodization.exists_measurableUnitDistanceColoring 11

/-- **Unconditional Lower Bound on `measurableChromaticNumber` (`χ_m(ℝ¹¹) ≥ m + 1`)**:
Whenever `unitDistanceSupremeDensity ≤ B` (`B ≥ 0`) and `(m : ℝ) * B < 1`, the measurable
chromatic number `measurableChromaticNumber` of `ℝ¹¹` is unconditionally at least `m + 1`. -/
theorem measurableChromaticNumber_ge_of_supreme_le {m : ℕ} {B : ℝ}
    (hB : unitDistanceSupremeDensity ≤ B) (hB_nonneg : 0 ≤ B)
    (hmB : (m : ℝ) * B < 1) :
    m + 1 ≤ measurableChromaticNumber :=
  TruthMines.Core.Geometry.EuclideanPeriodization.measurableChromaticNumber_ge_of_supreme_le hB hB_nonneg hmB

end TruthMines.Results.UnitDistanceDensity11D
