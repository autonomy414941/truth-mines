import TruthMines.Core.EuclideanPeriodization

/-!
# Centered-Cube Upper Density and Measurable Colorings of Unit-Distance-Avoiding Sets in `ℝ¹³`

This module instantiates the dimension-generic unit-distance density and measurable coloring
framework from `TruthMines.Core.EuclideanPeriodization` at dimension `d = 13`, exposing
`SpaceThirteen = ℝ¹³`, centered cubes `centeredCube L = [-L/2, L/2]¹³`,
`IsUnitDistanceAvoiding`, `upperCubeDensity`, `unitDistanceSupremeDensity` (`m₁(ℝ¹³)`),
`IsMeasurableUnitDistanceColoring`, and `measurableChromaticNumber` (`χ_m(ℝ¹³)`).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensityThirteenDim

open MeasureTheory Filter Topology Set
open TruthMines.Core.EuclideanPeriodization

/-- Thirteen-dimensional Euclidean space `ℝ¹³` equipped with the `L²` norm. -/
abbrev SpaceThirteen : Type := Space 13

/-- The closed centered cube `[-L / 2, L / 2]¹³` of side length `L` in `ℝ¹³`. -/
abbrev centeredCube (L : ℝ) : Set SpaceThirteen :=
  TruthMines.Core.EuclideanPeriodization.centeredCube 13 L

/-- A subset `A ⊆ ℝ¹³` avoids unit distances if no two points of `A` lie at Euclidean distance `1`. -/
abbrev IsUnitDistanceAvoiding (A : Set SpaceThirteen) : Prop :=
  TruthMines.Core.EuclideanPeriodization.IsUnitDistanceAvoiding A

/-- Normalized volume fraction of `A` inside the centered cube `[-L / 2, L / 2]¹³`. -/
noncomputable abbrev cubeDensityAt (A : Set SpaceThirteen) (L : ℝ) : ℝ :=
  TruthMines.Core.EuclideanPeriodization.cubeDensityAt A L

/-- Centered-cube upper density `d̄(A) = limsup_{L → ∞} vol(A ∩ [-L/2, L/2]¹³) / L¹³`. -/
noncomputable abbrev upperCubeDensity (A : Set SpaceThirteen) : ℝ :=
  TruthMines.Core.EuclideanPeriodization.upperCubeDensity A

/-- The set of centered-cube upper densities of all Lebesgue-measurable unit-distance-avoiding
subsets of `ℝ¹³`. -/
abbrev unitDistanceDensitySet : Set ℝ :=
  TruthMines.Core.EuclideanPeriodization.unitDistanceDensitySet 13

/-- The supreme centered-cube upper density `m₁(ℝ¹³)` over all Lebesgue-measurable
unit-distance-avoiding sets `A ⊆ ℝ¹³`. -/
noncomputable abbrev unitDistanceSupremeDensity : ℝ :=
  TruthMines.Core.EuclideanPeriodization.unitDistanceSupremeDensity 13

/-- A proper Lebesgue-measurable `k`-coloring of the unit-distance graph of `ℝ¹³`: every color
fiber `c ⁻¹' {i}` is Lebesgue-measurable (`NullMeasurableSet · volume`) and no monochromatic pair
lies at Euclidean distance `1`. -/
abbrev IsMeasurableUnitDistanceColoring (k : ℕ) (c : SpaceThirteen → Fin k) : Prop :=
  TruthMines.Core.EuclideanPeriodization.IsMeasurableUnitDistanceColoring k c

/-- The measurable chromatic number `χ_m(ℝ¹³)` of thirteen-dimensional Euclidean space, defined as
`sInf {k : ℕ | ∃ c : SpaceThirteen → Fin k, IsMeasurableUnitDistanceColoring k c}`. -/
noncomputable abbrev measurableChromaticNumber : ℕ :=
  TruthMines.Core.EuclideanPeriodization.measurableChromaticNumber 13

theorem isUnitDistanceAvoiding_empty : IsUnitDistanceAvoiding (∅ : Set SpaceThirteen) :=
  TruthMines.Core.EuclideanPeriodization.isUnitDistanceAvoiding_empty 13

theorem IsUnitDistanceAvoiding.mono {A B : Set SpaceThirteen} (hB : IsUnitDistanceAvoiding B)
    (hAB : A ⊆ B) : IsUnitDistanceAvoiding A :=
  TruthMines.Core.EuclideanPeriodization.IsUnitDistanceAvoiding.mono hB hAB

theorem IsMeasurableUnitDistanceColoring.fiber_avoiding {k : ℕ} {c : SpaceThirteen → Fin k}
    (hc : IsMeasurableUnitDistanceColoring k c) (i : Fin k) :
    IsUnitDistanceAvoiding (c ⁻¹' {i}) :=
  TruthMines.Core.EuclideanPeriodization.IsMeasurableUnitDistanceColoring.fiber_avoiding hc i

theorem centeredCube_eq_preimage_Icc (L : ℝ) :
    centeredCube L =
      WithLp.ofLp ⁻¹' Set.Icc (fun _ : Fin 13 => -(L / 2)) (fun _ : Fin 13 => L / 2) :=
  TruthMines.Core.EuclideanPeriodization.centeredCube_eq_preimage_Icc 13 L

theorem isClosed_centeredCube (L : ℝ) : IsClosed (centeredCube L) :=
  TruthMines.Core.EuclideanPeriodization.isClosed_centeredCube 13 L

theorem measurableSet_centeredCube (L : ℝ) : MeasurableSet (centeredCube L) :=
  TruthMines.Core.EuclideanPeriodization.measurableSet_centeredCube 13 L

theorem volume_centeredCube {L : ℝ} (hL : 0 ≤ L) :
    volume (centeredCube L) = ENNReal.ofReal (L ^ 13) :=
  TruthMines.Core.EuclideanPeriodization.volume_centeredCube 13 hL

theorem volume_centeredCube_lt_top (L : ℝ) :
    volume (centeredCube L) < ⊤ :=
  TruthMines.Core.EuclideanPeriodization.volume_centeredCube_lt_top 13 L

theorem cubeDensityAt_nonneg (A : Set SpaceThirteen) {L : ℝ} (hL : 0 ≤ L) :
    0 ≤ cubeDensityAt A L :=
  TruthMines.Core.EuclideanPeriodization.cubeDensityAt_nonneg A hL

theorem cubeDensityAt_le_one (A : Set SpaceThirteen) {L : ℝ} (hL : 0 < L) :
    cubeDensityAt A L ≤ 1 :=
  TruthMines.Core.EuclideanPeriodization.cubeDensityAt_le_one A hL

theorem isBoundedUnder_cubeDensityAt (A : Set SpaceThirteen) :
    IsBoundedUnder (· ≤ ·) Filter.atTop (cubeDensityAt A) :=
  TruthMines.Core.EuclideanPeriodization.isBoundedUnder_cubeDensityAt A

theorem isCoboundedUnder_cubeDensityAt (A : Set SpaceThirteen) :
    IsCoboundedUnder (· ≤ ·) Filter.atTop (cubeDensityAt A) :=
  TruthMines.Core.EuclideanPeriodization.isCoboundedUnder_cubeDensityAt A

theorem upperCubeDensity_nonneg (A : Set SpaceThirteen) :
    0 ≤ upperCubeDensity A :=
  TruthMines.Core.EuclideanPeriodization.upperCubeDensity_nonneg A

theorem upperCubeDensity_le_one (A : Set SpaceThirteen) :
    upperCubeDensity A ≤ 1 :=
  TruthMines.Core.EuclideanPeriodization.upperCubeDensity_le_one A

theorem upperCubeDensity_empty : upperCubeDensity (∅ : Set SpaceThirteen) = 0 :=
  TruthMines.Core.EuclideanPeriodization.upperCubeDensity_empty 13

theorem nonempty_unitDistanceDensitySet : unitDistanceDensitySet.Nonempty :=
  TruthMines.Core.EuclideanPeriodization.nonempty_unitDistanceDensitySet 13

theorem bddAbove_unitDistanceDensitySet : BddAbove unitDistanceDensitySet :=
  TruthMines.Core.EuclideanPeriodization.bddAbove_unitDistanceDensitySet 13

theorem upperCubeDensity_le_unitDistanceSupremeDensity {A : Set SpaceThirteen}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ unitDistanceSupremeDensity :=
  TruthMines.Core.EuclideanPeriodization.upperCubeDensity_le_unitDistanceSupremeDensity
    hA_meas hA_avoid

/-- **Finite-Additivity Measurable Coloring Obstruction**:
If `unitDistanceSupremeDensity ≤ B` and `c : ℝ¹³ → Fin k` is a proper Lebesgue-measurable
unit-distance coloring, then `1 ≤ (k : ℝ) * B`. -/
theorem one_le_card_mul_of_measurable_coloring {k : ℕ} {c : SpaceThirteen → Fin k}
    (hc : IsMeasurableUnitDistanceColoring k c) {B : ℝ}
    (hB : unitDistanceSupremeDensity ≤ B) :
    (1 : ℝ) ≤ (k : ℝ) * B :=
  TruthMines.Core.EuclideanPeriodization.one_le_card_mul_of_measurable_coloring hc hB

/-- No proper Lebesgue-measurable `k`-coloring of `ℝ¹³` exists whenever `(k : ℝ) * B < 1` and
`unitDistanceSupremeDensity ≤ B`. -/
theorem not_exists_measurable_coloring_of_lt {k : ℕ} {B : ℝ}
    (hB : unitDistanceSupremeDensity ≤ B) (hkB : (k : ℝ) * B < 1) :
    ¬ ∃ c : SpaceThirteen → Fin k, IsMeasurableUnitDistanceColoring k c :=
  TruthMines.Core.EuclideanPeriodization.not_exists_measurable_coloring_of_lt hB hkB

/-- If `c : ℝ¹³ → Fin k` is a proper Lebesgue-measurable coloring and `(m : ℝ) * B < 1` for
`B ≥ m₁(ℝ¹³)` (`B ≥ 0`), then `m + 1 ≤ k`. -/
theorem card_ge_of_measurable_coloring {k m : ℕ} {c : SpaceThirteen → Fin k}
    (hc : IsMeasurableUnitDistanceColoring k c) {B : ℝ}
    (hB : unitDistanceSupremeDensity ≤ B) (hB_nonneg : 0 ≤ B)
    (hmB : (m : ℝ) * B < 1) :
    m + 1 ≤ k :=
  TruthMines.Core.EuclideanPeriodization.card_ge_of_measurable_coloring hc hB hB_nonneg hmB

theorem volume_inter_centeredCube_congr_ae {A B : Set SpaceThirteen}
    (hBA : (B : Set SpaceThirteen) =ᵐ[volume] A) (L : ℝ) :
    volume (B ∩ centeredCube L) = volume (A ∩ centeredCube L) :=
  TruthMines.Core.EuclideanPeriodization.volume_inter_centeredCube_congr_ae hBA L

theorem cubeDensityAt_congr_ae {A B : Set SpaceThirteen}
    (hBA : (B : Set SpaceThirteen) =ᵐ[volume] A) (L : ℝ) :
    cubeDensityAt B L = cubeDensityAt A L :=
  TruthMines.Core.EuclideanPeriodization.cubeDensityAt_congr_ae hBA L

theorem upperCubeDensity_congr_ae {A B : Set SpaceThirteen}
    (hBA : (B : Set SpaceThirteen) =ᵐ[volume] A) :
    upperCubeDensity B = upperCubeDensity A :=
  TruthMines.Core.EuclideanPeriodization.upperCubeDensity_congr_ae hBA

theorem exists_measurable_subset_avoiding_eq_density {A : Set SpaceThirteen}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    ∃ B : Set SpaceThirteen,
      B ⊆ A ∧ MeasurableSet B ∧ IsUnitDistanceAvoiding B ∧
      (∀ L : ℝ, volume (B ∩ centeredCube L) = volume (A ∩ centeredCube L)) ∧
      upperCubeDensity B = upperCubeDensity A :=
  TruthMines.Core.EuclideanPeriodization.exists_measurable_subset_avoiding_eq_density
    hA_meas hA_avoid

theorem upperCubeDensity_le_of_compact_volume_bound_of_measurableSet {B : ℝ}
    (hK_bound : ∀ {L : ℝ}, 0 < L → ∀ {K : Set SpaceThirteen},
      IsCompact K → K ⊆ centeredCube L → IsUnitDistanceAvoiding K →
        (volume K).toReal ≤ B * (L + 2) ^ 13)
    {A : Set SpaceThirteen} (hA_meas : MeasurableSet A) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ B :=
  TruthMines.Core.EuclideanPeriodization.upperCubeDensity_le_of_compact_volume_bound_of_measurableSet
    hK_bound hA_meas hA_avoid

theorem upperCubeDensity_le_of_compact_volume_bound {B : ℝ}
    (hK_bound : ∀ {L : ℝ}, 0 < L → ∀ {K : Set SpaceThirteen},
      IsCompact K → K ⊆ centeredCube L → IsUnitDistanceAvoiding K →
        (volume K).toReal ≤ B * (L + 2) ^ 13)
    {A : Set SpaceThirteen} (hA_meas : NullMeasurableSet A volume)
    (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ B :=
  TruthMines.Core.EuclideanPeriodization.upperCubeDensity_le_of_compact_volume_bound
    hK_bound hA_meas hA_avoid

theorem unitDistanceSupremeDensity_le_of_compact_volume_bound {B : ℝ}
    (hK_bound : ∀ {L : ℝ}, 0 < L → ∀ {K : Set SpaceThirteen},
      IsCompact K → K ⊆ centeredCube L → IsUnitDistanceAvoiding K →
        (volume K).toReal ≤ B * (L + 2) ^ 13) :
    unitDistanceSupremeDensity ≤ B :=
  TruthMines.Core.EuclideanPeriodization.unitDistanceSupremeDensity_le_of_compact_volume_bound
    hK_bound

/-- Explicit finite proper Borel coloring of `ℝ¹³` using a periodic grid of side `1 / 8` and
period `2` (`16` colors per coordinate, `16¹³` colors total). -/
abbrev intModSixteenFin (n : ℤ) : Fin 16 :=
  intModFin 16 n

noncomputable abbrev boxColorCoord (x : ℝ) : Fin 16 :=
  TruthMines.Core.EuclideanPeriodization.boxColorCoord 8 x

theorem measurable_boxColorCoord : Measurable boxColorCoord :=
  TruthMines.Core.EuclideanPeriodization.measurable_boxColorCoord 8

theorem boxColorCoord_avoid_unit {x y : SpaceThirteen}
    (heq : ∀ i : Fin 13, boxColorCoord (x i) = boxColorCoord (y i)) :
    dist x y ≠ 1 :=
  TruthMines.Core.EuclideanPeriodization.boxColorCoord_avoid_unit (m := 8) (by decide) heq

theorem exists_measurableUnitDistanceColoring :
    ∃ k : ℕ, ∃ c : SpaceThirteen → Fin k, IsMeasurableUnitDistanceColoring k c :=
  TruthMines.Core.EuclideanPeriodization.exists_measurableUnitDistanceColoring 13

/-- **Unconditional Lower Bound on `measurableChromaticNumber` (`χ_m(ℝ¹³) ≥ m + 1`)**:
Whenever `unitDistanceSupremeDensity ≤ B` (`B ≥ 0`) and `(m : ℝ) * B < 1`, the measurable
chromatic number `measurableChromaticNumber` of `ℝ¹³` is unconditionally at least `m + 1`. -/
theorem measurableChromaticNumber_ge_of_supreme_le {m : ℕ} {B : ℝ}
    (hB : unitDistanceSupremeDensity ≤ B) (hB_nonneg : 0 ≤ B)
    (hmB : (m : ℝ) * B < 1) :
    m + 1 ≤ measurableChromaticNumber :=
  TruthMines.Core.EuclideanPeriodization.measurableChromaticNumber_ge_of_supreme_le
    hB hB_nonneg hmB

end TruthMines.UnitDistanceDensityThirteenDim
