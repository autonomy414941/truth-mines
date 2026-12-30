module

public import TruthMines.Results.UnitDistanceDensity5D.Statement

/-!
# Centered-Cube Upper Density and Measurable Colorings of Unit-Distance-Avoiding Sets in `ℝ⁵`

Building on `Space5`, `IsUnitDistanceAvoiding`, `upperCubeDensity`,
`unitDistanceSupremeDensity` (`m₁(ℝ⁵)`), `IsMeasurableUnitDistanceColoring`, and
`measurableChromaticNumber` (`χ_m(ℝ⁵)`) from `Statement.lean`, this module provides auxiliary
centered-cube, periodization, and density reduction lemmas at dimension `d = 5`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity5D

open MeasureTheory Filter Topology Set
open TruthMines.Core.Geometry.EuclideanPeriodization

/-- The closed centered cube `[-L / 2, L / 2]⁵` of side length `L` in `ℝ⁵`. -/
abbrev centeredCube (L : ℝ) : Set Space5 :=
  TruthMines.Core.Geometry.EuclideanPeriodization.centeredCube 5 L

/-- Normalized volume fraction of `A` inside the centered cube `[-L / 2, L / 2]⁵`. -/
noncomputable abbrev cubeDensityAt (A : Set Space5) (L : ℝ) : ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.cubeDensityAt A L

/-- Centered-cube upper density `d̄(A) = limsup_{L → ∞} vol(A ∩ [-L/2, L/2]⁵) / L⁵`. -/
noncomputable abbrev upperCubeDensity (A : Set Space5) : ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity A

/-- The set of centered-cube upper densities of all Lebesgue-measurable unit-distance-avoiding
subsets of `ℝ⁵`. -/
abbrev unitDistanceDensitySet : Set ℝ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.unitDistanceDensitySet 5

/-- A proper Lebesgue-measurable `k`-coloring of the unit-distance graph of `ℝ⁵`: every color
fiber `c ⁻¹' {i}` is Lebesgue-measurable (`NullMeasurableSet · volume`) and no monochromatic pair
lies at Euclidean distance `1`. -/
abbrev IsMeasurableUnitDistanceColoring (k : ℕ) (c : Space5 → Fin k) : Prop :=
  TruthMines.Core.Geometry.EuclideanPeriodization.IsMeasurableUnitDistanceColoring k c

/-- The measurable chromatic number `χ_m(ℝ⁵)` of five-dimensional Euclidean space, defined as
`sInf {k : ℕ | ∃ c : Space5 → Fin k, IsMeasurableUnitDistanceColoring k c}`. -/
noncomputable abbrev measurableChromaticNumber : ℕ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.measurableChromaticNumber 5

theorem isUnitDistanceAvoiding_empty : IsUnitDistanceAvoiding (∅ : Set Space5) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.isUnitDistanceAvoiding_empty 5

theorem IsUnitDistanceAvoiding.mono {A B : Set Space5} (hB : IsUnitDistanceAvoiding B)
    (hAB : A ⊆ B) : IsUnitDistanceAvoiding A :=
  TruthMines.Core.Geometry.EuclideanPeriodization.IsUnitDistanceAvoiding.mono hB hAB

theorem IsMeasurableUnitDistanceColoring.fiber_avoiding {k : ℕ} {c : Space5 → Fin k}
    (hc : IsMeasurableUnitDistanceColoring k c) (i : Fin k) :
    IsUnitDistanceAvoiding (c ⁻¹' {i}) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.IsMeasurableUnitDistanceColoring.fiber_avoiding hc i

theorem centeredCube_eq_preimage_Icc (L : ℝ) :
    centeredCube L =
      WithLp.ofLp ⁻¹' Set.Icc (fun _ : Fin 5 => -(L / 2)) (fun _ : Fin 5 => L / 2) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.centeredCube_eq_preimage_Icc 5 L

theorem isClosed_centeredCube (L : ℝ) : IsClosed (centeredCube L) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.isClosed_centeredCube 5 L

theorem measurableSet_centeredCube (L : ℝ) : MeasurableSet (centeredCube L) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.measurableSet_centeredCube 5 L

theorem volume_centeredCube {L : ℝ} (hL : 0 ≤ L) :
    volume (centeredCube L) = ENNReal.ofReal (L ^ 5) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.volume_centeredCube 5 hL

theorem volume_centeredCube_lt_top (L : ℝ) :
    volume (centeredCube L) < ⊤ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.volume_centeredCube_lt_top 5 L

theorem cubeDensityAt_nonneg (A : Set Space5) {L : ℝ} (hL : 0 ≤ L) :
    0 ≤ cubeDensityAt A L :=
  TruthMines.Core.Geometry.EuclideanPeriodization.cubeDensityAt_nonneg A hL

theorem cubeDensityAt_le_one (A : Set Space5) {L : ℝ} (hL : 0 < L) :
    cubeDensityAt A L ≤ 1 :=
  TruthMines.Core.Geometry.EuclideanPeriodization.cubeDensityAt_le_one A hL

theorem isBoundedUnder_cubeDensityAt (A : Set Space5) :
    IsBoundedUnder (· ≤ ·) Filter.atTop (cubeDensityAt A) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.isBoundedUnder_cubeDensityAt A

theorem isCoboundedUnder_cubeDensityAt (A : Set Space5) :
    IsCoboundedUnder (· ≤ ·) Filter.atTop (cubeDensityAt A) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.isCoboundedUnder_cubeDensityAt A

theorem upperCubeDensity_nonneg (A : Set Space5) :
    0 ≤ upperCubeDensity A :=
  TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity_nonneg A

theorem upperCubeDensity_le_one (A : Set Space5) :
    upperCubeDensity A ≤ 1 :=
  TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity_le_one A

theorem upperCubeDensity_empty : upperCubeDensity (∅ : Set Space5) = 0 :=
  TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity_empty 5

theorem nonempty_unitDistanceDensitySet : unitDistanceDensitySet.Nonempty :=
  TruthMines.Core.Geometry.EuclideanPeriodization.nonempty_unitDistanceDensitySet 5

theorem bddAbove_unitDistanceDensitySet : BddAbove unitDistanceDensitySet :=
  TruthMines.Core.Geometry.EuclideanPeriodization.bddAbove_unitDistanceDensitySet 5

theorem upperCubeDensity_le_unitDistanceSupremeDensity {A : Set Space5}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ unitDistanceSupremeDensity :=
  TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity_le_unitDistanceSupremeDensity
    hA_meas hA_avoid

/-- **Finite-Additivity Measurable Coloring Obstruction**:
If `unitDistanceSupremeDensity ≤ B` and `c : ℝ⁵ → Fin k` is a proper Lebesgue-measurable
unit-distance coloring, then `1 ≤ (k : ℝ) * B`. -/
theorem one_le_card_mul_of_measurable_coloring {k : ℕ} {c : Space5 → Fin k}
    (hc : IsMeasurableUnitDistanceColoring k c) {B : ℝ}
    (hB : unitDistanceSupremeDensity ≤ B) :
    (1 : ℝ) ≤ (k : ℝ) * B :=
  TruthMines.Core.Geometry.EuclideanPeriodization.one_le_card_mul_of_measurable_coloring hc hB

/-- No proper Lebesgue-measurable `k`-coloring of `ℝ⁵` exists whenever `(k : ℝ) * B < 1` and
`unitDistanceSupremeDensity ≤ B`. -/
theorem not_exists_measurable_coloring_of_lt {k : ℕ} {B : ℝ}
    (hB : unitDistanceSupremeDensity ≤ B) (hkB : (k : ℝ) * B < 1) :
    ¬ ∃ c : Space5 → Fin k, IsMeasurableUnitDistanceColoring k c :=
  TruthMines.Core.Geometry.EuclideanPeriodization.not_exists_measurable_coloring_of_lt hB hkB

/-- If `c : ℝ⁵ → Fin k` is a proper Lebesgue-measurable coloring and `(m : ℝ) * B < 1` for
`B ≥ m₁(ℝ⁵)` (`B ≥ 0`), then `m + 1 ≤ k`. -/
theorem card_ge_of_measurable_coloring {k m : ℕ} {c : Space5 → Fin k}
    (hc : IsMeasurableUnitDistanceColoring k c) {B : ℝ}
    (hB : unitDistanceSupremeDensity ≤ B) (hB_nonneg : 0 ≤ B)
    (hmB : (m : ℝ) * B < 1) :
    m + 1 ≤ k :=
  TruthMines.Core.Geometry.EuclideanPeriodization.card_ge_of_measurable_coloring hc hB hB_nonneg hmB

theorem volume_inter_centeredCube_congr_ae {A B : Set Space5}
    (hBA : (B : Set Space5) =ᵐ[volume] A) (L : ℝ) :
    volume (B ∩ centeredCube L) = volume (A ∩ centeredCube L) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.volume_inter_centeredCube_congr_ae hBA L

theorem cubeDensityAt_congr_ae {A B : Set Space5}
    (hBA : (B : Set Space5) =ᵐ[volume] A) (L : ℝ) :
    cubeDensityAt B L = cubeDensityAt A L :=
  TruthMines.Core.Geometry.EuclideanPeriodization.cubeDensityAt_congr_ae hBA L

theorem upperCubeDensity_congr_ae {A B : Set Space5}
    (hBA : (B : Set Space5) =ᵐ[volume] A) :
    upperCubeDensity B = upperCubeDensity A :=
  TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity_congr_ae hBA

theorem exists_measurable_subset_avoiding_eq_density {A : Set Space5}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    ∃ B : Set Space5,
      B ⊆ A ∧ MeasurableSet B ∧ IsUnitDistanceAvoiding B ∧
      (∀ L : ℝ, volume (B ∩ centeredCube L) = volume (A ∩ centeredCube L)) ∧
      upperCubeDensity B = upperCubeDensity A :=
  TruthMines.Core.Geometry.EuclideanPeriodization.exists_measurable_subset_avoiding_eq_density
    hA_meas hA_avoid

theorem upperCubeDensity_le_of_compact_volume_bound_of_measurableSet {B : ℝ}
    (hK_bound : ∀ {L : ℝ}, 0 < L → ∀ {K : Set Space5},
      IsCompact K → K ⊆ centeredCube L → IsUnitDistanceAvoiding K →
        (volume K).toReal ≤ B * (L + 2) ^ 5)
    {A : Set Space5} (hA_meas : MeasurableSet A) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ B :=
  TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity_le_of_compact_volume_bound_of_measurableSet
    hK_bound hA_meas hA_avoid

theorem upperCubeDensity_le_of_compact_volume_bound {B : ℝ}
    (hK_bound : ∀ {L : ℝ}, 0 < L → ∀ {K : Set Space5},
      IsCompact K → K ⊆ centeredCube L → IsUnitDistanceAvoiding K →
        (volume K).toReal ≤ B * (L + 2) ^ 5)
    {A : Set Space5} (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ B :=
  TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity_le_of_compact_volume_bound
    hK_bound hA_meas hA_avoid

theorem unitDistanceSupremeDensity_le_of_compact_volume_bound {B : ℝ}
    (hK_bound : ∀ {L : ℝ}, 0 < L → ∀ {K : Set Space5},
      IsCompact K → K ⊆ centeredCube L → IsUnitDistanceAvoiding K →
        (volume K).toReal ≤ B * (L + 2) ^ 5) :
    unitDistanceSupremeDensity ≤ B :=
  TruthMines.Core.Geometry.EuclideanPeriodization.unitDistanceSupremeDensity_le_of_compact_volume_bound
    hK_bound

/-- Explicit finite proper Borel coloring of `ℝ⁵` using a periodic grid of side `1 / 3` and
period `2` (`6` colors per coordinate, `6⁵ = 7776` colors total). -/
abbrev intMod6Fin (n : ℤ) : Fin 6 :=
  intModFin 6 n

noncomputable abbrev boxColorCoord (x : ℝ) : Fin 6 :=
  TruthMines.Core.Geometry.EuclideanPeriodization.boxColorCoord 3 x

theorem measurable_boxColorCoord : Measurable boxColorCoord :=
  TruthMines.Core.Geometry.EuclideanPeriodization.measurable_boxColorCoord 3

theorem boxColorCoord_avoid_unit {x y : Space5}
    (heq : ∀ i : Fin 5, boxColorCoord (x i) = boxColorCoord (y i)) :
    dist x y ≠ 1 :=
  TruthMines.Core.Geometry.EuclideanPeriodization.boxColorCoord_avoid_unit (m := 3) (by decide) heq

theorem exists_measurableUnitDistanceColoring :
    ∃ k : ℕ, ∃ c : Space5 → Fin k, IsMeasurableUnitDistanceColoring k c :=
  TruthMines.Core.Geometry.EuclideanPeriodization.exists_measurableUnitDistanceColoring 5

/-- **Unconditional Lower Bound on `measurableChromaticNumber` (`χ_m(ℝ⁵) ≥ m + 1`)**:
Whenever `unitDistanceSupremeDensity ≤ B` (`B ≥ 0`) and `(m : ℝ) * B < 1`, the measurable
chromatic number `measurableChromaticNumber` of `ℝ⁵` is unconditionally at least `m + 1`. -/
theorem measurableChromaticNumber_ge_of_supreme_le {m : ℕ} {B : ℝ}
    (hB : unitDistanceSupremeDensity ≤ B) (hB_nonneg : 0 ≤ B)
    (hmB : (m : ℝ) * B < 1) :
    m + 1 ≤ measurableChromaticNumber :=
  TruthMines.Core.Geometry.EuclideanPeriodization.measurableChromaticNumber_ge_of_supreme_le hB hB_nonneg hmB

end TruthMines.Results.UnitDistanceDensity5D
