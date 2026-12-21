import TruthMines.Core.Geometry.EuclideanPeriodization

/-!
# Centered-Cube Upper Density of Unit-Distance-Avoiding Sets in `ℝ³`

This module instantiates the dimension-generic unit-distance density framework from
`TruthMines.Core.Geometry.EuclideanPeriodization` at dimension `d = 3`, exposing `Space3 = ℝ³`,
centered axis-aligned cubes `centeredCube L = [-L/2, L/2]³`, `IsUnitDistanceAvoiding`,
`upperCubeDensity`, `unitDistanceSupremeDensity` (`m₁(ℝ³)`), and the Borel and compact
inner-regularity reductions.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity3D

open MeasureTheory Filter Topology Set

/-- Three-dimensional Euclidean space `ℝ³` equipped with the `L²` norm. -/
abbrev Space3 : Type := TruthMines.Core.EuclideanPeriodization.Space 3

/-- The closed centered cube `[-L / 2, L / 2]³` of side length `L` in `ℝ³`. -/
abbrev centeredCube (L : ℝ) : Set Space3 :=
  TruthMines.Core.EuclideanPeriodization.centeredCube 3 L

/-- A subset `A ⊆ ℝ³` avoids unit distances if no two points of `A` lie at Euclidean distance `1`. -/
abbrev IsUnitDistanceAvoiding (A : Set Space3) : Prop :=
  TruthMines.Core.EuclideanPeriodization.IsUnitDistanceAvoiding A

/-- Normalized volume fraction of `A` inside the centered cube `[-L / 2, L / 2]³`. -/
noncomputable abbrev cubeDensityAt (A : Set Space3) (L : ℝ) : ℝ :=
  TruthMines.Core.EuclideanPeriodization.cubeDensityAt A L

/-- Centered-cube upper density `d̄(A) = limsup_{L → ∞} vol(A ∩ [-L/2, L/2]³) / L³`. -/
noncomputable abbrev upperCubeDensity (A : Set Space3) : ℝ :=
  TruthMines.Core.EuclideanPeriodization.upperCubeDensity A

/-- The set of centered-cube upper densities of all Lebesgue-measurable unit-distance-avoiding
subsets of `ℝ³`. -/
abbrev unitDistanceDensitySet : Set ℝ :=
  TruthMines.Core.EuclideanPeriodization.unitDistanceDensitySet 3

/-- The supreme centered-cube upper density `m₁(ℝ³)` over all Lebesgue-measurable
unit-distance-avoiding sets `A ⊆ ℝ³`. -/
noncomputable abbrev unitDistanceSupremeDensity : ℝ :=
  TruthMines.Core.EuclideanPeriodization.unitDistanceSupremeDensity 3

theorem isUnitDistanceAvoiding_empty : IsUnitDistanceAvoiding (∅ : Set Space3) :=
  TruthMines.Core.EuclideanPeriodization.isUnitDistanceAvoiding_empty 3

theorem IsUnitDistanceAvoiding.mono {A B : Set Space3} (hB : IsUnitDistanceAvoiding B)
    (hAB : A ⊆ B) : IsUnitDistanceAvoiding A :=
  TruthMines.Core.EuclideanPeriodization.IsUnitDistanceAvoiding.mono hB hAB

theorem centeredCube_eq_preimage_Icc (L : ℝ) :
    centeredCube L =
      WithLp.ofLp ⁻¹' Set.Icc (fun _ : Fin 3 => -(L / 2)) (fun _ : Fin 3 => L / 2) :=
  TruthMines.Core.EuclideanPeriodization.centeredCube_eq_preimage_Icc 3 L

theorem isClosed_centeredCube (L : ℝ) : IsClosed (centeredCube L) :=
  TruthMines.Core.EuclideanPeriodization.isClosed_centeredCube 3 L

theorem measurableSet_centeredCube (L : ℝ) : MeasurableSet (centeredCube L) :=
  TruthMines.Core.EuclideanPeriodization.measurableSet_centeredCube 3 L

theorem volume_centeredCube {L : ℝ} (hL : 0 ≤ L) :
    volume (centeredCube L) = ENNReal.ofReal (L ^ 3) :=
  TruthMines.Core.EuclideanPeriodization.volume_centeredCube 3 hL

theorem volume_centeredCube_lt_top (L : ℝ) :
    volume (centeredCube L) < ⊤ :=
  TruthMines.Core.EuclideanPeriodization.volume_centeredCube_lt_top 3 L

theorem cubeDensityAt_nonneg (A : Set Space3) {L : ℝ} (hL : 0 ≤ L) :
    0 ≤ cubeDensityAt A L :=
  TruthMines.Core.EuclideanPeriodization.cubeDensityAt_nonneg A hL

theorem cubeDensityAt_le_one (A : Set Space3) {L : ℝ} (hL : 0 < L) :
    cubeDensityAt A L ≤ 1 :=
  TruthMines.Core.EuclideanPeriodization.cubeDensityAt_le_one A hL

theorem isBoundedUnder_cubeDensityAt (A : Set Space3) :
    IsBoundedUnder (· ≤ ·) Filter.atTop (cubeDensityAt A) :=
  TruthMines.Core.EuclideanPeriodization.isBoundedUnder_cubeDensityAt A

theorem isCoboundedUnder_cubeDensityAt (A : Set Space3) :
    IsCoboundedUnder (· ≤ ·) Filter.atTop (cubeDensityAt A) :=
  TruthMines.Core.EuclideanPeriodization.isCoboundedUnder_cubeDensityAt A

theorem upperCubeDensity_nonneg (A : Set Space3) :
    0 ≤ upperCubeDensity A :=
  TruthMines.Core.EuclideanPeriodization.upperCubeDensity_nonneg A

theorem upperCubeDensity_le_one (A : Set Space3) :
    upperCubeDensity A ≤ 1 :=
  TruthMines.Core.EuclideanPeriodization.upperCubeDensity_le_one A

theorem upperCubeDensity_empty : upperCubeDensity (∅ : Set Space3) = 0 :=
  TruthMines.Core.EuclideanPeriodization.upperCubeDensity_empty 3

theorem nonempty_unitDistanceDensitySet : unitDistanceDensitySet.Nonempty :=
  TruthMines.Core.EuclideanPeriodization.nonempty_unitDistanceDensitySet 3

theorem bddAbove_unitDistanceDensitySet : BddAbove unitDistanceDensitySet :=
  TruthMines.Core.EuclideanPeriodization.bddAbove_unitDistanceDensitySet 3

theorem upperCubeDensity_le_unitDistanceSupremeDensity {A : Set Space3}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ unitDistanceSupremeDensity :=
  TruthMines.Core.EuclideanPeriodization.upperCubeDensity_le_unitDistanceSupremeDensity
    hA_meas hA_avoid

theorem volume_inter_centeredCube_congr_ae {A B : Set Space3}
    (hBA : (B : Set Space3) =ᵐ[volume] A) (L : ℝ) :
    volume (B ∩ centeredCube L) = volume (A ∩ centeredCube L) :=
  TruthMines.Core.EuclideanPeriodization.volume_inter_centeredCube_congr_ae hBA L

theorem cubeDensityAt_congr_ae {A B : Set Space3}
    (hBA : (B : Set Space3) =ᵐ[volume] A) (L : ℝ) :
    cubeDensityAt B L = cubeDensityAt A L :=
  TruthMines.Core.EuclideanPeriodization.cubeDensityAt_congr_ae hBA L

theorem upperCubeDensity_congr_ae {A B : Set Space3}
    (hBA : (B : Set Space3) =ᵐ[volume] A) :
    upperCubeDensity B = upperCubeDensity A :=
  TruthMines.Core.EuclideanPeriodization.upperCubeDensity_congr_ae hBA

/-- **Borel-Subset Reduction for Lebesgue-Measurable Sets**:
Every Lebesgue-measurable (`NullMeasurableSet · volume`) unit-distance-avoiding set `A ⊆ ℝ³`
contains a Borel (`MeasurableSet`) unit-distance-avoiding subset `B ⊆ A` with identical volume
in every centered cube and hence identical `upperCubeDensity`. -/
theorem exists_measurable_subset_avoiding_eq_density {A : Set Space3}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    ∃ B : Set Space3,
      B ⊆ A ∧ MeasurableSet B ∧ IsUnitDistanceAvoiding B ∧
      (∀ L : ℝ, volume (B ∩ centeredCube L) = volume (A ∩ centeredCube L)) ∧
      upperCubeDensity B = upperCubeDensity A :=
  TruthMines.Core.EuclideanPeriodization.exists_measurable_subset_avoiding_eq_density
    hA_meas hA_avoid

/-- **Compact Periodized Reduction for Borel Sets**:
If every compact unit-distance-avoiding subset `K ⊆ centeredCube L` (`L > 0`) has Lebesgue volume
at most `B * (L + 2)³`, then every Borel (`MeasurableSet`) unit-distance-avoiding set `A ⊆ ℝ³`
satisfies `upperCubeDensity A ≤ B`. -/
theorem upperCubeDensity_le_of_compact_volume_bound_of_measurableSet {B : ℝ}
    (hK_bound : ∀ {L : ℝ}, 0 < L → ∀ {K : Set Space3},
      IsCompact K → K ⊆ centeredCube L → IsUnitDistanceAvoiding K →
        (volume K).toReal ≤ B * (L + 2) ^ 3)
    {A : Set Space3} (hA_meas : MeasurableSet A) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ B :=
  TruthMines.Core.EuclideanPeriodization.upperCubeDensity_le_of_compact_volume_bound_of_measurableSet
    hK_bound hA_meas hA_avoid

/-- **Compact Periodized Reduction for Centered-Cube Upper Density**:
If every compact unit-distance-avoiding subset `K ⊆ centeredCube L` (`L > 0`) has Lebesgue volume
at most `B * (L + 2)³`, then every Lebesgue-measurable (`NullMeasurableSet · volume`)
unit-distance-avoiding set `A ⊆ ℝ³` satisfies `upperCubeDensity A ≤ B`. -/
theorem upperCubeDensity_le_of_compact_volume_bound {B : ℝ}
    (hK_bound : ∀ {L : ℝ}, 0 < L → ∀ {K : Set Space3},
      IsCompact K → K ⊆ centeredCube L → IsUnitDistanceAvoiding K →
        (volume K).toReal ≤ B * (L + 2) ^ 3)
    {A : Set Space3} (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ B :=
  TruthMines.Core.EuclideanPeriodization.upperCubeDensity_le_of_compact_volume_bound
    hK_bound hA_meas hA_avoid

/-- **Supreme Density Reduction to Compact Subsets**:
If every compact unit-distance-avoiding subset `K ⊆ centeredCube L` (`L > 0`) has Lebesgue volume
at most `B * (L + 2)³`, then `unitDistanceSupremeDensity ≤ B`. -/
theorem unitDistanceSupremeDensity_le_of_compact_volume_bound {B : ℝ}
    (hK_bound : ∀ {L : ℝ}, 0 < L → ∀ {K : Set Space3},
      IsCompact K → K ⊆ centeredCube L → IsUnitDistanceAvoiding K →
        (volume K).toReal ≤ B * (L + 2) ^ 3) :
    unitDistanceSupremeDensity ≤ B :=
  TruthMines.Core.EuclideanPeriodization.unitDistanceSupremeDensity_le_of_compact_volume_bound
    hK_bound

end TruthMines.UnitDistanceDensity3D
