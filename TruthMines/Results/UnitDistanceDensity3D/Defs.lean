module

public import TruthMines.Results.UnitDistanceDensity3D.Statement
public import TruthMines.Core.Geometry.EuclideanPeriodization

/-!
# Centered-Cube Upper Density of Unit-Distance-Avoiding Sets in `ℝ³`

This module instantiates the dimension-generic unit-distance density framework from
`TruthMines.Core.Geometry.EuclideanPeriodization` at dimension `d = 3`, exposing `Space3 = ℝ³`,
centered axis-aligned cubes `centeredCube L = [-L/2, L/2]³`, `IsUnitDistanceAvoiding`,
`upperCubeDensity`, `unitDistanceSupremeDensity` (`m₁(ℝ³)`), and the Borel and compact
inner-regularity reductions.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity3D

open MeasureTheory Filter Topology Set

theorem isUnitDistanceAvoiding_empty : IsUnitDistanceAvoiding (∅ : Set Space3) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.isUnitDistanceAvoiding_empty 3

theorem IsUnitDistanceAvoiding.mono {A B : Set Space3} (hB : IsUnitDistanceAvoiding B)
    (hAB : A ⊆ B) : IsUnitDistanceAvoiding A :=
  TruthMines.Core.Geometry.EuclideanPeriodization.IsUnitDistanceAvoiding.mono hB hAB

theorem centeredCube_eq_preimage_Icc (L : ℝ) :
    centeredCube L =
      WithLp.ofLp ⁻¹' Set.Icc (fun _ : Fin 3 => -(L / 2)) (fun _ : Fin 3 => L / 2) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.centeredCube_eq_preimage_Icc 3 L

theorem isClosed_centeredCube (L : ℝ) : IsClosed (centeredCube L) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.isClosed_centeredCube 3 L

theorem measurableSet_centeredCube (L : ℝ) : MeasurableSet (centeredCube L) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.measurableSet_centeredCube 3 L

theorem volume_centeredCube {L : ℝ} (hL : 0 ≤ L) :
    volume (centeredCube L) = ENNReal.ofReal (L ^ 3) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.volume_centeredCube 3 hL

theorem volume_centeredCube_lt_top (L : ℝ) :
    volume (centeredCube L) < ⊤ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.volume_centeredCube_lt_top 3 L

theorem cubeDensityAt_nonneg (A : Set Space3) {L : ℝ} (hL : 0 ≤ L) :
    0 ≤ cubeDensityAt A L :=
  TruthMines.Core.Geometry.EuclideanPeriodization.cubeDensityAt_nonneg A hL

theorem cubeDensityAt_le_one (A : Set Space3) {L : ℝ} (hL : 0 < L) :
    cubeDensityAt A L ≤ 1 :=
  TruthMines.Core.Geometry.EuclideanPeriodization.cubeDensityAt_le_one A hL

theorem isBoundedUnder_cubeDensityAt (A : Set Space3) :
    IsBoundedUnder (· ≤ ·) Filter.atTop (cubeDensityAt A) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.isBoundedUnder_cubeDensityAt A

theorem isCoboundedUnder_cubeDensityAt (A : Set Space3) :
    IsCoboundedUnder (· ≤ ·) Filter.atTop (cubeDensityAt A) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.isCoboundedUnder_cubeDensityAt A

theorem upperCubeDensity_nonneg (A : Set Space3) :
    0 ≤ upperCubeDensity A :=
  TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity_nonneg A

theorem upperCubeDensity_le_one (A : Set Space3) :
    upperCubeDensity A ≤ 1 :=
  TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity_le_one A

theorem upperCubeDensity_empty : upperCubeDensity (∅ : Set Space3) = 0 :=
  TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity_empty 3

theorem nonempty_unitDistanceDensitySet : unitDistanceDensitySet.Nonempty :=
  TruthMines.Core.Geometry.EuclideanPeriodization.nonempty_unitDistanceDensitySet 3

theorem bddAbove_unitDistanceDensitySet : BddAbove unitDistanceDensitySet :=
  TruthMines.Core.Geometry.EuclideanPeriodization.bddAbove_unitDistanceDensitySet 3

theorem upperCubeDensity_le_unitDistanceSupremeDensity {A : Set Space3}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ unitDistanceSupremeDensity :=
  TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity_le_unitDistanceSupremeDensity
    hA_meas hA_avoid

theorem volume_inter_centeredCube_congr_ae {A B : Set Space3}
    (hBA : (B : Set Space3) =ᵐ[volume] A) (L : ℝ) :
    volume (B ∩ centeredCube L) = volume (A ∩ centeredCube L) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.volume_inter_centeredCube_congr_ae hBA L

theorem cubeDensityAt_congr_ae {A B : Set Space3}
    (hBA : (B : Set Space3) =ᵐ[volume] A) (L : ℝ) :
    cubeDensityAt B L = cubeDensityAt A L :=
  TruthMines.Core.Geometry.EuclideanPeriodization.cubeDensityAt_congr_ae hBA L

theorem upperCubeDensity_congr_ae {A B : Set Space3}
    (hBA : (B : Set Space3) =ᵐ[volume] A) :
    upperCubeDensity B = upperCubeDensity A :=
  TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity_congr_ae hBA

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
  TruthMines.Core.Geometry.EuclideanPeriodization.exists_measurable_subset_avoiding_eq_density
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
  TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity_le_of_compact_volume_bound_of_measurableSet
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
  TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity_le_of_compact_volume_bound
    hK_bound hA_meas hA_avoid

/-- **Supreme Density Reduction to Compact Subsets**:
If every compact unit-distance-avoiding subset `K ⊆ centeredCube L` (`L > 0`) has Lebesgue volume
at most `B * (L + 2)³`, then `unitDistanceSupremeDensity ≤ B`. -/
theorem unitDistanceSupremeDensity_le_of_compact_volume_bound {B : ℝ}
    (hK_bound : ∀ {L : ℝ}, 0 < L → ∀ {K : Set Space3},
      IsCompact K → K ⊆ centeredCube L → IsUnitDistanceAvoiding K →
        (volume K).toReal ≤ B * (L + 2) ^ 3) :
    unitDistanceSupremeDensity ≤ B :=
  TruthMines.Core.Geometry.EuclideanPeriodization.unitDistanceSupremeDensity_le_of_compact_volume_bound
    hK_bound

end TruthMines.Results.UnitDistanceDensity3D
