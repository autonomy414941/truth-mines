module

public import TruthMines.Results.UnitDistanceDensity4D.Statement
public import TruthMines.Core.Geometry.EuclideanPeriodization

/-!
# Centered-Cube Upper Density of Unit-Distance-Avoiding Sets in `ℝ⁴`

This module instantiates the dimension-generic unit-distance density framework from
`TruthMines.Core.Geometry.EuclideanPeriodization` at dimension `d = 4`, exposing `Space4 = ℝ⁴`,
centered axis-aligned hypercubes `centeredCube L = [-L/2, L/2]⁴`, `IsUnitDistanceAvoiding`,
`upperCubeDensity`, `unitDistanceSupremeDensity` (`m₁(ℝ⁴)`), and the compact inner-regularity
reductions.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity4D

open MeasureTheory Filter Topology Set

theorem isUnitDistanceAvoiding_empty : IsUnitDistanceAvoiding (∅ : Set Space4) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.isUnitDistanceAvoiding_empty 4

theorem IsUnitDistanceAvoiding.mono {A B : Set Space4} (hB : IsUnitDistanceAvoiding B)
    (hAB : A ⊆ B) : IsUnitDistanceAvoiding A :=
  TruthMines.Core.Geometry.EuclideanPeriodization.IsUnitDistanceAvoiding.mono hB hAB

theorem centeredCube_eq_preimage_Icc (L : ℝ) :
    centeredCube L =
      WithLp.ofLp ⁻¹' Set.Icc (fun _ : Fin 4 => -(L / 2)) (fun _ : Fin 4 => L / 2) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.centeredCube_eq_preimage_Icc 4 L

theorem isClosed_centeredCube (L : ℝ) : IsClosed (centeredCube L) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.isClosed_centeredCube 4 L

theorem measurableSet_centeredCube (L : ℝ) : MeasurableSet (centeredCube L) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.measurableSet_centeredCube 4 L

theorem volume_centeredCube {L : ℝ} (hL : 0 ≤ L) :
    volume (centeredCube L) = ENNReal.ofReal (L ^ 4) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.volume_centeredCube 4 hL

theorem volume_centeredCube_lt_top (L : ℝ) :
    volume (centeredCube L) < ⊤ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.volume_centeredCube_lt_top 4 L

theorem cubeDensityAt_nonneg (A : Set Space4) {L : ℝ} (hL : 0 ≤ L) :
    0 ≤ cubeDensityAt A L :=
  TruthMines.Core.Geometry.EuclideanPeriodization.cubeDensityAt_nonneg A hL

theorem cubeDensityAt_le_one (A : Set Space4) {L : ℝ} (hL : 0 < L) :
    cubeDensityAt A L ≤ 1 :=
  TruthMines.Core.Geometry.EuclideanPeriodization.cubeDensityAt_le_one A hL

theorem isBoundedUnder_cubeDensityAt (A : Set Space4) :
    IsBoundedUnder (· ≤ ·) Filter.atTop (cubeDensityAt A) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.isBoundedUnder_cubeDensityAt A

theorem isCoboundedUnder_cubeDensityAt (A : Set Space4) :
    IsCoboundedUnder (· ≤ ·) Filter.atTop (cubeDensityAt A) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.isCoboundedUnder_cubeDensityAt A

theorem upperCubeDensity_nonneg (A : Set Space4) :
    0 ≤ upperCubeDensity A :=
  TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity_nonneg A

theorem upperCubeDensity_le_one (A : Set Space4) :
    upperCubeDensity A ≤ 1 :=
  TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity_le_one A

theorem upperCubeDensity_empty : upperCubeDensity (∅ : Set Space4) = 0 :=
  TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity_empty 4

theorem nonempty_unitDistanceDensitySet : unitDistanceDensitySet.Nonempty :=
  TruthMines.Core.Geometry.EuclideanPeriodization.nonempty_unitDistanceDensitySet 4

theorem bddAbove_unitDistanceDensitySet : BddAbove unitDistanceDensitySet :=
  TruthMines.Core.Geometry.EuclideanPeriodization.bddAbove_unitDistanceDensitySet 4

theorem upperCubeDensity_le_unitDistanceSupremeDensity {A : Set Space4}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ unitDistanceSupremeDensity :=
  TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity_le_unitDistanceSupremeDensity
    hA_meas hA_avoid

/-- A compact-set volume bound extends to intersections of a Lebesgue-measurable
unit-distance-avoiding set with each centered cube. -/
theorem volume_inter_centeredCube_le_of_compact_volume_bound {B : ℝ}
    (hK_bound : ∀ {L : ℝ}, 0 < L → ∀ {K : Set Space4},
      IsCompact K → K ⊆ centeredCube L → IsUnitDistanceAvoiding K →
        (volume K).toReal ≤ B * (L + 2) ^ 4)
    {A : Set Space4} (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A)
    {L : ℝ} (hL : 0 < L) :
    (volume (A ∩ centeredCube L)).toReal ≤ B * (L + 2) ^ 4 :=
  TruthMines.Core.Geometry.EuclideanPeriodization.volume_inter_centeredCube_le_of_compact_volume_bound
    hK_bound hA_meas hA_avoid hL

/-- **Compact Periodized Reduction for Centered-Cube Upper Density in `ℝ⁴`**:
If every compact unit-distance-avoiding subset `K ⊆ centeredCube L` (`L > 0`) has
Lebesgue volume at most `B * (L + 2)⁴`, then every Lebesgue-measurable unit-distance-avoiding
set `A ⊆ ℝ⁴` satisfies `upperCubeDensity A ≤ B`. -/
theorem upperCubeDensity_le_of_compact_volume_bound {B : ℝ}
    (hK_bound : ∀ {L : ℝ}, 0 < L → ∀ {K : Set Space4},
      IsCompact K → K ⊆ centeredCube L → IsUnitDistanceAvoiding K →
        (volume K).toReal ≤ B * (L + 2) ^ 4)
    {A : Set Space4} (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ B :=
  TruthMines.Core.Geometry.EuclideanPeriodization.upperCubeDensity_le_of_compact_volume_bound
    hK_bound hA_meas hA_avoid

/-- **Supreme Density Reduction to Compact Subsets in `ℝ⁴`**:
If every compact unit-distance-avoiding subset `K ⊆ centeredCube L` (`L > 0`) has
Lebesgue volume at most `B * (L + 2)⁴`, then `unitDistanceSupremeDensity ≤ B`. -/
theorem unitDistanceSupremeDensity_le_of_compact_volume_bound {B : ℝ}
    (hK_bound : ∀ {L : ℝ}, 0 < L → ∀ {K : Set Space4},
      IsCompact K → K ⊆ centeredCube L → IsUnitDistanceAvoiding K →
        (volume K).toReal ≤ B * (L + 2) ^ 4) :
    unitDistanceSupremeDensity ≤ B :=
  TruthMines.Core.Geometry.EuclideanPeriodization.unitDistanceSupremeDensity_le_of_compact_volume_bound
    hK_bound

end TruthMines.UnitDistanceDensity4D
