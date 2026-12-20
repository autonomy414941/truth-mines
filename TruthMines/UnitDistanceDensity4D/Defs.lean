import TruthMines.Core.Geometry.EuclideanPeriodization

/-!
# Centered-Cube Upper Density of Unit-Distance-Avoiding Sets in `ℝ⁴`

This module instantiates the dimension-generic unit-distance density framework from
`TruthMines.Core.Geometry.EuclideanPeriodization` at dimension `d = 4`, exposing `Space4 = ℝ⁴`,
centered axis-aligned hypercubes `centeredCube L = [-L/2, L/2]⁴`, `IsUnitDistanceAvoiding`,
`upperCubeDensity`, `unitDistanceSupremeDensity` (`m₁(ℝ⁴)`), and the compact inner-regularity
reductions.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity4D

open MeasureTheory Filter Topology Set

/-- Four-dimensional Euclidean space `ℝ⁴` equipped with the `L²` norm. -/
abbrev Space4 : Type := TruthMines.Core.EuclideanPeriodization.Space 4

/-- The closed centered hypercube `[-L / 2, L / 2]⁴` of side length `L` in `ℝ⁴`. -/
abbrev centeredCube (L : ℝ) : Set Space4 :=
  TruthMines.Core.EuclideanPeriodization.centeredCube 4 L

/-- A subset `A ⊆ ℝ⁴` avoids unit distances if no two points of `A` lie at Euclidean distance `1`. -/
abbrev IsUnitDistanceAvoiding (A : Set Space4) : Prop :=
  TruthMines.Core.EuclideanPeriodization.IsUnitDistanceAvoiding A

/-- Normalized volume fraction of `A` inside the centered hypercube `[-L / 2, L / 2]⁴`. -/
noncomputable abbrev cubeDensityAt (A : Set Space4) (L : ℝ) : ℝ :=
  TruthMines.Core.EuclideanPeriodization.cubeDensityAt A L

/-- Centered-cube upper density `d̄(A) = limsup_{L → ∞} vol(A ∩ [-L/2, L/2]⁴) / L⁴`. -/
noncomputable abbrev upperCubeDensity (A : Set Space4) : ℝ :=
  TruthMines.Core.EuclideanPeriodization.upperCubeDensity A

/-- The set of centered-cube upper densities of all Lebesgue-measurable unit-distance-avoiding
subsets of `ℝ⁴`. -/
abbrev unitDistanceDensitySet : Set ℝ :=
  TruthMines.Core.EuclideanPeriodization.unitDistanceDensitySet 4

/-- The supreme centered-cube upper density `m₁(ℝ⁴)` over all Lebesgue-measurable
unit-distance-avoiding sets `A ⊆ ℝ⁴`. -/
noncomputable abbrev unitDistanceSupremeDensity : ℝ :=
  TruthMines.Core.EuclideanPeriodization.unitDistanceSupremeDensity 4

theorem isUnitDistanceAvoiding_empty : IsUnitDistanceAvoiding (∅ : Set Space4) :=
  TruthMines.Core.EuclideanPeriodization.isUnitDistanceAvoiding_empty 4

theorem IsUnitDistanceAvoiding.mono {A B : Set Space4} (hB : IsUnitDistanceAvoiding B)
    (hAB : A ⊆ B) : IsUnitDistanceAvoiding A :=
  TruthMines.Core.EuclideanPeriodization.IsUnitDistanceAvoiding.mono hB hAB

theorem centeredCube_eq_preimage_Icc (L : ℝ) :
    centeredCube L =
      WithLp.ofLp ⁻¹' Set.Icc (fun _ : Fin 4 => -(L / 2)) (fun _ : Fin 4 => L / 2) :=
  TruthMines.Core.EuclideanPeriodization.centeredCube_eq_preimage_Icc 4 L

theorem isClosed_centeredCube (L : ℝ) : IsClosed (centeredCube L) :=
  TruthMines.Core.EuclideanPeriodization.isClosed_centeredCube 4 L

theorem measurableSet_centeredCube (L : ℝ) : MeasurableSet (centeredCube L) :=
  TruthMines.Core.EuclideanPeriodization.measurableSet_centeredCube 4 L

theorem volume_centeredCube {L : ℝ} (hL : 0 ≤ L) :
    volume (centeredCube L) = ENNReal.ofReal (L ^ 4) :=
  TruthMines.Core.EuclideanPeriodization.volume_centeredCube 4 hL

theorem volume_centeredCube_lt_top (L : ℝ) :
    volume (centeredCube L) < ⊤ :=
  TruthMines.Core.EuclideanPeriodization.volume_centeredCube_lt_top 4 L

theorem cubeDensityAt_nonneg (A : Set Space4) {L : ℝ} (hL : 0 ≤ L) :
    0 ≤ cubeDensityAt A L :=
  TruthMines.Core.EuclideanPeriodization.cubeDensityAt_nonneg A hL

theorem cubeDensityAt_le_one (A : Set Space4) {L : ℝ} (hL : 0 < L) :
    cubeDensityAt A L ≤ 1 :=
  TruthMines.Core.EuclideanPeriodization.cubeDensityAt_le_one A hL

theorem isBoundedUnder_cubeDensityAt (A : Set Space4) :
    IsBoundedUnder (· ≤ ·) Filter.atTop (cubeDensityAt A) :=
  TruthMines.Core.EuclideanPeriodization.isBoundedUnder_cubeDensityAt A

theorem isCoboundedUnder_cubeDensityAt (A : Set Space4) :
    IsCoboundedUnder (· ≤ ·) Filter.atTop (cubeDensityAt A) :=
  TruthMines.Core.EuclideanPeriodization.isCoboundedUnder_cubeDensityAt A

theorem upperCubeDensity_nonneg (A : Set Space4) :
    0 ≤ upperCubeDensity A :=
  TruthMines.Core.EuclideanPeriodization.upperCubeDensity_nonneg A

theorem upperCubeDensity_le_one (A : Set Space4) :
    upperCubeDensity A ≤ 1 :=
  TruthMines.Core.EuclideanPeriodization.upperCubeDensity_le_one A

theorem upperCubeDensity_empty : upperCubeDensity (∅ : Set Space4) = 0 :=
  TruthMines.Core.EuclideanPeriodization.upperCubeDensity_empty 4

theorem nonempty_unitDistanceDensitySet : unitDistanceDensitySet.Nonempty :=
  TruthMines.Core.EuclideanPeriodization.nonempty_unitDistanceDensitySet 4

theorem bddAbove_unitDistanceDensitySet : BddAbove unitDistanceDensitySet :=
  TruthMines.Core.EuclideanPeriodization.bddAbove_unitDistanceDensitySet 4

theorem upperCubeDensity_le_unitDistanceSupremeDensity {A : Set Space4}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ unitDistanceSupremeDensity :=
  TruthMines.Core.EuclideanPeriodization.upperCubeDensity_le_unitDistanceSupremeDensity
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
  TruthMines.Core.EuclideanPeriodization.volume_inter_centeredCube_le_of_compact_volume_bound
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
  TruthMines.Core.EuclideanPeriodization.upperCubeDensity_le_of_compact_volume_bound
    hK_bound hA_meas hA_avoid

/-- **Supreme Density Reduction to Compact Subsets in `ℝ⁴`**:
If every compact unit-distance-avoiding subset `K ⊆ centeredCube L` (`L > 0`) has
Lebesgue volume at most `B * (L + 2)⁴`, then `unitDistanceSupremeDensity ≤ B`. -/
theorem unitDistanceSupremeDensity_le_of_compact_volume_bound {B : ℝ}
    (hK_bound : ∀ {L : ℝ}, 0 < L → ∀ {K : Set Space4},
      IsCompact K → K ⊆ centeredCube L → IsUnitDistanceAvoiding K →
        (volume K).toReal ≤ B * (L + 2) ^ 4) :
    unitDistanceSupremeDensity ≤ B :=
  TruthMines.Core.EuclideanPeriodization.unitDistanceSupremeDensity_le_of_compact_volume_bound
    hK_bound

end TruthMines.UnitDistanceDensity4D
