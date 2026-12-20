import TruthMines.Core.Geometry.EuclideanPeriodization
import TruthMines.Core.Geometry.QuaternionRotation

/-!
# Centered-Square Upper Density of Unit-Distance-Avoiding Sets in `ℝ²`

This module instantiates the dimension-generic unit-distance density and cover-obstruction
framework from `TruthMines.Core.Geometry.EuclideanPeriodization` at dimension `d = 2`, exposing
`Space2 = ℝ²`, centered axis-aligned squares `centeredSquare L = [-L/2, L/2]²`,
`IsUnitDistanceAvoiding`, `upperSquareDensity`, and `unitDistanceSupremeDensity` (`m₁(ℝ²)`,
Erdős Problem #232).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity2D

open MeasureTheory Filter Topology Set

/-- Two-dimensional Euclidean space `ℝ²` equipped with the `L²` norm. -/
abbrev Space2 : Type := TruthMines.Core.EuclideanPeriodization.Space 2

/-- Construct a vector `(x, y)` in `Space2 = ℝ²`. -/
noncomputable abbrev mk2 (x y : ℝ) : Space2 :=
  TruthMines.QuaternionRotation.mk2 x y

@[simp]
theorem mk2_apply_zero (x y : ℝ) : mk2 x y 0 = x := rfl

@[simp]
theorem mk2_apply_one (x y : ℝ) : mk2 x y 1 = y := rfl

theorem norm_sq_eq_two (v : Space2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 :=
  TruthMines.QuaternionRotation.norm_sq_eq_two v

theorem inner_eq_two (u v : Space2) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

/-- The closed centered square `[-L / 2, L / 2]²` of side length `L` in `ℝ²`. -/
abbrev centeredSquare (L : ℝ) : Set Space2 :=
  TruthMines.Core.EuclideanPeriodization.centeredCube 2 L

/-- A subset `A ⊆ ℝ²` avoids unit distances if no two points of `A` lie at Euclidean distance `1`. -/
abbrev IsUnitDistanceAvoiding (A : Set Space2) : Prop :=
  TruthMines.Core.EuclideanPeriodization.IsUnitDistanceAvoiding A

/-- Normalized area fraction of `A` inside the centered square `[-L / 2, L / 2]²`. -/
noncomputable abbrev squareDensityAt (A : Set Space2) (L : ℝ) : ℝ :=
  TruthMines.Core.EuclideanPeriodization.cubeDensityAt A L

/-- Centered-square upper density `d̄(A) = limsup_{L → ∞} vol(A ∩ [-L/2, L/2]²) / L²`. -/
noncomputable abbrev upperSquareDensity (A : Set Space2) : ℝ :=
  TruthMines.Core.EuclideanPeriodization.upperCubeDensity A

/-- The set of centered-square upper densities of all Lebesgue-measurable unit-distance-avoiding
subsets of `ℝ²`. -/
abbrev unitDistanceDensitySet : Set ℝ :=
  TruthMines.Core.EuclideanPeriodization.unitDistanceDensitySet 2

/-- The supreme centered-square upper density `m₁(ℝ²)` over all Lebesgue-measurable
unit-distance-avoiding sets `A ⊆ ℝ²`. -/
noncomputable abbrev unitDistanceSupremeDensity : ℝ :=
  TruthMines.Core.EuclideanPeriodization.unitDistanceSupremeDensity 2

theorem isUnitDistanceAvoiding_empty : IsUnitDistanceAvoiding (∅ : Set Space2) :=
  TruthMines.Core.EuclideanPeriodization.isUnitDistanceAvoiding_empty 2

theorem IsUnitDistanceAvoiding.mono {A B : Set Space2} (hB : IsUnitDistanceAvoiding B)
    (hAB : A ⊆ B) : IsUnitDistanceAvoiding A :=
  TruthMines.Core.EuclideanPeriodization.IsUnitDistanceAvoiding.mono hB hAB

theorem centeredSquare_eq_preimage_Icc (L : ℝ) :
    centeredSquare L =
      WithLp.ofLp ⁻¹' Set.Icc (fun _ : Fin 2 => -(L / 2)) (fun _ : Fin 2 => L / 2) :=
  TruthMines.Core.EuclideanPeriodization.centeredCube_eq_preimage_Icc 2 L

theorem isClosed_centeredSquare (L : ℝ) : IsClosed (centeredSquare L) :=
  TruthMines.Core.EuclideanPeriodization.isClosed_centeredCube 2 L

theorem measurableSet_centeredSquare (L : ℝ) : MeasurableSet (centeredSquare L) :=
  TruthMines.Core.EuclideanPeriodization.measurableSet_centeredCube 2 L

theorem volume_centeredSquare {L : ℝ} (hL : 0 ≤ L) :
    volume (centeredSquare L) = ENNReal.ofReal (L ^ 2) :=
  TruthMines.Core.EuclideanPeriodization.volume_centeredCube 2 hL

theorem volume_centeredSquare_lt_top (L : ℝ) :
    volume (centeredSquare L) < ⊤ :=
  TruthMines.Core.EuclideanPeriodization.volume_centeredCube_lt_top 2 L

theorem squareDensityAt_nonneg (A : Set Space2) {L : ℝ} (hL : 0 ≤ L) :
    0 ≤ squareDensityAt A L :=
  TruthMines.Core.EuclideanPeriodization.cubeDensityAt_nonneg A hL

theorem squareDensityAt_le_one (A : Set Space2) {L : ℝ} (hL : 0 < L) :
    squareDensityAt A L ≤ 1 :=
  TruthMines.Core.EuclideanPeriodization.cubeDensityAt_le_one A hL

theorem isBoundedUnder_squareDensityAt (A : Set Space2) :
    IsBoundedUnder (· ≤ ·) Filter.atTop (squareDensityAt A) :=
  TruthMines.Core.EuclideanPeriodization.isBoundedUnder_cubeDensityAt A

theorem isCoboundedUnder_squareDensityAt (A : Set Space2) :
    IsCoboundedUnder (· ≤ ·) Filter.atTop (squareDensityAt A) :=
  TruthMines.Core.EuclideanPeriodization.isCoboundedUnder_cubeDensityAt A

theorem upperSquareDensity_nonneg (A : Set Space2) :
    0 ≤ upperSquareDensity A :=
  TruthMines.Core.EuclideanPeriodization.upperCubeDensity_nonneg A

theorem upperSquareDensity_le_one (A : Set Space2) :
    upperSquareDensity A ≤ 1 :=
  TruthMines.Core.EuclideanPeriodization.upperCubeDensity_le_one A

theorem upperSquareDensity_empty : upperSquareDensity (∅ : Set Space2) = 0 :=
  TruthMines.Core.EuclideanPeriodization.upperCubeDensity_empty 2

theorem nonempty_unitDistanceDensitySet : unitDistanceDensitySet.Nonempty :=
  TruthMines.Core.EuclideanPeriodization.nonempty_unitDistanceDensitySet 2

theorem bddAbove_unitDistanceDensitySet : BddAbove unitDistanceDensitySet :=
  TruthMines.Core.EuclideanPeriodization.bddAbove_unitDistanceDensitySet 2

theorem unitDistanceSupremeDensity_nonneg : 0 ≤ unitDistanceSupremeDensity :=
  TruthMines.Core.EuclideanPeriodization.unitDistanceSupremeDensity_nonneg 2

theorem upperSquareDensity_le_unitDistanceSupremeDensity {A : Set Space2}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperSquareDensity A ≤ unitDistanceSupremeDensity :=
  TruthMines.Core.EuclideanPeriodization.upperCubeDensity_le_unitDistanceSupremeDensity
    hA_meas hA_avoid

/-- **Falconer's Measurable Hadwiger–Nelson Density-to-Coloring Inequality**:
If `ℝ²` is covered by `k` Lebesgue-measurable unit-distance-avoiding sets `C₀, …, C_{k-1}`, then
`1 ≤ (k : ℝ) * unitDistanceSupremeDensity`. -/
theorem one_le_card_mul_unitDistanceSupremeDensity_of_cover {k : ℕ} (C : Fin k → Set Space2)
    (hC_meas : ∀ i : Fin k, NullMeasurableSet (C i) volume)
    (hC_avoid : ∀ i : Fin k, IsUnitDistanceAvoiding (C i))
    (hC_cover : (⋃ i : Fin k, C i) = Set.univ) :
    (1 : ℝ) ≤ (k : ℝ) * unitDistanceSupremeDensity :=
  TruthMines.Core.EuclideanPeriodization.one_le_card_mul_unitDistanceSupremeDensity_of_cover
    C hC_meas hC_avoid hC_cover

/-- If `unitDistanceSupremeDensity < 1 / (m : ℝ)`, every measurable unit-distance-avoiding cover of
`ℝ²` requires at least `m + 1` colors. -/
theorem measurable_unitDistanceAvoiding_cover_succ_le_of_lt_inv {m k : ℕ} (hm : 0 < m)
    (hbound : unitDistanceSupremeDensity < 1 / (m : ℝ))
    (C : Fin k → Set Space2)
    (hC_meas : ∀ i : Fin k, NullMeasurableSet (C i) volume)
    (hC_avoid : ∀ i : Fin k, IsUnitDistanceAvoiding (C i))
    (hC_cover : (⋃ i : Fin k, C i) = Set.univ) :
    m + 1 ≤ k :=
  TruthMines.Core.EuclideanPeriodization.measurable_unitDistanceAvoiding_cover_succ_le_of_lt_inv
    hm hbound C hC_meas hC_avoid hC_cover

/-- A compact-set area bound extends to intersections of a Lebesgue-measurable
unit-distance-avoiding set with each centered square. -/
theorem volume_inter_centeredSquare_le_of_compact_volume_bound {B : ℝ}
    (hK_bound : ∀ {L : ℝ}, 0 < L → ∀ {K : Set Space2},
      IsCompact K → K ⊆ centeredSquare L → IsUnitDistanceAvoiding K →
        (volume K).toReal ≤ B * (L + 2) ^ 2)
    {A : Set Space2} (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A)
    {L : ℝ} (hL : 0 < L) :
    (volume (A ∩ centeredSquare L)).toReal ≤ B * (L + 2) ^ 2 :=
  TruthMines.Core.EuclideanPeriodization.volume_inter_centeredCube_le_of_compact_volume_bound
    hK_bound hA_meas hA_avoid hL

/-- **Compact Periodized Reduction for Centered-Square Upper Density in `ℝ²`**:
If every compact unit-distance-avoiding subset `K ⊆ centeredSquare L` (`L > 0`) has Lebesgue area
at most `B * (L + 2)²`, then every Lebesgue-measurable unit-distance-avoiding set `A ⊆ ℝ²`
satisfies `upperSquareDensity A ≤ B`. -/
theorem upperSquareDensity_le_of_compact_volume_bound {B : ℝ}
    (hK_bound : ∀ {L : ℝ}, 0 < L → ∀ {K : Set Space2},
      IsCompact K → K ⊆ centeredSquare L → IsUnitDistanceAvoiding K →
        (volume K).toReal ≤ B * (L + 2) ^ 2)
    {A : Set Space2} (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperSquareDensity A ≤ B :=
  TruthMines.Core.EuclideanPeriodization.upperCubeDensity_le_of_compact_volume_bound
    hK_bound hA_meas hA_avoid

/-- **Supreme Density Reduction to Compact Subsets in `ℝ²`**:
If every compact unit-distance-avoiding subset `K ⊆ centeredSquare L` (`L > 0`) has Lebesgue area
at most `B * (L + 2)²`, then `unitDistanceSupremeDensity ≤ B`. -/
theorem unitDistanceSupremeDensity_le_of_compact_volume_bound {B : ℝ}
    (hK_bound : ∀ {L : ℝ}, 0 < L → ∀ {K : Set Space2},
      IsCompact K → K ⊆ centeredSquare L → IsUnitDistanceAvoiding K →
        (volume K).toReal ≤ B * (L + 2) ^ 2) :
    unitDistanceSupremeDensity ≤ B :=
  TruthMines.Core.EuclideanPeriodization.unitDistanceSupremeDensity_le_of_compact_volume_bound
    hK_bound

end TruthMines.UnitDistanceDensity2D
