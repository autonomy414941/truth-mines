module

public import TruthMines.Results.UnitDistanceDensity2D.Defs

/-!
# Compact Distance-Gap Thickening and Periodic 2-Torus Embedding

This module instantiates the dimension-generic periodization layer from
`TruthMines.Core.Geometry.EuclideanPeriodization` at dimension `d = 2`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity2D

noncomputable section

open scoped TruthMines.Core.Geometry.EuclideanPeriodization
open MeasureTheory Set Topology

/-- Quotient projection `ℝ² → (ℝ / ℤ)²` from `Space2` to `UnitAddTorus (Fin 2)`. -/
abbrev torusProj (x : Space2) : UnitAddTorus (Fin 2) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.torusProj x

@[simp]
theorem torusProj_apply (x : Space2) (i : Fin 2) :
    torusProj x i = ((x i : ℝ) : UnitAddCircle) := rfl

@[simp]
theorem torusProj_zero : torusProj 0 = 0 :=
  TruthMines.Core.Geometry.EuclideanPeriodization.torusProj_zero 2

theorem torusProj_add (x y : Space2) : torusProj (x + y) = torusProj x + torusProj y :=
  TruthMines.Core.Geometry.EuclideanPeriodization.torusProj_add x y

theorem torusProj_sub (x y : Space2) : torusProj (x - y) = torusProj x - torusProj y :=
  TruthMines.Core.Geometry.EuclideanPeriodization.torusProj_sub x y

theorem continuous_torusProj : Continuous torusProj :=
  TruthMines.Core.Geometry.EuclideanPeriodization.continuous_torusProj 2

/-- Compactness of `K ⊆ ℝ²` upgrades `IsUnitDistanceAvoiding K` to avoidance of a thickened open
interval `(1 - η, 1 + η)` around distance `1`, with `0 < η < 1 / 2`. -/
theorem exists_thickened_unit_distance_gap {K : Set Space2}
    (hK_comp : IsCompact K) (hK_avoid : IsUnitDistanceAvoiding K) :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧
      ∀ ⦃x : Space2⦄, x ∈ K → ∀ ⦃y : Space2⦄, y ∈ K →
        dist x y ∉ Set.Ioo (1 - η) (1 + η) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.exists_thickened_unit_distance_gap hK_comp hK_avoid

/-- Image of `(L + 2)⁻¹ • K` inside the 2D unit torus `(ℝ / ℤ)²`. -/
abbrev scaledTorusSet (L : ℝ) (K : Set Space2) : Set (UnitAddTorus (Fin 2)) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.scaledTorusSet L K

theorem isCompact_scaledTorusSet (L : ℝ) {K : Set Space2} (hK : IsCompact K) :
    IsCompact (scaledTorusSet L K) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.isCompact_scaledTorusSet L hK

theorem measurableSet_scaledTorusSet (L : ℝ) {K : Set Space2} (hK : IsCompact K) :
    MeasurableSet (scaledTorusSet L K) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.measurableSet_scaledTorusSet L hK

/-- Characterization of `scaledTorusSet L K` on the fundamental square `(-1 / 2, 1 / 2]²`. -/
theorem mem_scaledTorusSet_iff_on_Ioc {L : ℝ} (hL : 0 < L) {K : Set Space2}
    (hK_sq : K ⊆ centeredSquare L) {y : Fin 2 → ℝ}
    (hy : ∀ i : Fin 2, y i ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)) :
    ((fun i : Fin 2 => (y i : UnitAddCircle)) ∈ scaledTorusSet L K) ↔
      WithLp.toLp 2 ((L + 2) • y) ∈ K :=
  TruthMines.Core.Geometry.EuclideanPeriodization.mem_scaledTorusSet_iff_on_Ioc hL hK_sq hy

/-- The Haar probability measure of `scaledTorusSet L K` on `UnitAddTorus (Fin 2)` equals
`(volume K).toReal / (L + 2)²`. -/
theorem integral_indicator_scaledTorusSet {L : ℝ} (hL : 0 < L) {K : Set Space2}
    (hK_comp : IsCompact K) (hK_sq : K ⊆ centeredSquare L) :
    (∫ u : UnitAddTorus (Fin 2), (scaledTorusSet L K).indicator (fun _ => (1 : ℝ)) u) =
      (volume K).toReal / (L + 2) ^ 2 :=
  TruthMines.Core.Geometry.EuclideanPeriodization.integral_indicator_scaledTorusSet hL hK_comp hK_sq

theorem abs_coord_le_norm (h : Space2) (i : Fin 2) : |h i| ≤ ‖h‖ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.abs_coord_le_norm h i

/-- **Periodic 2-Torus Distance-Avoidance Lemma**:
If `K ⊆ centeredSquare L` (`L > 0`) avoids distances in `(1 - η, 1 + η)` with `η < 1 / 2`, then for
every vector `h ∈ ℝ²` with `‖h‖ ∈ (1 - η, 1 + η)` and every `u ∈ scaledTorusSet L K`, the shifted
point `u + torusProj ((L + 2)⁻¹ • h)` does not belong to `scaledTorusSet L K`. -/
theorem scaledTorusSet_disjoint_shift {L η : ℝ} (hL : 0 < L) (hη : η < 1 / 2)
    {K : Set Space2} (hK_sq : K ⊆ centeredSquare L)
    (hK_gap : ∀ ⦃x : Space2⦄, x ∈ K → ∀ ⦃y : Space2⦄, y ∈ K →
      dist x y ∉ Set.Ioo (1 - η) (1 + η))
    {h : Space2} (hh : ‖h‖ ∈ Set.Ioo (1 - η) (1 + η))
    {u : UnitAddTorus (Fin 2)} (hu : u ∈ scaledTorusSet L K) :
    u + torusProj ((L + 2)⁻¹ • h) ∉ scaledTorusSet L K :=
  TruthMines.Core.Geometry.EuclideanPeriodization.scaledTorusSet_disjoint_shift
    hL hη hK_sq hK_gap hh hu

/-- Convenient specialization of `scaledTorusSet_disjoint_shift` at exact unit norm `‖h‖ = 1`. -/
theorem scaledTorusSet_disjoint_unit_shift {L η : ℝ} (hL : 0 < L) (hη_pos : 0 < η)
    (hη_lt : η < 1 / 2) {K : Set Space2} (hK_sq : K ⊆ centeredSquare L)
    (hK_gap : ∀ ⦃x : Space2⦄, x ∈ K → ∀ ⦃y : Space2⦄, y ∈ K →
      dist x y ∉ Set.Ioo (1 - η) (1 + η))
    {h : Space2} (hh : ‖h‖ = 1)
    {u : UnitAddTorus (Fin 2)} (hu : u ∈ scaledTorusSet L K) :
    u + torusProj ((L + 2)⁻¹ • h) ∉ scaledTorusSet L K := by
  refine scaledTorusSet_disjoint_shift hL hη_lt hK_sq hK_gap ?_ hu
  rw [hh]
  exact ⟨by linarith, by linarith⟩

end

end TruthMines.UnitDistanceDensity2D
