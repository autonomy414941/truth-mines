module

public import TruthMines.Results.UnitDistanceDensity11D.Defs

/-!
# Compact Distance-Gap Thickening and Periodic Torus Embedding in `ℝ¹¹`

This module instantiates the dimension-generic periodization layer from
`TruthMines.Core.Geometry.EuclideanPeriodization` at dimension `d = 11`: embedding a compact
unit-distance-avoiding `K ⊆ centeredCube L` into `(-1 / 2, 1 / 2)¹¹` and projecting to
`UnitAddTorus (Fin 11) = (ℝ / ℤ)¹¹` of Haar probability measure `(volume K).toReal / (L + 2)¹¹`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity11D

noncomputable section

open scoped TruthMines.Core.Geometry.EuclideanPeriodization
open MeasureTheory Set Topology

/-- Quotient projection `ℝ¹¹ → (ℝ / ℤ)¹¹` from `Space11` to `UnitAddTorus (Fin 11)`. -/
abbrev torusProj (x : Space11) : UnitAddTorus (Fin 11) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.torusProj x

@[simp]
theorem torusProj_apply (x : Space11) (i : Fin 11) :
    torusProj x i = ((x i : ℝ) : UnitAddCircle) := rfl

@[simp]
theorem torusProj_zero : torusProj 0 = 0 :=
  TruthMines.Core.Geometry.EuclideanPeriodization.torusProj_zero 11

theorem torusProj_add (x y : Space11) : torusProj (x + y) = torusProj x + torusProj y :=
  TruthMines.Core.Geometry.EuclideanPeriodization.torusProj_add x y

theorem torusProj_sub (x y : Space11) : torusProj (x - y) = torusProj x - torusProj y :=
  TruthMines.Core.Geometry.EuclideanPeriodization.torusProj_sub x y

theorem continuous_torusProj : Continuous torusProj :=
  TruthMines.Core.Geometry.EuclideanPeriodization.continuous_torusProj 11

theorem exists_thickened_unit_distance_gap {K : Set Space11}
    (hK_comp : IsCompact K) (hK_avoid : IsUnitDistanceAvoiding K) :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧
      ∀ ⦃x : Space11⦄, x ∈ K → ∀ ⦃y : Space11⦄, y ∈ K →
        dist x y ∉ Set.Ioo (1 - η) (1 + η) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.exists_thickened_unit_distance_gap hK_comp hK_avoid

abbrev scaledTorusSet (L : ℝ) (K : Set Space11) : Set (UnitAddTorus (Fin 11)) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.scaledTorusSet L K

theorem isCompact_scaledTorusSet (L : ℝ) {K : Set Space11} (hK : IsCompact K) :
    IsCompact (scaledTorusSet L K) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.isCompact_scaledTorusSet L hK

theorem measurableSet_scaledTorusSet (L : ℝ) {K : Set Space11} (hK : IsCompact K) :
    MeasurableSet (scaledTorusSet L K) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.measurableSet_scaledTorusSet L hK

theorem mem_scaledTorusSet_iff_on_Ioc {L : ℝ} (hL : 0 < L) {K : Set Space11}
    (hK_cube : K ⊆ centeredCube L) {y : Fin 11 → ℝ}
    (hy : ∀ i : Fin 11, y i ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)) :
    ((fun i : Fin 11 => (y i : UnitAddCircle)) ∈ scaledTorusSet L K) ↔
      WithLp.toLp 2 ((L + 2) • y) ∈ K :=
  TruthMines.Core.Geometry.EuclideanPeriodization.mem_scaledTorusSet_iff_on_Ioc hL hK_cube hy

theorem integral_indicator_scaledTorusSet {L : ℝ} (hL : 0 < L) {K : Set Space11}
    (hK_comp : IsCompact K) (hK_cube : K ⊆ centeredCube L) :
    (∫ u : UnitAddTorus (Fin 11), (scaledTorusSet L K).indicator (fun _ => (1 : ℝ)) u) =
      (volume K).toReal / (L + 2) ^ 11 :=
  TruthMines.Core.Geometry.EuclideanPeriodization.integral_indicator_scaledTorusSet hL hK_comp hK_cube

theorem abs_coord_le_norm (h : Space11) (i : Fin 11) : |h i| ≤ ‖h‖ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.abs_coord_le_norm h i

theorem scaledTorusSet_disjoint_shift {L η : ℝ} (hL : 0 < L) (hη : η < 1 / 2)
    {K : Set Space11} (hK_cube : K ⊆ centeredCube L)
    (hK_gap : ∀ ⦃x : Space11⦄, x ∈ K → ∀ ⦃y : Space11⦄, y ∈ K →
      dist x y ∉ Set.Ioo (1 - η) (1 + η))
    {h : Space11} (hh : ‖h‖ ∈ Set.Ioo (1 - η) (1 + η))
    {u : UnitAddTorus (Fin 11)} (hu : u ∈ scaledTorusSet L K) :
    u + torusProj ((L + 2)⁻¹ • h) ∉ scaledTorusSet L K :=
  TruthMines.Core.Geometry.EuclideanPeriodization.scaledTorusSet_disjoint_shift
    hL hη hK_cube hK_gap hh hu

end

end TruthMines.Results.UnitDistanceDensity11D
