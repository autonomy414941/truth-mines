module

public import TruthMines.Results.UnitDistanceDensity10D.Defs

/-!
# Compact Distance-Gap Thickening and Periodic Torus Embedding in `ℝ¹⁰`

This module instantiates the dimension-generic periodization layer from
`TruthMines.Core.Geometry.EuclideanPeriodization` at dimension `d = 10`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity10D

noncomputable section

open scoped TruthMines.Core.Geometry.EuclideanPeriodization
open MeasureTheory Set Topology

/-- Quotient projection `ℝ¹⁰ → (ℝ / ℤ)¹⁰` from `Space10` to `UnitAddTorus (Fin 10)`. -/
abbrev torusProj (x : Space10) : UnitAddTorus (Fin 10) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.torusProj x

@[simp]
theorem torusProj_apply (x : Space10) (i : Fin 10) :
    torusProj x i = ((x i : ℝ) : UnitAddCircle) := rfl

@[simp]
theorem torusProj_zero : torusProj 0 = 0 :=
  TruthMines.Core.Geometry.EuclideanPeriodization.torusProj_zero 10

theorem torusProj_add (x y : Space10) : torusProj (x + y) = torusProj x + torusProj y :=
  TruthMines.Core.Geometry.EuclideanPeriodization.torusProj_add x y

theorem torusProj_sub (x y : Space10) : torusProj (x - y) = torusProj x - torusProj y :=
  TruthMines.Core.Geometry.EuclideanPeriodization.torusProj_sub x y

theorem continuous_torusProj : Continuous torusProj :=
  TruthMines.Core.Geometry.EuclideanPeriodization.continuous_torusProj 10

theorem exists_thickened_unit_distance_gap {K : Set Space10}
    (hK_comp : IsCompact K) (hK_avoid : IsUnitDistanceAvoiding K) :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧
      ∀ ⦃x : Space10⦄, x ∈ K → ∀ ⦃y : Space10⦄, y ∈ K →
        dist x y ∉ Set.Ioo (1 - η) (1 + η) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.exists_thickened_unit_distance_gap hK_comp hK_avoid

abbrev scaledTorusSet (L : ℝ) (K : Set Space10) : Set (UnitAddTorus (Fin 10)) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.scaledTorusSet L K

theorem isCompact_scaledTorusSet (L : ℝ) {K : Set Space10} (hK : IsCompact K) :
    IsCompact (scaledTorusSet L K) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.isCompact_scaledTorusSet L hK

theorem measurableSet_scaledTorusSet (L : ℝ) {K : Set Space10} (hK : IsCompact K) :
    MeasurableSet (scaledTorusSet L K) :=
  TruthMines.Core.Geometry.EuclideanPeriodization.measurableSet_scaledTorusSet L hK

theorem mem_scaledTorusSet_iff_on_Ioc {L : ℝ} (hL : 0 < L) {K : Set Space10}
    (hK_cube : K ⊆ centeredCube L) {y : Fin 10 → ℝ}
    (hy : ∀ i : Fin 10, y i ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)) :
    ((fun i : Fin 10 => (y i : UnitAddCircle)) ∈ scaledTorusSet L K) ↔
      WithLp.toLp 2 ((L + 2) • y) ∈ K :=
  TruthMines.Core.Geometry.EuclideanPeriodization.mem_scaledTorusSet_iff_on_Ioc hL hK_cube hy

theorem integral_indicator_scaledTorusSet {L : ℝ} (hL : 0 < L) {K : Set Space10}
    (hK_comp : IsCompact K) (hK_cube : K ⊆ centeredCube L) :
    (∫ u : UnitAddTorus (Fin 10), (scaledTorusSet L K).indicator (fun _ => (1 : ℝ)) u) =
      (volume K).toReal / (L + 2) ^ 10 :=
  TruthMines.Core.Geometry.EuclideanPeriodization.integral_indicator_scaledTorusSet hL hK_comp hK_cube

theorem abs_coord_le_norm (h : Space10) (i : Fin 10) : |h i| ≤ ‖h‖ :=
  TruthMines.Core.Geometry.EuclideanPeriodization.abs_coord_le_norm h i

theorem scaledTorusSet_disjoint_shift {L η : ℝ} (hL : 0 < L) (hη : η < 1 / 2)
    {K : Set Space10} (hK_cube : K ⊆ centeredCube L)
    (hK_gap : ∀ ⦃x : Space10⦄, x ∈ K → ∀ ⦃y : Space10⦄, y ∈ K →
      dist x y ∉ Set.Ioo (1 - η) (1 + η))
    {h : Space10} (hh : ‖h‖ ∈ Set.Ioo (1 - η) (1 + η))
    {u : UnitAddTorus (Fin 10)} (hu : u ∈ scaledTorusSet L K) :
    u + torusProj ((L + 2)⁻¹ • h) ∉ scaledTorusSet L K :=
  TruthMines.Core.Geometry.EuclideanPeriodization.scaledTorusSet_disjoint_shift
    hL hη hK_cube hK_gap hh hu

end

end TruthMines.UnitDistanceDensity10D
