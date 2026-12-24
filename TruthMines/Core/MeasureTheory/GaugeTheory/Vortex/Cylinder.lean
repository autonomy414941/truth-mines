module

public import TruthMines.Core.MeasureTheory.GaugeTheory.Vortex.PositiveExpansion

/-! # Occupation cylinders in the positive Wilson expansion -/

@[expose] public section
namespace TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.Vortex

open _root_.MeasureTheory
open scoped BigOperators

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

private theorem weight_delete {β : ℝ} (hβ : 0 ≤ β) (t : Plaquette4D L → Bool)
    {K A : Finset (Plaquette4D L)} (hK : K ⊆ A) :
    weight β t A ≤ (Real.exp (2*β)-1)^K.card * weight β t (A \ K) := by
  classical
  let q := Real.exp (2*β)-1
  have integ (B : Finset (Plaquette4D L)) : Integrable (occupied β t B) (configHaar 2 L) :=
    (continuous_occupied β t B).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold weight
  rw [← integral_const_mul]
  apply integral_mono (integ A) ((integ _).const_mul _)
  intro U
  change (∏ p ∈ A, activity β (t p) p U) ≤ q^K.card * ∏ p ∈ A \ K, activity β (t p) p U
  rw [← Finset.prod_sdiff hK, mul_comm (∏ p ∈ A \ K, _)]
  apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun p _ => (activity_bounds hβ _ p U).1)
  calc
    (∏ p ∈ K, activity β (t p) p U) ≤ ∏ _p ∈ K, q :=
      Finset.prod_le_prod₀ (fun p _ => (activity_bounds hβ _ p U).1)
        (fun p _ => (activity_bounds hβ _ p U).2)
    _ = _ := Finset.prod_const _

/-- The total weight of all occupied sets containing a specified set of faces
is at most one factor of `exp(2β)-1` per prescribed face times the total
partition weight. No volume factor or independence of Wilson holonomies is used. -/
theorem cylinder_bound {β : ℝ} (hβ : 0 ≤ β) (t : Plaquette4D L → Bool)
    (K : Finset (Plaquette4D L)) :
    (∑ A : Finset (Plaquette4D L) with K ⊆ A, weight β t A) ≤
      (Real.exp (2*β)-1)^K.card * ∑ A : Finset (Plaquette4D L), weight β t A := by
  classical
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum_of_injOn (fun A => A \ K) _ (Finset.subset_univ _) _ _
  · intro A hA B hB hAB
    have ha := (Finset.mem_filter.mp hA).2
    have hb := (Finset.mem_filter.mp hB).2
    simpa only [Finset.sdiff_union_of_subset ha, Finset.sdiff_union_of_subset hb] using
      congrArg (fun C : Finset (Plaquette4D L) => C ∪ K) hAB
  · intro A hA
    exact weight_delete hβ t (Finset.mem_filter.mp hA).2
  · intro A _ _
    exact mul_nonneg (pow_nonneg (sub_nonneg.mpr (Real.one_le_exp (by linarith))) _)
      (weight_nonneg hβ t A)

end TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.Vortex
