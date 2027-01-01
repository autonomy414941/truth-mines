module

public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.BetaExpansion.Coincidence
public import TruthMines.Results.Cobham.Disjoint

/-!
# Bounded orbits with finitely many translations

For any finite word alphabet, a bounded sequence of complex remainders
realizes the associated convergent sum. Low complexity and algebraicity
over curve periods then force an exact return in this orbit.
-/

public section
noncomputable section

namespace TruthMines.BetaExpansions

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.BetaExpansion

open Core.NumberTheory.Transcendence.CurvePeriods Core.Combinatorics.Words Cobham
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
  Filter
open scoped Classical Topology

variable {K : Type} [Field K] [Algebra K ℂ] {α : K} {f : ℤ → K}
  {d : ℕ → ℤ} {y : ℕ → ℂ}

private theorem unfold_orbit
    (hy : ∀ i, y i = algebraMap K ℂ (f (d i)) + algebraMap K ℂ α * y (i+1)) (n : ℕ) :
    y 0 = algebraMap K ℂ (chunk α f d 0 n) + algebraMap K ℂ α ^ n * y n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, hy n, chunk_add, zero_add]
    simp only [chunk, Finset.sum_range_one, pow_zero, one_mul, add_zero, map_add, map_mul, map_pow,
      pow_succ]
    ring

theorem sum_orbit (hα : ‖algebraMap K ℂ α‖ < 1) (hd : (Set.range d).Finite)
    (hy : ∀ i, y i = algebraMap K ℂ (f (d i)) + algebraMap K ℂ α * y (i+1))
    (hb : ∃ D : ℝ, ∀ i, ‖y i‖ ≤ D) : series α f d = y 0 := by
  obtain ⟨D,hD⟩ := hb
  have ht : Tendsto (fun n => algebraMap K ℂ α ^ n * y n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => ‖algebraMap K ℂ α‖ ^ n * D) (fun n => ?_) ?_
    · rw [norm_mul,norm_pow]
      exact mul_le_mul_of_nonneg_left (hD _) (by positivity)
    · simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hα).mul_const D
  apply tendsto_nhds_unique (summable hα f hd).tendsto_sum_tsum_nat
  have hl := (tendsto_const_nhds (x := y 0)).sub ht
  rw [sub_zero] at hl
  refine hl.congr' (Eventually.of_forall fun n => ?_)
  rw [unfold_orbit hy n, add_sub_cancel_right]
  simp only [chunk, zero_add, map_sum]

theorem orbit_map {Z : K} (ha : α ≠ 0)
    (hy : ∀ i, y i = algebraMap K ℂ (f (d i)) + algebraMap K ℂ α * y (i+1))
    (hZ : algebraMap K ℂ Z = y 0) (i : ℕ) :
    algebraMap K ℂ (remainder α f d Z i) = y i := by
  rw [remainder, map_div₀, map_sub, map_pow, hZ, unfold_orbit hy i, add_sub_cancel_left]
  rw [mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ ((map_ne_zero_iff _
    (algebraMap K ℂ).injective).mpr ha))]

/-- Every bounded orbit with a low-complexity itinerary and algebraic
initial value over curve periods returns to a previous state. No
uniqueness of the digit choice is needed for the return. -/
theorem orbit_return {K : IntermediateField ℚ ℂ} [NumberField K]
    {α : K} {f : ℤ → K} (ha : α ≠ 0) (hα : ‖algebraMap K ℂ α‖ < 1)
    (hd : (Set.range d).Finite)
    (hy : ∀ i, y i = algebraMap K ℂ (f (d i)) + algebraMap K ℂ α * y (i+1))
    (hb : ∃ D : ℝ, ∀ i, ‖y i‖ ≤ D) (hz : IsAlgebraic PeriodComplex (y 0))
    (hs : ¬ Tendsto (fun n : ℕ => (words d n : ℝ) / n) atTop atTop) :
    ∃ i j, i < j ∧ y i = y j := by
  obtain ⟨B,hB⟩ := few_blocks_of_not_growth hd hs
  obtain ⟨s,hw⟩ := sampling_of_frequently hB
  have he := sum_orbit hα hd hy hb
  have hm : series α f d ∈ K :=
    (dichotomy (approximable_mem_blockField (approximable ha hα f hd hw))).resolve_right (fun h => h (he.symm ▸ hz))
  let Z : K := ⟨_,hm⟩
  have hZ : series α f d = algebraMap K ℂ Z := rfl
  have hrem := orbit_map ha hy (hZ.symm.trans he)
  obtain ⟨i,j,hij,heq⟩ := coincidence ha hα hd hw hZ
  exact ⟨i,j,hij, by rw [← hrem i, ← hrem j, heq]⟩

end TruthMines.BetaExpansions
