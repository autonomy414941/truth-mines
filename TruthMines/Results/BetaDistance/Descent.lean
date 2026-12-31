module

public import TruthMines.Results.BetaDistance.Prefixes
public import TruthMines.Results.BetaDistance.Shifts
public import TruthMines.Results.SparseSeries.Prefix
public import TruthMines.Results.BetaExpansions.Orbits
import TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation.GeometricTail
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions.ProductField

/-!
# Descent to the field of the base

First use the tables starting at a positive cutoff. Their monomials
live in a band, so the action theorem gives algebraicity over ℚ.
Then the block-field dichotomy with the cutoff restored gives
membership in the original number field.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BetaDistance

open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Transcendence
open TruthMines.MahlerPeriods TruthMines.BetaExpansions TruthMines.Cobham
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions (ProductField)
open TruthMines.Core.Combinatorics.Words (Sampling along)
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.BetaExpansion
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation (precision_length)
open Filter Real Finset
open scoped Classical Topology

open SparseSeries

variable {K : IntermediateField ℚ ℂ} [NumberField K] [Sampling]
    {α : K} {f : ℤ → K} {d : ℕ → ℤ}

private theorem generated {x : ℕ → K} (h : Moderate x) :
    ∃ v, Generated v ∧ v =ᶠ[along] fun n => K.val (x n) := by
  obtain ⟨B,hB,h⟩ := moderate_iff.mp h
  exact generate K.val hB.le h

theorem Comparison.expands (H : Comparison d) (hd : (Set.range d).Finite)
    (ha : α ≠ 0) (hα : ‖algebraMap K ℂ α‖ < 1) (f : ℤ → K) :
    Expands K.val (fun _ : Unit => α) (series α f d) := by
  intro A hA
  obtain ⟨T,ht,x,hx,-,h⟩ := H.tail hd ha (contracting_pow hα) f hA
  obtain ⟨g,hg,hg'⟩ := generated (prefix_moderate α f hd A)
  choose v hv hv' using fun t => generated (hx t)
  refine ⟨T,ht,g,v,hg,hv,fun w => ?_⟩
  obtain ⟨D,hD,hb⟩ := geometric α f hd
  obtain ⟨L,hL⟩ := precision_length (norm_nonneg _) hα hD hb w
  obtain ⟨p,hp,N,i,hi⟩ := h L
  obtain ⟨J,hj,c,u,r,hc,hu,he⟩ :=
    write_shifts K.val (contracting_height ha hα) hp hv' A
  refine ⟨J,hj,c,u,r,hc,hu,?_⟩
  obtain ⟨C,hC,h⟩ := hL (fun n => A*n+i n) (hi.mono fun _ h => h.1.trans (Nat.le_add_left _ _))
  refine ⟨C,hC,?_⟩
  filter_upwards [hi,hg',he,h] with n hn hg he h
  have hchunk := chunk_add α f d 0 (A*n) (i n)
  rw [zero_add] at hchunk
  rw [Pi.sub_apply,Pi.add_apply,he,hg,hn.2.2,← map_add,← hchunk,
    norm_sub_rev]
  simpa only [chunk,zero_add,map_sum,Pi.sub_apply,series] using! h

/-- Membership in the field of definition, including when the series
is assumed algebraic over a field with the product bound. -/
theorem Comparison.definedOver (H : Comparison d) (hd : (Set.range d).Finite)
    (ha : α ≠ 0) (hα : ‖algebraMap K ℂ α‖ < 1)
    {E : IntermediateField qbar ℂ} (hE : ProductField E)
    (hz : IsAlgebraic E (series α f d)) : series α f d ∈ K := by
  have act := (H.expands hd ha hα f).action (fun _ => hα)
  have hz' : IsAlgebraic ℚ (series α f d) :=
    mem_algebraicClosure_iff.mp (hE.algebraic_of_action hz act.mem)
  have hb := (H.prefixes hd ha (contracting_pow hα) f).approximable hα hd
  exact (dichotomy (approximable_mem_blockField hb)).resolve_right (fun h => h
    (hz'.extendScalars (algebraMap ℚ CurvePeriods.PeriodComplex).injective))

end TruthMines.BetaDistance
