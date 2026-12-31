module

public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions.Representations
public import TruthMines.Core.NumberTheory.Arith.AlgHeight.TraceCoordinates

/-!
# Rational coordinates from the field trace

A sequence in one fixed number field, of logarithmic Weil height at most
linear in the index, belongs to a generating space. Use the trace-dual
basis so every coordinate is a sum of a fixed number of conjugates.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

namespace TruthMines.MahlerPeriods
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions

open Filter Module Core.NumberTheory.Arith Core.NumberTheory.Transcendence
open scoped NumberField

/-- A complex sequence in a generating space of controlled coordinates. -/
def Generated (v : ℕ → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → ℕ → ℚ), (∀ i, LinearHeight (x i)) ∧ v ∈ generators qbar x

variable {K : Type} [Field K] [NumberField K] {u : ℕ → K}

/-- Rationalization in a fixed number field, with any complex embedding. -/
theorem generated_of_linearHeight (h : LinearHeight u) (σ : K →ₐ[ℚ] ℂ) :
    Generated (fun n => σ (u n)) := by
  let b := finBasis ℚ K
  let x (i : Fin (finrank ℚ K)) (n : ℕ) := b.traceDual.repr (u n) i
  let a (i : Fin (finrank ℚ K)) : qbar :=
    ⟨σ (b.traceDual i), mem_algebraicClosure_iff.mpr
      (IsAlgebraic.algHom σ (Algebra.IsAlgebraic.isAlgebraic _))⟩
  refine ⟨_, inferInstance, x, fun i => ?_, ?_⟩
  · simp only [x, Basis.traceDual_repr_apply, Algebra.traceForm_apply]
    exact h.trace_mul (b i)
  · have he : (fun n => σ (u n)) = ∑ i, a i • complexify (x i) := by
      funext n
      conv_lhs => rw [← b.traceDual.sum_repr (u n)]
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show σ (x i n • b.traceDual i) = x i n • σ (b.traceDual i) from σ.toLinearMap.map_smul _ _, Pi.smul_apply, complexify_apply]
      change (x i n) • σ (b.traceDual i) = σ (b.traceDual i) * (x i n : ℂ)
      rw [Rat.smul_def, mul_comm]
    rw [he]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (mem_generators x i))

end TruthMines.MahlerPeriods
