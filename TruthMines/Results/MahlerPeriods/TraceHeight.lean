module

public import TruthMines.Results.MahlerPeriods.Representations
public import TruthMines.Core.NumberTheory.Arith.AlgHeight.TraceCoordinates

/-!
# Rational coordinates from the field trace

A sequence in one fixed number field, of logarithmic Weil height at most
linear in the index, belongs to a generating space. Use the trace-dual
basis so every coordinate is a sum of a fixed number of conjugates.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MahlerPeriods

open Filter Module Core.NumberTheory.Arith Core.NumberTheory.Transcendence
open scoped NumberField

/-- A complex sequence in a generating space of controlled coordinates. -/
def Generated (v : ℕ → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → ℕ → ℚ), (∀ i, Controlled (x i)) ∧ v ∈ generators qbar x

theorem controlled_of_linearHeight {u : ℕ → ℚ} (h : LinearHeight u) : Controlled u := by
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun n => (u n).num, fun n => (u n).den, ?_⟩
  filter_upwards [h] with n hn
  have hd := (u n).den_pos
  have hb := height_rat_num_den_bounds (u n)
  have he := Real.exp_le_exp.mpr hn
  refine ⟨by positivity, ?_, ?_, by rw [Int.norm_natCast]; exact hb.2.trans he⟩
  · rw [Int.cast_natCast, Rat.den_mul_eq_num]
  · simpa only [Int.norm_eq_abs, Nat.cast_natAbs, Int.cast_abs, scale] using hb.1.trans he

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
    exact controlled_of_linearHeight (h.trace_mul (b i))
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
