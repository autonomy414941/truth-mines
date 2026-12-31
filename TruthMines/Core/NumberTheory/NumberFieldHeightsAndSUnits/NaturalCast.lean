module

public import TruthMines.Core.NumberTheory.NumberFieldHeightsAndSUnits

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory

open scoped Classical Finset BigOperators NumberField
open NumberField

lemma absoluteLogHeight_natCast_le {K : Type*} [Field K] [NumberField K] (m : ℕ) :
    absoluteLogHeight (m : K) ≤ Real.log (m : ℝ) := by
  have heq : (m : K) = ∑ _i ∈ Finset.range m, (1 : K) := by simp
  rw [heq]
  have hsum := absoluteLogHeight_finset_sum_le (Finset.range m) (fun _ => (1 : K))
  simpa only [Finset.card_range, absoluteLogHeight_one, Finset.sum_const_zero, add_zero] using hsum

end TruthMines.Core.NumberTheory
