module

public import TruthMines.Composition.Rate
public import TruthMines.Composition.Head
public import TruthMines.Composition.Suffix
public import TruthMines.Composition.Generating

/-!
# A uniform separation from the entropy bound with twice as many active items as letters
-/

@[expose] public section

noncomputable section

namespace TruthMines.Composition

open Finset Function Real
open scoped Classical

open EvenSums TruthMines.Core.InformationTheory.SubsetSum

variable {q : ℕ}

theorem old_bound (hq : 10000 ≤ q) : 0.80 < benchmark q (2*q) := by
  refine lt_of_lt_of_le ?_ (entropy_lower (by omega : 2 ≤ q) (by omega : 2 ≤ 2*q))
  apply (lt_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < 2*q))).mpr
  push_cast
  linarith [benchmark_cost hq]

/-- At every alphabet size q ≥ 10000 the per-test entropy bound at
order 2q exceeds 0.80 nats, but the code rate is at most 0.74 nats. -/
theorem compositional_gap (hq : 10000 ≤ q) :
    0.80 < benchmark q (2*q) ∧
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Column q n),
      Separates (2*q) f → (Fintype.card A : ℝ) ≤ exp (n*0.74) := by
  have hp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have he : 2 ≤ q := by omega
  refine ⟨old_bound hq, rate_at (p := 0.5815) (R := 0.7397) he he tilt_pos.le
    (by norm_num) (by norm_num) ?_ ?_ (by norm_num)⟩
  · linarith [head_cost hq]
  · linarith [suffix_cost he]

end TruthMines.Composition
