module

public import TruthMines.Results.AffineInvariance.Lower
public import TruthMines.Results.AffineInvariance.Upper

/-! # Sharp order of almost affine invariance over prime fields

Quantitative question of Ma, Tang and Xu, Remark 1.3, following Green's problem 90.
-/

@[expose] public section

namespace TruthMines.Results.AffineInvariance

open Finset

/-- Uniformly for prime p and K ≥ 2, the optimal worst-case number of changed
points is of order p min(1, K / log p). The lower bound holds on the full
middle half of the density range. The construction has size exactly ⌊p/2⌋. -/
theorem sharp_affine_invariance_proof :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime] (K : ℕ), 2 ≤ K →
      (∀ A : Finset (ZMod p), p ≤ 4 * A.card → 4 * A.card ≤ 3 * p →
        ∃ a b : ZMod p, allowed K a b ∧ scale p K ≤ C * changes A a b) ∧
      (∃ A : Finset (ZMod p), A.card = p / 2 ∧
        ∀ a b : ZMod p, allowed K a b → changes A a b ≤ C * scale p K) := by
  refine ⟨10000, by norm_num, ?_⟩
  intro p hp K hK
  exact ⟨lower hK, upper p hK⟩

end TruthMines.Results.AffineInvariance
