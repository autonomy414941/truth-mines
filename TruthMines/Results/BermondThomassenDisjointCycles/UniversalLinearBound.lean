module

public import TruthMines.Results.BermondThomassenDisjointCycles.FixedPointCert


/-!
# Universal Linear Upper Bound `f(k) ≤ 13k` for the Bermond–Thomassen Conjecture

Combining the finite pure-kernel vertex-splitting DAG up to `k = 524288 = 2^19`
(`validOutDegreeThreshold_thirteen_mul_of_le_524288`) with the closed-form symbolic `q`-th moment
potential cycle-deletion induction step for all `k ≥ 524288`
(`validOutDegreeThreshold_thirteen_mul_of_ge_two_pow_nineteen`), this module establishes the
unconditional universal linear bound `f(k) ≤ 13 * k` for every integer `k ≥ 1`, improving Bucić's
standing all-`k` bound `f(k) ≤ 18 * k` (*Discrete Math.* 341 (2018), 2231–2236) and breaking
below the `16 * k` uniform-splitting barrier.
-/

@[expose] public section

namespace TruthMines.Results.BermondThomassenDisjointCycles

/-- Every nonempty finite simple loopless digraph with minimum out-degree at least `13 * k`
(`k ≥ 1`) contains `k` pairwise vertex-disjoint directed cycles. -/
theorem validOutDegreeThreshold_thirteen_mul :
    ∀ k : ℕ, 1 ≤ k → ValidOutDegreeThreshold k (13 * k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk1
    by_cases hk_le : k ≤ 524288
    · exact validOutDegreeThreshold_thirteen_mul_of_le_524288 hk1 hk_le
    · have hk_ge : 524288 ≤ k := by omega
      exact validOutDegreeThreshold_thirteen_mul_of_ge_two_pow_nineteen hk_ge
        (fun k' hk'1 hk'_lt => ih k' hk'_lt hk'1)

/-- Universal linear upper bound `f(k) ≤ 13 * k` on the Bermond–Thomassen extremal function
for every integer `k ≥ 1`. -/
theorem bermondThomassenNumber_le_thirteen_mul (k : ℕ) (hk : 1 ≤ k) :
    bermondThomassenNumber k ≤ 13 * k :=
  bermondThomassenNumber_le_of_valid (validOutDegreeThreshold_thirteen_mul k hk)

/-- For every `k ≥ 1`, the Bermond–Thomassen extremal threshold `f(k)` is well-defined and valid:
every nonempty finite simple loopless digraph with minimum out-degree at least
`bermondThomassenNumber k` contains `k` pairwise vertex-disjoint directed cycles. -/
theorem validOutDegreeThreshold_bermondThomassenNumber_all (k : ℕ) (hk : 1 ≤ k) :
    ValidOutDegreeThreshold k (bermondThomassenNumber k) :=
  validOutDegreeThreshold_bermondThomassenNumber (validOutDegreeThreshold_thirteen_mul k hk)

/-- Unconditional two-sided sandwich `2 * k - 1 ≤ f(k) ≤ 13 * k` for every integer `k ≥ 1`. -/
theorem bermondThomassenNumber_bounds (k : ℕ) (hk : 1 ≤ k) :
    2 * k - 1 ≤ bermondThomassenNumber k ∧ bermondThomassenNumber k ≤ 13 * k :=
  ⟨two_mul_sub_one_le_bermondThomassenNumber hk (validOutDegreeThreshold_thirteen_mul k hk),
   bermondThomassenNumber_le_thirteen_mul k hk⟩

end TruthMines.Results.BermondThomassenDisjointCycles
