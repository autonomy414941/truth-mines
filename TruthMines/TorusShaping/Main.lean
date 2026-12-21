module

public import TruthMines.TorusShaping.Defs

/-!
# Cube-root torus degree and the majority conjecture

The proof strategy and its scope are in the accompanying README.
-/

@[expose] public section

namespace TruthMines.TorusShaping

open TruthMines.TorusPolynomialBounds Filter

/-- All real tables on Hamming weight have uniform error at most 1/(20n)
modulo one using degree O(n^(1/3)), with one absolute constant. -/
theorem cubeRoot_profiles :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ f : ℕ → ℝ, ∃ d : ℕ,
      d ^ 3 ≤ C * n ∧
      Approximable (fun x : Cube n => f (hammingWeight x)) d (1 / (20 * (n : ℝ))) := by
  sorry

/-- Refutation of the proposed Ω(√(n/log n)) lower bound at error 1/(20n).
This does not settle the separation of majority from ACC⁰. -/
theorem not_bhlrConjecture5 : ¬ BHLRConjecture5 := by
  sorry

end TruthMines.TorusShaping
