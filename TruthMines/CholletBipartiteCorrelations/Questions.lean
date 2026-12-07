import TruthMines.Frontier
import TruthMines.CholletBipartiteCorrelations.Main

/-!
# Named Questions and Frontier for Bipartite Self-Conjugate Permanent Inequalities

This module registers for `#frontier` our Lean 4 formalization of the main theorems from
`experiments/chollet-bipartite-correlations/README.md`:

* `StrongSelfConjugatePermanentBipartite` (**proved**): for every `n : ℕ` and every complex
  positive semidefinite matrix `A : Matrix (Fin n) (Fin n) ℂ` whose off-diagonal support graph
  `supportGraph A` is bipartite:
  1. Strong self-conjugate permanent inequality:
     `(A ⊙ A.map star).permanent ≤ A.permanent * ∏ i, A i i`.
  2. Zero-diagonal vanishing: if `∃ u, A u u = 0`, both sides vanish.
  3. Quantitative logarithmic edge gap (Equation (1)): if `∀ u, A u u ≠ 0` and
     `C = diagonalNormalization A`, then
     `(1 / 648) * ∑ e ∈ (supportGraph A).edgeFinset, symEdgeGap C e ≤
       Real.log (C.permanent.re / (C ⊙ C.map star).permanent.re)`.
  4. Equality classification: for `∀ u, A u u ≠ 0`, equality holds if and only if
     `diagonalNormalization A` is permutationally equivalent to a direct sum of `1 × 1` blocks
     `[1]` and `2 × 2` blocks `!![1, ω; star ω, 1]` with `‖ω‖ = 1`.
* `CholletSelfConjugatePermanentBipartite` (**proved**): the ordinary self-conjugate Chollet
  bound `(A ⊙ A.map star).permanent ≤ A.permanent * (A.map star).permanent` for all finite complex
  PSD matrices with bipartite off-diagonal support.

Note: `Main.lean` proves all theorems universe-polymorphically over arbitrary finite index types
`ι : Type u`; the frontier propositions below instantiate `ι = Fin n` (`n : ℕ`) so that each
proposition lives in `Prop` with no universe parameters.
-/

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.CholletBipartiteCorrelations

/-! ## Settled questions -/

/-- **Strong Self-Conjugate Permanent Inequality, Quantitative Logarithmic Gap, and Equality
Classification for Bipartite PSD Supports** (resolving the all-width bipartite self-conjugate case
of the Bapat–Sunder 1985 permanent question and extending Schubr's width-`≤ 5` results to arbitrary
part sizes): for every `n : ℕ` and every complex PSD matrix `A : Matrix (Fin n) (Fin n) ℂ` with
bipartite off-diagonal support graph `supportGraph A`,
1. `(A ⊙ A.map star).permanent ≤ A.permanent * ∏ i, A i i`,
2. if some diagonal entry vanishes then both sides are zero,
3. if all diagonal entries are nonzero then with `C = diagonalNormalization A`,
   `(1 / 648) * ∑ e ∈ (supportGraph A).edgeFinset, symEdgeGap C e ≤
     Real.log (C.permanent.re / (C ⊙ C.map star).permanent.re)`, and
4. for nonzero diagonal, equality holds iff `C` is permutationally equivalent to a direct sum of
   `1 × 1` `[1]` blocks and `2 × 2` blocks `!![1, ω; star ω, 1]` with `‖ω‖ = 1`. -/
@[open_question, search_keys "Chollet permanent conjecture" "Bapat-Sunder" "bipartite" "positive semidefinite" "Hadamard product" "permanent"]
def StrongSelfConjugatePermanentBipartite : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
    A.PosSemidef →
    (supportGraph A).IsBipartite →
    ((A ⊙ A.map star).permanent ≤ A.permanent * ∏ i, A i i) ∧
    ((∃ u, A u u = 0) →
      (A ⊙ A.map star).permanent = 0 ∧ A.permanent * ∏ i, A i i = 0) ∧
    ((∀ u, A u u ≠ 0) →
      let C := diagonalNormalization A
      letI := Classical.decRel (supportGraph A).Adj
      (1 / 648 : ℝ) * ∑ ed ∈ (supportGraph A).edgeFinset, symEdgeGap C ed ≤
        Real.log (C.permanent.re / (C ⊙ C.map star).permanent.re)) ∧
    ((∀ u, A u u ≠ 0) →
      ((A ⊙ A.map star).permanent = A.permanent * ∏ i, A i i ↔
        IsDirectSumOfUnitAndTwoByTwoBlocks (diagonalNormalization A)))

/-- Proof of `StrongSelfConjugatePermanentBipartite`. -/
theorem strongSelfConjugatePermanentBipartite_proved :
    StrongSelfConjugatePermanentBipartite := by
  intro n A hA hbip
  exact ⟨strong_self_conjugate_permanent_ineq hA hbip,
    strong_self_conjugate_permanent_zero_of_diag_zero hA,
    bipartite_correlation_log_gap hA hbip,
    strong_self_conjugate_permanent_eq_iff hA hbip⟩

/-- **Ordinary Self-Conjugate Chollet Permanent Bound for Bipartite PSD Supports**:
for every `n : ℕ` and every complex positive semidefinite matrix `A : Matrix (Fin n) (Fin n) ℂ`
whose off-diagonal support graph is bipartite,
`(A ⊙ A.map star).permanent ≤ A.permanent * (A.map star).permanent`. -/
@[open_question, search_keys "Chollet permanent conjecture" "self-conjugate" "bipartite" "positive semidefinite" "Hadamard product" "permanent"]
def CholletSelfConjugatePermanentBipartite : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
    A.PosSemidef →
    (supportGraph A).IsBipartite →
    (A ⊙ A.map star).permanent ≤ A.permanent * (A.map star).permanent

/-- Proof of `CholletSelfConjugatePermanentBipartite`. -/
theorem cholletSelfConjugatePermanentBipartite_proved :
    CholletSelfConjugatePermanentBipartite :=
  fun _ _ hA hbip => chollet_self_conjugate_permanent_ineq hA hbip

end TruthMines.CholletBipartiteCorrelations
