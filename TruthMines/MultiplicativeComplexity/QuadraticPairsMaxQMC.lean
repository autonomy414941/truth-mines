import TruthMines.MultiplicativeComplexity.Basic

/-!
# Exact maximum quadratic multiplicative complexity of pairs of quadratic Boolean forms

Mirwald and Schnorr (*Theoretical Computer Science* 102 (1992), 307–328, Theorem 4.5, p. 322;
repeated after Corollary 5.4, p. 327) stated that for every `n`, the maximum level-one
(quadratic) multiplicative complexity `L₁(f₁, f₂)` over all pairs of quadratic Boolean forms in
`n` variables equals `⌊3n / 4⌋`. Obuchi (*Small Results in Circuit Complexity and Tensor Rank*,
`10.5281/zenodo.24781429`, December 2026) observed that this formula fails for `n ≡ 2 (mod 4)`
with `n ≥ 6` via `2m`-variable all-nondegenerate pencils of level-one cost `⌈3m / 2⌉`.

In fact, Theorem 4.5 of Mirwald–Schnorr also fails for every `n ≡ 1 (mod 4)` with `n ≥ 9`
(starting at `n = 9`, where `max L₁ = 7 > 6 = ⌊27 / 4⌋`), and the exact maximum over all pairs
of quadratic Boolean functions in `n` variables for every `n : ℕ` is

* `⌊3n / 4⌋` for `n ≤ 5`, and
* `⌊(3n + 2) / 4⌋` for `n ≥ 6`.
-/

namespace TruthMines.MultiplicativeComplexity

open SixVsSeven Finset

/-- A two-output Boolean map on `n` inputs whose coordinates are homogeneous quadratic forms
`∑_{i < j} a_{o, i, j} x_i x_j` over `𝔽₂`, matching Section 2 of Mirwald–Schnorr (1992). -/
def IsHomogeneousQuadraticPair {n : ℕ} (f : (Fin n → F) → Fin 2 → F) : Prop :=
  ∃ a : Fin 2 → Fin n → Fin n → F,
    ∀ (x : Fin n → F) (o : Fin 2),
      f x o = ∑ i : Fin n, ∑ j : Fin n, if i < j then a o i j * x i * x j else 0

/-- Exact maximum quadratic (level-one) multiplicative complexity over all pairs of degree-`≤ 2`
Boolean functions in `n` variables. -/
def maxPairQMC (n : ℕ) : ℕ :=
  if n ≤ 5 then 3 * n / 4 else (3 * n + 2) / 4

/-- Every pair of Boolean functions in `n` variables computable by a quadratic XOR–AND circuit
can be computed by a quadratic XOR–AND circuit with at most `maxPairQMC n` AND gates. -/
theorem qmcLe_maxPairQMC (n : ℕ) (f : (Fin n → F) → Fin 2 → F)
    (hf : ∃ t, QMCLe f t) : QMCLe f (maxPairQMC n) := by
  sorry

/-- For every `n : ℕ`, there exists a pair of homogeneous quadratic forms in `n` variables whose
exact quadratic (level-one) multiplicative complexity equals `maxPairQMC n`. In particular, for
every `n ≡ 2 (mod 4)` with `n ≥ 6` and every `n ≡ 1 (mod 4)` with `n ≥ 9`, its quadratic
multiplicative complexity is `⌊3n / 4⌋ + 1 > ⌊3n / 4⌋`. -/
theorem exists_pair_exact_maxPairQMC (n : ℕ) :
    ∃ f : (Fin n → F) → Fin 2 → F, IsHomogeneousQuadraticPair f ∧
      ∀ t, QMCLe f t ↔ maxPairQMC n ≤ t := by
  sorry

end TruthMines.MultiplicativeComplexity
