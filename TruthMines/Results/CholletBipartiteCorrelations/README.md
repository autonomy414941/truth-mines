# Strong self-conjugate permanent inequality for bipartite supports

This directory formalizes
[`experiments/chollet-bipartite-correlations`](../../../experiments/chollet-bipartite-correlations/README.md)
in Lean 4 over Mathlib's `Matrix.permanent`, `Matrix.PosSemidef`, `Matrix.hadamard`, and
`SimpleGraph.IsBipartite`.

For every finite complex positive semidefinite matrix $A$ whose off-diagonal support graph
$G(A)$ is bipartite (with parts of arbitrary finite sizes), we prove

$$\operatorname{per}(A \circ \bar A) \le \operatorname{per}(A)\prod_i a_{ii},$$

along with the dimension-independent quantitative logarithmic gap over edges, the exact
equality classification, and the ordinary self-conjugate Chollet corollary.

## Results

All main theorems in `Main.lean` hold for arbitrary finite index types `ι : Type u`:

- **Strong self-conjugate permanent inequality** (`strong_self_conjugate_permanent_ineq`):
  `(A ⊙ A.map star).permanent ≤ A.permanent * ∏ i, A i i`.
- **Zero-diagonal vanishing** (`strong_self_conjugate_permanent_zero_of_diag_zero`):
  if `∃ u, A u u = 0`, both `(A ⊙ A.map star).permanent` and `A.permanent * ∏ i, A i i` are `0`.
- **Quantitative logarithmic gap, Eq. (1)** (`bipartite_correlation_log_gap`):
  for `∀ u, A u u ≠ 0` and `C = diagonalNormalization A`,
  $$\frac{1}{648}\sum_{\{u,v\} \in E(G(A))} |c_{uv}|^2(1 - |c_{uv}|^2) \le \log\frac{\operatorname{per} C}{\operatorname{per}(C \circ \bar C)}.$$
- **Equality classification** (`strong_self_conjugate_permanent_eq_iff`):
  for `∀ u, A u u ≠ 0`, equality holds if and only if `diagonalNormalization A` is permutationally
  equivalent to a direct sum of `1 × 1` blocks `[1]` and `2 × 2` blocks
  `!![1, ω; star ω, 1]` with `‖ω‖ = 1` (`IsDirectSumOfUnitAndTwoByTwoBlocks`).
- **Ordinary self-conjugate Chollet bound** (`chollet_self_conjugate_permanent_ineq`):
  `(A ⊙ A.map star).permanent ≤ A.permanent * (A.map star).permanent` (using `∏ i, A i i ≤ A.permanent`
  from `permanent_im_and_prod_diag_le`).

`Questions.lean` registers these results for `#frontier` on `Fin n` as
`StrongSelfConjugatePermanentBipartite` and `CholletSelfConjugatePermanentBipartite`, each with a
`_proved` theorem.

## Proof structure

1. **Diagonal and bipartite normalization** (`Defs.lean`, `Main.lean`):
   `2 × 2` principal minors give `‖A u v‖ ^ 2 ≤ (A u u).re * (A v v).re`. When all diagonal entries
   are positive, scaling by `D_{uu} = √(a_{uu})` reduces to a correlation matrix `C` permutationally
   equivalent to `bipartiteBlock X = fromBlocks 1 X Xᴴ 1`, whose squared off-diagonal moduli
   `y_{ij} = ‖X i j‖ ^ 2` have row sums `r_i ≤ 1` and column sums `≤ 1` by Bessel's inequality.
2. **Lemma 1 — Gram lower bound via Fischer moments** (`FischerMoments.lean`):
   Using the Fischer (Bargmann–Fock) inner product on `MvPolynomial (α ⊕ β) ℂ` and the
   Gram-permanent identity, `P = (bipartiteBlock X).permanent` is real, `1 ≤ P`, and equals
   `𝔼 ∏ i, (1 + ν_i)` with `𝔼 ν_i = r_i` and `𝔼 [ν_i(ν_i - 1)/2] = r_i^2 - s_i`. Applying Jensen's
   inequality for `Real.log` and `log (1 + k) ≥ k log 2 - (k(k-1)/2) log (4/3)` yields
   $$\log P \ge \sum_i \bigl[r_i \log 2 - (r_i^2 - s_i)\log(4/3)\bigr].$$
3. **Lemma 2 — Directed-cycle upper bound** (`DirectedCycles.lean`):
   Expanding over independent partial-map choices `α → Option β` and `β → Option α` gives
   `Q = (bipartiteBlock X ⊙ (bipartiteBlock X).map star).permanent = 𝔼 2^K`, where `K` counts
   directed cycles (including mutual pairs). Counting active left vertices `N` and mutual pairs `M`
   gives `N - M ≥ 2(K - M)` and `2^K ≤ t^N (2/t)^M` for `√2 ≤ t ≤ 2`. Expanding `(2/t)^M` over
   subsets of mutual pairs and relaxing right-endpoint distinctness gives
   $$Q \le \prod_i \bigl[1 + (t - 1) r_i + (2 - t) s_i\bigr].$$
4. **Scalar comparison and equality** (`ScalarGap.lean`, `Main.lean`):
   Evaluating Lemma 2 at `t = 17/12` (`t^2 = 289/144 > 2`) and proving the rowwise gap
   `D(r, s) ≥ r(1 - r)/96 + (r^2 - s)/648 ≥ (r - s)/648` gives Eq. (1). Equality forces
   `y_{ij} ∈ {0, 1}` for all `i, j`; the row/column sum bounds force the unit entries to form a
   matching, yielding the block-diagonal classification.

## Files

- `TruthMines/Core/LinearAlgebra/Permanent.lean`: shared `Matrix.permanent` identities reused here
  (permutation/reindexing invariance, `map`, `map star`, `conjTranspose`, zero row/column,
  diagonal scaling, block-diagonal multiplicativity, `2 × 2` expansion, nonnegative lower bounds).
- `Defs.lean`: `supportGraph`, `diagonalNormalization`, `bipartiteBlock`, `symEdgeGap`,
  `IsDirectSumOfUnitAndTwoByTwoBlocks`, `2 × 2` PSD principal minor bounds, and Bessel row/column
  sum bounds.
- `ScalarGap.lean`: elementary log bounds (`log(4/3) < 1/3 - 1/18 + 1/81`, `log 2 < 3/4`),
  discrete log quadratic lower bound for `k : ℕ`, and the rowwise gap `rowGap_ge` at `t = 17/12`.
- `FischerMoments.lean`: Fischer inner product on `MvPolynomial`, Gram-permanent identity,
  `pderiv` moment formulas, and `bipartiteBlock_permanent_and_log_bound` (Lemma 1).
- `DirectedCycles.lean`: finite partial-map probability space, bijection with permutations
  (`Q = 𝔼 2^K`), cycle-length inequality `2^K ≤ t^N (2/t)^M`, and `bipartiteBlock_hadamard_star_permanent_le`
  (Lemma 2).
- `Main.lean`: combines Lemmas 1–2 and `ScalarGap`, establishes the equality classification,
  and lifts from `bipartiteBlock X` to general PSD matrices with bipartite support.
- `Questions.lean`: `#frontier` declarations.

## Verification

From the repository root:

```bash
lake build TruthMines.Core.LinearAlgebra.Permanent TruthMines.Results.CholletBipartiteCorrelations.Questions
python3 tools/verify_lean.py --compiled --jobs 2 --timeout 900 --json TruthMines/Core/LinearAlgebra/Permanent.lean TruthMines/Results/CholletBipartiteCorrelations/*.lean
```

The proofs use no `sorry` and no `native_decide`, and depend only on the standard Lean axioms
`propext`, `Classical.choice`, and `Quot.sound`.
