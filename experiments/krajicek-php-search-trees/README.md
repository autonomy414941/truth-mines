# Krajíček `¬PHP_n` Bounded-Support Zero-Evaluation-Path Verifier (`experiments/krajicek-php-search-trees`)

Standalone Python 3 (stdlib-only) exact finite-field and combinatorics verifier for `TruthMines/PvsNPBarriers/KrajicekPhpSearchTrees.lean` and `TruthMines/PvsNPBarriers/KrajicekPhpQuestions.lean` (`arXiv:2609.35927`, §§4–6), stated on `LemmaFour.PhpSearchTree` and `LemmaFour.krajicekChiEvent` from `TruthMines/PvsNPBarriers/KrajicekLemmaFourObstructions.lean`:

- Exhaustively verifies the permutation double-counting identities on `LemmaFour.PhpRestriction(n, m)` (`|D^ρ| = m + 1`, `|R^ρ| = m`), including `card_restrictions_nonzeroVar_mul` for nonzero restricted variables (`x_p^ρ ≠ 0`), alongside the live-pair, matched-pair, and live-hole identities from `KrajicekLemmaFourObstructions.lean` across `(n, m) ∈ {(3, 2), (4, 3), (5, 4)}`.
- Regression-checks `LemmaFour.explicitDegreeTwoPhpDesign` (`KrajicekLemmaFourObstructions.lean`) over $\mathbb{F}_p$ ($p \in \{2, 3, 5, 7\}$, $m \in \{3, 4\}$) against every degree-$\le 2$ Polynomial Calculus generator of $(\neg\mathrm{PHP}_n)^\rho$ ($> 1{,}500$ generator checks).
- Builds the literal degree-$\le 2$ Polynomial Calculus spanning matrix of $V(n, 2)^\rho$ over $\mathbb{F}_2$ (verifying equivalence with restricting all unrestricted degree-$\le 2$ generators $g \cdot f$ of $\neg\mathrm{PHP}_n$ on $\mathrm{Res}(5, 4)$) and evaluates **both** conditions of Krajíček's Equation (2) (`LemmaFour.krajicekChiEvent`: $\mathrm{lab}(P) \notin D^\rho \times R^\rho$ and $1 \notin \mathrm{Span}(V(n, 2)^\rho \cup A(P)^\rho)$) by calling the exact Gaussian-elimination span oracle on **every** $(\rho, P)$ pair ($> 43{,}000$ oracle evaluations) across:
  - the sparse monomial query $x_{0,0} x_{1,1}$ on $\mathrm{Res}(5, 4)$ (including the regression restriction $\{2 \mapsto 0\}$ where $x_{0,0}^\rho = 0$ kills $x_{0,0} x_{1,1}$ while $x_{1,1}$ stays live),
  - a strictly non-vacuous zero-evaluation-path Equation (3) lower-bound instance on $\mathrm{Res}(7, 4)$ (`krajicekEquationThree_sparsePath_lower_bound`, $|U| = 1$, loss term strictly below LHS), and
  - `LemmaFour.readOnceColumnTree` on $\mathrm{Res}(4, 3)$ and $\mathrm{Res}(5, 3)$, cross-checking against the `LemmaFour.readOnceColumnTree_krajicekEquationThree_uniform_upper_bound` and `LemmaFour.readOnceColumnTree_krajicekEquationThree_refined_upper_bound` controls from `KrajicekLemmaFourObstructions.lean`.

## Commands

```bash
python3 -B experiments/krajicek-php-search-trees/verify_krajicek_php_search_trees.py --json
python3 -B -m unittest discover -s experiments/krajicek-php-search-trees -v
python3 -O -B -m unittest discover -s experiments/krajicek-php-search-trees -v
```
