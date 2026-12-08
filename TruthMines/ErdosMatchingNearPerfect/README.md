# Explicit Near-Perfect Range for the Erdős Matching Conjecture

Lean 4 formalization of the near-perfect clique-regime theorems from
[`experiments/erdos-matching-near-perfect`](../../experiments/erdos-matching-near-perfect/README.md)
for the Erdős matching number `erdosMatchingNum k n s` ($m_k(n, s)$), the maximum number of edges in a
$k$-uniform hypergraph on `Fin n` containing no $s + 1$ pairwise disjoint edges.

## Main Proved Statements

Writing $m = k(s + 1) - 1$, $b = n - m$, and $u = s - k + 1$:

- **`erdos_matching_clique_attained`** (`Defs.lean`): For $k \ge 1$ and $n \ge k(s + 1)$, the complete
  $k$-uniform hypergraph on the first $m$ vertices is $(s + 1)$-matching-free and has $\binom{m}{k}$ edges.
- **`erdos_matching_near_perfect`** and **`erdos_matching_near_perfect_upper_bound`** (`ExponentialWindow.lean`):
  If $k \ge 5$, $s \ge k$, $n \ge k(s + 1)$, and $k(\exp(b/u) - 1)\exp(k^2/u) \le 1$, then
  `erdosMatchingNum k n s = (k * (s + 1) - 1).choose k`.
- **`erdos_matching_quadratic_window`** (`ExponentialWindow.lean`): Whenever $k \ge 5$,
  $s \ge 2k^2 + k - 1$, and $k(s + 1) \le n$ with $n - (k(s + 1) - 1) \le \lfloor (s - k + 1)/(2k) \rfloor$,
  `erdosMatchingNum k n s = (k * (s + 1) - 1).choose k`.
- **`erdos_matching_five_uniform`** and **`erdos_matching_five_uniform_upper_bound`** (`FiveUniform.lean`):
  Whenever $s \ge 138$ and $5(s + 1) \le n \le 5(s + 1) + \lfloor (s + 1)/6 \rfloor$,
  `erdosMatchingNum 5 n s = (5 * s + 4).choose 5`.
- **`Questions.lean`**: Registers `ErdosMatchingNearPerfectExponential`, `ErdosMatchingQuadraticWindow`,
  and `ErdosMatchingFiveUniformWindow` in `#frontier`.

## Module Structure

- `Defs.lean` — `IsUniform`, `IsMatching`, `IsMatchingFree`, `erdosMatchingNum`, and core clique attainment.
- `Shifting.lean` — Vertex shifting operators and shifted extremal hypergraph reduction.
- `BoardReduction.lean` — Core traces, lexicographically first absent $(k-1)$-subset $G_0$, matching blocks, and board weight inequality reduction.
- `BoardOrbits.lean` — Board populations (`TypeF`, `TypeJ`, `TypeD`), board symmetry group, and transitive orbit averaging.
- `OrbitCompletions.lean` — Deterministic short-set completions ($z > 0$ and $z = 0$), orbit-averaging bounds, and total-load sufficiency.
- `ExponentialWindow.lean` — Exponential series bounds for $k \ge 5$ and the explicit quadratic threshold window.
- `FiveUniform.lean` — Exact 21-orbit / 18-polynomial falling-factorial slack certificate for $k = 5, s \ge 138$.
- `Questions.lean` — `@[open_question, search_keys ...]` frontier declarations and settlement theorems.

## Verification

From a full Lake build workspace at the repository root:

```sh
lake build TruthMines.ErdosMatchingNearPerfect.Questions
python3 tools/verify_lean.py --compiled --json TruthMines/ErdosMatchingNearPerfect/*.lean
python3 -E -B tools/check_submission.py --diff main --run-verifiers
```
