# Logarithmic reset-threshold improvement for regular synchronizing automata

Status: open

## Target

Improve I. K. Rystsov's 1995 upper bound `2(n - 1)^2` ([Rystsov 1995, Theorem 5](https://cyber.bibl.u-szeged.hu/index.php/actcybern/article/view/3453); [Cybernet. Systems Anal. 31(5):669-674, 1995](https://doi.org/10.1007/BF02366314); [Volkov, Entry D4](https://arxiv.org/abs/2508.15655)) on the reset threshold of `n`-state regular synchronizing automata.

## Central gap

Rystsov (1995) showed that every proper non-singleton subset of an `n`-state regular synchronizing automaton is `(2n - 2)`-extensible, yielding `rt(A) <= 1 + (n - 2)(2n - 2) < 2(n - 1)^2`. Unlike one-cluster (`Entry D1`) and completely reachable (`Entry D2`) automata, no logarithmic or harmonic saving below `2n^2 - O(n)` was established for regular automata (`Entry D4`).

## Verified progress

- **Argument (triangular coordinate-cover rank bound and dual-complement pullback chain).** Let `W` be a regular word collection of maximum word length `l` and multiplicity `m >= 1` (`forall p r in Q, |{w in W : p . w = r}| = m`, so `|W| = m n`). For any `T subsetneq Q` of size `k` (`1 <= k <= n - 1`) and any prefix `x`, `sum_{y in W} |(x y)^{-1}(T)| = |W| k`. Either some `y in W` already satisfies `|y^{-1}(T)| > k` (length `<= l`), or every `y in W` has `|y^{-1}(T)| = k`. In the uniform-size case, the `0/1` preimage indicators `v_y = 1_{y^{-1}(T)}` (`y in W`) have weight `k` and average `(k / n) 1_Q`, so `V_T = span_Q {v_y : y in W}` contains `1_Q` and all complementary weight-`(n - k)` indicators `1_Q - v_y`. Greedy coordinate covering produces a unit-diagonal triangular submatrix of size `r >= ceil(n / k)` on `{v_y}` and `r' >= ceil(n / (n - k))` on `{1_Q - v_y}`, proving `dim(V_T) >= d(n, k) := max(ceil(n / k), ceil(n / (n - k)))`. Pulling back the centered subspace `V_bar_T = span_Q {v_y - (k/n) 1_Q : y in W}` (`dim = dim(V_T) - 1`) inside the `(n - 1)`-dimensional zero-sum hyperplane `H_0` forces escape from `H_0` in at most `n - dim(V_T) + 1` steps, yielding an extending word `x y_+` of length at most `n + 1 + l - d(n, k)` (`2n - d(n, k)` when `l <= n - 1`).
- **Argument (harmonic and logarithmic upper bounds).** Summing from `k = 2` to `n - 1` (after a single singular letter at `k = 1`) proves `rt(A) <= 1 + sum_{k=2}^{n-1} (2n - max(ceil(n / k), ceil(n / (n - k)))) <= 2n^2 - 2n H_{floor(n/2)} - 3n + 3 <= 2n^2 - 2n ln(floor(n/2) + 1) - 3n + 3 < 2(n - 1)^2` for all `n >= 2`.

## Next

Formalize `TruthMines/RegularAutomataReset/` in Lean 4 (`Defs.lean`, `LinearBound.lean`, `ResetBound.lean`, `README.md`) and verify all Ready gates.
