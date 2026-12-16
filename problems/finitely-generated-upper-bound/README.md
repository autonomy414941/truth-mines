# Upper bound for finitely generated synchronizing automata

Status: parked

## Target

Improve the `3n - 5` upper bound of [Pribavkina and Rodaro, Theorem 4 and Section 9](https://doi.org/10.1016/j.ic.2010.11.020) ([Volkov, Entry B7](https://arxiv.org/abs/2508.15655)) on the reset threshold of `n`-state finitely generated synchronizing automata toward the lower bound `n` established for even `n >= 4` in [PR #633](https://github.com/tomato414941/truth-mines/pull/633).

## Central gap

Pribavkina and Rodaro prove `rt(A) <= 2 k(a) + n - 1 <= 3n - 5` for every letter `a` (where `k(a)` is the stabilization index `Q . a^{k(a)} = m(a)`). Narrowing the leading constant below `3` requires bounding the middle fiber-collapse word length `|u_a|` in terms of `n - k(a)` for a minimal-stabilization letter `a`, or bounding `rt(A)` directly from `Syn(S) = Syn(m(u))`.

## Verified progress

- **Argument (subalphabet closure, permutation exclusion, and core-subset equality).** Every synchronizing subalphabet of a finitely generated automaton remains finitely generated without decreasing `rt(A)`. If `rt(A) >= 2`, no non-empty word permutes `Q`, and every reachable `S` (`1 < |S| < n`) fixed by `u in Sigma^+` satisfies `Syn(S) = Syn(m(u))` via factor position analysis on `x u^t v`.
- **Computation (odd-order attainment of `n` and `2n - 2` coupling).** Exhaustive binary enumeration at `n = 4, 5` (`35,373` pairs at `n = 5`), exhaustive `Shape-I/II` (`k(a) = k(b) = n - 2`, `|m(a)| = |m(b)| = 2`) enumeration at `n = 4..7`, exhaustive `117,649` 3-state gadget extensions at `n = 7`, `39,366` rank-3 extensions at `n = 8`, and simulated annealing on 2- and 3-letter alphabets up to `n = 9` confirm `max rt(A) = n` for all `4 <= n <= 8` (odd and even, including strongly connected `n = 5` witness `a = (0,0,1,2,4), b = (1,3,4,1,0)` and general sink-state family `A = (0,0,1,...,M-1,T), B = (M-1,T,M,...,M,T)` for all `n = M + 2 >= 5`). Across all tested instances with `|m(c)| >= 2`, `max_{a : k(a) = k_min} |u_a| <= 2(n - k_min) - 1` and `min_{a in Sigma} (2 k(a) + |u_a|) <= 2n - 2`.

## Ruled out

- **Computation (greedy single-letter decrease to rank `<= 2`).** Fails at `n = 7` on `a = (1,1,6,4,4,4,6), b = (0,4,5,6,5,3,3)` (`rt = 3`, minimum greedy decreasing image size `3`).
- **Computation (minimal-SCC restriction).** Restricting to the minimal strongly connected component `K` can break finite generation when `K` is not reachable as a whole set (`14` examples at `n = 5`).
- **Computation (corank-1 one-state avoidance shortcut).** The maximum one-state avoiding threshold `at_1(A)` among finitely generated automata attains `n` at `n = 4, 5` (`rt(A) + 1`), so backward corank-1 avoidance does not give a shortcut below `rt(A)`.
- **Computation and argument (single-letter cycle test for bounding `|u_a|`).** At `n = 7`, `a = (0,1,1,2,3,4,5)` and `b = (0,6,0,3,2,4,5)` (`k(a) = k(b) = 5`, `|u_a| = 5`) violate finite generation only through a 5-letter commuting-diamond word `u = abbab` fixing `{0, 2}` inside `m(u) = {0, 2, 6}`; bounding `|u_a|` requires constructing multi-letter periodic cores rather than 2-letter loops.

## Next

Prove `|u_a| <= 2(n - k(a)) - 1` for `k(a) = min_c k(c)` (giving `rt(A) <= 2n - 1`) by extracting a multi-letter cycle in the live two-subset graph `(S_1, S_2)` whenever a split-fiber path exceeds `2(n - k) - 1` steps, or prove `rt(A) <= n` via global ideal-recognizer structure.
