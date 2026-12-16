# Upper bound for finitely generated synchronizing automata

Status: open

## Target

Improve the `3n - 5` upper bound of [Pribavkina and Rodaro, Theorem 4 and Section 9](https://doi.org/10.1016/j.ic.2010.11.020) ([Volkov, Entry B7](https://arxiv.org/abs/2508.15655)) on the reset threshold of `n`-state finitely generated synchronizing automata toward the lower bound `n` established for even `n >= 4` in [PR #633](https://github.com/tomato414941/truth-mines/pull/633).

## Central gap

Pribavkina and Rodaro prove `rt(A) <= 2 k(a) + n - 1 <= 3n - 5` for every letter `a` (where `k(a)` is the stabilization index `Q . a^{k(a)} = m(a)`). Closing or narrowing the gap requires bounding the middle word length `|u_a|` in terms of `n - k(a)` for a minimal-stabilization letter `a`, or bounding `rt(A)` directly via the finite-generation core-subset equality `Syn(S) = Syn(m(u))`.

## Verified baseline

- **Argument.** Every synchronizing subalphabet of a finitely generated automaton remains finitely generated without decreasing `rt(A)`. If `rt(A) >= 2`, no non-empty word permutes `Q`, and every reachable `S` (`1 < |S| < n`) fixed by `u in Sigma^+` satisfies `Syn(S) = Syn(m(u))`.
- **Computation.** Exhaustive enumeration at `n = 4, 5` and `Shape-I/II` (`k(a) = k(b) = n - 2`) at `n = 4..7`, plus gadget/rank-3 extensions at `n = 7, 8` and simulated annealing up to `n = 9`, attain `rt(A) = n` for every `4 <= n <= 8` (odd and even) and satisfy `min_{a in Sigma} (2 k(a) + |u_a|) <= 2n - 2`.
