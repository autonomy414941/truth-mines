# Upper bound for finitely generated synchronizing automata

Status: open

## Target

Improve the `3n - 5` upper bound of [Pribavkina and Rodaro, Theorem 4 and Section 9](https://doi.org/10.1016/j.ic.2010.11.020) ([Volkov, Entry B7](https://arxiv.org/abs/2508.15655)) on the reset threshold of `n`-state finitely generated synchronizing automata toward the lower bound `n` established for even `n >= 4` in [PR #633](https://github.com/tomato414941/truth-mines/pull/633).

## Central gap

Lowering the leading constant below `3` requires either:
1. proving the two-stage decomposition `min { |w| : |Q . w| <= 2 } <= n - 2` together with `max_{p != q} rt({p, q}) <= n` (giving `rt(A) <= 2n - 2`),
2. bounding the minimal-stabilization connector length `|u_a| <= C (n - k_min)` for `k_min = min_{c in Sigma} k(c)` (empirically `|u_a| <= 2(n - k_min) - 1`, giving `rt(A) <= 2n - 1`), or
3. proving `rt(A) <= n` directly from zero-primality of nonzero idempotents in the Rees quotient `T(A) / Z` of the transition monoid by its rank-`1` ideal `Z`.

## Verified progress

- **Argument (zero-prime idempotent and live-DAG characterizations, plus monoid/subautomaton closure).** In `M_0 = T(A) / Z` (collapsing rank-`1` maps to `0`), a synchronizing automaton `A` is finitely generated if and only if every nonzero idempotent `e = e^2 != 0` satisfies `x e y = 0 => x e = 0 or e y = 0` (equivalently, the live subset-pair graph `{(S, T) reachable from (Q . a, Q) : |S| >= 2, Syn(S) != Syn(T)}` is a DAG). Rank-`2` idempotents satisfy zero-primality vacuously, so non-finite-generation is witnessed if and only if some word `u in Sigma^+` has `|m(u)| >= 3` and fixes a reachable `S subsetneq m(u)` (`|S| >= 2`) with `Syn(S) != Syn(m(u))`. Every synchronizing finitely generated submonoid `(Q, Gamma)` (`Gamma subseteq Sigma^+`) and every reachable `Sigma`-invariant subautomaton `(K, Sigma)` of a finitely generated synchronizing automaton remains finitely generated.
- **Argument (corank-2 threshold `<= 2`, no-return-to-`m(a)`, and height-branching budget).** If `n >= 3` and `rt(A) >= 2`, no word permutes `Q` and there exists `w in Sigma^*` with `|w| <= 2` and `|Q . w| <= n - 2` (improving Pin's general `c^2 = 4` corank-`2` bound). For `a` with `k(a) = k_min = n - Delta` (assuming `|m(c)| >= 2` for all `c in Sigma`), every letter `c` has deficiency `n - |Q . c| <= Delta - 1` and `a`-height branching budget `(|m(c)| - 2) + sum_{j=1}^{k(c)} (|L_j(c)| - 1) <= Delta - 2`; along any shortest `tau` with `a^{k(a)} tau a^{k(a)} in Syn(A)` from a minimal-size `H_a in Reach(a)`, every intermediate `T_i` (`1 <= i < |tau|`) has `|T_i| = |H_a|`, hits `|H_a|` distinct fibers of `a^{k(a)}`, and satisfies `T_i not subseteq m(a)`.
- **Computation (corank-`c` profile, pair reset bound `<= n`, odd-order attainment of `n`, and `2n - 2` sandwich coupling).** Exhaustive binary enumeration at `n = 4, 5` (`35,373` pairs at `n = 5`), exhaustive `Shape-I/II` (`k(a) = k(b) = n - 2`, `|m(a)| = |m(b)| = 2`) checks at `n = 4..7`, exhaustive `117,649` 3-state gadget extensions at `n = 7`, `39,366` rank-3 extensions at `n = 8`, and adversarial simulated annealing on `2`- and `3`-letter alphabets up to `n = 9` confirm: (i) `max rt(A) = n` for all `4 <= n <= 9` (including strongly connected `n = 5` witness `a = (0,0,1,2,4), b = (1,3,4,1,0)` and sink family `A = (0,0,1,...,M-1,T), B = (M-1,T,M,...,M,T)` for `n = M + 2 >= 5`); (ii) corank-`c` threshold `min { |w| : |Q . w| <= n - c } <= c` for every `1 <= c <= n - 2` (attaining `[1, 2, ..., n - 2, n]`); (iii) `max_{|S| = 2} rt(S) <= n` across `8,000+` tested instances at `n = 4..8`; and (iv) `max_{a : k(a) = k_min} |u_a| <= 2(n - k_min) - 1` and `min_{a in Sigma} (2 k(a) + |u_a|) <= 2n - 2` whenever `|m(c)| >= 2`.

## Ruled out

- **Computation (pair reset threshold `rt({p, q}) <= n - 1` and cycle-free pair paths).** Fails at `n = 5` on `a = (3,2,4,0,3), b = (2,1,2,1,3)` (`rt(A) = 5`), where the reachable core pair `m(a) = {0, 3} = Q . a^3` satisfies `rt({0, 3}) = 5 = n` (shortest reset word `babaa`). Shortest pair-reset paths can also contain undirected edge triangles (e.g., `n = 4`, `a = (2,3,1,3), b = (3,3,0,0)` on `(0,2) -> (0,3) -> (2,3) -> (0,0)`).
- **Computation (backward preimage linear-dependence defect `<= 2`).** Along a shortest reset word `w = c_1 ... c_m` (`B_i = w[i:]^{-1}(q_*)`), `(m + 1) - rank(1_{B_m}, ..., 1_{B_0})` exceeds `2` at `n = 8` on `a = (5,2,3,2,2,6,1,6), b = (4,5,7,4,1,7,6,7)` (`rt = 7`, defect `3`).
- **Computation (arbitrary-letter sandwich `< 3n - 5` and short composite stabilization `<= n/2`).** For an unoptimized letter `a`, `2 k(a) + |u_a|` attains `3n - 5 = 10` at `n = 5` on `a = (0,4,2,0,3), b = (1,4,2,2,4)` (`k(a) = 3, |u_a| = 4`). Also `min_{v in Sigma^+} |v| k(v)` attains `n - 2 = 4` at `n = 6` on `a = (0,3,1,3,5,2), b = (2,2,1,0,5,3)`.
- **Computation (greedy single-letter decrease, minimal-SCC restriction, corank-1 avoidance, and 2-letter cycle test).** Greedy single-letter rank decrease stalls at rank `3` at `n = 7` (`a = (1,1,6,4,4,4,6), b = (0,4,5,6,5,3,3)`). Restricting to an unreachable minimal SCC `K` breaks finite generation (`14` examples at `n = 5`). Maximum `1`-state avoiding threshold `at_1(A)` reaches `n = rt(A) + 1` at `n = 4, 5`. Bounding `|u_a|` requires multi-letter periodic cores of size `|m(u)| >= 3` (e.g., `u = abbab` with `m(u) = {0,2,6}` at `n = 7`, or `u = (baa)^3` with `m(baa) = {0,1,2}` at `n = 5` on `a = (1,0,1,2,3), b = (1,4,0,4,3)`).

## Next

1. Attack the `2n - 2` two-stage route: extend the corank-`2` proof (`ct[2] <= 2`) by induction on `c <= n - 2` using zero-primality of rank-`>= 3` idempotents to prove `min { |w| : |Q . w| <= 2 } <= n - 2`, and prove `rt({p, q}) <= n` via live-DAG acyclicity on `(S, Q)`.
2. In parallel, test whether zero-primality `x e y = 0 => x e = 0 or e y = 0` in `T(A) / Z` extends the Perles-Rabin-Shamir ascending equivalence-relation chain (which gives `rt <= n - 1` in the idempotent-free nilpotent case) directly to `rt(A) <= n`.
