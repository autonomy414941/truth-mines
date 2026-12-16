# Aperiodic reset thresholds

Status: solved

## Target

Improve the n(n−1)/2 upper bound in [Volkov, B2](https://arxiv.org/abs/2508.15655), [Trahtman, Theorem 10](https://dmtcs.episciences.org/articles/395/download). Aperiodicity means that every cyclic point of every word is fixed by that word.

[Trahtman 2008, Lemma 9 and Theorem 4](https://u.cs.biu.ac.il/~trakhta/jcst08.pdf#page=5) gives the sharper predecessor (n−1)²/2 when n>2 and already uses letter powers to merge occupied edges. Its displayed accounting allows a cost of i with i holes. Retaining a fixed cap M throughout the occupied-edge phase and using the independent set for a permanent cap on subsequent exit paths improves the leading coefficient. The new real bound is smaller for n≥18.

## Central gap

The general upper bound now has leading coefficient 4/9. A subquadratic upper bound and improvements on the linear lower bound remain open. The n−1 conjecture for the strongly connected case is separate. Its published upper bound is floor(n(n+1)/6) from [Volkov, Theorem 1](https://doi.org/10.1016/j.tcs.2009.03.021).

## Ruled out

**Computation.** A scan of binary sink automata through eight states failed to beat the lower bound. Two eight-state examples attain it. One is outside the 0-monotonic class. See the first-turn log.

## Lean result

`TruthMines.AperiodicReset.aperiodic_reset_bound` proves 9 rt ≤ 4n². All 13 modules passed compiled verification. No external results are assumed.

Let U be the r states outside the sink component. It suffices in this phase that each letter has no nontrivial cycle. Take a letter moving the maximum M states in U. Its M-th power sends all these to fixed points or out of U. With M holes opened, continue compressing pairs of occupied points x and xa using a^M until the image in U is independent, say with h≥M holes. Cost at most M(1+h−M)≤(h+1)²/4. The independent set ensures that any shortest exit path costs ≤2h+1 since it cannot visit two adjacent points of the set. At j holes we can also exit in j+1 letters. Summing min(j+1,2h+1) for h≤j<r and optimizing gives (16r²+22r+9)/36.

For the final k states the proof includes a sufficient auxiliary bound 8 rt +6 ≤3k²+3k, via a terminal component of ordered pairs, a separating word of least rank, and induction on the quotient by weak components of the resulting invariant orientation.

## Next

Consider using all words of length ≤L to define the initial maximum M. Powering a short word gives a proportionally more expensive compression but leaves an image independent for paths of length up to L. Even an optimized version seems to retain a quadratic term when M is linear. Investigate how to amortize powers when many letters share the same long tail of moving states.

For the separate strongly connected case, Volkov's Lemma 4 repeatedly sends a current minimal element to some global maximum, spending at most n−K−i+1 with K global maxima and i current minima. The sum is worst at about n/3 minima and n/3 maxima. Replacing two current maxima sharing a common upper bound by that upper bound may reduce the number of extrema needed to cover the image. No amortization beyond the published estimate yet.

## Branch / PR

Proof checked on the first turn. Literature comparison updated on the second lease. [PR #642](https://github.com/tomato414941/truth-mines/pull/642) on `aperiodic-reset` at `1508e34e`.
