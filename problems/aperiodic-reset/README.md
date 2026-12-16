# Aperiodic reset thresholds

Status: open

## Target

Improve the general n(n−1)/2 upper bound in B2, or the floor(n(n+1)/6) upper bound toward the n−1 conjecture for strongly connected aperiodic automata in [Volkov, B2](https://arxiv.org/abs/2508.15655) and [Volkov, Theorem 1](https://doi.org/10.1016/j.tcs.2009.03.021). Aperiodicity means that every cyclic point of every word is fixed by that word.

## Central gap

Can we amortize merging edges of an invariant partial order to reduce the leading coefficient or exponent? The same strategy would apply more broadly to strongly connected automata preserving a chain of partial orders.

## Ruled out

**Computation.** A scan of binary sink automata through eight states failed to beat the lower bound. Two eight-state examples attain it. One is outside the 0-monotonic class.

## Extrema strategy

Volkov's Lemma 4 repeatedly sends a current minimal element to some global maximum, spending at most n−K−i+1 with K global maxima and i current minima. The sum is worst at about n/3 minima and n/3 maxima. A possible improvement replaces current maximal elements sharing a common upper bound by that upper bound, and likewise for minima. This reduces the number of extrema required to cover the image. No amortization beyond the original estimate yet.

## New approach to the general bound

Let U be the r states outside the sink component. It suffices that each *letter* has no nontrivial cycle. Take a letter moving the maximum M states in U. Its M-th power sends all these to fixed points or out of U. With M holes opened, continue compressing pairs of occupied points x and xa using a^M until the image in U is independent, say with h≥M holes. Cost at most M(1+h−M)≤(h+1)²/4. The independent set ensures that any shortest exit path costs ≤2h+1 since it cannot visit two adjacent points of the set. At j holes we can also exit in j+1 letters. Summing min(j+1,2h+1) for h≤j<r and optimizing gives (4/9)r²+O(r). Together with Volkov on the final component this should improve the general 1/2 coefficient.

## Next

Formalize the absorption proof. Earlier objective was to test the general B2 lower bound n+floor(n/2)−2 via aperiodic maps on an automaton with a sink. Outside strong connectivity a stable order can have many isolated states, and a crossing of trajectories which is impossible in a partially monotone machine may still preserve aperiodicity.

## Branch / PR

First turn. No submission yet.
