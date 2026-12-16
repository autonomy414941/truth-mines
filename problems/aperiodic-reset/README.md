# Strongly connected aperiodic reset thresholds

Status: open

## Target

Improve the floor(n(n+1)/6) upper bound toward the n−1 conjecture for strongly connected aperiodic automata in [Volkov, B2](https://arxiv.org/abs/2508.15655) and [Volkov, Theorem 1](https://doi.org/10.1016/j.tcs.2009.03.021). Aperiodicity means that every cyclic point of every word is fixed by that word.

## Central gap

Can we amortize merging edges of an invariant partial order to reduce the leading coefficient or exponent? The same strategy would apply more broadly to strongly connected automata preserving a chain of partial orders.

## Ruled out

No exclusions yet.

## Extrema strategy

Volkov's Lemma 4 repeatedly sends a current minimal element to some global maximum, spending at most n−K−i+1 with K global maxima and i current minima. The sum is worst at about n/3 minima and n/3 maxima. A possible improvement replaces current maximal elements sharing a common upper bound by that upper bound, and likewise for minima. This reduces the number of extrema required to cover the image. No amortization beyond the original estimate yet.

## Next

Also test the general B2 lower bound n+floor(n/2)−2 via aperiodic maps on an automaton with a sink. Outside strong connectivity a stable order can have many isolated states, and a crossing of trajectories which is impossible in a partially monotone machine may still preserve aperiodicity.

## Branch / PR

First turn. No submission yet.
