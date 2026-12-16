# Rendezvous for arbitrary fixed k

Status: open

## Target

Seek an o(n²) upper bound for the shortest word merging some k distinct states of any n-state synchronizing complete deterministic automaton, for every fixed k. This advances [Szykuła, §2.5, Conjecture 11](https://arxiv.org/abs/2608.24245) and [Behague and Johnson](https://doi.org/10.37236/9819), which ask for O(kn). The repository has subquadratic results for triples (#495) and four states (#499), and a quadratic bound with general slope 49/300 (#555).

## Central gap

An inductively available (k−1)-fold fiber gives words simultaneously omitting all fast neighbors of each designated point if there is no k-fold fiber. How can one turn these omissions into a useful bound on the charges paid by cells of arbitrary bounded size?

## Ruled out

- **Argument.** The proof for triples of inputs in #499 discounts a diameter charge by deleting an endpoint leaving a closest pair. This has no direct analogue on a four-point cell with two disjoint diameter pairs. Each deletion can leave an intact diameter pair.

## Next

Look for additional charges tracking separated subsets or other ordered distances and a less cardinality-sensitive terminal obstruction. Check against the presence and linear span arguments of #499.

## Branch / PR

No submission. This is the first turn.
