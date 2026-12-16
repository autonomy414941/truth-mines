# Compressing a prescribed state with another

Status: open

## Target

For every strongly connected synchronizing complete n-state deterministic automaton, bound the time to merge a prescribed state q with some other input. Szykuła, [Synchronizing Automata: Open Problems](https://arxiv.org/abs/2608.24245), Conjecture 6 asks for O(n). Seek at least the first subquadratic bound. The unrestricted lower bound is at least 3n/2 − O(1) by [Castens, Theorem 1](https://doi.org/10.5281/zenodo.25253962). The previous quadratic coefficient in Truth Mines is about 0.209456 (#545).

## Central gap

If q survives alone for T letters then steering q to any vertex in at most n letters simultaneously omits all its fast neighbors. Can these omissions produce a rapidly stabilizing cover by sets of fast pairs? Unlike triple or four-state rendezvous, there is no a priori bound on the sizes of fibers.

## Ruled out

- **Argument.** The count of all distinct pairs alone allows quadratic times. Even a prescribed pair in the Černý family can require quadratic time. The freedom to choose the partner is essential.

- **Argument.** The diameter fee for triples cannot be charged just by removing an endpoint on larger sets. A second disjoint pair can still have the same diameter. The letter can also have several preimages at a surviving endpoint.

## Next

Test multi-path automata for slow designated collisions. In parallel study weighted covers under pullbacks, and the rank constraints forced by the availability of short omissions.

## Branch / PR

None yet.
