# Compressing a prescribed state with another

Status: open

## Target

For every strongly connected synchronizing complete n-state deterministic automaton, bound the time to merge a prescribed state q with some other input. Szykuła, [Synchronizing Automata: Open Problems](https://arxiv.org/abs/2608.24245), Conjecture 6 asks for O(n). Seek at least the first subquadratic bound. The unrestricted lower bound is at least 3n/2 − O(1) by [Castens, Theorem 1](https://doi.org/10.5281/zenodo.25253962). The previous quadratic coefficient in Truth Mines is about 0.209456 (#545).

## Central gap

If q survives alone for T letters then steering q to any vertex in at most n letters simultaneously omits all its fast neighbors. Can these omissions produce a rapidly stabilizing cover by sets of fast pairs? Unlike triple or four-state rendezvous, there is no a priori bound on the sizes of fibers.

## Ruled out

- **Argument.** The count of all distinct pairs alone allows quadratic times. Even a prescribed pair in the Černý family can require quadratic time. The freedom to choose the partner is essential.

- **Argument.** The diameter fee for triples cannot be charged just by removing an endpoint on larger sets. A second disjoint pair can still have the same diameter. The letter can also have several preimages at a surviving endpoint.

- **Computation.** Cycling two, three or four alternating paths with one terminal exit each gave no improvement on the Castens bound at n=10,12,15,18,21,24,30 (all compositions, colors and targets modulo rotation and global letter interchange, reverse pair distances). This does not exclude other sizes.

## New constraint

For v minimizing n rank(v) + j |v|, j>0 real, let R=Qv. At horizon T−n−|v|≥0, the number b_i of vertices with at least i fast neighbors in R is at most n max(0,1−i/j) for every positive integer i. Steer q into the union of their fibers by a shortest path (length at most n−b_i when nonempty), then use the price inequality. Thus the independent set in #545 can be enlarged to at least |R|−sum_i b_i/(i(i+1)) by taking local minima of a random ordering. This alone still suggests a quadratic bound.

## Next

A related dense-image question is being studied separately as linear-defect-formula. For the prescribed state, try to account for simultaneous omissions of whole fibers, especially when both endpoints of a surviving fast edge have multiple representatives. A bound on one-step degrees loses too much information about the joint behavior of short words.

## Branch / PR

None yet.
