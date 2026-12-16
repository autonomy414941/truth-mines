# Compressing a prescribed state with another

Status: open

## Target

For every strongly connected synchronizing complete n-state deterministic automaton, bound the time to merge a prescribed state q with some other input. Szykuła, [Synchronizing Automata: Open Problems](https://arxiv.org/abs/2608.24245), Conjecture 6 asks for O(n). Seek at least the first subquadratic bound. The previous quadratic coefficient in Truth Mines is about 0.209456 (#545).

## Central gap

If q survives alone for T letters then steering q to any vertex in at most n letters simultaneously omits all its fast neighbors. Can these omissions produce a rapidly stabilizing cover by sets of fast pairs? Unlike triple or four-state rendezvous, there is no a priori bound on the sizes of fibers.

## Ruled out

- **Argument.** The count of all distinct pairs alone allows quadratic times. Even a prescribed pair in the Černý family can require quadratic time. The freedom to choose the partner is essential.

## Next

Study how short omission words interact with weighted covers under pullbacks, and whether a mandatory fiber can coexist with q remaining unmerged.

## Branch / PR

None yet.
