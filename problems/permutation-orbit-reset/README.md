# Synchronization with boundedly many permutation orbits

Status: open

## Target

Prove a uniform subcubic bound for the reset threshold of synchronizing automata whose permutation letters generate a group with at most r orbits, for every fixed r. Start with a bound on the maximum size of a single-letter fiber, allowing linear defect. This advances [Černý's conjecture](https://arxiv.org/abs/2608.24245) beyond the transitivity hypothesis of [Araújo, Cameron and Steinberg, Problem 12.37](https://arxiv.org/abs/1511.03184). There need not be a letter with a bounded number of cycles.

## Central gap

[PR #610](https://github.com/tomato414941/truth-mines/pull/610) uses a common mean for the transitive group. With several orbits, an orbit of vanishing mean could contribute through an unbounded preimage. [PR #603](https://github.com/tomato414941/truth-mines/pull/603) uses exact averaging on a bounded number of cycles. Such averaging need not be cheap for an arbitrary generating set.

## Approach

**Argument, awaiting formalization.** Average an additive function on a bounded set of labels approximately over its permutation orbit. Partition the labels by successively merging parts with a small union orbit and reserve only unions of parts for exceptional penalties. This should allow the placement method of [PR #609](https://github.com/tomato414941/truth-mines/pull/609) with no transitivity requirement.

For a small balanced test as in #610, all its bounded-size preimages under short words have approximately equal mass with the weights replaced by orbit means. Finitely many possible orbit profiles give exact equalities with some nonnegative vector, by compactness. For two bounded preimages with comparable profiles, use a short path to transport an atom of positive weight to the orbit of a strict difference, then average the two tests over permutations. The equalities extend to these averages by linear span. This would give unequal masses. If each letter has bounded fiber size, the profiles along a path to a large preimage must have a comparable pair already at bounded size, by Dickson's lemma with controlled growth. This gives a route to the bounded case. Large jumps remain an issue.
