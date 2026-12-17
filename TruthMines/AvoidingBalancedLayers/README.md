# Quadratic pair avoidance with transitive permutation letters

In a complete deterministic automaton on n states, suppose some
permutation letters alone act transitively on the state set. Then any
avoidable pair has an avoiding word of length at most
`n.choose 2 + n`. No synchronization or letter-rank assumption is made.

For a target of cardinality k, if all targets of cardinality at most k
are avoidable, the same method gives a length bound
`sum_{j=1}^k n.choose j`. In particular the lower-target assumption
holds for proper subsets in the strongly connected synchronizing case.

The Lean endpoints are `avoid_pair_transitive` and
`avoid_all_smaller_layers` in
[Main.lean](Main.lean), namespace `TruthMines.AvoidingBalancedLayers`.

## External comparison

[Ferens–Szykuła–Vorel, Conjecture 14 and Theorem 9](https://doi.org/10.4230/LIPIcs.MFCS.2021.46)
ask for the quadratic two-state avoiding bound in complete DFAs and
obtain an O(n^2+n f(n)) bound in terms of the one-state threshold.
The result here attains the conjectured order on the transitive
permutation subalphabet class, including non-synchronizing automata;
the general conjecture is open.

The transitive permutation assumption also occurs in
[Yinfeng Zhu's quadratic reset theorem](https://arxiv.org/abs/2407.08135),
which concerns synchronizing automata and requires every letter to
have rank at least n-1. This proof handles pair avoidance, not reset,
and does not use that rank restriction.

## Proof

Consider inverse images of a target k-set, and the reachable
cardinality-k layer obtained by keeping only transitions that preserve
its size. The orbit of the target under permutation letters is
contained in that layer. Its uniform law has equal state incidence by
transitivity. Re-scale the law so that every state has incidence
weight one.

If every transition out of the layer has inverse image size at least
k, then every positive-weight set in a balanced law has an inverse
image of size exactly k under every letter: the mean cardinality is
still k. Pushing the law by that letter retains the same balanced state
incidences, since membership in an inverse image is membership of its
image in the original set. Inductively any target of positive weight
in the starting orbit remains at size k. Thus an avoidable target
admits an inverse step to smaller size from some reachable vertex of
the layer.

The layer has `n.choose k` vertices. Use a shortest route within it
followed by one shrink, at cost at most `n.choose k`. Iterate as long
as the new targets are known avoidable. For pairs, a smaller target
is empty or a singleton. There is a missing letter output because an
avoidable nonempty target cannot occur in an all-permutation
automaton, and transitivity implies all singletons are avoidable.
This costs at most n in the last layer.

The more general invariant, `balanced_positive_invariant`, is also
formalized: the initial balanced support need not come from a
permutation orbit. This identifies a structural obstacle for a
general extension, since the start pair need not belong to any
balanced law on its reachable pair layer.

## Block-balanced letters

[BlockBalanced.lean](BlockBalanced.lean) extends the quadratic pair bound
to strongly connected DFAs whose permutation subgroup need not be
transitive. Use its orbits as blocks, and suppose every actual letter
has exactly |B| total preimages of each block B. Individual inputs in
one block may map into different blocks, and block sizes need not agree.

After an inverse step, average the law over the finite permutation
group to restore a constant marginal on each block. The identity keeps
the actual inverse image in the support. Equal incoming and outgoing
counts per block preserve the total marginal mass before averaging,
so the same obstruction to a nonshrinking cardinality layer applies.
In the singleton layer, strong connectivity gives a path from any
missing output to the target; if the inverse image on this path has
not grown, the missing-output letter makes it empty. Either exit gives
a short shrinking witness.

This does not require the per-state weighted balance in the
pseudo-Eulerian setting surveyed by
[Volkov](https://www.mathnet.ru/eng/rm10005). For instance, the letters
(0 1)(2 3) and (0,2,0,2) act strongly connectedly on four states, with
two permutation orbits. The second letter has two total preimages of
each block, but its individual indegrees are (2,0,2,0), so there is no
positive weighting of the two letters making all four indegrees equal.

[WeightedBlocks.lean](WeightedBlocks.lean) allows block balance only in
a positive rational average of all letters. In this setting every
possible letter and every positive-mass layer set has a nonnegative
cardinality excess if there is no shrink. The joint average excess
is zero, so every individual excess is zero. This unifies the
pseudo-Eulerian weighted case (singleton blocks) and the transitive
permutation case (one block). For example, with internal permutation
(0 1)(2 3), take singular letters (0,0,0,2) and (0,2,2,2).
Neither balances the two blocks individually; equal weights on the
letters do, and the automaton is strongly connected. Individual
state balance is still impossible with all letters given positive mass.
