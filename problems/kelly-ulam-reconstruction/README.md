# Kelly–Ulam graph reconstruction

Status: open

Does the multiset of unlabelled vertex deletions determine every finite simple graph on at least three vertices up to isomorphism? See [McKay](https://arxiv.org/abs/2102.01942). The existing [list size theorem](https://github.com/tomato414941/truth-mines/pull/463) does not give uniqueness.

* Argument to investigate. Use the signed distribution of labelled copies of two hypothetical reconstructions. Each vertex omission annihilates it. Try to exploit the sparsity of possible attachments of a minimum-degree vertex and the common deck of all remaining deletions to force the support of this trade to exceed two orbits. Seek exact uniqueness, including the open bounded-degree regime.

## Ordinary graph approaches

* Argument. For equal decks, let c(F) be the difference of the counts of injective, not necessarily induced embeddings. It vanishes on smaller patterns by Kelly and disconnected spanning patterns by expanding the product of the counts of the components. Assume at most two vertex degree values. For spanning patterns at the first possible edge discrepancy k, the sum of c over all ways of adjoining two new edges at a fixed vertex of a fixed (k−2)-edge spanning pattern is zero. Indeed the number of such choices in an embedding is a quadratic in the degree of the image there and hence affine on the two allowed values. This gives a proof of equality for every spanning tree type. If two bare pendant paths meet at a common vertex, delete their two first edges and apply this relation. Only reattaching both paths can keep the pattern connected. Attaching to an interior point creates two terminal paths of smaller total length, so induction leaves only endpoint reattachments, all isomorphic. Every tree with a branch has such a pair. The path follows by summing over all possible single-edge reattachments of its terminal leaf. The argument does not handle arbitrary cyclic cores.
* Argument. If A²1=sA1+t1 and the same equation holds in a deck mate, align at a deletion v and let δ be the original attachment column minus the rival column, extended by zero at v. Direct subtraction gives (A−(s−d_v)I)δ=h e_v with h=|supp δ|/2. For two consecutive degrees the sign of a nonzero δ entry is positive on the higher class and negative on the lower. Symmetry gives cross-inner-product equations for these columns but I have not excluded simultaneous ambiguities.

## Line graphs

* Change of focus. Seek the full conjecture for line graphs, equivalently [Harary's edge reconstruction conjecture](https://arxiv.org/abs/2402.14986) for at least four edges. Compare the [linear density bound](https://github.com/google-research/google-research/tree/master/cogentic_research_papers/edge_reconstruction) and the [recent low-degree analysis](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/edge-reconstruction).
* Argument. Suppose two distinct isomorphism types have the same edge deck. Choose a vertex set T of a given cardinality minimizing the number of edges touching T across both types, breaking ties by minimizing edges internal to T. For a deleted internal edge, any replacement giving either type must touch T by the first optimum and stay internal by the second. The signed cancellation on this restricted edge set survives after fixing the exterior. Investigate whether this forces further localization.

