# The weighted counting step in the four-step theorem

This is a proof note for the [four-step independence-three theorem](IndependenceThree.md), not an additional result claim. In the saturated graph the proof constructs a root with out-neighborhood S and strict second layer A; it proves that S has no independent triple. In the notation of the internal estimate their masses are d+e and d−s, with 0≤e<s, W denotes total mass, and every out-neighborhood has mass at least d.

The counting step `Digraph.DeficitFrame.sharp_excess_bound` in [IndependenceThreeOverlap.lean](IndependenceThreeOverlap.lean) gives 20d+16s≤5W+4e. Substituting the unit weights used by the main theorem then gives 4d<n.

## Proof outline

A packed pentagon in S supplies the set U of common strict-second-layer targets. Write u = w(U). Counting missing inputs gives u+e ≥ 4s, with additional nonnegative terms that pay for overlaps of the first comparison rows. For every y in U the exact inequality is

    4d + 4s ≤ W + w(O(y) ∩ U) + e.

If 5W+4e < 20d+16s, this forces every U-row to have a successor in U. Since U has independence number at most two, it contains a second packed pentagon. Its five internal rows are disjoint, so some y on it satisfies 5w(O(y) ∩ U) ≤ u.

Using this second pentagon, the endgame finds four pairwise disjoint full rows. Only the row of y can cover points of U. Hence 4d+u ≤ W+w(O(y) ∩ U), giving 20d+4u ≤ 5W. Together with u+e ≥ 4s, this proves the bound. The [structural argument](IndependenceThree.md) and [formal overlap calculation](IndependenceThreeOverlap.lean) allow the neutral clique to meet the strict second layer.
