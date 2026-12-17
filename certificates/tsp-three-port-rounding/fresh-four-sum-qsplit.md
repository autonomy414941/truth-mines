# Fresh split contractions pack three trees without any old Q6 assumption

Let A be a cubic bipartite three-edge-connected graph with a uniform
perfect matching law and coupled factor-quotient spanning trees of
edge probability at most 1/9. At an attachment center in A, remove
the two incident cap vertices and glue the four exposed ports to
those of a fresh capped torso B by a bipartition-compatible bijection.
Let B be any fresh simple
cyclically five-edge-connected cubic bipartite torso of girth at least
six. The [cap coloring lemma](bipartite-four-cut.md#adjustable-cap-profiles) supplies both extreme matching-mask tables;
adapt their mixture to the old law on A as before. The claim is that
any averaged uniform 8/9 matching/tree law on A lifts to the same
invariant after attaching B, with no increase in tree marginals on
old surviving edges and ordinary new seam budgets <=1/9.

In every fresh quotient
Q of a complementary factor all nontrivial cuts are even and cyclic,
hence >=6. Delete the at most two selected cap edges; three trees
still pack by the partition inequality. In a nonempty mask, both
caps are in the same cycle on each side, opened to one path; gluing
identifies the two old quotient vertices. If the parent used one
or both deleted cap edges, each departed branch breaks away at that
common vertex via a distinct old tree edge. Reconnect each such branch
with its corresponding seam edge to the intact fresh tree. An old
cap tree-edge usage event contributes to exactly its own seam edge.
In non-double-split empty
masks use the ordinary fresh quotient tree, likewise avoiding the
deleted old center. When both empty pairings are same-color, if the
old side used its center it can drop it: the intact fresh tree connects
the two shared factor vertices. For disagreeing path pairings, all
seam paths merge in one cycle, and any deleted used center on the old
side becomes a loop after merging. Repeated edges in a connected
projected tree union can be discarded, not added.

Only the agreeing opposite-color empty pairings split both old factor
cycles. Instead of starting with a tree in Q on the fresh side, work
directly in the split quotient Q': split its affected factor vertex
into the two opposite-color paths. The center edge in Q had been a
loop and is absent in Q'. Any cut in Q' not separating the copies
inherits an unchanged nontrivial cut of Q, hence size >=6. For a cut
separating the copies, lift to a fresh fragment cut and place the two
caps on the same side. Both lifted sides are balanced, being unions
of opposite-color paths or complete factor cycles together with both
caps on one side. Each side contains at least four vertices, since
a shorter opposite-color path through the fragment would, with the
center and its two cap stubs, make a 4-cycle. The lifted cut is even
and has size at least six: a smaller even cut would have size at most
four and both sides of order at least four, so the cubic edge count
forces a cycle on each side, violating cyclic5. Exactly two crossing
factor edges are restored cap stubs and no selected center crosses.
Therefore the corresponding Q' cut has size >=4.

In any partition of Q' into k>=2 parts, at most two parts separate
the copies. The partition crossing count is at least (6k-4)/2 =
3k-2 >= 3(k-1). The three-tree packing theorem applies, also for the
parallel edges of Q'. Sample one of these trees uniformly. The old
parent split of its old tree is a two-component forest, each
component anchored at one copy. Identify those copies with the two
fresh copies. The fresh tree attaches both old trees and introduces
no cycle. No old edge has been added. In all cases, conditional on
the coupled matching states, a given surviving fresh edge is used
with probability <=1/3 and only if matched, so its unconditional
tree rate is <=1/9. Fresh tree dependence on the coupled state is
legitimate. New seam edges are used only in the nonempty masks
and inherit just the old parent use of the corresponding port.
No assumption on old factor quotients beyond the given averaged-tree
law appears.

A bipartite cyclic5 torso of order >=8 has girth at least six (a
4-cycle would furnish a cyclic 4-cut by cubic edge counting on its
complement). The [earlier three-edge-connectivity argument](bipartite-four-cut.md#no-saturated-crossing-cut), whose lower bounds on fragment cuts use only 3-edge-connectivity on the old side, allows
arbitrary iteration with new attachments on any surviving edge.
Thus this extends two separate previous cases: the old side may
now have contraction 4-cuts, and the fresh side need not possess
a neutral cap matching or have all factors Hamiltonian. It still
does not license attaching an arbitrary low-girth or cyclic4 fresh
torso; the bound for a separating cut in Q' is the exact issue there.
