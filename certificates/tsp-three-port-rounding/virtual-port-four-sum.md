# Virtual-port edge repair removes the girth requirement for one Q6 four-sum

Take two simple cubic bipartite 3-edge-connected torsos with congruent
perfect-matching mask laws for their two adjacent-vertex caps. Each
torso matching law is uniform (every original edge marginal 1/3)
and each positive-mass matching's complementary factor quotient Q
is 6-edge-connected or trivial. No underlying cyclic5 or girth
restriction is imposed. Couple the mask and matching states however
desired, retaining the two laws. Then the four-sum has an ordinary
8/9 averaged tree cover.

In nonempty masks each torso admits three quotient spanning trees
avoiding the at most two selected removed cap edges: any k-part
crossing count drops from >=3k to >=3k-2. Choose one uniformly on
each side and unite them at their common factor vertex. In the
empty mask, if the port pairings are unequal, all seam paths merge
into a single factor cycle and the quotients project onto the final
one after this possible identification. If both pairings are
same-color, the quotient trees of the two torsos share two identified
vertices. In these cases use ordinary trees avoiding the selected
center on each side, by the same partition count. The projected
tree unions are connected and cycles can be discarded.

Only if both empty port pairings are the same opposite-color type
do both old quotient vertices split. In each split quotient Q'
the cuts not separating its two path copies inherit size >=6.
For a cut separating the copies, restore both cap vertices on one
side. The moved shores are balanced unions of even cycles and
opposite-color paths, together with both caps on one side. The
resulting original cubic bipartite cut is even and has size >=4,
by 3-edge-connectivity. Exactly two crossing edges are newly
restored factor cap stubs; the selected center is internal.
Hence the Q' cut has size >=2. Augment Q' by one artificial edge
joining the copies. Cuts separating them now have size >=3.
For a partition of k>=2 parts, at most two parts separate the
copies, hence the augmented crossing count is >=(6k-6)/2 =
3(k-1). Three edge-disjoint trees therefore pack. Parallel edges,
including an artificial parallel edge, are allowed by this
packing theorem.

Choose from each three-tree packing uniformly, coupling the two
choices so that the artificial edges, each used with probability
at most 1/3, are never both used. The event-level coupling exists
because the two probabilities sum to <=2/3; within usage classes
draw uniformly from the respective packing members. Remove any
used artificial edge. The resulting real graph on each side is
either a spanning tree or a spanning two-forest rooted at the two
copies. At least one side is a tree and a forest on the other
side attaches at its roots; with two trees discard a redundant
edge. No artificial edges survive, no new old budget is charged,
and each real edge is sampled with conditional probability at
most 1/3. Each original matching edge enters a conditional pool
only when selected as matched, with unconditional probability
1/3, so its expected tree contribution is <=1/9. The seam
matching edges are not used by this tree construction. This proof
allows underlying 4-cycles even through the cap. The resulting
averaged invariant need not have Q6 quotients and does not directly
iterate on arbitrary mask laws.

## One-sided budget variant

If A has only an averaged-tree law and B has the stated Q6 law,
in the double split take the old A tree, which divides into two
rooted pieces, together with a fresh uniformly sampled augmented
tree. When the latter uses its virtual edge, drop it and connect
the two resulting union components with one available ordinary
A matching edge. The cut argument on A gives at least two such
ordinary connectors. The edge charge conditional on the state
is <=(1/3)(1/2)=1/6 per parent edge. As double splits occur only
in an empty mask of unconditional mass 1/3, reserving 1/18 slack
on each parent edge is sufficient (or a tighter state-specific
bound). Outside this event use the inherited one-sided repair,
without adding any old-edge load. Thus the fresh real-edge budget
always holds, and parent slack can alone absorb low-girth defects.
