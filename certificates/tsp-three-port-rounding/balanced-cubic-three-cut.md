# Balanced cubic covers across a three-port cut

A balanced cover of a cubic graph is a law on connected spanning Eulerian multigraphs of maximum edge multiplicity two with probability 4/9 of odd usage and expected multiplicity at most 8/9 on each edge. This is the fixed-phase specialization of the mixed local lift, not a known consequence of an ordinary uniform cover. Cut the graph at three labeled edges and contract each opposite side to a cubic root. The two local laws induce the same distribution on root odd patterns: weight 2/9 on each of the three pairs and 1/3 on the empty pattern, by parity and the three individual marginals. Coupling these patterns is necessary when preserving the two internal states.

## Root-degree-two gluing and triangle expansion

Suppose one rooted law always has root degree two. After removing that root the remainder is connected: any component had positive even incidence with the root, of total two. Independently couple internal states conditional on their common odd pattern. Use the seam multiplicities from the other, unrestricted root. The degree parities on both sides agree with these choices. All components of the unrestricted side have positive incidence with its root, and hence meet the one connected component on the root-simple side. This proves connectedness. The internal edge laws are unchanged, the seam odd marginals are correct, and seam multiplicities inherit the bound from that unrestricted side.

In K4 at prescribed root r, mix a uniform Hamilton cycle with probability 2/3, and with probability 1/3 double a uniform tree of the other triangle together with an independent uniform edge from r. Its root is always of degree two, each edge's odd probability is 4/9, and its expected multiplicity is at most 8/9. Thus replacing any vertex of a cubic graph by a triangle preserves existence of a balanced cover; iterate with no symmetry assumption. The converse is immediate by contraction of the triangle (remove loops after contracting). This generalizes the earlier simultaneous, symmetric triangle expansions; it does not require a Hamilton cycle or a long cycle of the unexpanded quotient beyond what its balanced cover already supplies.

## Exact fixed-marginal seam test

For each root-deleted internal state label its components by the partition of the three seam endpoints. Every component contains a seam endpoint. On local odd pair ab, endpoints a,b are in the same component by parity. The only possible defect is a separate c component; call this state split. To glue over odd pair ab one must join a and b singly and double c exactly when one side is split, at minimum. If both are split no seam choice connects the two otherwise separate c components to the main component. Thus conditional split probabilities may sum to at most one, and their sum is the minimum conditional usage probability of doubled c. The minima across the three disjoint odd-pattern classes reserve part of each seam's doubled probability budget 2/9.

For the empty odd pattern all seam edges used have multiplicity two. For a pair of component partitions, make a bipartite multigraph with one vertex per component on each side and one edge for each seam label. A pair of states may be connected exactly when this graph is connected. Its possible minimum seam choices are its spanning trees. For example two partitions each with two components need all three seam labels and must have different singleton labels; a partition into three singleton components can only glue to a side with a single component. Consequently the remaining empty-pattern feasibility is a finite, exact transport problem over pairs of component partitions and spanning-tree choices, preserving both conditional partition distributions and using the remaining per-label doubled budgets. Pairing the components alone is sufficient here because no other property of the internal state affects feasibility or charge. Half of the connection cost issue is strict connectivity, not the ability to match the three parity marginal probabilities.

## A fixed-law obstruction already on two K4 sides

Label the other vertices a,b,c. The following law has total weight nine units. A listed triangle is used singly and an extra listed edge is doubled; the last state doubles a spanning tree.
```
rab + 2rc   2
rac + 2ab   1
rac + 2bc   1
rbc + 2ac   2
abc + 2ra   1
abc + 2rb   1
2(ra rb bc) 1
```
Every edge has odd weight four units and expected multiplicity at most eight units. On both sides use this same law and identify equal labels. The entire odd pattern ab has split type on both sides, necessarily producing a disconnected seam. This is an obstruction for preserving these fixed laws, not for their glued graph: the preceding degree-two K4 construction supplies a different feasible pair.

Compare Haddadan and Newman (arXiv:1907.02120v3, §§1.3–1.4 and 3), who explain the multiplicity and disconnectedness issues and control patterns of Christofides-type laws on critical cuts of cyclic points. Our criterion concerns fixed balanced uniform cubic laws and their retained internal states, not their approximation theorem or a claim to have first observed the pitfalls of three-cut gluing. Removing the root-simple assumption by changing the laws is still open.

## Exact obstruction to imposing a degree-two root

In a cubic balanced cover on q vertices, let L be the number of odd edges, and let k be the number of disjoint odd cycles. Odd-edge marginals give E[L]=2q/3 and place a prescribed root on an odd cycle with probability 2/3. Contract the k odd cycles. Connectivity requires at least q-L+k-1 doubled edges, so total expected multiplicity is at least 4q/3+2E[k]-2. If the root is always of degree two, its three incident multiplicities use only two in total rather than their allowed 8/3; the total upper bound improves to 4q/3-2/3. Hence E[k]<=2/3. Since k is at least the root-on-cycle indicator, equality forces k=1 on that event and k=0 otherwise. As E[L]=2q/3, the root-on-cycle event is then a Hamilton cycle in every such state. Its conditional edge vector is the everywhere 2/3 vector.

Conversely, in a cubic 3-edge-connected graph, if the everywhere 2/3 vector is a convex combination of Hamilton cycles, use that law with probability 2/3. In the other 1/3 double a spanning tree with the prescribed root as a leaf. The all-2/3 edge vector on the graph after deleting the root dominates a spanning-tree law: for a k-part partition the original cuts of its parts collectively have at least 3k incidences, at most three to the deleted root, so at least (3k-3)/2 surviving edges cross. The spanning-tree dominant partition inequalities follow. Attach the root by an independent uniform incident edge. Each edge therefore has doubled marginal at most 2/9 and each state has root degree two. This characterizes root simplicity by fractional Hamiltonicity, not merely by the existence of one Hamilton cycle.

More quantitatively, if the circumference is ell then k>=L/ell in every state. For any balanced cover and any root, the upper bound on multiplicity is at most 4q/3-8/3 plus the expected root degree. Comparing the lower bound above gives expected root degree at least 2+4(q-ell)/(3ell). In particular the already rounded non-Hamiltonian Petersen core cannot serve as the root-simple input to the previous gluing rule. This makes the boundary issue more than a missing construction for that specific graph.
