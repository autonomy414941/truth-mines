# Optimal uniform odd-rate Petersen substitution

In a cubic coarse tour law, an edge is odd if its realized multiplicity is one; multiplicities larger than two are unnecessary. Fix a common odd probability b in [0,3/5] for all edges. The Petersen-minus-root substitution can preserve this odd probability and realize a uniform internal edge multiplicity
`alpha(b)=4/3-35b/36`.
Moreover alpha(b) is optimal among internal connected laws of this single fragment with all internal odd marginals b and the specified root odd probabilities b. This optimization is local to one fragment; it is not the optimal TSP gap of the coarse graph.

## Fragment construction and optimality

The three port vertices P are the neighbors of the deleted root; the other six I vertices induce a 6-cycle. The fragment has six P--I edges and six I--I edges. The Petersen root stabilizer is transitive on each undirected edge class and on the three unordered port pairs. Conditional on an odd pair, choose an eight-vertex path between the ports, omitting the unused port with probability 1/3 or omitting an I vertex with probability 2/3; both kinds exist for each pair. Attach the omitted vertex with a doubled edge. Attach an omitted port through a P--I edge; attach an omitted I vertex through a P--I edge with probability 1/4, and an I--I edge otherwise. The odd pair is uniform (each pair probability b/2) and local symmetry averaging can be disintegrated conditional on it. The expected odd edge counts conditional on a pair are 10/3 on P--I and 11/3 on I--I; the total multiplicity counts are 13/3 and 14/3 respectively.

When the root odd pattern is empty, use a 9-cycle with **unconditional** probability b/6, and otherwise a doubled spanning tree of the fragment choosing uniformly over the local root-stabilizer orbit of a tree with four edges from each class. The residual unconditional tree probability 1-5b/3 is nonnegative. The 9-cycle counts six P--I and three I--I odd edges; for an explicit cycle in the usual outer/inner Petersen labels take 1,2,3,4,9,7,5,8,6,1. The two expected odd counts are therefore
`(3b/2)*(10/3)+(b/6)*6=6b`,
and
`(3b/2)*(11/3)+(b/6)*3=6b`.
The total expected multiplicity on either six-edge class is `8-35b/6` by the same calculation. Dividing by six gives alpha(b).

For optimality, let L be the number of odd edges inside the fragment and K the number of its odd cycle components. In an odd-pair state the odd subgraph also contains one path between those two ports. There cannot be a path spanning all nine vertices, because the deleted root would close it to a Petersen Hamilton cycle. In an empty-pattern state there are no odd paths. Consequently L<=7*I(odd pair)+9K. Since E[L]=12b and the pair probability is 3b/2, this gives E[K]>=b/6. The odd subgraph, counting isolated vertices, has 9-L+K components: the path, if present, has one more vertex than edge, and every cycle has equal counts. Connecting these components requires at least 8-L+K doubled edges, so expected total multiplicity is at least 16-E[L]+2E[K]>=16-35b/3=12alpha(b). The construction attains this bound and balances the edge classes.

The same law is used independently conditional on any base tour's root pattern, preserving all external marginals. For Petersen itself mix a transitive average of a 9-cycle with a doubled leaf with probability 5b/3, and a doubled spanning tree otherwise. This has uniform odd b and multiplicity 6/5-7b/9<=alpha(b). Induction therefore applies to arbitrarily many substitutions, including the short-circumference sequence. In particular b=3/5 yields a 3/4 uniform cover of that coarse family. This is an ordinary cover and need not obey the balanced 4/9 odd condition.

## Quantitative lift on the triangle-free sequence

The sequence is triangle-free: a triangle is not contained in a Petersen fragment, and any triangle crossing between fragments would need at least one vertex with two external edges, which no port has. Apply the one-rim activation scheme to this ordinary coarse cover. A cubic vertex has odd degree two with probability 3b/2. Even odd cycles activate one rim, and on odd cycles of length at least five the uniformly chosen switch and global reversal bound the conditional activation probability of each rim by 3/5. Thus the unconditional activation probability is at most 9b/10, giving expected rim multiplicity at most 1+9b/20 without any deletion. The thick edge charge is at most 2/(mR), which is below the ensuing ratio cap. Thin edge multiplicities give ratio `(3/2)alpha(b)=2-35b/24` over the subtour vector. Hence the total ratio is bounded by the larger of
`2-35b/24` and `(1+9b/20)/(1-1/R)`.
Equating them gives `b=120(R-2)/(229R-175)` and ratio `283R/(229R-175)`. This b is admissible for the contemplated widths (in particular odd R divisible by three and R>=33). The ratio at R=33 is 9339/7382 <4/3, and its large-width limit is 283/229. No claim is made about arbitrary coarse graphs, or about the general metric TSP conjecture.
