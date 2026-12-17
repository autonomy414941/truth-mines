# Balanced 8/9 uniform covers fail on a 46-vertex cubic graph

This is an obstruction to the fixed odd edge marginal method, not to the metric TSP conjecture or ordinary 8/9 uniform covers. Here a balanced cover means a law on connected spanning Eulerian multigraphs with edge multiplicity at most two, odd edge probability 4/9 on every edge, and average edge multiplicity at most 8/9.

## Budget on the number of odd cycles

Let q be the order of the cubic graph, L the number of odd edges in a state, and K the number of their disjoint cycles. Their components plus the vertices off those cycles total q-L+K. Connecting them requires at least q-L+K-1 doubled edges. Since E[L]=2q/3 and there are 3q/2 original edges, the total expected multiplicity is at least 4q/3+2E[K]-2 and at most 4q/3. Thus E[K]<=1.

## A 46-vertex obstruction

Start with K3,3. Replace five of its six vertices by the graph obtained by deleting a vertex of the Petersen graph; attach the three old incident edges to the three dangling ports in any bijection. The resulting graph has 5*9+1=46 vertices and is cubic and 3-edge-connected. For the latter claim, a vertex replacement is a cubic 3-sum of the two original 3-edge-connected cubic graphs: if both summands have their surviving vertex sets split by a putative cut, each contributes at least two internal crossing edges by considering the two sides for its deleted root (three dangling edges total). If only one surviving set splits, the sum cut equals the corresponding original cut with its missing root on the same side as the other summand. If neither splits a nontrivial cut is exactly the three new edges. This proves preservation.

In any even odd-edge subgraph, a fragment boundary is crossed by zero or two odd edges. Its three boundary edges have odd rate 4/9 by assumption, so its two-edge event has probability 2/3. When crossed there is exactly one crossing odd cycle, which visits the fragment by a single simple path between two ports. The path has at most eight vertices: a path visiting all nine could be closed through the deleted vertex of the Petersen graph, creating a Hamilton cycle there. The expected number of fragment vertices that belong to some odd cycle is 6, because every cubic vertex lies on an odd cycle with probability 2/3. Of these vertices at most 16/3 in expectation lie on a crossing cycle. Thus expected fragment-internal odd vertices are at least 2/3, and expected fragment-internal odd cycles are at least 2/27. This argument applies to each of the five fragments.

Every odd cycle not contained in a fragment projects to a simple cycle on K3,3: a fragment has at most two used boundary edges, and an odd crossing cannot visit it twice. At each of the six coarse vertices, the probability of appearing in this projected cycle collection is 2/3, including the singleton sixth vertex by ordinary cubic parity. So the expected total projected cycle length is four and there must be at least 2/3 crossing cycles in expectation. Adding the internal cycles gives E[K]>=2/3+10/27=28/27, in contradiction with the edge budget.

The finite ingredients have direct exact checks: Petersen from an outer 5-cycle, its five spokes and the inner pentagram has edge connectivity three and no Hamilton cycle, by enumerating proper cuts and paths starting at vertex zero. The arithmetic obstruction does not require enumerating its 46-vertex expansion's tours.

## A separate obstruction even when local odd probabilities vary

On a cubic quotient, the broader mixed local construction assumes that the probability p_v of a block lying on a disjoint simple odd cycle is at most 2/3, but may otherwise vary. It satisfies E[L]=sum p_v<=2q/3. If the quotient has circumference ell, then K>=L/ell, so the thin multiplicity budget requires
`4q/3 >= E[thin copies] >= 2q-2 - (1-2/ell) 2q/3`,
which is impossible when ell<2q/3. Such 3-edge-connected cubic examples follow from three full Petersen-fragment substitutions starting with Petersen itself. At each step the order multiplies by nine and circumference grows by at most eight times: a crossing cycle visits a fragment at most once, using at most eight vertices, and any internal cycle has length at most nine. The final order is 7290 and circumference is at most 4608, strictly below 4860. This explicitly rules out the broader variable-probability simple-cycle model, but not detour or other multistate coarse models. The general metric statement remains unresolved.

## Robustness to small changes in the allowable odd probability

The preceding circumference obstruction persists even if the fixed local restriction p_v<=2/3 is omitted, as long as the construction retains its original fair-phase rim rule: conditional on marks, odd and even arcs each occur with probability one half; multiplicities are respectively one and two, and at most one physical edge is deleted per even arc. This statement allows deleting either color, M or B. In a rim of D vertices, the even state retains D copies. The odd state before deletion has expected 3D/2 copies; accounting for all possible deletions saves at most the expected number of marks in that odd state, since each arc is even with probability one half and can lose two copies. Across all states the expected number of these marks is at most 4D/(3R) by the total allowed A incidence at this rim. The M and B allowance together is 4D/3-2D/(3R). Thus if the block is odd with probability p_v, then
`D(1+p_v/2)-4D/(3R) <= 4D/3-2D/(3R)`,
which implies p_v<=2/3+4/(3R).

For circumference ell<2q/3, a construction with only disjoint simple coarse odd cycles and a doubled connecting tree still has expected thin multiplicity at least `2q-2-(1-2/ell)q(2/3+4/(3R))`, since E[L]<=q(2/3+4/(3R)) and K>=L/ell. This exceeds 4q/3 whenever R>2q(ell-2)/(2q-3ell). Consequently bounded extra deletion room cannot remedy small circumference at large widths inside the fair-phase scheme. Either the coarse odd states or the fair-state rim incidence rule must change; this does not prove a lower bound on any unrestricted tour law.
