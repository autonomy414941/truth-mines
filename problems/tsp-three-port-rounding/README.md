# Three-port rounding for the metric TSP subtour relaxation

Status: open

[Draft PR 519](https://github.com/tomato414941/truth-mines/pull/519), head 25ea2f4a. Published exact canonical mixed path law for arbitrary Hamilton-decomposable cores, independent pricing and cyclic synchronization obstruction, and a separate analytical decomposition for balanced width-two rings with arbitrary real caps and matching weights. Both gates passed, with usual three heavy deferrals. General metric four-thirds remains open. Unpublished K4 endpoint-only two-arm proof verified on 7,491 adjacent/8,052 opposite templates and has a non-Hamilton-core witness; not yet packaged.

In a capless balanced width-three ring, subtour cuts are equivalent to the single-label closed trace inequalities: different layer cardinalities already force total crossing at least two; a unit rail split costs one and forces at least one additional cardinality change. For one free seam P, its feasible space is the doubly stochastic matrices with individual cell caps equal to (clipped) min-plus trace distances through the outside. This is a capacitated transportation polytope.

Entire free boundary matrix now proved for outer seams half identity plus transpositions (12) and (02). The doubled capacity array in row order is 122211122, and the doubled transportation polytope is integral. All 13 doubled integer candidates listed below have three equiprobable connected Euler certificates, independently checked for parity, connectivity, cross-edge loads and rolling out all nine arbitrarily subdivided unit rails. The edge order is matrix positive cells in row order from contracted layer 0 to layer 1 (indices 0,1,2 and 3,4,5), then 36,47,48,58,57,60,62,71,82,80. For a state, use each unit rail once if its outgoing cross total is odd, twice otherwise. This removes the need to fix one match sigma for the whole real boundary polytope, but does not handle arbitrary outside distributions.

{"101011110":["0000002111111211","0110101010110110","1001011101001101"],"101101020":["000002111111211","011011010101101","011011101010110"],"101110011":["0000002111111211","0110101010101101","0110101101010110"],"110011101":["0000002111111211","0101101101010110","1010011010101101"],"110101011":["0000002111111211","0110011010110110","0110011101001101"],"110110002":["000002111111211","011011010110110","011011101001101"],"002110110":["000002111111211","101121010101101","121101101010110"],"011101110":["0000002111111211","0110011010101101","0110011101010110"],"002200020":["0002111111211","1111010101101","1111101010110"],"011110101":["0000002111111211","0101101010110110","1010011101001101"],"020101101":["000002111111211","101121010110110","121101101001101"],"011200011":["000002111111211","011101010101101","011101101010110"],"020200002":["0002111111211","1111010110110","1111101001101"]}

For context, capless three distinct half-swaps cannot be Hamilton-decomposed: all Hamilton tours in support using the minimum three switched edges miss at least one mandatory unit edge. The three-state Euler construction was independently checked. For its first seam, which is empty in one state and uses a full swap in both other states, the empty state can be lifted by straight doubled detours, while through states use a jointly sampled permutation word of fixed product sigma. At any width, if its marginals Q_i are at most 2P_i for new doubled-budget seams P_i, use residual matching matrices 2P_i-Q_i for detours and obtain four-thirds. Fixed product is not implied by feasibility: replace the original first swap by the 3-cycle 0->2->1->0 with the same outside; the point is feasible (indeed Hamilton-decomposable by synchronizing both outside swaps), but the old sigma is impossible. Thus variable outer modes matter.

Two adjacent identical binary exchanges can be contracted while preserving feasibility via the interval of possible XOR rates; mixing constraints for shortest same-label and changed-label outside traces is valid because those traces share a start or end and have joint loss at least one. A parity-aware layered LP tests lifting a proposed rounded law: preserve endpoint-type totals, select intermediate labels, require both labels visited, and charge one/two on inserted unit rails according to parity. It is a test, not a guarantee that each fixed outer law lifts.

Next: package the exact free-boundary checker, compare closest primary literature; then obtain another structurally different outer kernel or a propagation theorem, not merely more examples. No general metric theorem or new Lean verification.








After absorbing pure seams, normalize the disjoint seam to (I,(012)). The second pair differs by a transposition, so there are 18 ordered possibilities. All cuts (doubled scale) give exactly six feasible ordered cases; below, the three words per case are equiprobable witnesses independently checked for connectivity, degree parity, original edge loads and all six rail-unit budgets. This proves four-thirds with at most one overlapping seam for arbitrary length and real weights. It is not yet published. Next test multiple overlap seams, where one trace may have multiple wildcard positions; test genuine non-half-integral obstructions before attempting a uniform proof.





Bounded-overlap length reduction, any k. Fix probabilities of all overlapping seams and vary only disjoint seams. The trace inequalities have form d_w>=f_w, where w is the binary sequence at disjoint seams, d_w is its L1 distance from the probabilities there, and f_w is the maximum over associated closed label traces of one minus total overlapping-seam loss (truncate below at zero). Thus 0<=f_w<=1. At any global vertex choose a nearest word, let y_i in [0,1/2] be deviations and Y their sum. If Y>1 every trace constraint is strict, so a global vertex would have to be binary, a contradiction. If 0<Y<=1, hold overlap probabilities and Y fixed. Only nearest and one-bit-neighbor constraints can matter; the other distances are >=1. The individual bounds become 0<=y_i<=min(1/2,(Y+1-f_neighbor)/2), whose upper bounds are all >=Y/2. If more than two y_i are positive, at most one can be at its upper bound (two would exhaust Y). Thus two distinct positive coordinates strictly inside their intervals can be perturbed oppositely, contradicting extremality. This includes Y=1. At most two disjoint seams are fractional at a vertex; after absorbing pure seams a point with k overlapping seams reduces by convexity to cases with at most k+2 nonpure seams. It removes arbitrary ring length from the obstruction for any fixed k and gives a concrete bounded enumeration route for k=2, but it says nothing yet about uniformity as k grows. For two overlap bits s,t, choose coding where 00,11 are even; the distance threshold for a given disjoint word is |s-t| if neither even product is identity, max(1-s,1-t) if only 00 is identity, max(s,t) if only 11 is identity, and 1 if both are identity. Next exact enumerate the resulting four-seam polyhedra. Staged one-overlap proof remains in standard verification; public head is unchanged.








Three-overlap residual closed. All 1782 configurations in cyclic orders OOO, OOOD, OOODD, OODOD split into eight gauge orbits per order under seam choice flips and layer relabeling. Propagate normalized first matchings from all six starting labels and record closing twist. Exact interior-basis enumeration across 32 representatives gives only the OOO central half-point in one orbit, already independently layer-isomorphic to the certified three distinct half-transpositions. Thus up to three overlapping seams are handled at arbitrary real weights. Package gauge verifier and certificate separately; the prior standard gate is still running and public head unchanged. The two-overlap independent replay remains 594 configurations and 5976 vertices, none all-nonpure.











General compression is known via Frank/Jackson Eulerian directed complete splitting-off (Frank, DOI 10.1016/S0167-5060(08)70459-X). Orient a capless balanced ring forward, scale rational capacities to integers; all directed local connectivities on surviving vertices are at least the scale, and splitting off each removed layer vertex preserves them and preserves unit row/column sums. Real weights follow by rational approximation/compactness. The earlier Bernoulli-pair obstruction only prohibits a single global coupling of permutation choices; independent routing at intermediate vertices bypasses it. This application is not claimed as a new splitting theorem.





Nonuniform full-matching lift: let U (left to middle), V (middle to right), W (effective left to right) be original/effective row-column marginals. If V=U^T W, choose an independent Birkhoff permutation of U for the intermediate assignment, and determine the second matching by composition with the actual outer permutation. This is exact and factor one; reverse if U=W V^T. For any fixed distribution lambda_sigma of outer full matchings P_sigma, the exact factor-one lift criterion is doubly stochastic matrices Z_sigma with sum lambda_sigma Z_sigma=U and sum lambda_sigma Z_sigma^T P_sigma=V. Each conditional matrix decomposes by Birkhoff. In the earlier C=(012) example at probabilities 1/4,3/4 with outside (01) at 1/4, extend rails to positive-length unit paths. Any Hamilton decomposition would use each mandatory unit edge and therefore each seam as a full matching. The C seam supports have precisely I/C as full matchings, so the earlier fixed-product coupling obstruction excludes all Hamilton decompositions, not just one chosen provenance. The point still has four-thirds by the published one-overlap theorem. Next pursue non-Hamilton modes rather than assuming exact full-matchings everywhere. Two-overlap theorem now public in Draft PR 519 at 82c56899, after static and standard pass. Three-overlap extension separately staged and its standard gate started.



Uniform-layer non-Hamilton lift: let N be the total seam passage multiplicity in a rounded compressed sample, k the width. Assign N passages to distinct tracks until k, and if N>k concentrate the excess on one track. Uniformly permute middle labels per sample, preserving original uniform marginals. This simultaneously minimizes omitted tracks and even-count tracks. Attaching missing middle vertices by doubled adjacent edges is feasible iff E[(N-k)_+]<=k/3: total original incident budget minus passage load is 8k/3-2 E N, and needs 2 E[(k-N)_+]. Allocate detours in proportion to unused edge budgets, with each original edge budget nonnegative by uniform assignment and the compressed boundary endpoint budget. For positive-length middle rails additionally require E[(k-N)_+]+Pr[N>=k, N-k odd]<=k/3, the exact minimum expected number of even/zero tracks. This is a criterion within the expansion-and-detour model. For an arbitrary length homogeneous uniform window use independent relabeling of those same tracks per removed layer and full-window doubled detours for omissions; interior edge budget additionally requires E|N-k|<=k/3. In particular |N-k|<=1 in every sample suffices for this entire uniform window when k>=3. A general rounded law with such concentration is not yet constructed. Public head 82c56899; three-overlap standard gate running.


Arbitrary matrices at two active width-three seams: absorb all pure seams into positive unit rails. For the remaining opposite matrices P,Q, the exact trace capacity is P_ij+Q_ji<=1. The affine map (P,Q)->(P,Q^T,J-P-Q^T), with J the all-ones matrix, identifies the feasible region with the order-three tristochastic polytope. Zhang and Zhang (arXiv:2008.04655, p. 4 preprint) report its 66 vertices (12 zero-one, 54 half-integral); the known classification also appears in Full Lines in Vertices of the Tristochastic Polytope (arXiv:2612.02540). Exact enumeration of all half-grid feasible pairs, not just vertices, yields 132 pairs and 8 orbits under simultaneous row/column relabeling and layer reversal. All eight have explicit equiprobable triplets, independently verified. Keys are doubled P then doubled Q^T; edge order is positive P row-major, then positive Q^T row-major with arc reversed, after contracting rails. For every state visit parity determines a unit rail multiplicity 1 (odd) or 2 (even); all budgets checked. This drops the binary-seam assumption entirely for two active seams. Next compare the three-seam trace polytope for non-half-integral vertices instead of assuming its reduction. The two-overlap Draft remains public at 82c56899; the separate three-overlap standard gate is still executing.

{"002020200020200002":["222220","111111","111111"],"002020200110101011":["212111000","111100110","101011110"],"002110110020101101":["2111120000","1100110110","1011012110"],"002110110110002110":["2111120000","1100101110","1011001112"],"002110110110011101":["21111200000","11001010110","10110010112"],"011101110011101110":["111111000000","011001100110","100110122110"],"011101110011110101":["111111000000","011001210110","100110012110"],"011101110101110011":["111111000000","100110011010","011001211210"]}






Arbitrary real width-three seams at lengths three and four: exact finite proofs. For three seams, complete half-grid classification has 4824 feasible points, 1260 vertices, four orbits. Both discovery and independent standard-library verifier of tangent cones give 321 extreme rays all exiting at half-grid vertices; positive and deliberately incomplete-ray negative replay passed. Thus the vertex graph is exhausted, and the preceding three-overlap theorem rounds every vertex by its two-matching decomposition. English proof and independent checker prepared but not staged in the earlier gate.



Master theorem (staged, standard verification running): every feasible capless balanced three-rail ring, at arbitrary length and with arbitrary nonnegative real doubly stochastic seams, has an edgewise 4/3 Euler law. At a vertex let F be the product of positive-support faces. The only needed subtour cuts are closed single-label traces. If two distinct supported tight traces share a label, their divergence and convergence each incur joint loss >=1 by row/column balance. Tightness forces precisely these losses, all other traversed edges are unit; the shared row and column are exhausted by the two edges respectively. Their affine losses therefore sum to the constant 2 on F, so their derivatives are opposite. Build the trace graph by sharing a label. Each component supplies rank <=1 and distinct components never share a label; there are at most 3. Tight traces with a zero edge have zero derivative on F. Thus dim F<=3, so at most three seams are nonpure. Residual one impossible. With two, dimension pattern (2,1) would force three disjoint tight traces and a constant positive diagonal for both matrices; the 2D candidate would then be a blend of I and the two 3-cycles, with dimension 1 or 4, not 2. The (1,1) face has two independent +/-1 equations, so half integral. With three, rank 3 requires three distinct two-one incidence columns; an all-one column would give determinant 1 and integral probabilities. Thus the residual is the three distinct half-transpositions. Two-half residual now independently replayed with eight explicit Euler orbits; three-half uses the earlier verified witness. This eliminates all binary/pair-count and length assumptions for this restricted geometry. Caps, four rails (new cuts with two rails), and arbitrary metric TSP remain open in this route. Next inspect those balanced two-label cuts rather than run length-by-length finite audits.

Draft head 225987df publishes the previous three-overlap theorem after positive standard/static, with older heavy deferrals. The master theorem has its own staged proof and exact residual checker; gate pending. Separate exact adjacency work for arbitrary three and four real seams independently corroborates the master result (1260 and 17280 vertices, 321 and 942 tangent rays respectively), but is not needed for it.
