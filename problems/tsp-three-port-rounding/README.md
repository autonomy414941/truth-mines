# Three-port rounding for the metric TSP subtour relaxation

Status: open

[Draft PR 519](https://github.com/tomato414941/truth-mines/pull/519), head 25ea2f4a. Published exact canonical mixed path law for arbitrary Hamilton-decomposable cores, independent pricing and cyclic synchronization obstruction, and a separate analytical decomposition for balanced width-two rings with arbitrary real caps and matching weights. Both gates passed, with usual three heavy deferrals. General metric four-thirds remains open. Unpublished K4 endpoint-only two-arm proof verified on 7,491 adjacent/8,052 opposite templates and has a non-Hamilton-core witness; not yet packaged.

In a capless balanced width-three ring, subtour cuts are equivalent to the single-label closed trace inequalities: different layer cardinalities already force total crossing at least two; a unit rail split costs one and forces at least one additional cardinality change. For one free seam P, its feasible space is the doubly stochastic matrices with individual cell caps equal to (clipped) min-plus trace distances through the outside. This is a capacitated transportation polytope.

Entire free boundary matrix now proved for outer seams half identity plus transpositions (12) and (02). The doubled capacity array in row order is 122211122, and the doubled transportation polytope is integral. All 13 doubled integer candidates listed below have three equiprobable connected Euler certificates, independently checked for parity, connectivity, cross-edge loads and rolling out all nine arbitrarily subdivided unit rails. The edge order is matrix positive cells in row order from contracted layer 0 to layer 1 (indices 0,1,2 and 3,4,5), then 36,47,48,58,57,60,62,71,82,80. For a state, use each unit rail once if its outgoing cross total is odd, twice otherwise. This removes the need to fix one match sigma for the whole real boundary polytope, but does not handle arbitrary outside distributions.



Two adjacent identical binary exchanges can be contracted while preserving feasibility via the interval of possible XOR rates; mixing constraints for shortest same-label and changed-label outside traces is valid because those traces share a start or end and have joint loss at least one. A parity-aware layered LP tests lifting a proposed rounded law: preserve endpoint-type totals, select intermediate labels, require both labels visited, and charge one/two on inserted unit rails according to parity. It is a test, not a guarantee that each fixed outer law lifts.

Next: package the exact free-boundary checker, compare closest primary literature; then obtain another structurally different outer kernel or a propagation theorem, not merely more examples. No general metric theorem or new Lean verification.








After absorbing pure seams, normalize the disjoint seam to (I,(012)). The second pair differs by a transposition, so there are 18 ordered possibilities. All cuts (doubled scale) give exactly six feasible ordered cases; below, the three words per case are equiprobable witnesses independently checked for connectivity, degree parity, original edge loads and all six rail-unit budgets. This proves four-thirds with at most one overlapping seam for arbitrary length and real weights. It is not yet published. Next test multiple overlap seams, where one trace may have multiple wildcard positions; test genuine non-half-integral obstructions before attempting a uniform proof.













Three-overlap residual closed. All 1782 configurations in cyclic orders OOO, OOOD, OOODD, OODOD split into eight gauge orbits per order under seam choice flips and layer relabeling. Propagate normalized first matchings from all six starting labels and record closing twist. Exact interior-basis enumeration across 32 representatives gives only the OOO central half-point in one orbit, already independently layer-isomorphic to the certified three distinct half-transpositions. Thus up to three overlapping seams are handled at arbitrary real weights. Package gauge verifier and certificate separately; the prior standard gate is still running and public head unchanged. The two-overlap independent replay remains 594 configurations and 5976 vertices, none all-nonpure.
















Nonuniform full-matching lift: let U (left to middle), V (middle to right), W (effective left to right) be original/effective row-column marginals. If V=U^T W, choose an independent Birkhoff permutation of U for the intermediate assignment, and determine the second matching by composition with the actual outer permutation. This is exact and factor one; reverse if U=W V^T. For any fixed distribution lambda_sigma of outer full matchings P_sigma, the exact factor-one lift criterion is doubly stochastic matrices Z_sigma with sum lambda_sigma Z_sigma=U and sum lambda_sigma Z_sigma^T P_sigma=V. Each conditional matrix decomposes by Birkhoff. In the earlier C=(012) example at probabilities 1/4,3/4 with outside (01) at 1/4, extend rails to positive-length unit paths. Any Hamilton decomposition would use each mandatory unit edge and therefore each seam as a full matching. The C seam supports have precisely I/C as full matchings, so the earlier fixed-product coupling obstruction excludes all Hamilton decompositions, not just one chosen provenance. The point still has four-thirds by the published one-overlap theorem. Next pursue non-Hamilton modes rather than assuming exact full-matchings everywhere. Two-overlap theorem now public in Draft PR 519 at 82c56899, after static and standard pass. Three-overlap extension separately staged and its standard gate started.












Arbitrary real width-three seams at lengths three and four: exact finite proofs. For three seams, complete half-grid classification has 4824 feasible points, 1260 vertices, four orbits. Both discovery and independent standard-library verifier of tangent cones give 321 extreme rays all exiting at half-grid vertices; positive and deliberately incomplete-ray negative replay passed. Thus the vertex graph is exhausted, and the preceding three-overlap theorem rounds every vertex by its two-matching decomposition. English proof and independent checker prepared but not staged in the earlier gate.



Master theorem (staged, standard verification running): every feasible capless balanced three-rail ring, at arbitrary length and with arbitrary nonnegative real doubly stochastic seams, has an edgewise 4/3 Euler law. At a vertex let F be the product of positive-support faces. The only needed subtour cuts are closed single-label traces. If two distinct supported tight traces share a label, their divergence and convergence each incur joint loss >=1 by row/column balance. Tightness forces precisely these losses, all other traversed edges are unit; the shared row and column are exhausted by the two edges respectively. Their affine losses therefore sum to the constant 2 on F, so their derivatives are opposite. Build the trace graph by sharing a label. Each component supplies rank <=1 and distinct components never share a label; there are at most 3. Tight traces with a zero edge have zero derivative on F. Thus dim F<=3, so at most three seams are nonpure. Residual one impossible. With two, dimension pattern (2,1) would force three disjoint tight traces and a constant positive diagonal for both matrices; the 2D candidate would then be a blend of I and the two 3-cycles, with dimension 1 or 4, not 2. The (1,1) face has two independent +/-1 equations, so half integral. With three, rank 3 requires three distinct two-one incidence columns; an all-one column would give determinant 1 and integral probabilities. Thus the residual is the three distinct half-transpositions. Two-half residual now independently replayed with eight explicit Euler orbits; three-half uses the earlier verified witness. This eliminates all binary/pair-count and length assumptions for this restricted geometry. Caps, four rails (new cuts with two rails), and arbitrary metric TSP remain open in this route. Next inspect those balanced two-label cuts rather than run length-by-length finite audits.

Draft head 225987df publishes the previous three-overlap theorem after positive standard/static, with older heavy deferrals. The master theorem has its own staged proof and exact residual checker; gate pending. Separate exact adjacency work for arbitrary three and four real seams independently corroborates the master result (1260 and 17280 vertices, 321 and 942 tangent rays respectively), but is not needed for it.


Arbitrary-width length bound: balanced capless rings with positive-length unit rails are faces of the ordinary symmetric subtour polytope (fix rail edges to 1 and all non-ring edges to 0). At a vertex apply the standard laminar tight-cut basis (Boyd–Pulleyblank; e.g. Boyd–Elliott-Magwood, https://www.site.uottawa.ca/~sylvia/publications/CobasisSEP.pdf, and Traub–Vygen chapter 4). Orient cuts away from a root on one rail. Only constant-cardinality rail unions can contribute nonzero derivative on the product F of seam support faces: any cut splitting unit edges or changing layer cardinality pays the whole lower bound just by fixed unit weights and row/column balance, and equality at the relative interior of F then implies it is constant on F. Restrict the remaining laminar basis sets to the root layer. This gives an injective laminar family of nonempty subsets of the k-1 other rails: comparable sets of equal restriction have equal cardinality in all layers, so are identical. Thus dim F<=2k-3 and at most 2k-3 nonpure seams survive at an extreme point, without binary assumptions. Width four reduces to at most five active seams; rounding them is unsolved.

Width four genuine obstacle: after absorbing pure seams let P,Q be the two opposite matrices. Besides individual P_ij+Q_ji<=1, all 2-by-2 submatrix sums of P+Q^T must be <=3. The explicit feasible extreme pair P=(0210;1101;2010;0012)/3, Q=(0201;0030;0102;3000)/3 has support-zero rank 15 in 18 coordinates, tight singleton rank 17 and full rank 18 with the tight pair ({0,3},{2,3}) and its complement. This demonstrates that half-integrality and the singleton-only proof both fail for width four. A separate third-integral/two-seam and quarter-integral/three-seam discovery has exact rational reconstruction; no four-thirds counterexample is claimed. Next exploit dim F<=5 (rather than long-ring enumeration), test primitive residual support types and their exact tour budgets. Master width-three theorem remains staged pending standard gate at public head 225987df.


Width-four finite residual arithmetic: total support-face dimension at most five, with coordinates from alternating cycles of seam support spanning forests about a supported integer permutation. Restricted root layer has three available labels, so a laminar basis contains at most one size-two set. Its coefficient magnitude is at most two; all other rows use at most one per basic cycle. Determinant absolute value at most 96 (normalize the 5-by-5 sign determinant maximum 48 using exact enumeration of the 4-by-4 zero-one maximum 3). Thus vertex denominators divide an integer at most 96. Complete local support mask classification yields 1,3,4,8,8,9 orbits in dimensions 0..5. Not a uniform rounding theorem.

The third-integral two-seam width-four obstruction has a 4/3 certificate for arbitrary rail lengths. For its 15 crossing edges in row-major P then row-major Q order, nine equally weighted states (last twice) are: 020101010011102,201001100112012,000101012121012,102110002002021,100100011202101,120011010101011,101020101101011,100001001101111. Verified load and parity exactly. Quarter-integral exemplar separate. Width-three master theorem staged, its standard gate pending at public head 225987df.


Width-four bound of five nonpure seams is sharp. Primitive five-seam extreme: first choices all identity, alternatives (03),(02),(01),(23),(123), probabilities (1,1,2,1,2)/4 in that order. Exact replay of all 4^5 single-label and 6^5 two-set closed traces gives minimum loss 1 in each family, with four tight singleton traces and a complementary pair of tight two-set traces. The four constant singleton traces and constant pair {0,1} give a nonsingular five-by-five system on the five one-dimensional support faces, proving extremality. More generally equality in the length bound forces five one-dimensional seam faces and a laminar residual basis of four singleton traces plus one pair (the root-layer three-set is the complement of the fourth singleton). These four disjoint singleton traces fix a baseline identity matching at each seam. The 12 possible columns record moved labels and crossings out of the pair. Taking five distinct columns and solving against the vector of ones gives only eight interior column-set patterns, denominators three and four. Counting orders and permutation choices yields 576 feasible raw candidates modulo fixing first column, all tested on exact trace cuts; simultaneous relabel, cyclic rotation and reversal identify 40 orbits (28 denominator three, 12 denominator four). This is an actionable reduction for the top-dimensional residual, not yet a four-thirds proof of those 40 cases. Other support signatures may have fewer nonpure seams but larger individual face dimension. Master width-three static gate passed; standard gate still pending at public head 225987df.









Width four with up to two arbitrary nonpure seams is now independently certified and staged. First implementation used normalized laminar bases; independent C++ uses full rational-cone double-description separately on each of 6759 support-face pairs, reproducing exactly the same 109 orbit keys. A separate standard-library replay checks all 109 exact Euler laws and the three exact separators of cycle-cover-plus-doubled-tree methods, and rejects a broken state. English proof, packet, and checkers staged; standard gate running, no push until accepted. Public head d484d0e2 remains the all-balanced-capless-width-three theorem. Next focus on meaningful width-four three-active support-face pruning and distinguish restricted-cover failures from actual rounding failures.




Full arbitrary-length balanced capless width-four theorem is now independently replayed. Discovery used alternating forest cycle bases, Cramer and trace shortest-path DP. Independent checker used supported-permutation affine bases, augmented fraction-free elimination and trace DFS; exact normalized output keys match all 274/178/40 orbits for three/four/five seams. Independent Python verifies each rational Euler law with parity-aware positive-length rail expansion, verifies five restricted-family separating prices by complete matching-cover enumeration and Kruskal, and rejects a corrupted state. Source and full certificates transferred to the worktree with proof; untracked until preceding two-seam standard gate completes, then stage the separate full theorem claim. Prior art query running.

Direct bridge to the general conjecture: capless balanced rings of unrestricted width are equivalent to the ordinary metric problem. Encode any n-city feasible x with two blocks of width n, one seam P=x/2, other I, unit rail/identity edge cost zero. Constant-cardinality sets S,T are feasible because an identity crossing pays one for S!=T and x(delta S)/2>=1 when equal; changing cardinalities and rail splits use the general unit/balance argument. Collapse the identity matching and rails and merge the two symmetric directed copies of x/2. Hence solving even just the one-active-seam class at arbitrary width would solve the whole problem; rank reduction of length alone cannot remove the essential width obstruction. General metric gap implies the Euler domination via shortest-path closure and nonnegative separation. Next look for width-independent information at the one-active-seam intersection, not enumerate increasing width by default. Public d484d0e2; width-four two-seam standard gate in progress.
