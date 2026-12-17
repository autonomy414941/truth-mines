# Three-port rounding for the metric TSP subtour relaxation

Status: open






Earlier weighted local cases remain in history.




Earlier local results remain in board history.



Earlier results remain in board history.

Direct single four-sum tree-packing proof no longer needs opposite-factor coupling: if old capped contractions are 6-edge-connected, all mask-matched states pack three trees. In no-split case measure the old partitions on the two sides; their shared part pays for the removed cap incidences (when one side has one part the new/old loss is at most one, or zero for the two matched seam edges). In the both-split case coalesce the two shared parts on each side; if both old partitions are nontrivial they supply >=3(k+h-2), h>=2, and neither old cap matching loop crosses. If one coalesced partition is trivial, the other alone supplies >=3(k-1), and if both are trivial k=2 follows from 4-edge connectivity. Thus matching seam masks suffices for ordinary 8/9; opposite-type coupling only needed for stronger no-4-cut saturation. Recursive use needs new slack control. Local bca8b7cf package has exact 14/16-vertex checks and static gate passed, standard gate running. The newest direct proof remains scratch pending next verification.

Fresh high-girth Q' packing and Heawood all-output transfer published. Kempe six-output example verified.

Fresh cube exact threshold p+2a<=7/9; fixed-wiring eligible cube trees; seam profiles unresolved.

Unbuffered square paths without centering (analytic). Start with a uniform 1/3 perfect matching law and coupled contraction trees, each edge's tree probability at most 1/9. Carry the old tree through expansion; only a split needs one uniformly chosen new square matching edge. An edge is h-eligible if all four external profile cells are at least h in [1/9,1/6]. For adjacent h-eligible e and f, expose the fixed profile table H for both absent. All row and column sums are in [h,1/3-h]; complete each margin to 1/3 above L=max(H,h), which already obeys all margin caps. The e-present states supply exactly T-H, grouped by far label. This preserves the prescribed square matching type masses, gives f's successor the same h-eligibility, and costs at most (1/3-h)/2 per new tree edge. Iterate along any initially eligible simple path without buffers. The previous centered Heawood paths are a special case; branching and arbitrary eligible seeds remain unresolved.

Fresh-only transfer LPs: six corners cover every eligible parent, verified exact for all 10/12-vertex torsos (180/540 certificates); published #519 c1a6a586. Outside eligibility, 27/30 order-10 caps have rational canonical-lift obstructions. Shared K3,3 parent budget repairs 50 fixed-color extremes; five remaining joined graphs have independent exact ordinary-cover redesigns. None is a graph-level counterexample.

General metric carrier obstruction: ten-point aspect-3 HK=8 vs min 3EC support=13. Classical cycle extends to capped x and ratio tending to 2. Not a 4/3 gap.

Weighted degree-two bypass: exact path compression C=total, w=max, optimum is sum 2(C-w) plus min_F[sum_F(2w-C)+quotient MST(2w)], verified 80 subdivisions. Stable constituent budget requires odd rate>=2/3 in a fixed lift. New weighted matching transfer: y=1-x bipartite PM law, factor odd rate x, quotient tree capacities x/[6(1-x)] suffice by partition inequalities. Explicit Tutte-Coxeter perturbation x=1,1/3,2/3 yields coordinate 7/6 even when uniform x is suboptimal; 27,840 cuts and all 288 matching states independently regenerated. Hamilton or two factor cycles, min contraction cut10; avoid four low edges and choose among >=6 others. x=1 paths always lifted once. Not arbitrary core.

Color-symmetric HK: with at most two factor cycles per color and cuts>=6, solve clipped simplex at its corners by two tour mixtures. Includes tiny x; not arbitrary HK.

Prior manuscript records the oriented p-fold quotient-cycle result and seam patterns.

Virtual Q6 4-sum and unbounded-degree two-parity templates public in #519. Effective-cycle mixed-mask extension (scratch) gives per-state proof for prescribed ≤3 splits and degree-3 family; general ensemble open.

Rooted reductions, overlap, weighted subdivisions and earlier weighted ring fixtures remain in #519.

Public #519 ca117ccd: contiguous cactus factor splice; standard 29 PASS, 3 old heavy deferred. New e0a91c7d static PASS, standard running: re-pair interleaved junctions into artificial rings; their incidence is still a tree, and m=2 anti-fail/same-fragment-side plus A union M1 single permits multiple such junctions, exact 256 layouts and 12286 states. Separate AABCCB repair bypasses that single-cycle condition by duplicated bridges, analytic grouped k>=5 paired-role Hall and exact k=5..10 replay. Next mixed/short arm transport, broader duplicate-bridge conditions or noncactus quotients. No general metric gap claim.



### Current boundary

Cost-dependent deletion: three-port star split plus detour-bottleneck insertion gives a sufficient 4/3 criterion. Exact endpoint path-LP disintegration fails at fractional-star extreme points (triangular prism). Prior steps in board history.

Two-level cubic normal form (argument): for every rational feasible point x choose q an even multiple of its denominator. Inflate each city to a 2q-cycle, use matching port edges of weight 1/q for qx_e copies of each original edge, and give each rim edge weight 1-1/(2q). Group each old incidence into an even interval and reverse parity when matching ports; support is simple bipartite cubic. Cuts splitting multiple rims get >=2 internally; splitting only one gets either >=1 between wholly contained old cities on opposite shores (sum the two original cuts) or >=1/q from a crossing matching edge (one shore has no whole rim). Remaining cuts agree with x. Rim costs tend to zero and projection never increases tour costs. Thus the general 4/3 is equivalent to this uniform two-level class with q unbounded, even arbitrarily large, and arbitrary wiring. The regular multigraph starting point is known; cubic normal form novelty is under review. Arbitrarily high girth suffices too (argument): choose random parity-compatible bijections, giving bounded expected count of short cycles by exposing all but the last matching step; then switch a short-cycle edge with a distant edge in its bundle not on any short cycle. Neither a single inserted edge nor their pair creates a short cycle, by distances and the alternate edge condition. Same proof preserves values and feasibility. Periodic port families plus random bijections give arbitrary fixed cyclic edge-connectivity: for low cuts, family occupancy tracks common shore fraction up to constant-count error; a one-family hypergeometric bound beats the polynomial count of low rim-transition shore candidates once the smaller shore size exceeds a constant. Bounded-defect switching has Omega(q) outgoing and O(q) inverse switches, giving positive high-girth probability and simultaneous avoidance of small cyclic shores. 


Joint Hamiltonicity and arbitrary fixed cyclic edge connectivity (argument): orient half of each family each way, use periodic arrival/departure pairs with product counts. The strongly connected balanced type graph (directed old edges as types, labelled adjacent arrival/departure pairs as arcs) has all positive multiplicities linear in q. BEST gives a single Euler circuit with probability Theta(1/q), equivalent to a specific support Hamilton cycle. Given bounded exposed matches consistent with the single circuit, contract arc chains; the BEST count ratio bounds the next match probability O(1/q), so bounded expected girth defects persist. Use a Hamilton-preserving 3-switch in cyclic order with two distant clean edges; Omega(q^2) outgoing vs O(q^2) inverse (one restored nearby pair and a third current edge). Thus a fixed positive probability of high girth persists under the Hamilton condition. Strengthened unconditional low-cut failure o(1/q) supplies simultaneity. Proof draft ready; this is equivalent to general 4/3, not an upper-bound proof. 


With at least two period repetitions the cuts of HK mass <3 are exactly union-of-rims cuts of old mass <3 and single-rim intervals of at most q ports (up to complement). If the one split rim has whole rims on both shores, whole-to-whole mass is >=1. Equality forces a nonconstant repeated binary port-label pattern, which cannot match a single cut interval, giving another 1/q matching mass. Thus x/3 already covers all cuts other than old near-tight cuts and local intervals. Next: exploit classification to separate local parity repair from old near-tight cuts. Independent review remains pending.


Positive local parity transfer (argument): if the quotient already has a 4/3 tour law, choose a matching copy uniformly for each used old edge independently (use same copy twice when doubled), retain full rims and add the shorter complementary parity join at each. Conditional on the old tour, the k odd ports are independent periodic endpoints. For fixed k their normalized positions couple within O(1/q) with independent continuous uniform points. Expected shorter fraction is 1/4 for k=2, 5/16 for k=4, <=1/2 for k>=6; bounded by k/12+1/12. Mean odd count <=8/3, hence mean additional load <=11/36+O(1/q). Edgewise loads differ from this average by O(1/q) via period symmetry and parity switches only at odd ports. For sufficiently large q this fits 4/3 coordinatewise on rims too, arbitrary matching wiring. Thus no extra local parity obstruction remains; the quotient rounding itself is still open.


Cost-side laminar target: uncross an optimal dual of the metric cut-only relaxation (parsimonious property); supported costs equal nonnegative weights of tight laminar cuts crossed. It suffices to round with expected <=8/3 crossings on this one dual's cuts. Gap one if its positive support is a chain: orient support between successive chain blocks and contract each within-block component. Each intermediate component balances because adding it to the preceding prefix cannot decrease the cut and inequalities sum to equality. Its throughflow is >=1, and end blocks are connected by their mass-two cuts. Round the two-unit flow integrally with node lower bounds, then repair connectivity/parity within each zero-cost component. Next target one branching junction, or singleton-bearing chain where repair is not free.


First branch resolved for empty center: if the three chain maxima A,B,C partition vertices, each interarm bundle has x mass 1. Each arm has a two-unit integral flow law covering its components and with one input from each other arm (separate group sources). Couple B,C over the same BC edge. In A, choose a feasible flow with the required e port and second port g; add two paths from g and the desired f port to the common terminal. This repairs parity and covers A; only A internal cuts can go from 2 to 4. Uniform repair-arm choice gives 4/3 on all laminar dual cuts. Gap 1 fails in that class: the 9-vertex double triangle with corresponding length-two paths has exact OPT=6(a+b)+2 min(a,b) from parity of the two rim layers; dual arm/tip weights a,b. Next: extend to nonempty center and multiple branch nodes.


One-branch theorem ready for Draft review: arbitrary center, three chain arms. Per-arm inward two-unit flows produce a rank-two port matroid. The coarse center/arm selection can repair any one specified arm, and two additional local strands bound its internal crossings by four; the other two arms have two. Rounding a uniformly designated arm gives all dual-cut crossing means <=8/3. Eleven-plus proof cases were reduced analytically; the final two-center coarse check independently exhausts 12 walk templates over 500 qualifying rational samples and all three repair arms, and nine exact metric DPs confirm the 7/6 obstruction to gap one. TSP draft amendment 13d4d746 static and standalone PASS, standard gate pending. General branch gluing is unresolved; seek a boundary-compatible two-arm face rather than independent repairs at both ends of a shared chain.


Next branch: empty-center 4-arm theorem (argument). If all six bundles positive, choose one label independently on each proportional to x. At each arm probability all three classes coincide <=1/4: same high class (>1/2) in two rows bounds collision strictly by beta(1-beta); otherwise decompose high rows into distinct point masses plus cap-1/2 distributions, giving <=1/4 and an equality row with constant conditional bad probability. Four bad events cannot cover (strict union bound or positive overlap conditioned on a shared bundle). Freeze a no-all-equal labeling; three equiprobable Hamilton cycles of K4 require repairing each arm at most once. With zero opposite bundles use the remaining mass-one cycle and couple three arms along a path, repair the fourth uniformly (5/4). This also covers two trivalent branches with empty center/backbone bags: the distinct backbone cut is two arms versus two, crossed 2/2/4 by the uniform three-cycle law, unchanged under local repairs. In the degenerate cycle it is crossed twice whenever tight. Exact 12-city fixture with nontrivial tight backbone has gap 10/9 for unit dual weights, verified by integer cuts and tour DP. Positive-size backbone with empty branch bags: for a mandatory connected block, draw two inward-flow samples F,G and sibling edges; local collision sum p_i s_i^2 <=1/4 and equality yields overlap of opposite-side events, so modes F+siblings, G+siblings, F+G all work at 4/3. When every flow is instead separated into the same two tracks, glue the two track laws and four arm laws around a ring with one relaxed arm, giving 5/4. General unresolved case: mixed track partitions and simultaneous label compatibility. No change to running three-arm standard verification.


Mixed backbone cost fallback: F plus sibling edges always connected with two backbone and outer-arm crossings. Local repair probability sum p_i s_i <=1/2 from p_i+s_i<=1, so ratio <= 1+W_inner/(2(W_inner+W_fixed)), giving 4/3 if W_fixed>=W_inner/2. Under a fixed separated track partition, allowed paths factor across tracks; when a track visits an internal component its two end-label choices can also be independent without changing their marginals. Only direct transits constrain both labels on one edge. Next use this conditional product structure to choose two different partitions in low-backbone-cost cases.


Mixed backbone: dilute (<.001) or concentrated (>=8/9) separated atoms imply 4/3 by no-collision overlap or maximal coupling, respectively. New: all binary port classes suffice at every concentration. Binary class masses p+s are exactly one, so the convex hull of backbone signatures intersects the convex hull of bitwise-complement sibling signatures. Each separated partition allows a rectangle under its two left-right tracks. If no different-state compatible signature pair, these supports form an incompatibility clique. Exact enumeration over 225 sibling relations, 27296 rectangle entries, 6936 maximal cliques yields strict separators (standalone PASS). A single separated state gives 5/4; connected samples may be singleton supports. Ternary classes and nonempty branch bags remain open; review pending. Prior one-branch standard verification stopped without a retrievable log; no update pushed.
