# Three-port rounding for the metric TSP subtour relaxation

Status: open

[Draft PR 519](https://github.com/tomato414941/truth-mines/pull/519), head 25ea2f4a. Published exact canonical mixed path law for arbitrary Hamilton-decomposable cores, independent pricing and cyclic synchronization obstruction, and a separate analytical decomposition for balanced width-two rings with arbitrary real caps and matching weights. Both gates passed, with usual three heavy deferrals. General metric four-thirds remains open. Unpublished K4 endpoint-only two-arm proof verified on 7,491 adjacent/8,052 opposite templates and has a non-Hamilton-core witness; not yet packaged.

In a capless balanced width-three ring, subtour cuts are equivalent to the single-label closed trace inequalities: different layer cardinalities already force total crossing at least two; a unit rail split costs one and forces at least one additional cardinality change. For one free seam P, its feasible space is the doubly stochastic matrices with individual cell caps equal to (clipped) min-plus trace distances through the outside. This is a capacitated transportation polytope.




Two adjacent identical binary exchanges can be contracted while preserving feasibility via the interval of possible XOR rates; mixing constraints for shortest same-label and changed-label outside traces is valid because those traces share a start or end and have joint loss at least one. A parity-aware layered LP tests lifting a proposed rounded law: preserve endpoint-type totals, select intermediate labels, require both labels visited, and charge one/two on inserted unit rails according to parity. It is a test, not a guarantee that each fixed outer law lifts.

Next: package the exact free-boundary checker, compare closest primary literature; then obtain another structurally different outer kernel or a propagation theorem, not merely more examples. No general metric theorem or new Lean verification.

















































Arbitrary real width-three seams at lengths three and four: exact finite proofs. For three seams, complete half-grid classification has 4824 feasible points, 1260 vertices, four orbits. Both discovery and independent standard-library verifier of tangent cones give 321 extreme rays all exiting at half-grid vertices; positive and deliberately incomplete-ray negative replay passed. Thus the vertex graph is exhausted, and the preceding three-overlap theorem rounds every vertex by its two-matching decomposition. English proof and independent checker prepared but not staged in the earlier gate.




Draft head 225987df publishes the previous three-overlap theorem after positive standard/static, with older heavy deferrals. The master theorem has its own staged proof and exact residual checker; gate pending. Separate exact adjacency work for arbitrary three and four real seams independently corroborates the master result (1260 and 17280 vertices, 321 and 942 tangent rays respectively), but is not needed for it.



Width four genuine obstacle: after absorbing pure seams let P,Q be the two opposite matrices. Besides individual P_ij+Q_ji<=1, all 2-by-2 submatrix sums of P+Q^T must be <=3. The explicit feasible extreme pair P=(0210;1101;2010;0012)/3, Q=(0201;0030;0102;3000)/3 has support-zero rank 15 in 18 coordinates, tight singleton rank 17 and full rank 18 with the tight pair ({0,3},{2,3}) and its complement. This demonstrates that half-integrality and the singleton-only proof both fail for width four. A separate third-integral/two-seam and quarter-integral/three-seam discovery has exact rational reconstruction; no four-thirds counterexample is claimed. Next exploit dim F<=5 (rather than long-ring enumeration), test primitive residual support types and their exact tour budgets. Master width-three theorem remains staged pending standard gate at public head 225987df.



The third-integral two-seam width-four obstruction has a 4/3 certificate for arbitrary rail lengths. For its 15 crossing edges in row-major P then row-major Q order, nine equally weighted states (last twice) are: 020101010011102,201001100112012,000101012121012,102110002002021,100100011202101,120011010101011,101020101101011,100001001101111. Verified load and parity exactly. Quarter-integral exemplar separate. Width-three master theorem staged, its standard gate pending at public head 225987df.
















Direct bridge to the general conjecture: capless balanced rings of unrestricted width are equivalent to the ordinary metric problem. Encode any n-city feasible x with two blocks of width n, one seam P=x/2, other I, unit rail/identity edge cost zero. Constant-cardinality sets S,T are feasible because an identity crossing pays one for S!=T and x(delta S)/2>=1 when equal; changing cardinalities and rail splits use the general unit/balance argument. Collapse the identity matching and rails and merge the two symmetric directed copies of x/2. Hence solving even just the one-active-seam class at arbitrary width would solve the whole problem; rank reduction of length alone cannot remove the essential width obstruction. General metric gap implies the Euler domination via shortest-path closure and nonnegative separation. Next look for width-independent information at the one-active-seam intersection, not enumerate increasing width by default. Public d484d0e2; width-four two-seam standard gate in progress.



Pointwise equality with general metric domination on the symmetric one-active-seam embedding: for P=x/2,Q=I any ring law collapses to x; conversely randomly orient each Euler walk from a rho-law on x to split expected arc loads in half, then use each expanded city rail/identity path once if N=deg/2 is odd and twice if even. This preserves connectedness/parity, and E[rail]=1+Pr(even N)<=E[N]<=rho since N>=1. Therefore symmetric embedding has no stronger requirement than general TSP; width is genuinely essential. Nonsymmetric orientation budgets remain an interesting local question.














Exact portal repair for a fixed law (analytic). Given a connected projected Euler multigraph and a physical arc label per copy, force one rail at each odd portal pair. Contract components of physical edges plus these odd rails. Remaining even rails selected twice need only form a spanning tree on the quotient (loops discarded). For all subsets S of the cities, the expected rail budgets 4/3 are jointly feasible iff sum_{v in S}(4/3-Pr[odd at v])/2 >= E[kappa(quotient after adding all remaining rails outside S)-1], via the Minkowski sum of graphic matroid base polytopes. Directional arc loads are a separate constraint. This replaces compulsory weak coherence with exact set budgets on the portal graph. Full capless-ring lift by traversal of the rail paths suffices; no claim of necessity in an expanded graph admitting separate excursions along a subdivided rail.









Width-four all balanced capless public Draft #519 head 741ac450; static/standard PASS, 492 newly regenerated orbit laws; three legacy heavy deferrals. General proof direction: positive-rail label optimization strictly weaker than allowing zero rails, even after optimizing labels for a fixed projected law. A uses both length-two paths from i to i+1 (mod4) via 4+2i and 5+2i, for i=0..3. Disjoint cycles B1=(0,6,10,7,4,9,11,1,2,3,5,8), B1'=(0,9,5,4,3,6,11,2,10,1,8,7), B2=(0,1,3,7,11,10,5,6,9,8,4,2), C=(4,10,9,7,5,11,8,6). B1 and B1' reverse at each seam 0..3 with opposite local signs, B2 and C coherent. Projected law (A,B1,B1',B2)=(1/3,1/12,1/12,1/2). P is 3/4 of its directed load plus C/4. Exact integer check: 16P has row/col sums16 and 2-way mincut32. Only one arc orientation supported per edge, so positive rails force load 3/2 on each seam. Allowing zero rails choose uniformly one C4 quotient edge to omit in A, recovering exactly 4/3 at seams. No counterexample to other projected laws or the original conjecture. Next develop a joint labeling/optional-rail pricing oracle or construct good projected laws directly.




Unbounded omissions genuinely necessary for some fixed projected laws. In m copies of the 12-city example split internal city 4 into in/out cities with unit connector; reroute the connectors cyclically from in city of block i to out city of i+1. Degree balance persists. Each block cut separating its split cities contributes internal mass >=1; two suffice; one is supplemented by odd number of cyclic connectors crossing; no such blocks uses an internal >=2 cut or a block-union cut. Integer Stoer-Wagner gave numerator 32 for 16(P+P^T), m=1,2,4,12. Splicing lifted Euler states along the always-used connectors preserves connectedness (removed edges nonbridge) and seam types. Each of 4m seams needs omission probability >=1/12, so k<m/3 fails for this law. Full repair chooses uniform omission in every A block. Not an obstruction to other projected laws. Next investigate decomposition of the unbounded omissions without fixed caps.


Lossless fixed-law pricing with no omission cap on projected H of given carving-width b. For each cut in a supplied vertex-leaf carving tree, track physical copy direction bits and the boundary partition induced by lifted connected components. Blocks have even size by parity. At leaves enumerate rail 0/1/2 with positive even portal degrees. Glue matching directions, union child blocks on internal cross-copies, reject disappearing components except at root, and charge each copy once. This yields 2^{O(b log b)} poly input time, so separates all directional/rail marginals for explicit laws with such trees. At 2-edge cuts only one block is possible, exactly giving independent minimization conditional on the two direction bits. Compared brute-force integer optimum against the DP in 80 priced instances; exact agreement. The prior 13m-city omission-cap obstruction has constant carving width: cyclic intervals of whole blocks cross only two edges and within-block cuts are bounded by a constant. Thus unbounded omission demand can be handled locally for this family. Seymour--Thomas 1994 for carving width definition. Outstanding general bridge: how to construct laws that admit this surgery at arbitrary width, or a counterexample.




Return to constructive law generation. Carr-Vempala fundamental points suffice (unit perfect matching M and alternating perfect matchings A,B forming one fractional cycle; cf. Traub--Vygen ch.2). Exact feasible interval for x=M+aA+(1-a)B is [2/lambda_A,1-2/lambda_B] intersect [0,1], lambda_A the A-edge mincut after contracting M+B cycles, and symmetric lambda_B; trivial quotient means infinity. Counts of the three matchings across every cut have the same parity. Only cuts where M and one of A,B do not cross constrain a. Analytic, no priority claim. Next exploit those quotient strengths near endpoints to build useful tours rather than just fixed-law pricing.


Fundamental-point obstruction to preserving heavy B cycles. On 0..31, M pairs i with i xor 1, B pairs 1-2,3-4,5-6,7-0 in each consecutive block of eight. Partner array A=12,26,11,30,31,20,23,29,16,27,18,2,0,24,22,17,8,15,10,25,5,28,14,6,13,19,1,9,21,7,3,4. Exact replay: A+B and M+A are each 32-cycles, M+B four 8-cycles, A quotient mincut 8. Thus a=1/4 is feasible. If all B edges are retained then budget forces them each always one; parity at M endpoints forces every A multiplicity to have common parity via M+A. Odd needs 16 A copies, even needs >=6 to join the four blocks. But the A budget is 16/3. Every 4/3 law must sometimes drop B. Quantitatively all states use >=3 A, so probability some B differs from one is >=2/9; expected omission count >=1/9 by the B edge budgets. This is an obstruction to the B-preserving construction, not to arbitrary tours. Next try quotient Hamilton states with paired deletion/doubling on a path between their two ports in each block.




Analytic family from the deletion/doubling route. If every M+B cycle has length even d>=4 and a quotient Hamilton law gives uniform unordered port pairs at each cycle, take a=2/d, shortest repair path with tied paths equally mixed, and delete a uniform B edge on that path (if no B, delete its sole M edge). Expected path length mu=d^2/(4(d-1)); extra M/B per-edge loads are (mu-4/(d-1))/d and (mu-4+4/(d-1))/d, bounded by 1/3 and 1/3-8/(3d). Verified exact rational inequalities d=4..128. Concrete infinite class: M+B has just two equal d-cycles and A entirely joins them; draw two distinct A edges uniformly. If M+A Hamilton, interpolate the repair law and this Hamilton to cover the whole feasible interval a=[2/d,1]. More generally, with a fixed path distribution, deletions meeting lower bounds ell_e=max(0,(1+Pr[e is on path]-budget_e)/2) exist iff every edge-set F has sum ell(F)<=Pr[path intersects F], by bipartite flow. This supplies the exact local condition for designing nonuniform quotient laws. No priority claim after initial search; prepare unified manuscript and checker, and probe beyond two blocks before claiming general progress.


Beyond two blocks: mK_q A-quotient (q>=3) with q-1 neighbor labels repeated cyclically m times around each M+B cycle, d=m(q-1) even. Uniform quotient Hamilton and independent uniform parallel copies yield uniform pairs of unlike labels. Rotate-invariant shortest length mean mu=(d^2/4-(q-1)floor(m^2/4))/(d-m); probability shortest path has no B is 1/(d-m). Resulting per-edge M/B extras (mu-4/(d-m))/d and (mu-4+4/(d-m))/d meet 4/3 at a=2/d for d>=6 and for d=4,m=1. Exceptional d=4,m=2 works by correlation: each of three quotient edge copy choices is a bit, and each block's preference for a B-adjacent pair is xor of its two incident bits. Satisfy all if consistent; otherwise uniformly choose just one violated block. Pair each assignment with complement. Each B missing probability >=1/3, no M doubled, and A marginals 1/2. Same xor construction works for any doubled simple cycle quotient with alternating neighbor ports. Points with M+A Hamilton interpolate a up to 1. Related half-integer/cycle results and general carrier are not subsumed. Initial prior art found no exact weighted mK_q match; next independent package and wider correlated lifts.


Cycle-deletion English manuscript, 17-state exact package, independent standard-library verifier and positive/negative manifest claim staged. Direct checks pass; full standard run started, not published yet. Wider theorem (not in gate): quotient m times any k-regular Hamilton-decomposable graph (even k>=4), cyclic port order repeats a k-slot list pairing each color's two ports as adjacent B pairs. A uniform Hamilton color plus independent uniform parallel copies gives A marginals 2/d and repair distance 1+tk modulo d, d=km. Shortest length never ties and always contains B. M/B mean counts are d/8 each for even m; for odd m they are d/8-k/(8m) and d/8-k/(8m)+1/m. Uniform B deletion yields the required 4/3 bound at a=2/d; exact check 920 parameter pairs. k=2 handled by previous doubled-cycle/cyclic-group results for d>=4. No priority claim or general proof. Keep staged gate contents unchanged until outcome; then decide whether to add the wider theorem before/after PR review.




Arbitrary binary port order on an m-fold cyclic quotient passed exact independent-copy shortest-path Hall repair for all 33,094 orders m=3..9. At m=48 it fails even with arbitrary correlations and nonuniform marginals under the actual cap. Contiguous groups of 48, price one on F=0..5,41..53,89..95 (26 edges, B14), zero elsewhere. Every two-port repair price increment c_ij satisfies c_ij >=11-r_i-r_j, r_i=max(0,6-min(i,47-i)); checked integer 2304 pairs. Each port probability <=1/36 hence mean >=26/3, but permitted <=149/18. This rules out any law visiting every quotient block exactly once, not just one recipe: parity forces odd/even arcs and two missing edges on the even arc disconnect interior, hence its min-price repair is exactly path price minus twice its maximum. Actual feasible fundamental carrier: A joins outgoing j to next incoming j+1 mod48; in one bundle swap arrival labels 0,1 (one M pair). M+A remains one cycle per bundle, B quotient a doubled cycle; A quotient mincut96. A+B merges its two initial circuits into one. Verified q=3,4,9. Next permit variable visit counts across states, seeking exact positive law or wider obstruction, not a claim against general 4/3.
