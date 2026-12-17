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
















Analytic family from the deletion/doubling route. If every M+B cycle has length even d>=4 and a quotient Hamilton law gives uniform unordered port pairs at each cycle, take a=2/d, shortest repair path with tied paths equally mixed, and delete a uniform B edge on that path (if no B, delete its sole M edge). Expected path length mu=d^2/(4(d-1)); extra M/B per-edge loads are (mu-4/(d-1))/d and (mu-4+4/(d-1))/d, bounded by 1/3 and 1/3-8/(3d). Verified exact rational inequalities d=4..128. Concrete infinite class: M+B has just two equal d-cycles and A entirely joins them; draw two distinct A edges uniformly. If M+A Hamilton, interpolate the repair law and this Hamilton to cover the whole feasible interval a=[2/d,1]. More generally, with a fixed path distribution, deletions meeting lower bounds ell_e=max(0,(1+Pr[e is on path]-budget_e)/2) exist iff every edge-set F has sum ell(F)<=Pr[path intersects F], by bipartite flow. This supplies the exact local condition for designing nonuniform quotient laws. No priority claim after initial search; prepare unified manuscript and checker, and probe beyond two blocks before claiming general progress.










Mixed repair defeats the single-visit obstruction. With 2m ports per block (m>=4), suppose a quotient Hamilton law has A marginals <=1/m and every local unordered pair mass <=1/m^2. Mix 2/3 single visits and 1/3 doubling a quotient Hamilton path obtained by deleting one edge, retaining full block cycles. A marginals <=4/(3m). For visits use shortest path and uniform B deletion if m even. For odd m choose fewer B on ties, delete uniform M with probability 1/m and B otherwise (forced if sole color). Whole-pair counting gives path probability <=1/2 except M at odd m <=1/2+1/(2m^2). Single-visit increments M<=1/2 and B<=1/2-2/m meet 4/3 after mixture, at a=1/m. Counts checked m=4..80. Covers m-fold cycles and complete multigraphs of even degree >=8, arbitrary port order, including prior m=48 obstruction. m=3 cyclic covered via finite local flows. Next seek bounded-turn laws for non-Hamilton quotients.




Public Draft #519 head a27ef18b adds complete-quotient repeated-order theorem and 32-city obstruction/17-state repair; standard PASS, 8 standard claims and 3 old heavy deferrals. Automated comparison complete, direct classical carrier and half-integer references in manuscript. Broader results not yet in PR. New nonsymmetric theorem: any 3-edge-connected cubic base quotient with every cut separating cycles of size >=8, expanded to t copies (even t>=4, arbitrary order), admits the a=2/(3t) bound. Edmonds gives a uniform-marginal perfect matching, its 2-factor complementary turns uniform locally. The component quotient has mincut>=8, admitting tree marginals<=1/4; doubled tree plus 2-factor gives each base edge <=5/6. Mix 8/9 of this with 1/9 of whole quotient doubled tree (edge cap 4/3), giving 8/9 per base edge and local pair mass <=2/(3m^2), m=3t/2. Apply mixed deletion bounds. No symmetry needed. Also edge/turn-transitive k>=4 with c<=n/6+1 2-factor components follows by doubled quotient tree and uniform turns (even k and girth>=6 suffices). Need package expanded results, then seek low cyclic-cut repairs adapting extra visits to specific defective blocks.





Sufficient 4-cut gluing for cubic matching-plus-forest law. Split cut ports into the same two pairs on both sides; close each side with two cubic cap vertices joined by a cap edge. Require same marginal law of which cut ports are matched (none, or one in each paired group) and cap-incident edges excluded from contracted trees. When two cut edges are matched, remaining two fuse the root cycles. When zero, each side's internal paths specify one of three pairings. The only splitting danger is both sides having the same noncap pairing (all 9 pairing combinations checked). Couple conditioned on zero to avoid it: necessary/sufficient each noncap p has Pr_left(p)+Pr_right(p)<=1. Then each local factor cycle maps intact to a global factor cycle, at least one merged cycle is shared, and the union of trees connects; trim cycles. Internal marginal forest budgets preserved, cut edges never forest. An independent single-group port-exchange symmetry on each capped atom can enforce uniform 2x2 matching table and equal noncap pair probabilities by averaging; still need cap avoidance and a local forest law. This is a sufficient interface, not closure for every 4-cut. Next seek explicit broader families of capped atoms and package prior quotient theorems.


Mixed-block-visits package staged on a27ef18b: English analytic proof, independent standard-library verifier for local portal counts and rational cubic arithmetic, Petersen example and 48-obstruction dual, manifest positive/negative gate. Independent direct checks pass and full standard replay started. This package includes symmetry-free cyclic-8, nearby low-lambda endpoint and sufficient 3-cut gluing, not the conditional 4-cut rule. Next target cyclic-6 lower endpoint: Christofides on the contracted factor quotient could give connecting-edge marginals 1/2 (rather than double-tree 2/3) and exactly the desired base A budget. But a quotient connection used an odd number of times creates additional odd terminals on the original factor cycles; it cannot be substituted for the doubled trees without a new parity repair. Extra deletions cannot be rescued by a bridge-only connector forest. Seek a cycle-aware interface that pays the new parity without exceeding physical A/M/B budgets.


Explicit law dependence on a cyclic-4 cubic base. For the prism C_(2b) x K2, b>=3, the ordinary uniform three color-matching law has factor cycle counts 2,b,b, so expected contraction-tree size (2b-1)/3 > |V|/8, violating the all-edge unconditional forest budget despite exact perfect-matching marginals 1/3. A different uniform-marginal law has Hamilton complements only: (I) choose an adjacent column pair uniformly, traverse both complete rim paths via the two vertical edges at their ends; (II) take all vertical edges and alternate rim edges on top/bottom around the prism using a fair phase. Mix I with b/[3(b-1)], II otherwise. Complement vertical marginals are (b-1)/b and 0 respectively, rim marginals 1/(2b) and 1/2. Exact connectivity and 1/3 checked for b=3..22. This removes all connector costs on the prism and passes the low endpoint construction; not a novelty claim about prism Hamilton cycles. For general cyclic-4 quotients, the matching law rather than solely its marginals must be optimized. Related base 5/4 unweighted TSP results (Wigal--Yoo--Yu) do not supply this marginal law. Staged mixed-visit package gate in progress, no changes to staged files this round.


Higher-degree quotient theorem: any k-regular k-edge-colorable base graph (k>=4) with cyclic connectivity >=6(k-2), t-fold A expansion d=kt even >=8, arbitrary port order. Uniform pair of perfect matching colors gives each base edge factor marginal 2/k and each local turn uniform. Cycle quotient tree marginals <=2/lambda by cuts, so connecting by doubling gives total base A <=2/k+(1-2/k)*4/lambda<=8/(3k). Physical turn probability <=2/(3m^2), m=d/2, allowing mixed-repair local increments without any second mode. At a=2/d. Explicit example: point-line incidence of PG(2,q), prime powers q>=3. Cyclic cut small side s=6,7 has internal edges <=s by girth; s>=8 spectral bound (q+1-sqrt(q))*s*(1-s/n) >=6(q-1), n=2(q^2+q+1). Cuts with forest side >=degree. The bound is attained by a 6-cycle. Direct analytic proof, no priority assertion.

Carrier embedding independent of that theorem: every connected loopless Eulerian quotient is realizable by port matchings with both M+A and A+B Hamilton and M+B exactly the prescribed block cycles. Use Euler circuit transitions to define M, cyclic local B to start, and switch two B-edges from different A+B circuits in a common block. One crossed pairing preserves the local M+B cycle; both merge the global circuits. Replayed on 100 integer Eulerian multigraphs. For d-regular d-edge-connected quotients this construction yields feasible a throughout [2/d,1], and therefore embeds PG examples as actual non-half-integral fundamental points. Check Kotzig/compatible-transition prior art before making scope/novelty claims. Mixed-visit package remains unchanged in standard replay.
