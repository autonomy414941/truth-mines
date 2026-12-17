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



















Pointwise equality with general metric domination on the symmetric one-active-seam embedding: for P=x/2,Q=I any ring law collapses to x; conversely randomly orient each Euler walk from a rho-law on x to split expected arc loads in half, then use each expanded city rail/identity path once if N=deg/2 is odd and twice if even. This preserves connectedness/parity, and E[rail]=1+Pr(even N)<=E[N]<=rho since N>=1. Therefore symmetric embedding has no stronger requirement than general TSP; width is genuinely essential. Nonsymmetric orientation budgets remain an interesting local question.







































Analytic family from the deletion/doubling route. If every M+B cycle has length even d>=4 and a quotient Hamilton law gives uniform unordered port pairs at each cycle, take a=2/d, shortest repair path with tied paths equally mixed, and delete a uniform B edge on that path (if no B, delete its sole M edge). Expected path length mu=d^2/(4(d-1)); extra M/B per-edge loads are (mu-4/(d-1))/d and (mu-4+4/(d-1))/d, bounded by 1/3 and 1/3-8/(3d). Verified exact rational inequalities d=4..128. Concrete infinite class: M+B has just two equal d-cycles and A entirely joins them; draw two distinct A edges uniformly. If M+A Hamilton, interpolate the repair law and this Hamilton to cover the whole feasible interval a=[2/d,1]. More generally, with a fixed path distribution, deletions meeting lower bounds ell_e=max(0,(1+Pr[e is on path]-budget_e)/2) exist iff every edge-set F has sum ell(F)<=Pr[path intersects F], by bipartite flow. This supplies the exact local condition for designing nonuniform quotient laws. No priority claim after initial search; prepare unified manuscript and checker, and probe beyond two blocks before claiming general progress.










Mixed repair defeats the single-visit obstruction. With 2m ports per block (m>=4), suppose a quotient Hamilton law has A marginals <=1/m and every local unordered pair mass <=1/m^2. Mix 2/3 single visits and 1/3 doubling a quotient Hamilton path obtained by deleting one edge, retaining full block cycles. A marginals <=4/(3m). For visits use shortest path and uniform B deletion if m even. For odd m choose fewer B on ties, delete uniform M with probability 1/m and B otherwise (forced if sole color). Whole-pair counting gives path probability <=1/2 except M at odd m <=1/2+1/(2m^2). Single-visit increments M<=1/2 and B<=1/2-2/m meet 4/3 after mixture, at a=1/m. Counts checked m=4..80. Covers m-fold cycles and complete multigraphs of even degree >=8, arbitrary port order, including prior m=48 obstruction. m=3 cyclic covered via finite local flows. Next seek bounded-turn laws for non-Hamilton quotients.
















Carrier embedding independent of that theorem: every connected loopless Eulerian quotient is realizable by port matchings with both M+A and A+B Hamilton and M+B exactly the prescribed block cycles. Use Euler circuit transitions to define M, cyclic local B to start, and switch two B-edges from different A+B circuits in a common block. One crossed pairing preserves the local M+B cycle; both merge the global circuits. Replayed on 100 integer Eulerian multigraphs. For d-regular d-edge-connected quotients this construction yields feasible a throughout [2/d,1], and therefore embeds PG examples as actual non-half-integral fundamental points. Check Kotzig/compatible-transition prior art before making scope/novelty claims. Mixed-visit package remains unchanged in standard replay.








Explicit infinite low cyclic connectivity quotient family via 4-cut. Mobius-Kantor G(8,3) has spokes color0 and alternating colors1/2 on each rim (edge starting at even index color1). Spokes at indices 0,2,4,6 are an induced matching. Glue atoms along any degree<=4 tree, removing a separate such cap spoke per adjacency and matching port colors, outer-to-outer and inner-to-inner. Uniform choose matching color. Complements of 1/2 are Hamilton in each atom and merge along the tree; complement of 0 stays two cycles (outer circuits merged with outer, inner with inner). In color0 only, connect them with uniform one of the remaining 6b+2 spokes, giving unconditional forest marginal 1/[3(6b+2)]. Order is 12b+4. Each cap join preserves triangle-free cubic cyclic-4: subset partial on both sides has at least two internal crossing edges per side (restoring the two caps costs <=2, and a single old vertex meets <=1 cap because triangle-free); a one-side partial cut reduces to an original cut with both caps on the same side. Atom checks all cuts and 33 matchings: mincut3, cyclic cut6, nontrivial factor quotients 6 or 8 parallel edges; direct combined construction replay b=1,2,3,8,17,40. Thus feasible endpoint a=2/(3t) and 4/3 via prior lifting criterion for explicit arbitrarily many 4-cuts. No general closure claim; explore pair-compatible caps without a fixed common coloring.






Public Draft #519 head f7ebc21b: corrected mixed visits, arbitrary ports in uniform thick cyclic/complete quotients, cyclic-8 cubic theorem/nearby low-connectivity range, m=48 obstruction and remedy, cap-avoiding/protected 3-sum. Standard PASS 9 claims; 3 earlier heavy deferrals. The earlier pre-correction gluing text was never published.

Unequal alternating analogous mixed law (2/3 single visit, 1/3 doubled path) with independent uniform ports and fair shortest paths becomes locally feasible for all port orders by conditional deletion in eight tested pairs: (4,6),(4,8),(5,7),(5,9),(6,8),(6,10),(6,12),(7,9). Exhaustive exact flow checked 44514 labelings, enough for any even block count at these multiplicities. Contiguous groups already defeat this fixed law for (2,4),(3,5),(3,7),(3,9),(4,10),(4,12). This is a failure of a particular independent law, not of four-thirds. Next derive a correlated law or sharper boundary statistic for these failures. None of the unequal-thickness result is in the current PR.





Aligned unequal ladder expanded: thin r in {3,5,7,9,11,13}, any odd s>r, any #superblocks>=2. Thin ports 0..r-1, thick aligned, left/right M/B phases opposite, thin R_j to next L_(j+1 mod r). M+A has one main snake cycle plus (r-3)/2 four-cycles per thin interface; the B quotient is a bouquet of doubled cycles. Thus a=1/r is feasible, with upper feasible endpoint 1/2 if r>=5 or 1 if r=3. No A+B Hamilton assertion. Exact table at base s=r+2, respectively 11,17,24,22,23,29 periodic states of denominator 1e8 (stored privately), with extension gap k=4,6,7,10,12,14 respectively. All ordinary rows use both gap edges positively; their ordinary loads within B budget, plus heavy snake probability within M, with snake alone within A. Insert an even number of thick ports at gap, subdivide ordinary edge multiplicities and extend snake through new columns. This proves all odd s, not sample extrapolation. Exact base checks at 2,3,7 copies for every state and all loads/extension bounds. r=3,5,7,9 use positive snake mass, 11/13 do not. Arbitrary port orders and general r not resolved. Next package exact tables and mathematical extension; main PR remains f7ebc21b.




Thin-mode rigidity for contiguous odd r ports, irrespective of thick repair. All thin-copy counts b_i have common parity; odd probability alpha satisfies alpha>=2/3-2/[3(q-2)] for q>2 superblocks by total thin budget. Nested intervals trim j ports each end, boundary sum >=2+1_{inside thin count odd}-2*1_{boundary omitted}; budget 8/3-4/(3r); odd probability >=alpha-8j/(3r). Thin-rim omitted edge count Z<=1+floor(b_i/2) (between omissions each interior fragment needs two thin copies). Hence E Z<=5/3-alpha/2. Summing k disjoint boundaries gives k(alpha-2/3+4/(3r))-4k(k-1)/(3r)<=10/3-alpha. Thus alpha approaches 2/3 for r,q large, excess thin visits above parity-mode minima are o(q). Always-one-thin fails for odd r>=81; always-odd even with larger counts fails r>=97. Next build thick local repair under the necessary thin modes. Unequal batch staged, static and direct checks pass, standard running; old common-snake barrier superseded by this stronger one.


Analytic unbounded-r aligned ladder, identity thin wiring. For every odd r>=3 and s=(2h+1)r (h>=1), align thick ports and set thin R_j -> next L_j. At weight 2/3 choose uniform shift j<r: thin j and thick r+j,2r+j,...,s+j. At either rim these split it into intervals of exactly r edges. Use alternating odd/even intervals, opposite left/right, with fair phase. Odd intervals single, even intervals remove a uniform B edge and double the other edges. Odd paths and selected thick copies form a snake between the two thin ports; every remaining fragment attaches. For a fixed B edge its offset in the length-r interval is uniform over all r shifts, so conditional even deletion probability is [(r+1)/2]/[r*(r+1)/2]+[(r-1)/2]/[r*(r-1)/2]=2/r. Thus conditional M/B are <=1.5 and 1.5-2/r; each physical A marginal 1/r. In remaining 1/3 mode double a thin spanning path and one uniformly chosen thick edge per pair, keep full rims. This gives 4/3 at a=1/r with no forced common thick edge, meeting the asymptotically necessary thin parity mix. M+A and A+B both Hamilton: on left even ports the alternating composition moves by minus/plus two, with superblock drift -1 per port lap. Therefore actual fundamental carrier and all a in [1/r,1] by interpolation. Exact direct replay 18 r,h parameter pairs, all shifts and phases. Arbitrary s/r remains open; next investigate nonuniform spacings using local deletion-flow rather than equal interval counting. Staged earlier unequal-ladder table package remains unchanged in standard gate.


Analytic unbounded-width aligned ladder, identity thin wiring R_j->next L_j. Odd r>=3, s=(2h+1)r: odd mode weight 2/3, uniform j<r, thick ports r+j,2r+j,...,s+j. Opposite fair alternating rim parity, odd intervals single, each even interval remove a uniform B then double rest. Odd intervals/copies form a connected snake, other fragments attach; uniform offsets give conditional even B deletion 2/r. Even mode double one uniform thick edge per pair and thin spanning path, full rims. Both M+A and A+B Hamilton (even port indices step by two, block drift -1 per port lap); interpolate for full a in [1/r,1]. Exact replay 18 r,h pairs all phases and shifts.
Broader odd r>=5,s>=2r+1: split s-r into even count g of odd gaps 3..r with adjacent pair sums >=r, using near-half gaps and short explicit exceptions. Vary spacing by those gaps. Each thick edge has c<=2 breakpoints in an r-window; even-mode cap (2-c)/r sums >=1. Each fixed B edge scans r offsets: a full segment contributes 2 to deletion mass, or partial suffix/prefix dominate the length-r benchmark and sum >=2. Exact gap arithmetic 10976 cases. Arbitrary small s-r and arbitrary wiring remain open. Staged earlier unequal table package unchanged.


Public Draft #519 head 0ec57900 adds six unequal aligned point laws with integer certificates/extension and visit lower bound. Static/standard PASS, 10 standard and 3 previous heavy deferrals. Later identity-wiring result is separate. Near contrast s<2r under identity wiring: conditional odd mode shifted thick offsets {r}, {s}, {r,b,s} with even b between r and s, weights (1-theta)/2,(1-theta)/2,theta, theta=min((s-r)/r,1/2). The cap theta<=1/2 is necessary for overlaps: pair probability1/r times expected local count <=2/r; sum residual even capacities >=1 since theta<=(s-r)/r. Conditional deletion maxflow rather than uniform B deletion. Independently integer-audited r=3..37 odd and every odd r<s<2r: 169/171 pairs pass for some b. Exceptions (3,5),(5,9); earlier 231-pair deletion-only pass used theta=(s-r)/r but missed physical cap when theta>1/2, not a valid four-thirds result. Hall can be checked just on contiguous B-edge runs by complement since each deletion-event support is an interval; next prove closed condition or address exceptions using even-mode repair.
