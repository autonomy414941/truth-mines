Status: open

# Hadwiger–Nelson problem in the plane

[Draft PR #518](https://github.com/tomato414941/truth-mines/pull/518) gives an exact six-colouring of M2's 105 direction pairs, not a planar colouring. The exact extension by 38 of the 42 extra direction pairs does not certify full M3.

The cyclic two-lane planar upper-bound model fails even when every lane in every column is independently assigned its own period and unequal row heights. Scope: each period has one row for each of the lane's three colours, row heights in [m,1), p>sqrt(1+lambda^2), g(v)=sqrt(1-v^2)+lambda*v positive for within-row shifts, and 24 abs(lambda)<m. Same-palette adjacent periods are forced equal by a forbidden interval and a greatest-common-divisor argument. The two different palettes' periods are then forced equal by a boundary-density or two-sided budget argument. The previously proved equal-length reduction and concavity obstruction apply.

This is not a chromatic lower bound for arbitrary plane colourings. Neither varying phases, row heights, nor periods rescues this specific model. Prioritize a distinct palette structure or an exact finite graph route.

New exact-coordinate route: the complex cyclotomic field Q(zeta_21) reduces componentwise at its unique prime above 3 to the 729-vertex unit-quadrance graph D27 over F27. A six-colouring of D27 would exclude seven-chromatic witnesses in the whole cyclotomic field, not the entire plane; D27 lower bounds do not transfer backward. Exact RREF enumeration of all 33,880 rank-three row spaces found 20,216 noncollapsing quotients, each with 27 vertices and independence number 3 (20,006 cases) or 4 (210 cases), so no rank-at-most-three linear compression gives six colours. Direct tabu six-colouring left 99 edges monochromatic, not a proof. Next explore nonlinear residue colourings or higher local-precision lifts.


Local lift follow-up: modulo pi^2 the residue graph D27 is an induced coefficient-field subgraph, so the colouring number is unchanged. Modulo pi^3 not even a graph homomorphism D27-to-lift exists: residue endomorphisms are automorphisms, and a putative section fails the norm-one conditions around a residue triangle. Independently, exact enumeration of all 11,011 rank-four row spaces found 9,408 noncollapsing 81-vertex quotients, none with a 14-vertex independent set; rank-four linear compression therefore also fails at six colours. This leaves full D27 and the first mixed-characteristic lift colourability open. No residue lower bound is asserted for the real plane.


Mixed-characteristic search refinement: for any additive quotient of the pi^3 graph retaining a-dimensional image of the high digits 3R, a copy up to homomorphism of D27 survives after deleting at most (3^a-1)/2 antipodal direction pairs. With one high digit, there is an explicit quotient that retains all residue and first digits but receives no homomorphism from all D27; it has 3^13 vertices and its potential six-colourability is unknown. Thus one residual direction deletion is a necessary test for this smallest high-digit strategy. This is a criterion for an upper-bound route over actual cyclotomic coordinates, not a planar lower bound.


One-direction deletion check: for D27 with the pair +-1 removed, all 11,011 rank-four row spaces were tested; 9,516 admissible 81-vertex quotients each have independence number at most 13, so none of these quotients is six-colourable. The full 729-vertex deleted graph has a verified 121-point independent set; 122 would be needed in any six-colouring, but the 121 lower bound does not establish an upper bound. The best direct six-colour heuristic had 81 monochromatic edges, not an infeasibility certificate. An exact global 122-independent-set exclusion or a checked six-colouring is the next decisive test for the one-high-digit route.


Direct weak-six route: OpenAI family 158 transfers arbitrary colourability to weak measurable colourability for every finite number of colours. Its binary-center argument bounds six-colour palettes by three, not two. A local model demonstrates why complementary three-colour circles cannot simply replace binary centers. A new quantitative exclusion rules out triple-label sets B on the direction circle when an alternating three-sector set B0={sin(3theta)>0}, up to rotation, has |B0 minus B| <= 1/2000 radians. A checked robust Moser spindle lies in the corresponding sums of two unit directions; one common tiny translation absorbs the allowed omission. This is relevant directly to weak six-colourings, but extracting such a near-sector triple from an arbitrary weak six-colouring is unproved. The full question remains open.


Rapidly repeating triple palettes: the same exact planar spindle obstructs B_m={sin(3m theta)>0}, up to rotation, for all sufficiently large integers m, and for all odd m from 1 through 201 by explicit integer interval certificates. No effective asymptotic cutoff was computed, so this is not a proof for every odd m. More generally a fixed positive-measure prototype C repeated at increasing frequency is eventually obstructed, with uniformity for L1-precompact prototype families of measure bounded below. Arbitrarily variable measurable R-alternating sets and forcing any rapid-repeat pattern from weak six-colourability remain open. The exact cyclotomic route is logically separate.


Saturation-specific bridge: if B alternates under 60 degrees and has angular measure pi, B intersects any irrational-angle translate in positive measure. For rational shift 2pi*p/q in lowest terms, overlaps are at least pi/q when q is odd and 2pi/q when q is divisible by four. A transverse exact four-chromatic graph on the two selected unit circles at a qualifying separation would therefore rule out saturated B. No such graph was found in the finite exploratory closures. Rational-angle grids of center sums alone cannot supply it, by Davidson's rational-direction theorem plus Kronecker for cyclotomic integers. The Moser spindle itself needs at least five selected centers on a single unit circle when those centers are pairwise unit-independent; an exact five-center construction exists. This identifies the need for another finite witness or a way to force a genuine five-center pattern in arbitrary saturated B.


Near-saturation reformulation. An alternating triple-palette set B of angular measure pi has its two-summand region D_B covered at exactly 3/4 under every rotationally invariant measure whose radial law is invariant under r -> sqrt(4-r^2); this includes normalized area on the radius-two disk. A positively weighted, exact embedded unit graph in this disk with such a radial profile and maximum independent weight <1/4 of total (or a rigid-motion mixture with this aggregate profile) would exclude all saturated B. The Dúcz–Varga unrestricted fractional bound >4 does not give this radius-constrained symmetric certificate; no certificate is known here. In the other direction, near-saturation forces two equilateral triples of unit-circle centers at many exact separations, but a four-chromatic witness on their six bare circles was not found. Next prioritize the symmetric weighted witness or an independent geometric mechanism over simply enlarging numerical circle closures.


Saturation, stronger finite certificate: under the exact antipodal alternation, each 4-point orbit of T(z)=i*z*sqrt(4-|z|^2)/|z|, 0<|z|<2, has exactly one missing point in D_B. An exact non-three-colourability certificate after every such deletion, especially respecting shared angular parity, would exclude saturation without a fractional-weight bound. Moser-lattice templates of 360 and 824 vertices pass this stronger model (explicit checked feasible assignments); 1532 vertices were undecided after a bounded MILP run. The natural three-shell template radii 1,sqrt(2),sqrt(3) is always colourable under the saturation rule by an exact angle-parity construction. The recent G27/G29 uniform radial-weight idea also fails the second-moment balance, even allowing arbitrary rigid-motion mixtures inside radius 2. Next design a genuinely new shell/angular relation or apply a certifying SAT solver to expanded T-orbit constraints rather than treating near-colourings as infeasible.


Direct weak-six progress: a saturated triple-palette angular set at x forbids positive-measure occurrence of its complementary triple-palette at every center y with |x-y|<=1. This also holds with saturation deficit eps satisfying 2eps<2acos(1/4)-pi/3. Along almost every selected unit neighbor y=x+e0, the complementary three labels nevertheless meet every palette by the transfer trace; hence each such palette has only one or two complementary labels. At four explicit angular directions of these y, the complementary singleton state has angular density one. The remaining obstacle is to propagate these local constraints across the entire direction circle or across nearby centers to a contradiction; no arbitrary six-colour lower bound follows yet.


Saturated-center rigidity update: if the same triple A fills an alternating half-circle B at x, then P_x is a singleton from A-complement almost everywhere on the other half, not a complementary pair. Saturated centers of the same triple are isolated at each such center, with a local linear angular-deficit bound for nearby centers (nonuniform in B; no claim of local finiteness). For almost every selected unit neighbor y, the complementary singleton state holds almost everywhere on three open angular arcs, about the inward direction and the two directions f where |y+f-x|=1. These are necessary conditions, not a global impossibility. The next obstacle is to force incompatible singleton assignments across these arcs or move from saturation to a condition present in every weak six-colouring.


Saturated centers are locally finite, not merely isolated. For any convergent sequence of distinct centers of one fixed saturated triple, the angular half-set indicators have a weak-star limit. Pairwise palette transport and the uniform inverse-Jacobian estimate force its distributional derivative to vanish. A constant half-density limit would make the corresponding two-summand regions converge weak-star to 3/4 on the limiting radius-two disk. Since all these regions lie a.e. in the same complementary palette, that palette must fill the disk a.e., contradicting saturation on the approximating unit circles. This removes accumulation for saturated centers only; the general cycle-extraction reduction to these centers remains open.


Quantitative near-saturation: in a fixed weak colouring and compact region, two sufficiently close distinct centers for the same triple have sum of angular deficits at least c times their separation for some c>0. Otherwise pairwise transfer, the uniform inverse Jacobian expansion, and approximate 120-degree invariance give a constant weak-star half-set limit, contradicting the complementary-region tensor argument above. Consequently the centers of deficit <= epsilon admit a uniformly bounded number of cover disks with total radii O(epsilon). This provides small-hole control if cyclic cores can be reduced to near-saturated centers. That reduction is not established.


Connection to cycle extraction: in a weak six-colouring the centers whose transition graph contains K5 are locally finite. For a fixed such clique let X be the remaining label. The avoiding trace for each clique edge excludes palettes contained in that edge, so palettes without X must be triples (the palette size cap is three). Two complementary triples on positive angular sets are impossible by transverse circle-sum transport, hence neighboring sixty-degree directions cannot both omit X. They cannot both contain X either. Thus the support of the single fixed label X is saturated. The local-finiteness argument for a fixed saturated triple applies verbatim to any fixed single label: cross-palette transport supplies the same exclusion, and the tensor limit forces that label absent in a disk, contradicting its trace. A finite union over the outside labels completes the claim. Cyclic transition graphs without K5 are not covered.


Approximate K5 criterion. For a fixed label X, let F_x be the angular set where the palette omits X and has size at most two. A sixty-degree adjacent pair of directions both omitting X must hit F_x, since two disjoint three-label palettes are complementary and cannot both occur with positive measure by circle-sum transfer. Thus the deficit of the support of X from half-circle saturation is at most |F_x|: its two adjacent supports are disjoint and the uncovered gap has measure twice the deficit. The quantitative near-saturation argument applies unchanged to any fixed label, so centers with |F_x| <= epsilon can be covered locally by a bounded number of disks with total radii O(epsilon). This handles approximate, not only exact, clique-type cores; a bound of this form for general cyclic centers is not proved.


The centers whose transition graph has complement of matching number at most one are locally finite. Stars in the complement give the earlier K5 argument. The other case has missing edges contained in a fixed triangle C. Nontriple palettes are C-pairs, and alternate with triples; each adjacent triple contains at least two labels in A=C-complement. At any purported accumulation, the pair half-set tends weak-star to 1/2 by cross-center transport (C-pairs intersect) and the prior distribution argument. The weak limits of palette memberships therefore have at least two positive labels in each of A and C almost everywhere: each restricted per-label limit is <=1/2 and the sum is >=1 in either group. Complements of these positive support states consist of a cross-pair or a singleton (empty is impossible by transfer). They are pairwise intersecting by the circle-sum tensor argument, hence share one vertex since they form a bipartite star. The other labels in that vertex's group are in the limiting support a.e. and so absent spatially in the limiting radius-two disk. This contradicts their occurrence in nearby traces. Missing disjoint pairs remain unhandled.


Minimal disjoint-nonedge case. If the only two nonedges of the transition graph are disjoint pairs U,V, the angular states are U-pair, V-pair, and triple T. Every T has two neighboring pair states of the same type (otherwise it would avoid four labels), and contains a label from the remaining pair W. Each of the three states occupies at most a half-circle. If any one has angular measure <= epsilon, some fixed U or V pair has angular support at least pi-epsilon; the near-saturation covering argument applies to that fixed pair without changes. Thus these almost two-state cores admit bounded numbers of disks with total radii O(epsilon), but a genuine three-state core is still unhandled. Enumeration of six-position words just using these necessary adjacency rules admits all three states, with one T (12 ordered words) or two T (18 ordered words), so these restrictions alone cannot eliminate that case.



For a fixed K_{2,2,2} closed transition locus, three angular pair states are L1-continuous and uniformly positive on compact subsets; spatial accumulation is not yet ruled out.















































































































































































