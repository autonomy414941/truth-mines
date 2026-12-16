# Minimum binary affine partition is NP-complete

Given a point list S in F_2^n or the complete truth table of its indicator, minimize the number of disjoint nonempty affine flats with union exactly S. The decision problem is NP-complete for both encodings. The optimization problem is APX-hard, and APX-complete on the restriction where S contains no 3-dimensional affine flat (more strongly, hardness holds for instances in which each point is in at most two affine planes). These are worst-case reductions, not claims about general circuit lower bounds.

Source: maximum independent set in simple graphs of maximum degree three, APX-complete by Alimonti–Kann, https://doi.org/10.1016/S0304-3975(98)00158-3. For an input graph G, remove its c isolated K4 components and denote the remaining graph by H. Then alpha(G) = c + alpha(H). Construct the points from H only, so the equality below uses alpha(H). For decision threshold k in G, targets k <= c and k > c + |V(H)| can be decided directly and sent to fixed yes/no instances; otherwise the partition threshold is ceil(M/2) - (k-c). Fixed yes and no examples use a singleton with thresholds 1 and 0, respectively. For optimization, adjoin one chosen vertex per removed component to the recovered independent set. This preserves the additive error, including when H is empty (use the empty support).

Assign a coordinate to each edge, plus 3-deg(v) private coordinates for each vertex v. Let its support E_v be its incident edge coordinates and private coordinates, a triple. Let S consist of every coordinate unit point e_i and each point t_v=sum_(i in E_v) e_i. Coordinates belong to at most two triples; distinct triples intersect in exactly one coordinate for adjacent vertices and zero otherwise. Put P_v={t_v} union {e_i:i in E_v}.

Four distinct points form an affine plane precisely when their XOR is zero. A quartet of units cannot, and a quartet with one t_v is zero precisely for P_v. Two triples share at most one coordinate, so their XOR has weight at least four and cannot cancel two units. For three triples their sum has weight at least 9-2*3=3, since cancellation occurs only at an edge between a pair of chosen vertices, and cannot cancel a single unit. A collection of four triples has zero sum only if no selected vertex has a private coordinate and no edge crosses the selected vertices' cut. In a simple subcubic graph these four selected saturated vertices must form a K4 component, which was excluded. Thus all planes are the P_v. A hypothetical affine 3-flat partitions into two parallel planes, so has exactly two triple points. But a plane in the 3-flat through both points would have two triple points, contradiction. Any higher-dimensional flat contains a 3-flat.

Planes P_v and P_w intersect exactly when v,w are adjacent. Consequently a disjoint packing of p planes corresponds to an independent set of size p. Every distinct pair of points is a line, so the remaining M-4p points (M=|S|) can be partitioned into pairs and at most one singleton. Conversely a partition with p planes cannot use fewer than this many residual parts. The exact optimum is ceil(M/2)-alpha(H). In any feasible solution the independent-set error is at most the partition's additive error. Since M <= 4|V(H)| and |V(H)| <= 4 alpha(H) by the maximum-degree greedy bound, the partition optimum is at most 2|V(H)| - alpha(H) <= 7 alpha(H) <= 7 alpha(G). Thus the L-reduction constants are 7 and 1. For restricted instances with no flats bigger than a plane, pairing is a 2-approximation. NP membership in the list encoding follows by verifying a partition of the listed points into blocks: a nonempty block with one point translated to zero is a linear subspace iff its cardinality equals 2^rank of its translated vectors. The same certificate works on a truth table.

A sharp tractability boundary follows from the same packing identity. On an arbitrary input set with no 3-flat, enumerate its planes by checking all four-point subsets and build their intersection graph. Maximum independent set in that graph gives the optimum via the same pairing formula. If each plane intersects at most two other planes, the intersection graph consists of isolated vertices, paths and cycles, and the exact optimum can be found in polynomial time: a path on h vertices contributes ceil(h/2), a cycle contributes floor(h/2). The hardness construction has intersection degree at most three. Thus increasing this degree bound from two to three already suffices for NP-hardness; this parameter is the number of other planes meeting a plane, not the number of planes through a point.

Large girth does not yield tractability at degree three. For every fixed girth bound g, the NP/APX hardness still holds when the plane intersection graph has girth at least g. Before the affine encoding, replace each edge of a simple subcubic source graph by a path with 2t internal vertices, where t >= 1 and 3(2t+1) >= g. This is the even subdivision idea of [Poljak (1974)](https://dml.cz/handle/10338.dmlcz/105554). The subdivision remains subcubic, has no K4, and every cycle length is multiplied by 2t+1. Write H for the subdivided graph and m for the original edge count.

For an independent set I in H, let A be the original vertices in I. A replacement path contributes at most t internal vertices, or at most t-1 if both endpoints are in A. Thus |I| <= tm + |A| - e(A), where e(A) counts original edges with both ends in A. Deleting at most one endpoint per such edge gives an independent set J in the original graph with |J| >= |I| - tm. Conversely every independent original set extends by exactly t internal vertices per path. Hence alpha(H) = tm + alpha(G), and recovery never increases additive error. Since m <= 3|V(G)|/2 <= 6 alpha(G), the subdivision is an L-reduction with constants (1+6t, 1); composing with the affine encoding preserves APX-hardness for fixed g. This is a written corollary of the encoding and the subdivision lemma, not a separately formalized complexity theorem. In contrast, a bipartite plane intersection graph permits polynomial-time exact optimization by the matching/minimum-vertex-cover theorem.

To produce a polynomial-length full truth table, let D be the nonzero XORs of two or four distinct points of S. Choose a binary linear map L with kernel disjoint from D. A deterministic construction uses at most floor(log_2 |D|)+1 rows (zero if D is empty and there is at most one point). At each iteration choose a row whose dot product with at least half the current subset D' is 1. Such a row exists by uniform random averaging, and bitwise conditional expectation finds it in polynomial time: each still-unfixed dot product with a nonzero suffix is fair, otherwise fixed. Remove these vectors and repeat. The map preserves distinct points and the complete zero/nonzero four-XOR predicate. Hence its image has the same planes and no 3-flat (the latter argument uses only the distinguished points and plane incidences). The truth table in O(log M) dimensions has polynomial length, since |D|<=binom(M,2)+binom(M,4); constructing it preserves the threshold and approximation reduction.

The exact finite point-list minimization was asked in https://mathoverflow.net/questions/246840/finding-a-set-of-disjoint-affine-subspaces-such-that-their-union-is-equal-to-a-g ; its answer identifies the XOR-SAT interpretation but gives no hardness proof. Related DNF-of-parities size work (https://authors.library.caltech.edu/records/z7ha7-85c80) allows intersecting terms and studies bounds on representation size, not the minimum disjoint decomposition of an explicitly given point list. I did not find this reduction in those sources. No novelty or priority assertion.

Closer prior art: Hirahara, Oliveira and Santhanam, CCC 2018 Theorem 1, https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2018.5, already prove deterministic many-one NP-hardness for total truth-table minimization of OR–AND–MOD circuits measured by top fan-in, including m=2. Their model is unrestricted covering by affine flats (terms may overlap); they also discuss approximation in Appendix C and use a derandomized set-cover reduction. The present formula uses disjointness essentially and must not be represented as first hardness for affine covering or as a result about conventional MCSP. The two measures differ already on the seven points obtained from the single-edge graph: both four-point planes cover the set but intersect in one unit point, so the cover optimum is 2 and the partition optimum is 3. This separates the objective values; it is not a claim that every overlapping-cover reduction fails for partitions. The novelty candidate is disjoint minimum partition, with all allowed flats of dimension <=2 and each point in at most two planes, plus the explicit plane-intersection encoding; priority is not claimed.

### Why the published totalization does not transfer verbatim

[Hirahara–Oliveira–Santhanam, Section 3.2, Theorem 16 and Claim 17](https://drops.dagstuhl.de/storage/00lipics/lipics-vol102-ccc2018/LIPIcs.CCC.2018.5/LIPIcs.CCC.2018.5.pdf#page=14) totalize a partial function by putting a linear fiber above each unspecified input. The upper-bound proof can cover the fiber origin with both the fiber itself and a lifted partial term. This overlap is necessary for its stated bound on some inputs, even under the scattered-fiber prerequisite.

For d >= 2, take the partial input on the d-dimensional binary cube that is 1 on every nonzero point and unspecified at 0. Its minimum partial disjoint affine cover has one term: the whole cube. In the totalized support there is one vertical linear fiber of dimension r >= d, intersecting the horizontal copy of the d-cube only at the origin. There is no pairwise scatteredness condition to check with just one fiber, and we take a full-rank fiber. The cover optimum is 2: the two cubes cover it, and the cardinality 2^r + 2^d - 1 is not a power of two. The partition optimum is d+1. Indeed this cardinality has d+1 ones in binary. Every partition represents the cardinality as a sum of powers of two, and carrying never increases the number of summands. Conversely, take the whole vertical fiber and partition the punctured horizontal cube by the position of the first nonzero coordinate, yielding d affine pieces.

Thus replacing covers by partitions in Theorem 16's additive identity would predict 2 instead of d+1, an unbounded additive discrepancy. This refutes the replacement on the totalization theorem's full partial-input domain, not on every structured instance produced by Section 3.1, and does not rule out a new reduction or prove novelty. The original high-dimensional fibers also do not meet the dimension-two restriction of this result.

The same failure occurs on a concrete output of the paper's Section 3.1 encoding, not just arbitrary partial inputs. Take one legal set containing three universe elements and choose three linearly independent vectors for them; this is an admissible nice family in Definition 12 because one legal set contains the whole universe. There are three required positive points and five unspecified points in their binary span, and all inputs outside that span are zero. One partial affine term suffices. Totalize with five scattered fibers of size greater than six, as allowed by the stated parameters. A flat containing two points from one fiber must stay inside that fiber: their nonzero second-coordinate difference would otherwise also occur in another fiber by affine closure, contradicting scatteredness, or in a required positive slice that has only one point. Thus any partition into at most six pieces has one distinct fiber-contained piece per fiber by pigeonhole. Only one piece remains to contain all three required positives. This remaining piece meets a fiber in at most one point, so each designated fiber piece contains all but at most one point of its fiber. Since an affine piece has power-of-two size and a fiber has at least eight points, each designated piece must be the entire fiber. The remaining piece then has exactly three points, impossible. Five full fibers plus one line and one singleton show that the partition optimum is seven rather than six. This example lies in the image of the encoding, but it does not rule out a modified reduction or different threshold calibration.

The dependency-free verifier `check_examples.py` ran to exit code zero: 962 graphs, exhausting the labelled graphs through five vertices satisfying the degree and K4-component condition and supplementing them with fixed-seed examples on six to ten vertices. It independently enumerates all four-point planes before and after deterministic compression and checks the encoded plane intersection relation. For every valid labelled source graph through four vertices it also enumerates admissible blocks by translated XOR closure and computes the optimal cost by subset dynamic programming, independently of the plane-packing formula, before and after compression. It checks the optimum, not the solution-recovery algorithm. Explicit failures preserve every check under Python optimization. The optimized replay passed 962 graphs; these are finite examples separate from the Lean proof.

## Kernel-checked components

`Core.lean` proves the four-quadrant obstruction, the three-triple weight arithmetic, the exact residual pairing and approximation inequalities, and the separating-row compression lemmas. In particular it checks parity balance on a nonzero Boolean vector, double counting to find a row that separates at least half the active vectors, iterative separation by (t) rows if their count is less than (2^t), linearity, and separation of the images of any indicated pair. The module was checked with Lean 4.35.0, with no warnings and standard axioms only. This is partial formalization: the graph-to-point-set plane classification, the deterministic polynomial-time implementation and the full complexity reduction remain written arguments. The PR is still Draft.

`Incidence.lean` now checks the complete zero-XOR case analysis on an incidence table: the coordinate-by-coordinate parity and collision identity, unit/triple balancing, the exclusion of two and three triple points, the forced six intersections in the four-triple case, and the one-triple support identity. It also checks, on the edge/private coordinate type, that at most two distinct vertices use a coordinate and that shared coordinates of distinct vertices are exactly their edge. Its Lean 4.35.0 audit also passed with no warnings and standard axioms only. The structured incidence hypotheses are exact mathematical premises, but the construction of the full graph instance, transfer to the affine-subspace API, and computational hardness reduction are not packaged as a single formal theorem. The external NP/APX-hardness theorem for independent set remains an explicit cited dependency.

`Geometry.lean` then checks the finite-dimensional binary geometry directly: the equivalence of a zero four-point XOR and a nondegenerate affine square, and the incompatibility of an injective 3-flat frame with exactly one marked point on every contained plane. It constructs residual pair/singleton blocks from a point list and proves the exact optimum formula conditioned on a maximum admissible plane packing and its residual list. Admissibility of four-point blocks is explicit, rather than inferred from size. Its Lean 4.35.0 run passed without warnings and with standard axioms only.

`GraphBridge.lean` applies the geometric and incidence modules to actual vertex and unit vectors on an injective list of ordered edge/private coordinates. It checks injectivity of these point labels for weight-three vertices, construction of the designated planes, intersection iff the vertices are adjacent (both for labels and for geometric points), and that zero XOR among four distinct vertex vectors forces all six graph edges. It proves the packing/independence correspondence for designated planes. It does not yet package all mixed unit/vertex plane cases on this graph model or the complete computational complexity reduction. This bridge was checked with its imports compiled locally on Lean 4.35.0, without warnings and with standard axioms only.

`Mixed.lean` connects the incidence arguments to actual mixed vertex/unit quartets. For four distinct encoded labels ordered with vertices first, zero XOR is proved to occur only with one vertex label and exactly its three support-index unit labels (under weight three and absence of a four-clique). A separate list-permutation theorem shows that sorting by label type preserves XOR and distinctness. The module passed its local kernel audit with imports compiled, no warnings, and standard axioms only. The complete reduction, particularly the polynomial-time construction and its full complexity statement, is not yet a single checked theorem; this is still a Draft.

The same module now proves the order-independent classification, using a checked permutation to sort and returning a permutation of the unique vertex with its three supported coordinate labels. It applies this to the actual encoded support, proving exactly one vertex point per affine plane and excluding every 3-flat frame contained in that support. All new declarations passed the local kernel audit without warnings and with standard axioms only. The global optimum construction and complexity statements are still not packaged as one Lean theorem.

`Optimum.lean` verifies both directions at the point-list level. It extracts distinct independent owners from disjoint plane blocks, builds disjoint designated plane blocks from an independent list, supplies the residual point list, and pairs its elements. The theorem `graph_list_partition_threshold` states the exact threshold equivalence between labelled geometric partitions and independent vertex lists for the supplied graph coordinates. The imported modules separately verify the geometric square criterion, absence of three-flats, and injectivity of the encoding. The abstract coordinate family, weight-three and clique-free premises are explicit. The polynomial-time graph-coordinate and truth-table output procedure and the external NP/APX-hardness theorem are not formalized here. This module passed the local Lean kernel audit with no warnings and standard axioms only.

`Construction.lean` generates the coordinates from concrete duplicate-free, ordered edge and vertex lists. Lean verifies coordinate injectivity, degree padding to support size three, preservation of the original adjacency relation, and a linear coordinate-count bound. The theorem `concrete_decision_reduction` applies the earlier threshold equivalence to this constructed instance, with `K4` excluded in the input and the usual nontrivial target bound. The audit passed without warnings and with standard axioms. It is a formal mathematical reduction on these encodings, not a formal time-complexity theorem: deleting `K4` components, the gate-level/runtime account including truth-table generation, and the external NP/APX-hardness theorem remain outside the checked statement.

`TruthTable.lean` checks that the same compression row list preserves zero versus nonzero XOR for all pairs and quartets of input points (even allowing repeated choices), and verifies the exact indicator-table entry and length. With M input points the table length is at most 2(M²+M⁴). The checked result is a size and correctness statement; the deterministic polynomial-time row-selection implementation is still justified in the written reduction. The local kernel audit passed without warnings and with standard axioms only.

`Transfer.lean` proves that pair and quartet preservation transports whole partitions of singletons, lines, and planes in both directions. The inverse is only used on compressed support points, where pair preservation gives injectivity. The theorem `compression_preserves_cost` gives one polynomial-length indicator table whose compressed support admits a partition with at most k such blocks if and only if the original support does, simultaneously for all k. The local kernel audit passed without warnings and with only standard axioms. The condition excluding higher-dimensional flats after compression and the deterministic row-selection runtime are not combined with this theorem.

`CompressedGeometry.lean` closes the no-new-three-flat bridge. Pull back the mark on each compressed point using a preimage; the quartet test makes every compressed four-point plane pull back to four distinct original points of zero XOR, and therefore to exactly one marked point. The finite-dimensional three-frame theorem now excludes a 3-flat in the compressed support. The combined theorem `compressed_graph_no_three_frame` gives one compression that simultaneously preserves all small-flat partition thresholds, excludes three-frames, and has the polynomial indicator-table length bound. The local Lean kernel audit passed without warnings and with standard axioms only. Runtime and the external NP/APX-hardness source remain outside the formal statement.

`EndToEnd.lean` establishes the graph-to-table mathematical reduction as one theorem, `graph_to_boolean_table`. It transfers partitions between graph point labels and binary lists, then supplies one compressed support and exhaustive indicator table with polynomial length, threshold equivalence for each permitted independent-set target, and no injective three-flat frame. With the checked per-entry theorem in `TruthTable.lean`, the table is the exact indicator of that support. The theorem is not a formal complexity-class result: runtime for constructive row selection and the external source NP/APX theorem remain in the written argument. Local Lean checks finished with no warnings and standard axioms only. Draft status is unchanged.

`Greedy.lean` replaces existential row selection by an executable deterministic `fastTable`. The row procedure compares the two conditional expectations for each next bit, halves the surviving nonzero constraints at each row, and uses a logarithmic number of rows. The theorem `fast_graph_table` verifies the same threshold equivalence, polynomial table length, and absence of compressed three-frames for this specific executable output. In the explicit scan-charge model, at most 4 M d(d+1) charge units suffice for row selection (M nonzero constraints, width d). This is not a Lean evaluator/time-complexity theorem; counting candidate generation, output, integer operations, and the source NP/APX theorem is still the written computational account. The local kernel audit passed with standard axioms and no warnings.

## A cubic table-size refinement for the sparse incidence encoding

The general Lean compression has a quartic output bound. For these graph instances there is a simpler specialized deterministic construction with cubic output length. Each input coordinate appears in at most three points: its unit vector, and at most the two endpoint vertex vectors (only one for a private coordinate). Order all input coordinates. Enumerate every nonzero sum of two or four **distinct** input points, and assign it to the bucket of its last nonzero coordinate. For a fixed coordinate, each sum in its bucket has some input point containing that coordinate. The number of such pairs and quartets is at most `K = 3[(M-1) + binom(M-1,3)]`, where M is the number of input points. The bound can overcount and is still valid after deduplication.

Assign the images of basis vectors in ascending order in a binary group of size the least power of two strictly larger than K. At each coordinate each sum in its bucket has exactly one forbidden value for the new basis image, namely the XOR of its already assigned basis images. Testing the first K+1 values, or only the first B+1 for B actual forbidden values, chooses a legal value deterministically. No later assignment changes sums in a completed bucket. Point injectivity and four-point plane preservation follow as before, including the argument excluding newly created higher flats. The output table length is at most `2(K+1) = O(M³)`; enumerating the quartets and computing all forbidden values has polynomial cost in the explicit input length. This is the sharper constant of the written distinct-subset variant; the ordered-tuple Lean variant below gives the same cubic exponent.

A separate dependency-free implementation `check_sparse_compression.py` replayed the 962 finite graphs with the new construction and exhaustively compared the quartet relation before and after compression. It passed under Python optimization too because its checks do not use removable assertions. The computation is a finite example check, not the proof of the bound.

Related models: [Bamberg, Filmus, Ihringer and Kurz](https://arxiv.org/abs/2211.16561) study partitions of the entire affine space with geometric constraints; [Gavinsky et al.](https://arxiv.org/abs/2401.11274) study unambiguous parity-query complexity. They do not address the explicit-input optimization classified here. The closest minimization theorem remains the overlap-allowed result of Hirahara, Oliveira and Santhanam.

`Sparse.lean` now kernel-checks the specialized allocator and its cubic incidence bound. At every coordinate the executable allocator finds a palette value not prohibited by its local bucket, and later assignments preserve all previously processed constraints. For an ordered enumeration of pairs and quartets, not requiring removal of duplicates, a coordinate that occurs in at most three input points yields at most 6M+12M³ emitted constraints in its bucket. The combined theorem `cubic_palette_of_emission` supplies the cubic palette and all nonzero conditions when the emitter identifies the last active coordinate and its earlier support. `SparseEmitter.lean` supplies the exact executable emitter, `SparseGraph.lean` proves the occurrence bound on actual graph points, and `SparseLinear.lean`, `SparseImage.lean`, and `SparseVectors.lean` identify support evaluation with XOR of the bounded point images. Finally `SparseTable.lean` proves `cubic_graph_to_boolean_table`: the complete output table has length at most 12M+24M³, preserves every permitted decision threshold, and has no injective three-flat. The output is executable; the preimage used for transfer is only part of the proof. The local Lean 4.35.0 kernel audit finished without warnings and with standard axioms only. The formal result does not include machine-model time complexity, external NP/APX-hardness, or component preprocessing on general graphs.

### Explicit running-time account for the reduction

This is a construction bound, not a claim about Lean evaluator timing.
First reindex the graph vertices and remove isolated K4 components in
polynomial bit time in the graph encoding. Thereafter graph indices need
only O(log M) bits. Construct the unit and vertex supports as sorted coordinate
tuples of lengths 1 and 3. In O(M^4) word operations, enumerate ordered pairs
and quartets, compute each exact XOR support (at most 12 coordinate indices)
by merging the sorted lists and canceling even multiplicities, and append each
nonempty result to the bucket of its largest coordinate. This step implements
the same allowed-value constraints as the exact Lean emitter.

For each coordinate, XOR the earlier assigned images for each bucket entry,
marking the forbidden values in a reusable Boolean array of size K+1,
where K=6M+12M^3. Values greater than K need not be marked because the search
is over 0 through K. Select the first unmarked value, then clear the array
before processing the next coordinate. There are O(M) coordinates, O(M^4)
total bucket entries, at most 11 earlier indices per entry, and O(K) marking
array entries per coordinate. Thus this phase also uses O(M^4) word operations.
The chosen values and the XORs use O(log M) bits. The compressed point list
requires XORing at most three images per point. A membership array over the
2^t possible compressed vectors then yields the exact indicator table, where
t is the width in the cubic theorem; enumerate its rows in the same order
as `binaryRows` for the declared truth-table encoding. This final phase uses
O(M + 2^t) word operations if the table is indexed in that order.

The construction therefore uses O(M^4) operations and memory words after
preprocessing on a RAM with O(log M)-bit words (the constant can accommodate
addresses for polynomial storage). A multitape bit model can simulate each
indexed access by scanning the polynomial-size memory, so the construction
is deterministic polynomial bit time without any unit-cost assumption for
unbounded integers. This argument analyzes the array implementation of the
same construction, not the asymptotic execution of the Lean list/closure
implementation. The Lean theorem checks the output-size and preservation
properties; the source hardness theorem and this machine-model accounting
remain external to Lean.

### Quadratic lower bound for any plane-preserving compression

For M distinct binary points, group the unordered pairs by their nonzero XOR.
Different pairs in a single group have no common point. Every collision of
two pairs gives one affine plane, and every plane gives exactly three
collisions, one for each splitting into two pairs. In the graph construction,
two distinct planes intersect in at most one point. A pair-sum group therefore
has size at most two: three pairs in a group would yield two distinct planes
containing the same pair of points. Consequently, if P is the number of
planes, exactly 3P groups have size two, and there are binom(M,2)-3P distinct
pair sums.

This count applies unchanged to any injective encoding preserving the
four-point plane relation in both directions, whether or not the encoding
is linear. The containing binary cube must therefore have at least
1+binom(M,2)-3P points (including zero), giving that lower bound on the length
of its complete indicator table. Here P is the number of source vertices and
P <= 2M/5, since M = 4P minus the subcubic graph's edge count. The lower bound
is quadratic in M; the construction gives a cubic upper bound. These bounds
describe compressions that preserve the whole plane relation, not arbitrary
reductions preserving only the optimum. The sparse finite checker verifies
the exact pair-sum count on all 962 examples. This counting argument is
written and is not part of the Lean theorem.

### Barrier for unconditioned random linear compression

The gap between the quadratic counting lower bound and the cubic
constructive upper bound is not closed by taking a single uniformly random
linear map. Let D be the number of unit points in the original encoding,
and take a uniformly random linear map to a binary cube of size Q. There
are N = binom(D,4) different nonzero input sums of four units. Let X count
how many map to zero. Each has probability 1/Q to map to zero. Any two
distinct nonzero input vectors are linearly independent over the binary
field, so their respective images are independent and the events are
pairwise independent. Thus E[X] = N/Q and Var(X) = (N/Q)(1-1/Q).
For D >= 4, the second moment inequality gives

```text
Pr[the map is injective on the points and preserves all planes]
    <= Pr[X=0] <= (Q-1)/(N+Q-1).
```

Indeed E[X]^2 <= E[X^2] Pr[X>0] by Cauchy--Schwarz. The first
inequality uses both requirements: four distinct unit points with zero
image XOR either have an image collision or become a spurious plane. Since
D >= 3M/5 for the subcubic construction, N grows as M^4. Thus an
unconditioned draw at a cubic table size succeeds with probability at
most O(1/M), and at a quadratic size at most O(1/M^2). This does not
exclude successful particular maps, polynomially many rejection samples
where success is possible, or other distributions. The sparse greedy
construction is not an unconditioned draw. This is a written
obstruction, not a lower bound on the optimal size.

### Lean-checked quadratic lower bound

`PairSums.lean` and `PairGraph.lean` prove that distinct unordered pairs
with equal sum are disjoint, and that more than two representatives
would contradict unique plane completion in the graph encoding.
`PairCount.lean` and `PairCapacity.lean` formalize the canonical pair
enumeration and the bounded-fiber lower bound. In particular
`quadratic_bound_for_graph_reencoding` proves M(M-1) <= 4*2^t
for any injective graph-point encoding into t bits that reflects zero
four-point XORs. The map need not be linear. This verifies the quadratic
order, with a weaker constant than the sharper written count above,
which identifies exactly three double fibers per plane. The Lean 4.35.0
audit passed with standard axioms only and no warnings.

### Coding-theoretic formulation of the compression gap

Let B be the binary matrix whose M columns are the original points. The A
unit columns form an identity block. For each graph vertex, form the weight-four
word supported on its designated plane. These words lie in ker B and are
independent, since each has its own vertex-point coordinate and no other
vertex-point coordinate. Their number is M-A, so they form a basis of K=ker B.

A candidate compressed matrix H is induced by a linear compression exactly
when K is contained in ker H: the map B is surjective onto the original
coordinate space, so H factors through B if and only if it vanishes on K.
If we augment H by the common parity-check row (all entries one), producing
H+, that addition does not change any two- or four-point condition and costs
at most one extra bit. The exact preservation condition is then that every
word in ker H+ outside K has weight at least six, with an empty difference
allowed. All of K has even weight, odd words cannot be in ker H+, and weight
two and four are precisely the forbidden new even dependencies. Conversely
any low-codimension binary code C containing K with this relative distance
condition gives the desired compression by taking a parity check for C.
If C contains odd words of weight at least seven they cause no problem,
and adding the parity row is optional in that direction. This is a
relative-distance requirement with a *prescribed* subcode, not the minimum
distance of C, which contains the required weight-four words.

In particular, a standard distance-six code does not directly solve this
problem. One cannot simply use its parity-check columns because they
forbid the prescribed weight-four words; nor does taking a distance-six
code and then adjoining K preserve the needed relative distance. As an
illustration of the latter issue, for a uniformly random t-row matrix H0,
the restriction to the fixed P-dimensional K is a uniform linear map.
The probability that H0(K) is not the full syndrome space is at most
(2^t-1)2^(-P), by a union bound over nonzero syndrome functionals.
If H0(K) is full, ker H0 + K is the whole coordinate space. This last
calculation is for unconditioned random matrices, not all high-distance
codes. It explains the need to enforce the prescribed checks when
designing the compression, rather than add the corresponding words later.

[Optimal binary locally repairable codes with disjoint repair groups](https://arxiv.org/abs/1711.07138)
constructs ordinary distance-six binary codes with disjoint local groups;
in that model the local constraints are parity checks, whereas our plane
words must belong to the code, and can overlap. Thus neither the usual
distance guarantee nor the disjoint-group construction supplies a general
quadratic compression. The equivalence above isolates a possible structured
coding route; it does not improve the graph-to-table size bounds.

### Exponentially small success of independent random restarts

The second moment bound above can be strengthened enough to rule out a
polynomial number of independent uniform restarts at cubic size. For the
N = binom(D,4) all-unit quartet events, use the graph joining different
quartets that share a unit. This is a dependency graph in the strong
sense: two families with no edges between them depend on disjoint
collections of independent basis images. Its degree L is at most
4 binom(D-1,3). Adjacent events still have intersection probability
1/Q^2 by linear independence of their two distinct nonzero input sums.
Thus the parameters of
[Janson's Suen inequality, Theorem 6(10)](https://www2.math.uu.se/~svantejs/papers/sj126.pdf#page=4)
are mean N/Q, unordered intersection sum NL/(2Q^2), and maximum
neighbor probability sum L/Q. Substitution gives

```text
Pr[success] <= exp(-min(N/(2Q), N/(6L)))
            <= exp(-min(N/(2Q), D/96)).
```

The term with L=0 is interpreted as infinite. The last inequality uses
N = D binom(D-1,3)/4. Since D >= 3M/5, at any Q = O(M^3) this probability
is at most exp(-c M) for a positive constant c depending on the size
constant in Q. In particular polynomially many independent uniform
restarts still fail with probability tending to one.

For a sufficiently large constant times M^3, the exponential scale is
also attainable for the full preservation event under the same sampling
model. Let R be the number of nonzero two-/four-point candidate supports.
Each support has at most 12 coordinates; the frequency-three argument
bounds the number of supports using any fixed coordinate by
3[(M-1)+binom(M-1,3)]. Thus the bad-event dependency graph has degree
at most L' = 36[(M-1)+binom(M-1,3)]. For Q >= 4 max(1,L'), the
quantitative [Lovasz local lemma](https://users.renyi.hu/~p_erdos/1975-34.pdf)
with x=2/Q applies: x(1-x)^L' >= 1/Q by Bernoulli's inequality.
Its product bound is (1-2/Q)^R >= exp(-4R/Q). As R=O(M^4), this gives
exp(-O(M)) when Q is a sufficiently large constant times M^3.
Together these bounds give exp(-Theta(M)) success in that regime.
They concern independent uniform sampling, not structured or adaptive
sampling and not a size lower bound for individual compressions.

The sharper constant is now also kernel-checked. In `PairSharp.lean`,
`sharp_graph_reencoding_bound` states
M(M-1)+2 <= 2*2^t+6P, or equivalently 2^t >= 1+binom(M,2)-3P
with integer arithmetic, for M distinct points from the graph encoding
and P designated vertices. Its proof charges only repeated sums, covers
those pairs by the six pairs of each designated plane, and excludes zero
from the palette. The theorem does not assume linearity, and requires
only injectivity and that zero output quartets were already zero in the
source. This checks the sharp bound, not the exact enumeration of all
double fibers. Lean 4.35.0 passed without warnings and with standard
axioms only.

### Optimal small encodings for disjoint designated planes

As a test case for the exponent gap, suppose the graph is edgeless with P
vertices. Its M=4P points consist of P designated planes with no common
points and no further planes. Choose P labels from a binary Sidon set
A (no four distinct elements XOR to zero), and P mutually disjoint-off-zero
two-dimensional linear subspaces U_i in a second binary space. Take the
sets {a_i} × U_i. For four distinct points to XOR to zero, their labels
must all agree or occur in two pairs. In the second case the two nonzero
pair differences belong to different U_i, so cannot cancel. Hence the only
planes are the prescribed ones. Assign any three points of each block to
its three original units; the sum of their images is the fourth point.
As the unit points are a basis, this reencoding is linear on the original
coordinates.

For P = 1,...,6 the minimum width is **2, 5, 6, 7, 8, 9** respectively.
The sharp pair-sum lower bound gives these six widths. For P=1 use the
whole two-bit plane. For P=2,3,4,5 take respectively Sidon labels in
1,2,3,4 bits, and distinct lines over F_4 in F_4^2 (four binary bits;
five lines are available). For 2,3,4 labels use zero and up to three
independent vectors. For 5 or 6 labels use a subset of the six-element
Sidon set {0,e_1,e_2,e_3,e_4,e_1+e_2+e_3+e_4} in four bits: its 15
pair sums are precisely all nonzero four-bit words. For P=6 use six
two-dimensional subspaces in five bits by taking graphs of x ↦ s_i x
for distinct slopes s_i in F_8 and x in a fixed two-dimensional binary
subspace of F_8. Different graphs meet only at zero.

This route extends uniformly to P>=1 using q=2^s >= max(P,4), labels
(x,x^3) in F_q^2, and slopes for graphs on a two-dimensional binary
subspace of F_q. The labels are Sidon: for any fixed nonzero sum u=x+y,
the cubic sum determines xy by x^3+y^3=u^3+u*xy, and sum and product
determine the unordered pair. The resulting cube size is 4q^3, still
cubic, so the construction meets the finite counting bound only in
the six cases above and does not close the exponent gap. Neither the
six-case upper bounds nor this special-family construction are Lean
claims.

### Obstruction to merging the labels and the slopes by a cubic shear

A tempting quadratic-size variant for the edgeless family keeps the cluster
coordinate x and the cubic coordinate x^3, perturbing the latter instead
of storing the direction in a separate field coordinate. Over F_q of
characteristic two, take clusters indexed by an affine binary subspace
S = x0 + W of size P, and use points (x,u,x^3 + ux), with u in a fixed
two-dimensional binary subspace U. The second coordinate uses only two
bits. Each cluster is an affine plane. Nevertheless this design cannot
achieve quadratic size for large P.

Fix any nonzero w in U. If W contains nonzero a,b with ab=w and a!=b,
select the four cluster labels x0, x0+a, x0+b, x0+a+b with tags 0,w,w,0
respectively. Their three coordinate sums are zero: the cubic sum on a
parallelogram is ab(a+b), and the shear sum is w(a+b). These are four
different clusters, so the map creates an unwanted plane.

Write q=2^s, c=codim W, and use the trace pairing over the binary field.
The number of ordered representations of w as ab with a,b in W and
a,b nonzero is
```text
2^(-2c) sum_{lambda,mu in W^perp} sum_{a != 0}
                    (-1)^Tr(lambda*a + mu*w/a).
```
The term lambda=mu=0 contributes (q-1)/2^(2c); the exactly-one-zero
terms are -1, and the others have absolute value at most 2 sqrt(q)
by the [Kloosterman bound in even characteristic](https://doi.org/10.1016/S0022-314X(02)00011-2).
Consequently the representation count is at least
P^2/q - 2 sqrt(q) - 1. At most one representation has a=b by
injectivity of squaring. If this shear creates no extra plane, it
therefore must satisfy P^2/q <= 2 sqrt(q)+2, yielding
q = Omega(P^(4/3)) and ambient cube size 4q^2 = Omega(P^(8/3)).
In particular one cannot take the cluster labels from an affine
subspace of bounded codimension and obtain quadratic size this way.

This is an obstruction only to the specified shear and affine-subspace
label sets; it does not apply to arbitrary nonlinear maps, arbitrary
subsets of x-labels, or the preceding independent slope-coordinate
construction. The argument uses a written character-sum estimate, not Lean.

### Exact widths above the pair-count bound on five small graphs

There is a separate obstruction for encodings preserving the full plane
relation in both directions. Let D be the number of original unit points
and let E be their even-parity difference space. The unit points are an
affine basis of the odd-parity hyperplane. Any point map preserving the
designated planes, even one not assumed to be affine, must agree on the
whole point set with the affine map on that hyperplane determined by its
unit images: the image of each marked vertex is forced to be the XOR of
its three supported unit images.

If every nonzero vector in E is a sum of two or four distinct points,
the linear part of this affine map must be injective on E. Otherwise a
nonzero kernel vector represented by a pair causes a point collision,
or one represented by a quartet creates an unwanted plane. Thus the
minimum width is exactly D-1; identifying the original hyperplane
affinely with a (D-1)-cube attains it.

For example, a single edge plus an isolated vertex produces two planes
meeting at their common origin, with disjoint direction spaces U and V,
and one plane c+Z in an independent affine position. Write W=U+V, so
the difference space is W + Z + <c>, a direct sum of dimension seven.
Every nonzero w in W is the sum of two distinct points of U union V.
Every z!=0 in Z is a sum of two points of c+Z. This realizes every
nonzero vector in W+Z by a pair or quartet. For the other coset, every w
in W is a sum of one or three distinct points of U union V (use the
origin as a third point if both components are nonzero). Add the point
c+z to realize c+w+z. Thus seven output bits are necessary, whereas the
pair-count lower bound alone gives six.

The dependency-free checker `check_full_even_coverage.cjs` verifies all
the required nonzero vectors directly in this and four more examples.
The exact widths are seven for the single edge plus isolated vertex,
eight for the four-vertex star and four-vertex path, and seven for the
triangle with a pendant edge and the four-cycle. Their pair-count bounds
are one bit lower. These are finite separations, not an asymptotic lower
bound or claims about embeddings allowed to destroy old planes.

### Exponential separation between the cover and partition objectives

The distinction from covering need not be a constant-size effect. On r
independent d-bit blocks, let S be the points with at least one all-zero
block (a translated read-once Tribes). There is a cover by r affine
subspaces of codimension d, whereas the disjoint partition number is
at least
```text
1 + (2^r - 2)(1 - 2^(-d))^r.
```
For fixed d>=2 this is exponential in r. This is a direct application
of the standard Fourier spectral norm; see
[Shpilka, Tal and Volk](https://eccc.weizmann.ac.il/report/2013/049/).
For normalized Walsh coefficients the indicator of an affine flat has
norm one, so any disjoint partition upper-bounds the indicator norm by
the number of pieces. The complement of S is the product of r copies
of h = 1 - 1_{0} on a d-bit block. The block norm is 2(1-2^(-d)) and
its constant coefficient is 1-2^(-d). Norms multiply over disjoint
blocks. Subtracting the complement from one changes only the magnitude
at the constant coefficient relative to the complement's norm, giving
the displayed lower bound. The simple partition by the first zero
block, with each earlier nonzero block split according to its first
nonzero coordinate, gives the upper bound 1+d+...+d^(r-1).
This separation is in the unrestricted flat-dimension model, not the
dimension-two restriction of the hardness theorem, and uses standard
spectral tools rather than a new general circuit lower bound.

For three two-bit blocks the partition number is exactly seven while
the cover number is three. A full exact enumeration of affine pieces
in this 37-point set appears in `check_tribes_three.cjs`. It builds
all linear subspaces in dimension at most five by repeatedly adjoining
one direction, then checks their translates. The six-dimensional flat
is not contained. It finds that there is no four-piece disjoint packing
of size-eight flats, no two disjoint size-eight flats outside any
size-sixteen flat, and no packing outside a size-sixteen flat with one
size-eight flat and three size-four flats. These facts exclude all
partitions into at most six pieces: without a size-sixteen flat there
can be at most 3*8+3*4=36 covered points; with one, the remaining 21
points and five pieces require 8+4+4+4+1. Two size-sixteen pieces never
occur disjointly because all three are the coordinate slices and meet
at zero. The first-zero construction attains seven. The largest flat
has size sixteen, so 37 points require at least three covering flats.
The exhaustive check and the asymptotic argument are separate from the
Lean formalization of the graph reduction.

### Structure of large flats in the Tribes support

Let S again be the points with an all-zero d-bit block, with d>=2 and
r>=2. Every flat contained in S of codimension <=2d-2 is contained in
a coordinate slice {x_i=0}. The breakpoint is sharp: an affine line in
the first two blocks joining (a,0) and (0,b), for nonzero a,b, times
the full remaining blocks, has codimension 2d-1 and is contained in
no single slice.

To prove the bound, write a flat as the fiber at y of a surjective
linear map to a k-bit syndrome space, k<=2d-2, and write V_i for
the image of block i. Under the all-blocks-nonzero restriction, a
block of rank less than d still supplies all of V_i, since its kernel
has a nonzero element. A rank-d block supplies V_i without 0.
If there are no rank-d blocks, all syndromes are realized. With one
rank-d block, let W be the sum of the other block images. If their
intersection is nonzero then W+(V_i without 0) is the whole syndrome
space. If their intersection is zero, the only unrealized syndromes
lie in W, and every point in such a fiber necessarily has x_i=0.
With at least two rank-d blocks, their images intersect in dimension
at least 2d-k>=2. Every point of their sum has at least four
decompositions, of which at most two use a zero summand. Thus these
two punctured images already fill their linear sum. Add each further
rank-d image: it meets that sum (of dimension at least d)
nontrivially, so excluding its zero does not change the expanded
linear sum. The remaining full block images complete the syndrome
space. This proves the assertion. In particular no flat has
codimension less than d, and the flats of codimension exactly d are
precisely the coordinate slices.

As a consequence, the cover optimum is exactly r whenever
2^d > 2(r-1), not merely at most r. In a hypothetical cover with
at most r-1 pieces, choose an index i for which no piece lies entirely
in its slice. There are (2^d-1)^(r-1) points with i their only zero
block. A piece confined to another slice covers none of them. A
piece confined to no slice has size at most 2(2^d)^(r-2), and at most
half of it lies in slice i because that intersection is a proper
affine subspace or empty. Hence at most (r-1)(2^d)^(r-2) such points
are covered, insufficient by Bernoulli's inequality under the stated
condition. This structural argument applies to arbitrary dimension
and is independent of the finite three-block certificate and the
dimension-two hardness reduction.

### Exact classification for the union of two intersecting flats

For this special case, one can determine all minimum partitions, also over
a finite field of size q not necessarily two. Let A,B have dimensions
a>=b, meet in a k-dimensional affine flat K, and suppose k<b. After
translation regard K as a linear subspace. The minimum count is
`1+(q-1)(b-k)`. The cardinality is q^a+q^b-q^k; its base-q expansion
has one digit at a and q-1 parts at each size q^k,...,q^(b-1).
Numerically replacing any q equal powers by one next power strictly
lowers the part count. Hence any minimum partition must have exactly
these sizes, since the flag construction below attains the digit sum.

For q>2 a flat lying in A union B must lie in one of A,B: otherwise its
intersections with them would be two proper affine flats, each of size
at most 1/q of the whole. For q=2, any flat that crosses has those
intersections as two parallel disjoint hyperplanes in itself. Their
common direction lies in the direction of K, so that crossing flat
has dimension at most k+1. Except when q=2 and a=b=k+1, the largest
piece of a minimum partition is therefore A, or either A or B if their
dimensions tie. The remaining points form the smaller flat minus K.
Any next largest piece in the remaining flat is a hyperplane coset
avoiding K; its direction must contain K, since otherwise the defining
linear functional is surjective on K. All q-1 of these cosets must be
parallel, because affine hyperplanes of different directions meet.
They fill the complement of one hyperplane containing K, leaving the
same problem in that hyperplane. Repeating gives precisely a complete
flag in the quotient of the smaller flat by K, lifted back to it.
Consequently the number of optimum partitions is the number of complete
flags in a (b-k)-dimensional q-space, times two if a=b. The flag count
is the product over i=1,...,b-k of (q^i-1)/(q-1).
In the binary exception the union is three cosets of K in an affine
(k+2)-space, and any two can form the large piece. There are precisely
three optimum partitions. This result is a written structured case of
the minimization problem, independent of the NP-hardness reduction.

The same flag argument classifies the largest and second-largest squared
size sums for partitions of a punctured q-ary space of dimension n>=2.
The numerical maximum is (q^(2n)-1)/(q+1), and every maximizer is a flag:
the q-1 largest cosets are parallel hyperplanes and the residual
is a punctured hyperplane. The next largest value is less by q(q-1).
Indeed each numerical carry replacing q parts of size q^i raises the
squared sum by q(q-1)q^(2i); the smallest positive deficit is attained
by refining one size-q part of a flag into q singletons. Conversely,
for exactly this deficit the sizes differ from the flag's only by
that one refinement. Peel off all the dimension-at-least-two layers
by the same parallel-hyperplane argument. In the residual punctured
plane there are q-2 disjoint lines avoiding zero, all parallel if more
than one, and all other pieces are singletons. Complete the parallel
class with its missing nonzero coset and then refine that line to
recover the partition. If q=2 there are no retained lines in this
residual plane, and any of the three nonzero parallel-coset choices
gives a flag whose refinement is the same partition. This
classification is geometric, not a statement about equality in any
external operational or analytic model where the squared-size
objective appears.

### A sharp stability bound for the punctured-space flag objective

Starting from a punctured n-dimensional space, peel its complete outer
flag layers as long as possible: a complete layer means q-1 disjoint
hyperplanes avoiding zero, necessarily all the nonzero cosets of one
hyperplane through zero. If a partition is not a flag, let h>=2 be the
dimension of the residual space at the first incomplete layer. The
minimum squared-size deficit possible at this h is exactly
```text
q(q-1) * q^(2(h-2)).
```
All the removed pieces agree with a single flag. In particular, if the
deficit from the optimum is Delta, one can choose a flag and change
only points in the residual h-space, a set of size q^h-1 at most
q^2 sqrt(Delta/[q(q-1)]) (with zero changes if Delta=0). This is a
geometric stability statement, not merely a bound on the number of
large pieces.

For the sharp deficit, put L=q^(h-1), B=q^(h-2), and let t<=q-2 be
the number of largest residual pieces, each of size L. Lower sizes
are at most B. Carrying up to B increases the squared sum and gives
q^2-tq-1 such B-sized parts, followed by the base-q digits of B-1.
The remainder below B is independent of t; increasing t by one
adds exactly L^2-q B^2>0 to this upper bound. The best incomplete
tier has t=q-2, numerically exactly the result of splitting one
outer flag coset into q parts of size B. That splitting is feasible
and gives the stated loss. For q>=3 it also classifies every equality
case at this tier: the q-2 retained hyperplanes determine a common
direction, leaving the punctured zero coset and one nonzero coset.
A flat cannot cross between those two cosets because two proper
affine subspaces of a flat cover at most 2/q of it. The punctured
coset must have its own optimal flag; the nonzero coset must be
partitioned into q parallel hyperplanes within that coset.

At q=2, the numeric bound and stability statement still hold, but
the preceding equality classification need not hold at h>=3. In
three binary bits, the four pairs (0,1), (2,4), (3,7), (5,6) form a
partition with four different directions. Remove 0 and keep 1 as
a singleton; the three remaining lines and one point attain the
incomplete outer tier's bound, but none of the lines are parallel,
so this is not a refinement of one outer flag coset. For higher h,
take the product of these four lines with the full (h-3)-dimensional
space, and replace the product part containing zero by a flag
partition of its punctured space. The three remaining largest
directions are again distinct. This does not affect the earlier
classification of the global second-largest value, which occurs
at h=2. The stability calculation here is written and does not
require a quantum-operational interpretation.

### Complete equality classification at the binary incomplete tier

For q=2 one can classify the sharp tier above without assuming parallelism.
Its three largest pieces are disjoint codimension-two affine flats in the
residual h-space. Their complement is always a fourth codimension-two
flat, necessarily containing zero. Indeed the Fourier coefficients of
its indicator are multiples of 1/4 (subtract the three flat indicators
from one). Its density is 1/4, so every nonzero coefficient has magnitude
exactly 1/4. By Parseval there are exactly four such coefficients, including
the constant one. A coefficient of magnitude equal to the density is
precisely a character constant on the complement; these characters form
a two-dimensional subspace, forcing the complement into one of its
annihilator cosets. Equal cardinality gives the entire coset. The
remaining small pieces form a flag in this punctured fourth flat.

Here is a three-type classification of partitions of F_2^h into four
codimension-two flats, including their counts in fixed coordinates. For
each part write W_i for its two-dimensional annihilator of directions.
Every nonzero character occurs in an even number of W_i, since its
signed 1/4 contributions sum to zero. If a W_i repeats, the possibilities
are all equal or two repeated pairs. In the latter case the distinct
annihilators must share a line: if disjoint, the two signs would have
to be opposite on all three nonzero characters of a two-space, which
is impossible for a linear character on that space. Their common line
separates two halves of the cube, each split in a different direction.
If all four W_i are distinct, no frequency can occur in all four,
since the other eight occurrences could not pair up without making two
spaces equal. So each of the six pairs of W_i intersects in a different
line. W_1+W_2 has dimension three and contains both other W_i, each
spanned by its intersections with W_1 and W_2. Thus the partition
descends to a three-bit quotient with four pairwise different matching
directions. This last type is the small tight irreducible geometry in
the setting of [Bamberg et al., Section 4](https://epub.uni-bayreuth.de/id/eprint/6775/1/avsp.pdf);
the statement here identifies its role in the punctured stability tier.

The parallel type contributes one partition per two-dimensional dual
span. For each fixed three-dimensional dual span, the two-pair type
contributes 7*3*2=42 partitions: choose a common line, two distinct
two-spaces through it, and assign them to the two halves. The all-distinct
type contributes 56. In its three-bit quotient the four different edge
directions XOR to zero (sum the eight endpoints), so they are one of
seven affine planes avoiding zero. For each such plane, every edge crosses
the corresponding two halves. Identify the halves with F_2^2; the
matching is a permutation p such that x+p(x) is also a permutation.
Every permutation of F_2^2 is affine, and its linear part must have
order three (equivalently both it and its sum with identity are invertible).
This gives two choices of linear part and four translations, hence eight
matchings per direction plane.

It follows that the number of equality cases in a *fixed* h-dimensional
binary residual space is
```text
( GaussianBinomial(h,2;2) + 98*GaussianBinomial(h,3;2) )
    * product_{i=1}^{h-2} (2^i - 1).
```
The four-part partition supplies the first factor and the flag inside
its origin-containing part supplies the second. Every pair of choices
recovers one distinct tier extremizer since the large pieces, their
complement and the inner flag are determined by it. The Gaussian
binomial counts fixed-coordinate linear subspaces of the indicated
dimension, and is zero if the dimension exceeds h. The checker
`check_codim_two.cjs` verifies the three type counts in dimensions 2,
3 and 4. This is a written classification with finite independent
verification, not a Lean or operational equality claim.

### Uniform-projection completion, including mixed sizes

The binary completion step above has a field-independent replacement
that works even for mixed-size pieces. Let a disjoint family of affine
flats in F_q^n leave exactly q^d points uncovered, and suppose every
used flat has dimension at least d. Then the uncovered set is itself
a d-dimensional affine flat. In particular, a packing of q^k-1
codimension-k affine flats uniquely completes to a full partition.
This is a simple affine divisibility argument; for related divisibility
background see
[Honold, Kiermaier and Kurz, Section 3](https://epub.uni-bayreuth.de/id/eprint/3244/3/partial_spreads_and_vsp_rev_arxiv.pdf).

Let Y be the uncovered set and let l be a linear functional from the
ambient space to F_q. If l is nonzero, its fibers in the full space
all have equal size. On each used flat, l is either uniform or
constant. The uniform case subtracts the same count from each
fiber; the constant case changes one count by a multiple of q^d.
Consequently the counts of Y in the q fibers are all congruent
modulo |Y|. Because they are nonnegative and sum to |Y|, either they
are all equal or one equals |Y| and all others are zero. The zero
functional already has the latter property.

For completeness, the property that every linear functional is
constant or uniform on a finite nonempty set characterizes affine
flats. Let a be the dimension of its affine span. For a uniformly
chosen linear functional (including zero), the probability of being
constant on the set is q^(-a). Then for two independent uniform
points X,Z of the set the probability that l(X)=l(Z) is
1/q+(1-1/q)q^(-a). Counting instead conditional on X,Z gives
1/q+(1-1/q)/|Y|, since a nonzero difference is annihilated with
probability 1/q. Thus |Y|=q^a and the set fills its affine span.
This proof avoids Fourier integrality and applies intact over
nonprime fields.

The dimension hypothesis on the used pieces matters. In three
binary bits, remove the disjoint lines {0,1} and {2,4}; four points
remain, but their XOR is nonzero, so they do not form a plane. The
removed lines were smaller than the proposed two-dimensional hole.
Finite-field replay of the completion condition on a fixed-seed set
of greedy line packings in three dimensions agreed for q=2,3,4.
This written completion lemma does not improve the compression bounds.

### Two missing planes: the first obstruction in binary space

Completing one missing piece is not the same as completing two. The
certificate `check_two_holes.cjs` packs 14 disjoint binary affine
planes into six bits and leaves exactly the eight points
{0,e_1,e_2,e_3,e_4,e_5,e_6,e_1+...+e_6}. These eight points contain
no plane, so they cannot fill the remaining two plane slots. This is
about an actual affine packing, not just a point set satisfying the
necessary divisibility conditions. For the related broader
classification of divisible sets of this size, see
[Kurz, Divisible Codes, Sections 5 and 11](https://arxiv.org/abs/2112.11763);
no priority is claimed for the divisible cap itself.

Six is the smallest ambient dimension for such an obstruction with
two missing binary planes. For any packing of planes leaving eight
points in dimension at least three, the XOR of the holes is zero
(each removed plane has zero XOR, as does the whole cube). If there
is a plane among the holes, the other four distinct points also have
XOR zero and form the second plane. Otherwise the only affine
dependence of the eight points is the sum of them all: a dependence
has even size, two is impossible for distinct points, four is ruled
out by hypothesis, and a dependence of size six would yield a
two-point dependence by subtracting from the total. Hence their
affine rank is six: the matrix of eight lifted point columns with a
common leading 1 has rank seven. This also shows every noncompletable
eight-point hole set of such a packing is affinely equivalent to the
displayed cap, even in a larger ambient space.

For every d>=2, taking the product with the full (d-2)-dimensional
binary space gives a packing of 14 d-flats in dimension d+4 with a
hole of size 2^(d+1) that requires exactly four pieces rather than
two. Any affine piece in that hole projects into the cap, so its
projected dimension is at most one and its total dimension is at
most d-1. The cardinality therefore forces at least four; pairing
the cap points and taking products gives four. This does not claim
minimal ambient dimension for general d, or a bound for arbitrary
two-slot holes.

### The two-slot bound in every binary dimension

The previous product example is worst possible for exactly two slots.
Let a disjoint packing of binary affine flats of dimensions at least d
leave exactly 2^(d+1) points, with d>=1. The minimum number of affine
pieces needed to fill the hole is either two or four. In the two-piece
case both have dimension d. In the four-piece case the hole contains
no d-flat, all four optimal pieces have dimension d-1, and the
affine span of the hole has dimension exactly d+4. In particular, for
d>=2 the first possible ambient dimension of a noncompletable
two-slot packing is d+4, matching the product construction above.

This follows by applying [Xie, Xu and Xu, Theorem 1.4](https://arxiv.org/pdf/2103.16811#page=4)
to the hole indicator, and then using the packing premise. Let A be
the affine span of the hole H, of dimension h, and translate its
origin to a point of H. Each ambient unnormalized Walsh coefficient
of 1_H is an integer multiple of 2^d: subtract the indicators of the
removed flats from the entire cube, and the contribution of a flat
of dimension e is zero or signed 2^e. Each linear functional on the
direction of A extends to the ambient space, so its unnormalized
coefficient on the hole inherits the same divisibility, up to sign.
The normalized coefficients on A therefore belong to
{0, +-2^(-(h-d)), +-2*2^(-(h-d))}. The constant coefficient is
2*2^(-(h-d)), and on A the hole spans affinely, so its indicator is
irreducible in the paper's sense. If H=A, split it into two
parallel d-flats directly. Otherwise apply Theorem 1.4 with its
n=h, k=h-d: it gives either two d-flats or four (d-1)-flats, and
the latter alternative can arise only at k=4.

If H contains even one d-flat, add that flat to the original packing.
The remainder has size 2^d, and the single-slot completion result
above shows it is another d-flat. Therefore a noncompletable hole
has no piece of size 2^d or larger. The four-piece upper bound from
the Fourier theorem is thus tight. Unlike a classification of all
divisible sets, the step excluding even one large flat uses that H
is the complement of an actual packing. The Fourier theorem is
prior work and is an explicit dependency; this corollary is not
Lean-checked.

For d=1 any hole of four points splits into two lines. For d>=2 the
six-bit certificate times a (d-2)-space attains the exception in
dimension d+4; in higher dimensions tile all other cosets of that
ambient (d+4)-space with d-flats. As an independent finite sanity
check, 2500 fixed-seed complete six-piece greedy packings were
tested in each of five and six bits (d=2 and d=3, respectively,
ambient dimension d+3), and all left two completable pieces.

On the noncompletable side, the explicit exceptional spectrum in
[Xie, Xu and Xu, Section 4.3, Construction 4.2 and Claim 4.3](https://arxiv.org/pdf/2103.16811#page=16)
also identifies the geometry up to affine equivalence. Its spectrum
is supported on six coordinates, so the hole is the product of a
(d-2)-dimensional binary space with the eight-point cap consisting of
zero, the six unit vectors and their sum. The weight-five version
of the cap in their construction becomes this one under the
invertible map sending each e_i to e_i plus the all-ones vector.
Every largest affine piece in that product projects onto a line of
the cap and must contain the whole fiber over each of the two
points. Thus the optimal four-piece partitions correspond exactly
to perfect matchings of the cap, giving 7*5*3=105 choices.

For a completable hole A union B, let c be the dimension of the
intersection of the directions of the disjoint d-flats A and B.
Any additional d-flat crossing both has two parallel (d-1)-dimensional
intersection flats, so c >= d-1 is necessary. For c <= d-2 the
partition is unique. For c=d-1, quotient by the common direction:
the two original lines give four affinely independent points, and
every crossing d-flat is the lift of a line between two of them.
There are exactly three matchings. For c=d, A and B are parallel
and their union is a (d+1)-flat, with 2^(d+1)-1 choices of a
hyperplane direction giving the two pieces. This classifies the
geometry and counts of all optimal two-slot fillings. The
exceptional-support classification is prior Fourier work; its
application to completions is the claim here.
