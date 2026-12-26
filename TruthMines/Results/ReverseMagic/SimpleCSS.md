# Removing all parallel clauses while retaining the terminal circuit bounds

Paper theorem, 26 December 2026. The conclusions of CSSTerminal.md hold with a simple interaction graph. Every edge carries exactly one signed unit clause, the graph is bipartite, each vertex has bounded degree, and there are no fields. The proof retains the penalty on every simulator qubit beyond the target register. In particular the final output-only gates of arbitrary prescribed constant depth may use these additional qubits.

## 1. Setting and order of choices

Use n physical target qubits before simulating the real family of Combined.md and CleanDepth.md. Let epsilon>0 be a common target threshold. Work in extensive target units and fix 0<zeta<epsilon/16. By the three rounds and the retained number estimate of CSSTerminal.md Section 2, obtain a fieldful two-body sum A with

    A >= H_* + G_med - zeta n/2,       lambda_min(A) <= zeta n/2.

Here G_med is the sum of longitudinal number penalties over all those mediators. Choose a fixed positive integer M clearing denominators including constants. The raw sum C_0=M A+h_n I consists of unweighted single-bit and two-bit costs, with h_n an integer of magnitude O(n). Coefficients, the number of unit occurrences per bit and all constants may be large. They are fixed independently of n. Let E_0 be the list of its pair occurrences, of length m=O(n). Take all its current bits as the left side of a new bipartition. Every pair is replaced below, so the previous bipartition is irrelevant.

## 2. A block of L private bridges per unit pair

Consider one occurrence e=(I-sigma P_i P_j)/2, where P=X or Z. Write T=P_i+sigma P_j. Choose a large integer L>=2M. For each of L distinct new right-side bits r, use two pair costs and L single-bit costs, with total

    1 - (T/2) P_r + L Q_r,       Q_r=(I-P'_r)/2,

where P' is the other basis. Thus the pair edges to i,j have signs + and sigma, respectively. Only the fields have multiplicity at this point. In the longitudinal basis write R=T/(2L), V=(-R,I), F=T^2/(4L). The exact square identity is

    L Q_r - (T/2) P_r + F I = L V* V + F Q_r.

Since ||R||<=1/L and L>=2M, the right side dominates M Q_r - (2M/L^2) I, by the inequality ||v||^2<=2||v-Ru||^2+2||R||^2 ||u||^2. Summing over the L bridges and using T^2=2 I+2 sigma P_i P_j gives

    block_e >= (L-1) I + e + M sum_r Q_r - (2M/L) I.                  (S1)

In particular the penalty on each new auxiliary survives division by M. This avoids any dependence of an earlier accuracy target on a denominator chosen later.

## 3. Completeness uniformly as L grows

It is important to avoid a factor L from the growing number of interactions at an old vertex. Use one block operation U_e per old unit pair. On the L fresh zeros apply the product of L equal rotations with angle arctan(T/(2L)) about the real rotation generator -iY in the longitudinal basis. It fixes old spectral labels of T and prepares the normalized column (I,R)^T on each bridge. In particular each corresponding V annihilates the vector immediately after its block. The excited amplitude of any one bridge is at most 1/L. Treat the fresh block as an isometry J_e. Its distance from appending L zeros is O(L^(-1/2)) since in a spectral component the overlap is

    (1+R^2)^(-L/2) >= 1-1/(2L).

Order the blocks, or color their old edges with boundedly many colors. Consider a particular bridge just after its block. Commute its V through all subsequent block isometries by telescoping a single factor at a time. Only the O(1) later blocks incident on its two old endpoints contribute. Their number is bounded by the old occurrence degree, fixed before choosing L. On the zero component the commutator is with R, of norm <=1/L. Appending fresh zeros commutes exactly, so each commutator has norm O(L^(-3/2)) by the isometry estimate. The one component commutes exactly. All other intervening maps are contractions. Consequently L V*V costs O(L^(-2)) on the final state per bridge. So does F Q_r, even with the stronger bound O(L^(-3)), since the excited probability is unchanged by later blocks. The total square residual is O(1/L) per old pair.

The old terms also change by only O(1/L) per occurrence in expectation. The single fresh bridge induces the Heisenberg contraction O -> C O C + S O S with C=(1+R^2)^(-1/2), S=R C, of distance O(1/L^2) from the identity in operator norm on unit observables. For L bridges telescope this bound L times. Telescope again on the original observable over the bounded number of incident blocks, as in CSSConstruction.md. This covers the old fields and T^2/4 terms. The two estimates imply that for the raw new sum C_1,

    lambda_min(C_1) <= M zeta n/2 + h_n + (L-1)m + O(n/L).

Take L large after the older constants so the last error and the error in (S1) are each <=M zeta n/2. Thus, after the adjusted shift, the completeness and number bounds have error at most zeta n. This many-bridge estimate is independent of n. It uses the fresh-input isometries, since the operator norm of the full product of L rotations need not approach that of the identity.

## 4. Simple reference graphs and exact thresholds

Choose integer C>M epsilon with C n>=h_n+(L-1)m on every size. Add C n-h_n-(L-1)m opposite pairs of single-bit fields spread over the old bits with bounded occurrence. Each pair contributes the identity. Now remove every unit field by a separate opposite-side port of an expander of its color. The two reference expanders are disjoint. Each has R_0 n vertices on each side for a sufficiently large fixed R_0. This gives enough ports of each color on both sides. Every field becomes a single pair cost on a different endpoint pair.

Use a simple bipartite reference graph with edge expansion at least M+1, in the sense that every set of at most half the vertices has that many boundary edges per vertex. Put one ferromagnetic clause of that color on each edge. In each reference-basis sector, the minority field errors cost at most one per minority port. The residual penalty is at least M per minority bit. Therefore after subtracting C n and dividing by M the sector inequality (4) in CSSTerminal.md holds with G_med enlarged by all bridge bits. The global frame acts on every nonreference bit, and on each bridge sends its number test to a one-bit test in the corresponding basis. All aligned sectors have the intended fieldful energy after correction.

For completeness, simple reference graphs with the stated property exist for every sufficiently large part size r. Superpose D independent random permutations of r vertices to the other side, where D>=max(128,5(M+2)) is fixed. For a set of total size j<=r with a,b vertices on the two sides, let X be its number of internal edges, with multiplicities. For t>=0,

    E exp(t X) <= (1+(b/r)(exp(t)-1))^(D a)
                <= exp[(exp(t)-1) D j^2/(4r)].

The first inequality follows by expanding the product of 1+(exp(t)-1) times the membership indicator over the a positions in each permutation. A specified k-tuple of successes has probability (b)_k/(r)_k <= (b/r)^k using falling factorials. The cut size is D j-2X. To bound the probability X>=0.4 D j, use t=log(r/j) for j<=r/4 and t=log(8/5) otherwise. After a union bound over at most (2 e r/j)^j subsets, the resulting bounds are

    [(2 e r/j) exp(D/4) (j/r)^(0.4D)]^j,           j<=r/4,
    [8 e exp(D(0.15-0.4 log(8/5)))]^j,             j>r/4.

Both brackets are <1/2 for D>=128, and for each fixed j the first tends to zero. The sum tends to zero. With probability tending to one every vertex has at most one duplicate incidence beyond its distinct neighbors. The chance of two excess coincidences at a specified vertex is O_D(r^-2) by independence of its D images or inverse images and a union bound over two equality constraints. Deleting repeated edges then costs at most j cut edges, leaving expansion D/5-1>=M+1.

The current number of edges is O(n). Choose a fixed integer C' larger than its maximum ratio to n and large enough to put the desired thresholds below the two strict triangle sides. Fill to exactly C'n clauses with additional ferromagnetic edges of the same color between unused pairs of one of the reference expanders. These only improve the minority estimate. A greedy construction suffices. With a fixed degree cap larger than D+2C'/R_0+2, at least half of each side remains unsaturated throughout, so for large n there is always an unused pair with both endpoints unsaturated. The extra edges do not change any aligned-sector energy.

There are no repeated endpoint pairs. All original two-body edges were replaced, each bridge has a distinct right endpoint and two distinct neighbors, all fields have distinct private ports, and reference edges are internal to each disjoint simple graph. Thus the output is unweighted, field-free and genuinely simple. Its N=Theta(n) vertices have bounded degree. The common bipartition includes all the old bits on the left, all bridges on the right and the prescribed two parts of both reference graphs.

## 5. Consequences and limitations

Take rational a=(C+M epsilon/8)/C' and b=(C+M epsilon/4)/C', with epsilon decreased to a positive rational before the construction. Then 0<a<b<min(3a/2,1/4+a/2) after the stated choices. Use the four reference frames, their direct-sum spectral estimate, and the two terminal cases of CSSTerminal.md Sections 3-5. At the smaller cut epsilon n/4 the low-energy probability satisfies (1) there. The small joint return threshold is available on additional terminal scratch wires. In particular the second case tests no external wires at all when the final circuit operates on the N simulator outputs only. The fixed ratios N/n, C' and the spectral constants can all be absorbed into the constants of the bound.

This constructs low-energy preparation obstructions on a sequence of yes instances. Neither orientation is a QMA decision reduction. The two-layer exchange example in CSSTerminal.md remains a limitation when combining the two terminal options.

The two sloping bounds on b express the requested location of the displayed cuts. They add no independent hardness to an existential pair of thresholds. Indeed for 0<a<b<1/2 one can always choose a rational b' strictly between a and min(b,3a/2,1/4+a/2), and the lower-energy spectral event is a subset of the old one. The substantive gap is positive and constant at bounded degree with a simple unweighted interaction graph. The same observation applies to the version with both depths prescribed. Neither statement supplies a test for an arbitrary promised instance.

## 6. An explicit uniform choice and uniform decision simulation

Randomness in Section 4 is dispensable. For instance, take the 8-regular Margulis--Gabber--Galil adjacency matrix A on Z_s^2 with its original multiplicities. Its norm on the orthogonal complement of constants is <=5 sqrt(2). A precise reference including the graph convention is the Archive of Formal Proofs theory Expander_Graphs_MGG, definitions mgg_graph, MGG_bound and lemma mgg_numerical_radius:

https://isa-afp.org/browser_info/current/AFP/Expander_Graphs/Expander_Graphs_MGG.html

The quoted graph theorem is external to this package. Use the bipartite biadjacency A tensor J_k, where J_k is the all-ones matrix of order k. The weighted graph has degree 8k and second largest algebraic eigenvalue at most 5 sqrt(2) k, by the singular values. For j vertices among the 2 k s^2 with j<=k s^2, center their indicator and apply the Laplacian bound. The cut has at least (8-5 sqrt(2)) k j/2 edges counted with multiplicity. Every entry is at most 8. Collapsing parallel edges to one therefore leaves expansion at least (8-5 sqrt(2)) k/16. Take k>=20(M+1). Choosing s of order sqrt(n), large enough to fit all needed ports, gives part sizes between fixed positive multiples of n. This variant needs no exact part size. The greedy padding proof uses only the lower and upper bounds on the two part sizes.

Thus simplicity is also compatible with the constant-gap decision simulation, independently of the circuit theorem. For a general bounded-locality bounded-occurrence input use the fixed rational grid and complex-reference preprocessing of CSSConstruction.md, with all approximation errors below a fixed fraction of the input promise gap. Treat each resulting two-body occurrence as in Sections 2-4, after integer clearing. The procedure is uniform at fixed gap. The scalar shift is fixed at C times the original term count m_0 and the clause count at C' m_0 using the same field pairs and reference padding. Given input thresholds a_0<b_0 and an error eta<(b_0-a_0)/2, the mapped thresholds can be taken to be

    (C+M(a_0+eta))/C',     (C+M(b_0-eta))/C'.

Choose C first large enough to meet the 3/2 slope strictly and to cover the variable shifts, then C' large enough for the other strict inequality. The input need not have perfect completeness. Only the lower comparison by sectors and the upper dressing are needed for decision. No fixed-depth decoder of arbitrary complex circuits is asserted. Removing parallel clauses is separate from making the topology independent of the instance or amplifying a vanishing promise gap.
