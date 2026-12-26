# A single expanding degree-six family against both orders of depth selection

Paper theorem, 26 December 2026. The construction uses the binary input of PhaseSeparation.md, the probability proofs of PhaseBound.md and FiniteTail.md, the real case of CSSConstruction.md and the simulation in UnitDegree.md. This note combines them, giving a common physical Hamiltonian family **before both end depths are selected**. It also gives a version with polynomial-time generation.

## 1. Result

Take any finite number of wires initially zero. In chronological order apply a depth-D circuit, any global Clifford, Pauli rotations interleaved with any further Cliffords, a depth-d circuit, and discard any subset down to N output wires. A layer at either end permits any disjoint one- and two-qubit gates, at arbitrary connectivity. R denotes the dimension of the binary span of the rotation axes transported through subsequent middle Cliffords, ignoring phases. Earlier rather than later transport gives the same dimension by a common invertible change of coordinates. Both end circuits may act on the entire width. The statements include mixtures of such preparations with the indicated upper bounds.

There is a sequence, for **every sufficiently large N**, of simple bipartite graphs on N qubits, maximum degree at most six, with edge expansion bounded below by one positive constant. Each edge has just one unit clause (I-sigma P_u P_v)/2 for P=X or Z and sigma in {+1,-1}. There are no fields. Write H_N for their average and lambda_N for its lowest eigenvalue. We can take

    1/8 - 1/N <= lambda_N <= 1/8.

The following hold on this one sequence.

* For **every fixed D,d** there are eps,b,c>0 such that, eventually in N,

      R <= b N   implies   Pr[H_N <= 1/8 + eps] <= exp(-c N).                 (G1)

* For **every fixed d** there are eps,c,c',b>0 such that, eventually in N,

      2^D <= c log log N,   R <= c (log N)^b
                imply   Pr[H_N <= 1/8 + eps] <= exp(-c' (log N)^b).          (G2)

The constants in the two assertions can differ. In particular the cut in (G2) precedes D. All eps can be taken rational with 0<eps<1/16. Each pair of thresholds lies strictly inside a<b<min(3a/2,1/4+a/2). The probability refers to the spectral measure. It controls even a postselection event whose successful normalized state has small enough average excess above the minimum, by the elementary bound in Section 6.

In a second version the signed graph is specified in polynomial time, with the same graph conditions, lambda_N between two positive constants strictly below 1/2, and the events in (G1)-(G2) replaced by H_N<=lambda_N+eps. For the fixed 1/8 version our last padding step uses ground energies. We make **no polynomial-time generation claim** for that calibration.

Thus vanishing excess density on this fixed interaction family is impossible at any fixed pair of depths with sublinear transported rank, even with unlimited discarded ancillas. The proof yields no single positive excess working for every d. This distinction matters for NLSS. Nor does hard preparation at a given depth provide decision hardness for QMA.

## 2. Each individual block

Fix j>=1. We need two sequences of signed graphs, each with the following data.

1. The graphs are simple bipartite, with unit XX or ZZ clauses of either sign, maximum degree six and a linear number of edges.
2. There is a set of reference vertices of degree at most four, each used only in a specified axis. Every vertex lies within distance two of a reference.
3. There is a fixed excess e_j>0 in **extensive cost per vertex** above the true minimum. On the first sequence, at depths at most j,j, the event that the cost is <=minimum+e_j n on n vertices has probability at most exp(-c_j n) for R<=b_j n, with c_j,b_j>0. The second sequence has the same assertion at final depth j with the growing initial depth, rank and rate in (G2), in units n and with its own positive constants.
4. Each sequence can fill an allowance of B vertices to within a fixed positive factor for every sufficiently large B. Its construction for given B has polynomial running time with an exponent independent of j. The factor and time constant may depend on j. A separate finite program per j and sequence is sufficient.

Here is a justification including the precision and the extra frame layers. Use PhaseSeparation.md Sections 2-4 with terminal depth j+2 and the binary group sizes q^(2t)(q^(4t)-1) at a fixed power of two q. For the first sequence take initial depth j in PhaseBound.md. For the second sequence use FiniteTail.md, whose hypotheses for this binary input are checked in PhaseSeparation.md Section 4. These give real rational frustration-free families with a finite list of local templates, bounded degree and locality, and upper bounds on the probability of the spectral event H<=e n_0 on n_0 physical qubits for some e>0. Use a separate e for the two sequences. Their minima are zero. All extra output wires outside the n_0 are arbitrary.

For clarity the real case of CSSConstruction.md first gives a signed unit list L with m_1=Theta(n_0) clauses, n_1=Theta(n_0) vertices and fixed maximum degree, with parallel occurrences allowed. It satisfies, up to the four reference frames, for shift h_1 and scale a_1>0,

    min L <= h_1 + a_1 eta n_0,
    L_r >= h_1 I + a_1 (F_r* H F_r - eta n_0 I).                            (G3)

Here eta<e/8. Indeed the full-space inequalities of the three squares compose by positive multiplication and addition, and the trial upper bounds compose on all old inputs. For the real templates no imaginary reference registers are necessary. All matrix entries, Pauli coefficients and grid denominators come from fixed finite lists after the constants of each round are chosen. Fields use classical reference vertices. Their majority sectors compare by a product of Paulis on all pre-reference qubits. On the original H this restricts to the indicated frame. Additive scalar shifts are retained. Clause and vertex counts can be bounded above and below by fixed multiples of n_0 by keeping the old vertices and padding with satisfiable edges.

The exponential band estimate in UnitDegree.md Section 8 applies directly to (G3), using u=e, t=e/2. It requires just the local bounded-degree sums after fixing the reference sector. In particular Pr[L<=min L+a_1 e n_0/4] is bounded by a constant times the maximum of the four target probabilities plus an exponentially small term. Passing a product Pauli to the end of the preparation costs at most one terminal layer. The old-system event is measured ignoring arbitrary additional wires. For both sequences this gives the claimed type of estimate on L with an extensive excess e_1 n_1 for some e_1>0, and terminal depth j+1. Shrink the allowed linear rank, or the constants in (G2), by fixed factors to account for sizes and prefactors.

Next apply UnitDegree.md to L with accuracy <e_1/8. Exactly the same comparison gives the claimed block estimates with terminal depth j and some e_j>0 at the new size. Its new reference graphs have maximum degree three before adding ports. Every chain spin has a field, every tree vertex has a field, and a center is adjacent to a terminal with a field. Hence the new references satisfy condition 2, regardless of the form of the previous list L. The cuts here are only used relative to the true minima. There is no need for within-block padding to rational thresholds.

The unexpanded target sizes have bounded consecutive ratios. Each of the two simulations has a fixed linear overhead for each j and type. For an allowance B use the largest original size whose fixed upper size estimate fits B. This gives condition 4. For the running-time claim, the binary check incidence lists use the fixed explicit group of PhaseSeparation.md and local bases of constant size. Systematic reduction for the single-bit Hadamard choices uses at most cubic binary arithmetic work in the length. All subsequent relabelings and simulations use one of finitely many templates, of fixed size for the program. All finite choices for one program may be hardwired. The reference graphs of UnitDegree.md Section 7 use only the fixed modular graph, path replacement and fixed-radius searches. Even quadratic searches on all pairs of vertices suffice with the slots already chosen. These operations, including writing and sorting edge lists and integer labels, admit a fixed polynomial exponent independent of j. There is no uniform bound claimed on the onset of these estimates or the template sizes.

## 3. One list of programs, with no unknown cut as advice

For existence alone one may just allocate geometrically decreasing fixed positive fractions to the two sequences for each j. We give more detail to obtain uniformity without knowing any upper bound on the necessary simulation accuracies.

Enumerate finite deterministic programs by length and then lexicographically. At size N allow program i>=1 at most

    B_i = floor(N / 2^(6+i))

vertices. Ignore zero allowances. Simulate each with input B_i for at most N^C steps for one sufficiently large absolute exponent C, also permitting the fixed polynomial overhead for a universal machine. Use its output only if it describes graph data as in conditions 1-2, where we check the finite requirements only. Concretely check that the vertex number is at most B_i, that the edge list is simple with a bipartition and allowed labels, the maximum degree is at most six, each designated reference has the assigned axis on every incident edge and degree at most four, and every vertex lies within distance two of a reference. Empty outputs may be ignored. No spectral condition is tested.

The disjoint union of all accepted outputs, called the core, occupies n_0<=N/64 vertices. For each fixed j and type a correct finite program in this list eventually always finishes, giving at least delta_j N vertices for some delta_j>0. The list can also contain arbitrary other outputs. The construction below never requires the minimum of a spurious output to occur for a special assignment of its references.

## 4. A connected expanding host with an exact minimum formula

Take a fresh base graph from UnitDegree.md Section 7, of maximum degree three with a common proper bipartition and edge expansion h>0. Use the largest size H<=N/8 in that construction, so H>=N/16 for large N by the ratio tending to one. All base edges are ferromagnetic Z pairs. In what follows orient each core bipartition once. Each reference has a separate attachment to a distinct base vertex, with the correct parity. This is possible even if all attachments ask for the same side, since n_0<=N/64 and each base side has H/2 vertices.

* For an X reference use a path of two edges, of axes X then Z, ending at the chosen base vertex of the same side. For fixed endpoint signs x,z the cost on its private bit is I-(x X+z Z)/2, with minimum k_X=1-1/sqrt(2).
* For a Z reference use a path of three edges, of axes Z,X,Z, ending on the opposite side. For signs z,w the cost on the two private bits is (3I-z Z_1-X_1 X_2-w Z_2)/2. Its minimum is k_Z=(3-sqrt(5))/2. Indeed conjugation by X on each individual bit removes the corresponding endpoint sign. In the two parity sectors the largest eigenvalues of Z_1+X_1 X_2+Z_2 are sqrt(5) and 1.

Both minimum costs are **independent of all endpoint signs**. Each path Hamiltonian commutes with the entire core and with the base Hamiltonian, including other paths, since only the specified axis is used at a shared vertex. Neither equality nor independence of the core's reference signs is required. Every core minimum can be achieved in some joint reference sector because its reference observables commute with it and with each other.

Set T=floor(N/5). Add T disjoint Z four-cycles. Each is either wholly ferromagnetic or has one unfavorable edge. Give each cycle one incoming ferromagnetic Z edge, from the base or the previous cycle of a short branch as specified below. At fixed incoming sign the edge can be satisfied with a minimum-cost cycle of either type. Its minimum cost is zero or one, respectively.

Here are the precise attachment and size conventions. After reserving the core, its paths, the base and all 4T cycle vertices, the remaining count L is nonnegative because

    3 n_0 + H + 4T <= (3/64 + 1/8 + 4/5) N < N.

Give each base vertex one ordered list of cycles, distributing them as evenly as possible. Join the first by the single edge to the base. For each later cycle join it to the preceding cycle at a different vertex from the preceding cycle's incoming edge. These are the short branches used for the connections above. The endpoint signs can be extended recursively. Orient the bipartitions down each branch. Use all remaining L vertices in simple Z paths, one per base vertex as needed, distributing their lengths as evenly as possible. These paths all have zero minimum for either starting sign. A base vertex uses at most three base edges, one reference attachment, one cycle branch and one path. A cycle vertex uses at most three edges. Each old reference has gained only one edge. The graph is simple, bipartite and has degree at most six.

Every vertex is within an absolute bounded distance r of a base vertex. In fact a core vertex needs at most 2+3 edges, and the added branches have bounded lengths by H>=N/16. This gives **uniform edge expansion**. Partition the graph into connected cells by a multi-source breadth-first search from all base vertices, each cell containing one base vertex and having size at most K=1+6+...+6^r. For any cut of boundary size b, at most b cells are split. The cut on the base has boundary at most b, so its smaller side has at most b/h base vertices. The side of the original cut containing these vertices has at most K(b/h+b) vertices. This proves the stated expansion even if the core programs were chosen adversarially.

Write M for the total number of edges, E for the minimum total cost of the core, and r_X,r_Z for its reference counts. If t cycles have an unfavorable edge, the exact ground cost in extensive units is

    E_tot = E + k_X r_X + k_Z r_Z + t.                                        (G4)

Each summand has the indicated lower bound, and simultaneous attainment follows from a minimizing sector of each block, a constant base sign and private path ground states. In particular the fixed choice t=floor(T/2) gives the polynomial-time version of the construction. Its minimum density is bounded away from zero and from 1/2 by (G4), since E<=3 n_0/2 by normalized trace.

For the common rational cut use

    t = floor(M/8 - E - k_X r_X - k_Z r_Z).

There are enough cycles. In fact E+k_X r_X+k_Z r_Z <=(5/2)n_0, and

    N <= M = N + (#core edges) - n_0 + (#base edges) - H + r_X+r_Z + T
           <= N + 3 n_0 + H/2 + T

for large N. For the lower bound use connectedness and the T edge-disjoint cycles. In particular M/8<T by a fixed linear margin. Thus 0<=t<=T for all large N. The count can be determined by finite algebraic computation. By (G4) the average minimum is in (1/8-1/M,1/8]. The computation here may be expensive.

## 5. Spectral comparison with one block

For any one selected block i of extensive cost A_i, the total cost decomposes into A_i and a commuting rest with minimum exactly E_tot-min A_i, by the same sector argument. Equivalently the lower inequality after subtracting the minima holds and commutation gives

    1[M H_N <= E_tot + x] <= 1[A_i <= min A_i + x] tensor I                   (G5)

for every x>=0. No tensor-product hypothesis on the tested state occurs. The reduced output on this block is a legal preparation in the same model at the same width, since one may simply discard all other output wires.

For (G1) fix j>=max(1,D,d), choose its first type of block and take eps small enough that M eps+1 <= e_j delta_j N. Here one may use M<=3 N. Choose b small enough that b N<=b_j delta_j N. By (G5) and the block estimate the probability is <=exp(-c_j delta_j N). The extra one in the first inequality accounts for rounding (G4). The polynomial-time relative version needs no rounding allowance. For (G2) choose j>=max(1,d) and use the second type. For fixed delta_j the inequalities log(delta_j N)>=log(N)/2 and log log(delta_j N)>=log log(N)/2 hold eventually. Decrease the constants accordingly. This proves both conclusions.

## 6. Consequences and limits

If a prepared state has average cost <=lambda_N+eps/2, its probability inside lambda_N+eps is at least 1/2 by Markov applied after subtracting the minimum. The same reasoning for a conditional output of a successful branch shows that its success probability is at most twice the unconditional band bound whenever its conditional average is this low and the unconditional output obeys the preparation model. Thus the obstruction also covers mixtures, or postselection of sufficiently large probability within that model. It is independent of the number of qubits thrown away. The theorem does not give a bound for unrestricted adaptive corrections.

A useful comparison is the finite-depth order considered by Parham [arXiv:2504.19966v2](https://arxiv.org/abs/2504.19966), and the bounded-degree circuit bounds of Wei, Han, Li and Liu [arXiv:2609.40220v1](https://arxiv.org/abs/2609.40220). The hard side here is the order with a single full Clifford stage between the two arbitrary end circuits, together with the stated extra rank budget. No claim against two separated full Clifford stages with unrestricted intervening parallel gates is made. Connectivity and expansion here are those of the physical unsigned graph. The connection terms can attain their minima in every reference sector, so no inference about energy barriers, spectral gaps or logical interaction between different blocks follows from this expansion.

In particular (G1) does not furnish one fixed positive gap for unbounded choices of both end depths. The positive size fraction of the selected program and its physical scales can tend to zero with j. The question of one such gap, the general NLSS conjecture and QMA hardness at constant gap remain open here.
