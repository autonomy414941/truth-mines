# The complexity of biclique homomorphism profiles

For finite simple undirected graphs, deciding equality of the numbers of homomorphisms from **all complete bipartite graphs** is $\mathsf C_{=}\mathsf P$-complete under deterministic polynomial-time many-one reductions. The hardness already holds on bipartite targets, with their bipartitions forgotten. It also holds if the tests are restricted to balanced bicliques $K_{s,s}$. On bipartite targets the same completeness classification holds for tests by all cographs. This answers the biclique question posed immediately before Theorem 7.1 of Curticapean, Neuen, Nikabadi, Seppelt and Young. [Primary sources](sources.md)

## Reusable core & next barrier

The reduction extracts the vertex-cover polynomial from a bipartite incidence graph by substituting a negative activity. Cloning produces the interpolation nodes. Every interpolation cofactor is a product of elementary differences, each realized by changing the edges at a single vertex. A balanced tree of products converts this signed calculation to two ordinary graphs of polynomial order. Their difference of mixed biclique polynomials factors in the two shore variables. This last feature lets balanced homomorphism tests detect it even after forgetting the shores.

A single polynomial-size biclique suffices to test equality of the full profile at any fixed target order (Theorem 2). Counting its maps is the expensive step. These results leave the polynomial-time graph isomorphism problem open. For unrestricted targets, the cograph result gives hardness; a matching upper classification and the complexity for larger fixed bounds on cliquewidth are separate questions.

## The statements

Write $G\equiv_{\mathcal F}H$ if $\hom(F,G)=\hom(F,H)$ for every $F\in\mathcal F$. Homomorphisms preserve edges and are counted as maps on a labelled source. Let $\mathcal B=\{K_{s,t}:s,t\ge0\}$ and $\mathcal D=\{K_{s,s}:s\ge1\}$. Zero shores in $\mathcal B$ include all edgeless tests. A language is in $\mathsf C_{=}\mathsf P$ if membership is equality of two polynomial-time nondeterministic accepting-path counts. All reductions below output adjacency lists or matrices of ordinary unweighted graphs.

**Theorem 1.** Each of $\equiv_{\mathcal B}$ and $\equiv_{\mathcal D}$ is $\mathsf C_{=}\mathsf P$-complete, both on arbitrary graphs and on bipartite graphs. For tests by all cographs the problem is $\mathsf C_{=}\mathsf P$-complete on bipartite targets and $\mathsf C_{=}\mathsf P$-hard on unrestricted targets.

**Theorem 2.** For two targets of the same order $N\ge1$, equality on the single test $K_{4N^2,8N^4}$ is equivalent to $\equiv_{\mathcal B}$. For $N\ge1$ and targets of orders at most $N$, equality on $K_{4N^3,4N^3}$ is equivalent to $\equiv_{\mathcal D}$.

### One test and the upper bounds

For positive $s,t$, classify maps from $K_{s,t}$ by the ordered pair $(A,B)$ of nonempty image sets. They are disjoint and completely joined in the target. The number for a given pair is $U_s(|A|)U_t(|B|)$, where the number of onto maps to $a$ fixed points is

$$U_s(a)=\sum_{i=1}^a(-1)^{a-i}\binom ai i^s.$$

Thus a difference of two homomorphism counts has the form $\sum_{1\le i,j\le N} c_{ij} i^s j^t$ with integers $c_{ij}$ independent of $(s,t)$. Its coefficient norm is at most $2\cdot5^N$: for one target the sum over eligible ordered pairs of $2^{|A|+|B|}$ is at most $(1+2+2)^N$. In the balanced case group coefficients by $ij\le N^2$. If a nonzero coefficient remains, the largest occupied base dominates at exponent $4N^3$. Every smaller base has ratio at most $\exp(-1/N^2)$ to the largest, and $2\cdot5^N e^{-4N}<1$.

For the full profile use bases $i j^{2N^2}$ and exponent $4N^2$. In increasing lexicographic order of $(j,i)$ the ratio of any earlier base to a later one is at most $e^{-1/N}$. Within a single $j$ use $(i-1)/i$; across different $j$ use $N(1-1/N)^{2N^2}\le Ne^{-2N}\le e^{-1/N}$. Thus the largest nonzero term again dominates. For $N=1$ there are no smaller bases. Edgeless tests agree at equal target order. This proves Theorem 2. Each test has polynomially many vertices, hence its homomorphism count is a $\#\mathsf P$ function by guessing a vertex image for each source vertex. Take $N$ to be the maximum of 1 and both target orders. For $\mathcal B$ first reject unequal orders. This proves membership in Theorem 1.

### A counting-hard starting problem

Write $C_G(x)=\sum_k c_k(G)x^k$ for the clique polynomial, including the empty clique. We give the many-one argument because the published clique-profile completeness theorem (Böker, Chen, Grohe and Rattan, Theorem 18) is stated for **Turing** reductions. We use their Corollary 14 and the tensor-product filter from their proof of Theorem 2.

Every pair of $\#\mathsf P$ counts can be given by two Boolean verifier circuits with fixed-length binary witnesses and unique gate values. Indeed one may encode each accepting path by its branch bits with forced zero padding, rejecting invalid branch codes; deterministic polynomial-time verification unrolls into a polynomial-size circuit. For each circuit form a part for every input bit and every fan-in-at-most-two gate. Vertices of a part are the satisfying local assignments of wire bits (both choices in an unconstrained input part); impose output bit one in its part. Parts are independent sets. Between different parts put an edge exactly for consistent assignments on overlapping wires. Pad both constructions to the larger part count $k\ge1$ with compatible singleton parts (use at least one output part). Each $k$-clique then meets every part and specifies exactly one accepting witness. Denote the graphs by $X,Y$.

Corollary 14 constructs in polynomial time $U,V$ with $C_U-C_V=x^k$. Here is also a direct polynomial-size construction. Write $+$ for the ordinary graph join. Joining multiplies clique polynomials, while disjoint union adds them and subtracts one. Thus $((A+C)\sqcup(B+D),(A+D)\sqcup(B+C))$ represents the product of the differences for $(A,B)$ and $(C,D)$. Start from $k$ copies of $(2K_1,K_1)$, each representing $x$, and multiply along a balanced binary tree. Each of the $k$ pairs is copied at most $2^{\lceil\log_2 k\rceil}$ times, so the order is $O(k^2)$.

In the categorical graph product $X\times U$, homomorphism counts multiply. Since $\hom(K_i,X)=i!c_i(X)$, the difference $C_{X\times U}-C_{X\times V}$ is $k!c_k(X)x^k$. Combining such differences by **disjoint union** gives the pair $(X\times U)\sqcup(Y\times V)$ and $(X\times V)\sqcup(Y\times U)$, whose clique polynomials agree exactly for equal witness counts. The constant terms cancel. This proves the required many-one hardness of comparing clique polynomials.

### Encoding the vertex-cover polynomial

Take two clique-polynomial inputs and pass to their ordinary complements $G,H$. Equality now means equality of independence polynomials $I_G,I_H$. Check vertex and edge counts first: unequal orders or unequal edge counts already give unequal clique polynomials in the original inputs (use coefficients of degree one and two). Return fixed unequal output graphs $K_{1,1}$ and two isolated vertices in these cases. If orders and edge counts agree and the complements have at most one edge, return two copies of $K_{1,1}$. Henceforth write $n=|V(G)|=|V(H)|$ and $m=|E(G)|=|E(H)|\ge2$.

For a graph $G$ define
$$Q_G(x,u)=\sum_{S\subseteq V(G)} x^{|S|} u^{|E(G[V(G)\setminus S])|}.$$
Then $Q_G(x,0)=x^n I_G(1/x)$, interpreted polynomially. For a bipartite graph $A$ with specified left and right shores let $P_A(x,y)$ count independent subsets by their two sizes. Put $z=1+y$. Form $A_j(G)$ with the original vertices on the left and $j$ copies of each edge on the right, adjacent to its two endpoints. Then $P_{A_j(G)}(x,y)=Q_G(x,z^j)$, including $j=0$. Choosing the left subset leaves exactly the clones of its unhit edges free.

A **pair** $(A,B)$ of such graphs with the same corresponding shore sizes represents $P_A-P_B$. Swapping entries changes the sign. Disjoint union multiplies individual polynomials. To add pair differences, use the bipartite join $A\bowtie C$ that adds all edges between opposite shores of different summands. Every independent set meeting both shores lies within one summand. Indeed, any selected opposite-shore pair must lie in a common summand and forces all other vertices selected into that summand. The axis contributions depend only on the two shore sizes. Consequently $(A\bowtie C,B\bowtie D)$ represents $(P_A-P_B)+(P_C-P_D)$ whenever both input pairs match in sizes internally. To multiply differences, sum the two pairs
$$
(A\sqcup C,A\sqcup D),\qquad (B\sqcup D,B\sqcup C).
$$
This gives $(P_A-P_B)(P_C-P_D)$, again with equal shore sizes in the output pair. Each child pair occurs twice. A product of $r$ pairs formed by balanced binary splits has depth $\lceil\log_2 r\rceil$, so each input occurs at most $2r$ times. A sum uses each input once. This bound counts actual vertices after expanding all operations.

### Interpolation by ordinary graphs

In the variable $z$ put $D_m(z)=\prod_{0\le a<b\le m}(z^b-z^a)$. For $0\le j\le m$ define
$$
b_j(z)=(-1)^j z^{\sum_{h\ne j} h}
\prod_{\substack{0\le a<b\le m\\a,b\ne j}}(z^b-z^a)
$$
where $h$ ranges over $\{0,\ldots,m\}$. For every $Q$ of degree at most $m$ in $u$,
$$
\sum_{j=0}^m b_j(z)Q(x,z^j)=D_m(z)Q(x,0).
$$
This is Lagrange interpolation over $\mathbb Q(x,z)$ at the $m+1$ distinct nodes $z^j$, evaluated at zero and cleared of denominators. The numerator has sign $(-1)^m$ and the denominator at node $j$ has $m-j$ reversed differences. The cleared identity is polynomial.

For each $a<b$ a graph pair on one left and $b$ right vertices represents $x(z^b-z^a)$: take the empty-edge graph first, then join its left vertex to $b-a$ of the right vertices. There are $q=\binom m2$ factors in the product omitting $j$, independent of $j$. Multiply their pairs and $(A_j(G),A_j(H))$ by balanced splits. Add $\sum_{h\ne j}h$ isolated right vertices to each entry to multiply by the corresponding power of $z$, and swap the entries for odd $j$. Sum these $m+1$ pairs by bipartite joins. The resulting actual pair $(U_+,U_-)$ satisfies
$$
P_{U_+}(x,y)-P_{U_-}(x,y)
=F(x)D_m(1+y),\qquad
F(x)=x^q\big[Q_G(x,0)-Q_H(x,0)\big]. \tag{1}
$$
Each term has $q+1$ input pairs with total order $O(n+m^3)$, then $O(m^2)$ vertices of padding. The entire output has order $O((m+1)^3(n+m^3))$ by the balanced-split bound. All edges can be listed in polynomial time. This constructs a single pair of graphs from the input; it requires no counting queries.

### Forgetting the shores

Output the **bipartite complements** of $U_+$ and $U_-$, complementing across their chosen shores only and then discarding the shore labels. For $s,t>0$ each map from $K_{s,t}$ chooses one of the two orientations. A pair of nonempty support sets in that orientation forms a complete bipartite subgraph of the output just when it was independent before complementation. Thus the homomorphism-count difference is obtained from the mixed part of (1) by applying $T_s\otimes T_t+T_t\otimes T_s$, where $T_s(x^i)=U_s(i)$ for $i\ge1$ and $T_s(1)=0$. Both factors of (1) have zero constant term. The outputs agree in order.

If $I_G=I_H$, (1) vanishes and all tests agree. Otherwise both factors are nonzero. On a balanced test the difference is
$$2 T_s(F)T_s(D_m(1+\cdot)).$$
For any polynomial $f$ of positive degree $a$, $T_s(f)/a^s$ tends to its leading coefficient as $s\to\infty$. This follows immediately from the onto-map formula, including $a=1$. Therefore all sufficiently large balanced tests distinguish the outputs. This proves both hardness statements. In general balanced tests give a strictly weaker equivalence: $K_{2,2}$ plus an isolated vertex and $K_{1,4}$ agree on every $K_{s,s}$, while $K_{1,2}$ gives counts $16$ and $20$.

Finally a connected cograph mapping to a bipartite target is itself bipartite. A connected bipartite cograph is a biclique: a nonadjacent opposite-shore pair would start an induced four-vertex path along a shortest path. Include the single vertex and multiply counts across components. Thus on bipartite targets the cograph and full biclique equivalences coincide (Curticapean et al., Fact 7.2 and Lemma 7.3). This completes Theorem 1.

## Exact checks

Run `python3 -E -B -O verify.py` and `python3 -E -B -O independent.py` from this directory. The computational checks replay finite instances of the identities and include controls for incorrect signs, shore handling and distinguishing power. The reductions and all-order assertions are proved above.
