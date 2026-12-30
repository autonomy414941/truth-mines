# Proof of the robust width criterion

[Statement, upper bounds and attribution](README.md) · [Four finite lemmas](../../TruthMines/Results/RobustCarving/README.md)

We use the notation of the statement. Write ZR for [Zhu and Ren, v2](https://arxiv.org/abs/2612.29936v2). All entropies are in bits. The external inputs are ZR Theorem 2.1, Lemma 2.3, Proposition 2.4 and Theorem 5.1. This proof gives the reductions and estimates for using those results with errors.

## 1. Starting with the selected table

First reduce the one-hot case to the coefficient sum $Y_h$. Suppose A is the table of values on all-present inputs. The [anchor argument](../functional-screening/README.md#5-only-one-hot-inputs-are-needed) gives an anchored difference on a subset S, obtained from a fixed anchor z. It retains at least $M/2^n$ hits and has support ratio at most $6^n R$. This works for different alphabets at the different positions. Swapping any subset of letters between two uniform words preserves the uniform product law.

If $t=n-|S|$ positions are omitted, let u be the total number of incidences at those positions. A cylinder on those free positions contains $q^u$ words. At most $q^{u/2}$ are valid, since only hyperedges completely contained in the omissions have free labels and each uses at least two incidences. As $u\ge t$,

$$
t\le 2\log_q(6^n R)=o(n).
$$

Use the affine substitution of the anchor argument and multiply by a linear sum in each omitted block. The circuit, program or formula gains $O(n)$ operations or edges, and the degree allowance becomes $n+h+t$. For a program append the linear sums in series. The resulting mixed difference is the selected component. In the closure the component map is fixed **after** choosing S and z for the limiting table. It is linear and has the stated realization on every approximant. We may therefore use $Y_h$ throughout, with $h=o(n)$ and (1) of the statement. Ordinary projected coefficients need no reduction.

### Turning hyperedges into paired ports

Set
$$
p=\operatorname{lcm}\{\tbinom j2:2\le j\le L\},\qquad
u=\lfloor w/p\rfloor,\qquad Q=2^u.
$$

Discard finitely many parameters with $u=0$. In each hyperedge independently keep a uniform subset of $Q^p$ letters, by setting all variables with any other labels to zero. Some choice keeps at least the original relative hit fraction, by expectation. The support ratio increases by at most $(q/Q^p)^m\le 2^{pm}$. Since $m\le Dn/2$ and $u\to\infty$, in base Q the logarithmic loss is still $o(n)$. The restriction acts entrywise, including for a table in the closure.

Identify the kept alphabet with p registers of size Q. In a hyperedge of order j, distribute these registers equally among its unordered pairs. This gives a multigraph G with one edge per register. Denote its number of edges by $e=pm$ and its degree bound by $\Delta=pD$. Every vertex has at least one incident edge. At each vertex forget all registers of an incident hyperedge except those allocated to pairs containing that vertex. This is a **local linear map on the table indices**. Send each original basis letter to its reduced letter times a scalar chosen separately for this original letter and vertex.

The support can be made exactly the image of the old support. For each nonempty fiber its new entry is a nonzero polynomial in the scalars, since different old words give distinct monomials. Choose a simultaneous nonvanishing specialization in the algebraic closure. This prevents cancellation even in small characteristic. The image of the original valid words is precisely the assignments that agree at the two ends of each graph edge. The map on valid words is bijective.

Use M and R from now on for the resulting support, relative to these valid assignments. Thus

$$
M=Q^{e-\theta},\qquad \theta=o(n),\qquad \log_Q R=o(n).
$$

These local maps are applied to external indices **after** expanding the circuits into networks. They need not commute with Boolean evaluation. Norms or values of coefficients play no further role.

Deleting r edges of G and then deleting every affected original hyperedge removes at most r hyperedges. The intact hypergraph then has at most the corresponding graph width or component bound. Every crossing intact hyperedge has a crossing pair, and the connected components agree before any deletions. This explains why proving the necessity on G suffices.

## 2. Network expansions

A network has vertex tables, external indices each at one vertex, and independent internal labels each visible to the vertices incident with it. Multiply the tables and sum over the labels. A label may be shared by more than two vertices. We use **fixed lists of types** of networks, with arbitrary vertex tables and zero padding. The table lies in the closure of sums with one term per listed type. This is important for ZR's field transfer.

Fix the positive exponents in one contribution to $Y_h$. There are $\binom{n+h}h$ choices. At most h positions repeat, and their total exponent is at most $2h$. Treat variables at repeated positions as the coefficient ring. Denote the remaining positions by V, the clean letters. For large n there are at least two. We describe expansions for their ordinary coefficients. All polynomial operations here are valid over the coefficient ring.

### General circuits

For a product gate and a nonempty set of clean letters, split them disjointly between the predecessors. Follow all terms in which just one child receives a nonempty set, putting the other's constant coefficient in the multiplier. Additions and subtractions give signed choices. Stop at the first product with a nonempty split. For two or more letters an affine input gives zero. The total path multiplier from a current operation to a given splitting gate is independent of the values of the letters, as only empty coefficients occur before the split. It may depend on the circuit and the repeated variables. The acyclic order makes all path sums finite.

Group by the plane full binary tree of nonempty splits and the bijection of its leaves with V. On each tree edge use a label of size at most s, the splitting gate at its parent. Enforce equality on the two child edges at that parent. At the root the current operation is the output. At every other internal node the incoming label and the child's left or right position specify the current predecessor. Its local table is the path multiplier to the selected split, zero for inadmissible choices. A singleton leaf uses the ordinary one-letter coefficient at its indicated predecessor, including an affine input. This reproduces the full coefficient by induction over the split tree. Even a repeated use of the same gate on different paths requires no larger label.

### Algebraic branching programs

Expand each path product by selecting the edges that contribute clean letters. Each such edge contributes exactly one. Group by the permutation of V encountered on the path. Between consecutive selections use the sum of all intervening path weights with clean variables set to zero, including a length-zero path when appropriate. The source and sink give the two end factors. This is a path of tables, one per letter, with an edge label of size at most s specifying the preceding selected edge. For clarity, the table of a selection reads its incoming and outgoing edge names, with the outgoing name equal to that selection. It includes the intervening path multiplier and its linear coefficient. At the last selection sum the absent outgoing name locally together with the final path multiplier. Zero padding handles nonexistent edges. Thus each graph letter is at a node in one linear order.

### Formulas

A size-s binary formula can first be balanced to depth $H=O(\log(s+2))$. For example choose a subtree on between a third and two thirds of the leaves by following a larger child. The remaining context depends affinely on this single occurrence. Evaluate the context at zero and one, combine with the subtree using a constant number of operations, and recurse. Each context has at most two thirds of the original leaf count plus one. Bounded sizes are handled directly. This uses no division. Apply it to the actual formulas before closure.

Use the nested-address expansion of [Chapter II, Theorem II.5.1](https://hexagonmath.org/abs/2612.02958v3). The clean split tree and leaf bijection are as for circuits. At every internal split node t record also the length $\ell_t$ of the path from the current subformula to the first split, and share an address of $\ell_t$ bits with its whole descendant leaf set $B_t$. It specifies the sequence of child choices before the split. A leaf knows its ancestors' addresses, so knows its own remaining subformula. All signs and empty-coefficient factors of a path are put at **one** designated descendant, for instance the leftmost. This leaf can also set inconsistent addresses to zero. Summing over all address choices and types gives the coefficient. Discard types violating
$$
\sum_{t:v\in B_t}\ell_t\le H \quad(v\in V).
$$
The sets $B_t$ are intervals of the leaf order. No depth assumption was made about the original formula.

### Restoring the repeated positions

For each repeated position distribute its prescribed exponent as nonnegative integers among the vertex tables of this type. There is one term per allocation, with no multinomial coefficient. The number is at most $(2n)^{2h}$. Take the indicated coefficient at each vertex. For a positive allocation of a repeated position at a vertex, one extra label from its retained alphabet suffices to ensure the correct letter is used there. Put each repeated external letter at the origin, with an auxiliary table enforcing label equality, and connect it to the recipients. Each label has dimension at most $Q^{pD}$. The number of added labels is at most $2h$, by [incidences](../../TruthMines/Results/FunctionalScreening/README.md). For a formula this allocation is made in the leaf tables after assigning path multipliers. Now apply the local maps of Section 1 to both clean and repeated external letters.

If the original sizes are polynomial in $n+q$, the number J of network types satisfies

$$
\log J=O(n\log(2n)+n\log(2+u)).
$$

Indeed the binary trees and leaf permutations cost at most $4^n n!$, the lengths at most $(H+1)^n$ for formulas, and the exponent and allocation choices obey the bounds just proved. The underlying circuit or formula need not be fixed in a border approximation. None of its names, path coefficients, or scalar parameters affect the list. The labels of ordinary circuit or program edges have $\log_Q$ size bounded by a fixed constant A, which we take at least one. For formulas increase A if necessary to have $H/u\le A$.

## 3. A price lower bound with local errors

Index the two ends, or ports, of graph edge i by a pair of sites $+e_i,-e_i$ in $\mathbb R^e$. The sign assignment is arbitrary and fixed. The coordinates of an external letter are now separate Q-dimensional port indices. Work with the price system supplied by ZR, normalized by u. A Q-valued wire costs its Euclidean length. A register shared among sites S costs its logarithmic size in base Q times
$$
W(S)=\sqrt{2\pi}\,\mathbb E\max_{z\in S}\langle G,z\rangle
$$
for a standard Gaussian G. Only the set of sites matters, so a singleton costs zero. The output width is at most $\sqrt{4\pi\ln(2e)}$. Local linear maps and contractions at one site are free.

We show that it is impossible to place **every type**, separately, with total normalized cost at most $2e-\lambda n$ for a fixed $\lambda>0$ and all internal sites of norm at most one. The cost includes the port wires. This is the sole lower-bound fact about prices required below.

### Filtering

Fix small positive constants $\gamma,\tau<1$. For every graph edge choose an independent binary linear map on its u-bit letters with $\lceil\tau u\rceil$ output bits. Test equality of the two images. By [localScreen](../../TruthMines/Results/FunctionalScreening/README.md), a choice of these maps keeps all hits and leaves at most
$$
MR\, Q^{-\tau\gamma n}\le M/n^2
$$
entries disagreeing on at least $\lceil\gamma n\rceil$ edges. A nonzero difference has uniform image under a random binary map. Each test uses one shared label of size $2^{\lceil\tau u\rceil}$ between the two supplying vertices, by summing over the common image with two equality factors. This is exact over any field. If both ports have the same supplier, test locally. These checks add at most $2e(\tau+1/u)$ to the cost without changing J. They act diagonally on the table, so continuity gives the same network containment in the closure.

Write Ω for the masked support. Suppose one end per edge is observed, with arbitrary fixed orientations. Among words violating fewer than $\gamma n$ edges there are at most $2^e Q^{\gamma n}$ preimages per observation, by choosing the set of violations and their other letters. Set
$$
\eta=e/u+\gamma n,\quad
D_0=\theta+\eta+1/u+2e/n^2,\qquad \rho=\log_Q R.
$$

### The actual law after field transfer

For each positive integer t, ZR Lemma 2.3 supplies a prime-field array on the ports grouped across t copies. It is supported on at least half of $\Omega^t$ and nowhere else. Choose its actual uniform support law and write $H_{\rm all}$ for its entropy. For any selection A of one port per edge, write $H_A$ for the entropy of the observed registers, including all t copies. Then

$$
H_A\ge tu(e-D_0)-1,\qquad H_{\rm all}\le tu(e+\rho).               \tag{2}
$$

Indeed the full entropy is at least $t\log M-1$. Conditioned on the observation allocate weight $1/(2Q^\eta)$ per compatible near word, and $1/(2Q^{e+\eta})$ per exceptional far word, then take products over the copies. The sums of weights are at most one. The expected number of far copies is at most $2t/n^2$ since the actual law is dominated by twice uniform on $\Omega^t$. The conditional coding inequality gives (2), as in the [retention proof](../sparse-table-screening/README.md#2-entropy-after-errors-and-field-transfer). It is unnecessary for any fully valid t-tuple to survive.

### Opposite terminals and mean information

For fixed Gaussian signs let A contain the positive-height end of each pair. The absolute heights are independent of the signs. Their order is uniform, independently of their sorted values. The first e sites are the members of A in this order. The last e are their opposite ends in reverse order. For a subset S of edges let $A_S$ be their first ports and $B_S$ the corresponding second ports. Regard all registers on these sites as grouped across copies. Define
$$
f(S)=H(A_S)+H(\text{all ports except } B_S)-H_{\rm all}.
$$
It is submodular by entropy submodularity, also under complementation. Its endpoints are $f(\varnothing)=0$ and $f([e])=2H_A-H_{\rm all}$. For an ordering of the edges the increment of f is exactly the information increment of the first end minus that of the second end in the complete ordering of sites.

For fixed decreasing absolute heights, the finite **ordering** lemma bounds the mean height-weighted sum below by their arithmetic mean times $2H_A-H_{\rm all}$. In detail, exchange two adjacent positions of a uniform permutation. Submodularity shows the expected successive increments are nonincreasing. Apply Chebyshev's sum inequality to these expectations and the ordered heights. The expected arithmetic mean multiplied by $\sqrt{2\pi}$ is 2.

ZR Theorem 5.1 and (2) now lower-bound the normalized price per copy by
$$
2e-4D_0-2\rho-4/(tu).
$$

On the other hand, ZR Proposition 2.4 bounds this same price per copy by
$$
2e-\lambda n+2e(\tau+1/u)
+\frac{\sqrt{4\pi\ln(2e)}}u\log J+o_t(1)
$$
under the asserted placements. The grouped copies of a type may use joint vertex tables. The wire and shared-register costs scale linearly in their multiplicity. Take $t\to\infty$ at fixed network parameters, including n. Then let n grow. The J term is $o(n)$ by $u\gg(\log n)^{3/2}$, where here the ratio tends to infinity. We get
$$
\lambda n\le 4\gamma n+2 e\tau+o(n).
$$
Choose $\gamma,\tau$ small enough using $e\le\Delta n/2$ to obtain the contradiction.

### A useful variant

When a saving is only a positive constant rather than linear in n, the same comparison still works if the normalized network-sum cost tends to zero and the target is exact. For a single common binary test of all differences, take range P the least power of two at least $\max(1,n^2(R-1))$. It leaves at most $M/n^2$ spurious entries and requires a single shared label of size P in the closure, by [the additive degeneration](../functional-screening/README.md#4-one-shared-additive-test). In (2) take $\eta=0$ and $\rho=\log_Q(1+n^{-2})$. In place of $2e(\tau+1/u)$ use the width of the supplying sites times $\log_Q P$. Thus a saving of S before masking must satisfy
$$
S\le 4(\theta+1/u+2e/n^2)+2\log_Q(1+n^{-2})
    + W(\text{suppliers})\log_Q P
    + \frac{\sqrt{4\pi\ln(2e)}}u\log J,                           \tag{3}
$$
using a common upper bound on the supplier width. The comparison also works with different valid costs for each type by taking the smallest saving.

## 4. Circuits and branching programs

Let $a_v$ be the sum of the port site vectors for graph vertex v. For any set U of vertices,
$$
a_U=\sum_{v\in U}a_v,\qquad \|a_U\|^2=|\partial_G U|.
$$
Internal edges cancel and crossing edges give distinct unit coordinates. Initially put all internal tables at zero, for cost $2e$. If a connected piece of the computation tree containing precisely the external clean letters U moves to y, the total decrease in its port cost is at least
$$
\langle y,a_U\rangle-\tfrac12\,\operatorname{vol}(U)\|y\|^2,
\qquad \operatorname{vol}(U)=\sum_{v\in U}\deg_G(v).              \tag{4}
$$
This follows from $\sqrt{1+z}\le1+z/2$. If at most four tree edges leave the piece their additional cost is bounded by $4A\|y\|$. For several disjoint pieces, adding these charges upper-bounds even an edge with both ends moved, by the triangle inequality. Edges from repeated letters cost at most $2h p D=o(n)$ in total for sites of norm at most one.

Fix $K=\lceil(4A+1)^2\rceil$. Suppose that in the graph on the clean letters a set U as above has more than K crossing edges. This also holds in G. Move the piece in direction $a_U/\|a_U\|$ by distance $1/\operatorname{vol}(U)$. Its net saving before the repeated-letter edges is at least
$$
1/(2\operatorname{vol}(U)).
$$
This is the finite **saving** calculation. It is immaterial if other tables in the piece have no output letters.

### A tree partition

Take an integer k, fixed independently of n. Divide the binary computation tree, including its internal nodes, into disjoint connected clusters with at most k nodes and at most three external tree edges per cluster. The number of clusters is at most $32n/k$ for large n. In fact start with singletons. Merge adjacent clusters whenever their combined size is at most k and the new cluster has degree at most three in the quotient tree. At termination with at least two clusters every cluster of degree one or two and size at most $k/2$ has only neighbors of size greater than $k/2$. At least half of the clusters have degree one or two, by counting degrees in a tree. Each large cluster can neighbor at most three of these small ones. Thus at least an eighth of all clusters have size greater than $k/2$. There are fewer than $2n$ tree nodes. The finite **clusters** lemma gives the same count. For a program use consecutive intervals of k nodes in the path, with a possible shorter last interval.

In a circuit cluster orient the internal tree from its top node. Consider the clean letters in the entire cluster and in the descendant side of each internal tree edge **within** that cluster. These sets form a binary hierarchy on its letters after removal of empty and redundant nodes. Each is supplied by a connected set with at most four tree edges leaving it. In a program interval use the entire interval and all nonempty prefixes, each with at most two leaving edges. Call a cluster wide if one such test crosses more than K edges of the graph induced by the clean letters.

### The edit bound

If there are B wide clusters, delete all edges incident to their letters, and all crossing edges of each other cluster as a whole. Also delete the original graph edges touching a repeated letter. This deletes at most
$$
\Delta h+\Delta kB+32Kn/k                                         \tag{5}
$$
edges. What remains on each narrow cluster has carving width at most K using its indicated hierarchy. The disconnected clusters and isolated vertices can be joined by a binary tree above the cluster roots, with no new crossing edges. This is the content of the finite **deletion** lemma for the clean graph. In the program case concatenate the interval orders. Each prefix then cuts at most K edges, which proves the same assertion for cutwidth.

If along some subsequence reaching width K needs $\epsilon n$ deletions, choose $k>128K/\epsilon$. For all large n every type has $B\ge\epsilon n/(2\Delta k)$ by (5). Use one witnessing piece of each wide cluster. By (4) the simultaneous saving is at least $B/(2\Delta k)-o(n)$, linear in n. This contradicts Section 3. Consequently the minimum deletion count for this fixed K is $o(n)$.

## 5. Formulas

In a formula the cost is for a label shared by a whole descendant set. Charging that label across each edge would destroy the useful bound. We give the multiscale placement explicitly to handle many components.

Fix a power of two k, to be chosen in terms of A and the degree bound alone. Suppose the components of G of order greater than k have $n'\ge\epsilon n$ vertices along a subsequence, for some fixed $\epsilon>0$. Retain precisely these components. It matters that we can pay only for their addresses, even when $\epsilon$ is very small.

Bin the hits by the assignment of all edges outside these components, and include in each bin only entries valid on the discarded components. If the retained graph has $e'$ edges, there are $Q^{e-e'}$ bins, with all hits and at most the original number of errors. By the [two-count pinning lemma](../sparse-table-screening/README.md#4-shortening-with-errors) some bin retains at least half the original relative hit fraction and has support ratio at most twice R. Restrict to this bin as a local operation on the expanded tables. The result still satisfies (1) relative to the retained graph, since $n'\ge\epsilon n$. Use only its ports in the comparison of Section 3. The cost of choosing the network type is still $o(n')$.

Let V now consist of the **retained clean leaves**. Every discarded clean leaf has become a scalar table in its labels, with no external port. In the formula tree assign it to a retained clean leaf in its smallest ancestor subtree containing one, using the same leftmost choice throughout. Such leaves exist for large n since $h=o(n')$. Place each discarded leaf at its assignee's site. For any descendant set containing retained clean leaves, the set of its sites is exactly that of its retained clean leaves. A descendant set with none has just one site and width zero. Prune the tree to the retained clean leaves and suppress unary nodes for the following construction. Original nested labels may now have equal leaf sets, but the sum of their lengths along any retained path is still at most H.

For each $s=1,2,4,\ldots,k/2$ partition the ordered leaves into consecutive groups of size at most $2s$. First take maximal rooted subtrees with at most s leaves. They partition the leaves into intervals. Greedily collect these intervals from the left until the next addition would exceed $2s$, then start another group. Every group except possibly the last has at least s leaves. No descendant set of at most s leaves is split, since it lies in one maximal subtree.

For a group U use direction $a_U/\|a_U\|$ if $a_U\ne0$ and zero otherwise. Define $z_v$ as the sum, over these scales, of the direction of the group containing v times $s/k$. Then $\|z_v\|\le1$. Denote by B the size of V, so $B\ge n'-h$. For any retained clean vertex, each of its groups meets but cannot contain its component, so $\|a_U\|\ge1$. There are at least $B/(2s)$ such groups at scale s. Hence

$$
\sum_{v\in V}\langle a_v,z_v\rangle\ge \frac{B}{2k}\log k.          \tag{6}
$$

For a descendant set I of l leaves, all scales $s\ge l$ give only a common translation. At finer scales at most $2+l/s$ groups meet I, by consecutiveness and the group sizes. The width of a sum of site vectors is at most the sum of the corresponding widths, by the pointwise bound on the maximum. The Gaussian maximum estimate for vectors of norm at most one gives

$$
W(\{z_v:v\in I\})\le
  \sum_{s<l}\frac{s}{k}\sqrt{4\pi\ln(2+l/s)}
  \le C_*\,l/k                                                    \tag{7}
$$
for an absolute constant. In the last sum the dyadic ratios give a convergent bound by a constant times $\sum_{j\ge0}2^{-j}\sqrt{j+2}$. This argument uses all components at once, even if their leaves are interleaved in the formula.

Place the clean leaf tables at $t z_v$ for $0<t\le1$ and repeated suppliers at zero. By (7) and the path address budget the total label cost, excluding repeat incidences, is at most
$$
\frac{C_* t}{k u}\sum_j\ell_j |B_j\cap V|\le C_* t A B/k .
$$
The sum of the quadratic losses in (4) is at most $t^2\Delta B/2$.

Choose k with $(\log k)/2>C_* A+1$. By (6) the saving is at least
$$
t B/k -t^2\Delta B/2-o(n').
$$
The last error covers all repeat incidences, even at discarded positions. With $t=1/(\Delta k)$ this is linear in $n'$ and contradicts Section 3 on the retained graph. Crucially k does not depend on $\epsilon$. The number of vertices in components larger than this k must be $o(n)$. Delete their incident edges to finish.

## 6. Quantifiers

The comparisons work for a sequence of computation fields, since the used price bounds are uniform and the transfer is taken separately at each finite parameter. For any fixed polynomial exponent the choices of A and then K or k above are fixed before testing the deletion fraction. A failure at a fixed positive deletion fraction with all three permitted losses tending to zero relative to n would contradict the corresponding argument. Equivalently there is a fixed positive tolerance for that fraction. One can see this by choosing an increasing subsequence of counterexamples with tolerances below $1/j$ if no such tolerance existed.

For the formula condition, if bounded components can be obtained with $o(n)$ deletions at a fixed cap k, the vertices originally in components larger than k number $o(n)$ as well. Each final piece of such a component must meet a deleted edge, so at most $L k$ vertices are charged to each deletion. This explains the equivalent form used in Section 5.

## 7. No initial vertex-degree bound

The following extension takes size polynomial in $n+q$, even when the number of variables is much larger. Keep the fixed upper bound L on hyperedge size and the requirement that every vertex belongs to at least one hyperedge. Allow arbitrary vertex degrees and numbers of parallel hyperedges. Require **bounded remaining degree** as well as the indicated width or component bound after deletion of $o(n)$ hyperedges. The theorem continues to hold. In the circuit and program cases this extra condition is automatic. A leaf of a carving layout tests the degree. For a linear order any incident edge crosses at least one of the prefixes just before and after a vertex. For formulas with parallel edges, component order alone would not suffice.

The easy direction is unchanged when pinning the deleted labels. Each vertex then uses at most $q^D$ letters for D the remaining degree bound. With free affine inputs one can alternatively sum the ignored labels, although $o(n)$ deleted hyperedges still have at most $L\,o(n)$ incidences. For necessity first use the anchor reduction, which needed no upper incidence bound, to get $Y_h$.

**A rank estimate.** For every subset U of vertices let b be the number of hyperedges crossing it. We claim

$$
b\le A_0 |U|+o(n)                                                   \tag{8}
$$

uniformly over U, for a constant depending on the polynomial size bound. Use matrix flattening across U. The rank of the selected table is at most
$$
2^{n+h}(2s+2)^{|U|+h}.
$$
Indeed the output is a polynomial in at most $2s+2$ affine forms, counting all inputs to operation gates or all edge labels of a program. Regard each original variable column as its vector of coefficients in these forms. With a positive exponent pattern fixed, the row dependence of the selected coefficient is a linear combination of products of $a_v$ column entries at each position $v\in U$. This follows by substituting the forms in the polynomial and collecting the specified occurrences. Constants and all entries of columns outside U go into the multipliers. The number of ordered choices is at most $(2s+2)^{|U|+h}$ and there are at most $2^{n+h}$ patterns. The rank bound passes to the closure by minors.

Conversely let l and r count hyperedges wholly on either side. Restrict the rows and columns to internally consistent words. Each assignment to the l internal labels and the r internal labels selects a square submatrix of order $q^b$, indexed on both sides by the crossing assignments. The intended positions in it are exactly the diagonal. These submatrices partition the internally consistent part of the flattening. The two-count pinning lemma gives one with at least $M/(2q^{l+r})$ nonzero diagonal entries and at most $2(R-1)$ off-diagonal nonzeros per such entry on average.

On the nonzero diagonal positions connect two indices if either off-diagonal entry between them is nonzero. This undirected graph has average degree at most $4(R-1)$. A random ordering keeps an independent set of expected size at least the number of vertices divided by $1+4(R-1)$, by retaining vertices that precede all their neighbors and using convexity of $1/(1+x)$. The corresponding principal minor is nonsingular over every field. Thus rank is at least
$$
\frac{M}{2q^{l+r}(1+4(R-1))}=q^{b-o(n)}
$$
in the sense of a lower bound. Comparing logarithms proves (8).

**Deleting high incidences.** Choose a fixed integer $D>4 L A_0$. Let H consist of vertices of degree greater than D, and let P count the hyperedges meeting H. Then $D|H|\le L P$. Choose U a uniform subset of H. Every hyperedge meeting H crosses U with probability at least half, including when entirely inside H since it has size at least two. By (8),
$$
P/2\le A_0 |H|+o(n)\le A_0 L P/D+o(n).
$$
Consequently $P=o(n)$.

Pin one valid assignment of these P hyperedges. As in Section 5 there is a choice keeping at least half the previous relative hit fraction and increasing R by at most two. Set all variables incompatible with it to zero. Each block now has the alphabet of its remaining incidences, possibly just a singleton. Keep even singleton blocks in the expansion. At most $LP=o(n)$ positions become isolated, all non-isolated positions have degree at most D, and no further anchor reduction is required. The proof in Sections 1–5 applies unchanged. Isolated clean letters have no port cost, and every piece used in (4) for a saving has positive volume. This proves the extension including the full quantification over fields and closure.
