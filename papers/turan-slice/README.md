# Linear Boolean circuits near the Turán threshold

31 December 2026

## 1. Result

There are $m$ vertices and $N=\binom m2$ unordered edge bits. Let $1\le r<m$, $a=\lfloor m/r\rfloor$ and write $T_r(m)$ for the number of edges of the balanced complete $r$-partite graph. We consider the total monotone function

$$
 f_{m,r,w}(G)=[e(G)>w]\ \lor\ ([e(G)=w]\land [K_{r+1}\subseteq G]).
$$

Only the layer of weight $w$ can be nonconstant. The gate basis $B_2$ permits arbitrary two-input Boolean operations and arbitrary fan-out.

**Theorem 1.** For every $0\le w\le N$ with $t=T_r(m)-w$ in the range

$$
             0\le t\le 4a + a^{4/5},
$$

the full function has nonuniform $B_2$ circuits of size $O(N)$ with an absolute constant. It has monotone fan-in-two circuits of size $O(N\log(2N))$.

**Theorem 2.** For every fixed $C$ the larger window $0\le t\le Ca$ has polynomial-size monotone circuits, with the polynomial allowed to depend on $C$. For $w>T_r(m)$ only a threshold computation is needed.

In particular the proposed Turán layer and a growing interval below it cannot give superpolynomial or $\omega(N\log^2 N)$ monotone bounds for the single-layer transfer. No claim is made here about all dense weights, the full clique function, or a separation of complexity classes. This is an upper bound for a specific route. It does not appeal to relativization, algebraic oracles or a constructive large property of random truth tables.

The main point is to recover a partition **without** having it as input, even when a negative graph need not be $r$-partite. We will use a hidden partition only to prove correctness on negatives. On positives, completeness follows from an actual clique no matter how the partition recovery behaves.

## 2. How a negative graph is organized

All missing edges below are unordered pairs of different vertices. Write $H(v)$ for the closed non-neighborhood, which also includes $v$, and $d_v=|H(v)|$. Thus $d_v=m-\deg_G(v)$. Put

$$
 F(m,r)=N-T_r(m)=a m-r\binom{a+1}2,\qquad
 D_a(x)=\frac{(x-a)(x-a-1)}2.
$$

For any $r$ nonnegative integral group sizes of sum $m-h$ we have
$\sum_i\binom{x_i}2=F(m,r)-ha+\sum_i D_a(x_i)$.
Every summand $D_a(x_i)$ is nonnegative. Also $D_a(x)+x\ge a$ even for an undersized group. We will need the latter inequality at the endpoint of the linear bound.

Assume $G$ contains no $(r+1)$-clique and $e(G)=T_r(m)-t$. Choose a partition into $r$ parts $A_i$, allowing empty parts, minimizing the number $p$ of present internal edges. Let $q$ count missing cross edges.

**Stability.** We have $p\le t$ and

$$
 q+\sum_iD_a(|A_i|)=t+p\le2t. \tag{1}
$$

For completeness, the first assertion follows by [Füredi's maximum-degree construction](https://arxiv.org/abs/1501.03129) (Theorem 1 and Corollary 2). Choose a maximum-degree vertex of the remaining induced subgraph. Remove it and all its remaining non-neighbors as one part $U$, leaving $W$. The chosen vertices are pairwise adjacent, hence at most $r$ parts are needed. Every vertex of $U$ has degree at most $|W|$ in the current graph, so $2e(U)+e(U,W)\le |U||W|$. Summing shows that the internal edge count of this partition is at most the difference between its complete multipartite edge count and $e(G)$, at most $t$. The minimizer does at least as well. The identity in (1) counts missing edges.

**Transversals.** If each of some distinct parts offers at least $z>0$ candidates and $q<z^2$, one can pick a clique meeting all these parts. Independently choose one candidate per part uniformly. Any missing cross edge is selected with probability at most $1/z^2$. A union bound suffices, including the empty collection.

Let $p_v$ be the number of neighbors of $v$ in its part, and $q_v$ the number of its missing cross edges. By moving $v$ to any other part, optimality gives at least $p_v$ neighbors in that part as well. Hence $p_v^2\le q$, since otherwise the transversal argument applied to neighbors in all $r$ parts would extend $v$ to a forbidden clique. For $t=O(a)$ this and (1) give uniformly

$$
 |A_i|=a+O(\sqrt a),\qquad
 p_v=O(\sqrt a),\qquad
 d_v=|A_i|-p_v+q_v,\qquad
 \sum_v q_v=2q. \tag{2}
$$

### A constant list of possible exceptional sets

Fix an integer $c\ge1$ and a constant $0<\xi\le1$ with $t\le(c-\xi)a$. For Theorem 1 take $c=5,\xi=1/2$ for all sufficiently large $a$. For Theorem 2 use $c=\lfloor C\rfloor+1$ and $\xi=c-C$. All unspecified constants may depend on $c,\xi$. Bounded $a$ is handled separately in Section 7.

Set $z=1+\lfloor 2\sqrt t\rfloor$. By (1) and (2), $||A_i|-a|\le z$ and $p_v<z$. Take the integer parameters

$$
 R=\left\lceil512(c+1)^2/\xi\right\rceil,\qquad
 A=\left\lfloor\frac{\xi a}{16(c+1)}\right\rfloor,\qquad
 B_0=\left\lfloor\frac{\xi a}{128(c+1)^2\,2^R}\right\rfloor .
$$

For all sufficiently large $a$ these satisfy $B_0>0$, $2(z+1)\le B_0$, $2A\le B_0^2$, $16t<RA$, $32\cdot 2^R B_0\le a$ and
$t+4(c+1)(A+c\,2^R B_0)<ca$. Indeed $B_0$ grows linearly in $a$ for fixed $c,\xi$, while $z=O(\sqrt a)$. Also $RA\ge32(c+1)a-R$ and the last additive term is at most $(1/4+1/32)\xi a$.

For $0\le j<R$ put $b=2^jB_0$ and compute

$$
 B=\{v:d_v>a+b\},\qquad h=|B|,\qquad L=V\setminus B,\qquad g=4(c+1)b.
$$

Use a scale exactly when $z+h+1\le b$, $32b\le a$ and $t+(h+c)g<ca$. This forces $h$ to be bounded in terms of $c,\xi$, since $B_0$ is linear in $a$.

Every negative graph has a usable scale. Membership in $B$ implies $q_v>b-z\ge b/2$. For each vertex the sum of the scales $b$ with that vertex in $B$ is at most $4q_v$ by geometric summation. Thus the sum of $bh$ over the scales is at most $16t$. At least one scale has $bh\le A$. For this scale $2h\le B_0\le b$, so $z+h+1\le b$. The other two requirements follow from the displayed parameter bounds.

On every usable scale for a negative input, each $L_i=A_i\cap L$ has size between $a-b$ and $a+b$. For $v\in L$, (2) gives $q_v\le b+2z\le3b$. **Every $L_i$ is independent in $G$.** Otherwise the endpoints of an internal edge would have at least $a-7b$ common neighbors in every other $L_j$. Since $a-7b\ge z$ and $q<z^2$, a transversal would extend the edge to a forbidden clique.

Thus on $L$ the closed complement is a union of disjoint complete blocks with a sparse set of extra edges. Each row has only a small fraction of extra positions. We next recover those blocks deterministically.

## 3. Recovering the ordinary vertices' groups

Order vertices by their fixed input labels. Set $J=64(c+1)$. Each $j\in L$ lists the first $J$ elements of $H(j)\cap L$, or all of them if fewer are present. For each $i\in L$, take the multiset of the lists for all $j\in H(i)\cap L$. Use frequency estimates that never overcount and undercount by at most $a/16$. Label $i$ by the least tag whose estimate is at least $a/2$. Use the vertex itself as a fallback if no tag meets the threshold.

On a negative input, suppose $i$ belongs to $L_d$ and $u$ is its least vertex. Every member of $L_d$ contains $u$ in its closed non-neighborhood. To omit $u$ from a list requires $J$ foreign positions. There are at most $q/J$ such omissions in $L_d$. Thus $u$ has frequency at least $a-b-q/J$. For a tag $z'$ outside $L_d$, every row contributing it lies in $H(i)\cap H(z')\cap L$. Each such row gives a foreign position of $i$ or of $z'$, so its frequency is at most $6b$. The accuracy gap distinguishes $u$ from every smaller label. Every negative graph therefore recovers exactly the blocks $L_i$, including their number.

### Why the label circuit uses only $O(m^2)$ gates

All sizes here count individual binary gates, including address, comparison and routing work. A hardwired wiring pattern, fan-out and constants are free. The cases with bounded $m$ can be absorbed into constants.

1. Binary counts of $u$ bits take $O(u)$ gates. Apply full adders to triples of like-weight bits until at most two bits remain per position, then add the two binary numbers. Each compressor reduces the number of live bits by one. All row counts and the global edge count therefore fit. First-$J$ lists in one row take $O(m)$ gates by a balanced interval tree. Merge the two child lists keeping valid entries first in order, and use indices relative to the current interval. A width-$s$ node costs $O_J(\log(2s))$, and $\sum_{s=2^j\le 2m}m\log(2s)/s=O(m)$. Pad to powers of two when needed.
2. There is one shared array of at most $Jm$ tags, the concatenated lists. Each query row has its own Boolean mask selecting entries. For $i\in L$ there are at most $2Ja$ selected entries. A binary tree summarizes a masked interval by at most $K=64J$ distinct tags with positive weights. At a merge combine equal tags and add weights. While more than $K$ tags remain, subtract the smallest weight among any $K+1$ of them from those $K+1$, deleting zeroes. This takes at most $K$ rounds per merge. The total loss to any particular tag is at most the total weight discarded in the entire tree divided by $K+1$. This is at most $2Ja/(K+1)<a/16$. These are mergeable frequent-item counters. No final recount is needed.
3. To avoid charging $\log m$ bits for every leaf operation, preprocess the **shared** array once. For each interval of width $s$, give equal tags equal local names of $\lceil\log_2(2s)\rceil$ bits, different for distinct tags. Store the name at every position. Sorting by tag, marking the first occurrence, propagating its position within each run and sorting back suffices. A sorting network with $O(s\log^2(2s))$ comparators on $O(\log m)$-bit records suffices. The total preprocessing costs $O_J(m\log^4(2m))$. Propagation along the sorted list can use a linear scan, since depth is unrestricted.
4. For each surviving tag store one source position relative to the interval and its current count. Both take $O(\log(2s))$ bits. To merge across **all** query rows at one node, translate the child positions to parent positions and look up their parent names in batches of $s$ queries. Sort the $s$ table records together with a batch by position, placing the table entry first at each position. Propagate the table name to all queries at that position and sort the answers back by query number. A batch costs $O(s\log^3(2s))$ gates, including all data movement. Repeated queries are allowed. The node costs $O_J((m+s)\log^3(2s))$ including the constant number of counter operations per query row. The sum over widths $s=2^j$ and $O_J(m/s)$ nodes per width is $O_J(m^2)$. At the root recover the actual tags by one more batched lookup and select the least surviving tag above threshold.
5. The matrix of all equalities of $m$ final tags also costs $O(m^2)$. Compare two lists of length $s$ with $O(\log(2s))$-bit names by splitting each in half. For each of the four pairs of halves, recompress their joint names in order by sorting and restoring positions, then recurse. The recurrence is $U(s)\le4U(s/2)+O(s\log^3(2s))$, so $U(s)=O(s^2)$. Recompression at every level prevents an extra factor in the cost of the smallest subproblems.

Given the equality matrix, a row represents its group iff it has no equal predecessor. Counts over groups, representative flags, and testing for an edge within an equal-label group take $O(m^2)$ gates. All of these operations use the labels alone.

## 4. Reducing the remaining test

Fix a usable scale. Accept if the number of groups differs from $r$, an equal-label pair is a present edge in $L$, or more than $2t$ cross edges are missing in $L$. All such checks are safe by (1) and Section 3. Find the bounded list $B$ by a first-elements circuit. Its induced edges and its adjacencies to all of $L$ are obtained by direct multiplexing in $O(m^2)$ gates, for example by using a one-hot selector of each exceptional vertex.

Consider every nonempty clique $S\subseteq B$, writing $s=|S|$. This is a constant number of cases. For each ordinary group, mark the vertices adjacent to **all** of $S$. A group with at least $g$ marked vertices is rich. The other groups are poor. Let $D$ count the poor groups, $U$ their total number of marked vertices, and $Q$ the number of missing cross edges between ordinary groups (all of $L$). Write

$$
                  p_*=1+D-s.
$$

If $p_*\le0$, accept. If $p_*>c$, also accept. Otherwise accept this case precisely when $p_*$ pairwise adjacent marked vertices exist in distinct poor groups. We justify an additional early acceptance check needed for efficient implementation below.

### Exact deficit accounting

On a negative graph the following stronger local inequality holds for each $S$.

$$
                 Q+(D-s)a\ \le\ t+U. \tag{3}
$$

Indeed the missing edges within ordinary groups cost $F(m,r)-ha+\sum_i D_a(|L_i|)$. Every vertex of $B\setminus S$ misses at least $a$ vertices in $L$ since $d_v>a+b$ and $h\le b$. For the pairs from $S$ into the poor groups, every unmarked vertex costs at least one missing edge. Their number is at least $Da-U-\sum_iD_a(|L_i|)$ by $D_a(x)+x\ge a$. Finally count the $Q$ missing cross edges inside $L$. Comparing the sum to $F(m,r)+t$ proves (3). The different terms charge disjoint sets of pairs.

Since $U\le Dg$, (3) implies $D(a-g)\le sa+t$. Usability gives $g<a$ and $(s+c)(a-g)>sa+t$. Thus $D<s+c$, or $p_*\le c$. In particular violation of (3) or of this last cap is itself a sound reason to accept.

### Soundness and completeness

On negatives, suppose the test can select $p_*$ marked vertices, or take none when $p_*\le0$. In every rich group these choices rule out at most $3cb$ vertices. At least $g-3cb=(c+4)b\ge z>\sqrt q$ marked choices remain. A transversal of the rich groups extends $S$ and the selected vertices to a clique of size at least
$s+\max(0,p_*)+r-D\ge r+1$. This contradiction proves soundness.

On positives, suppose no preliminary test has accepted. In a fixed $(r+1)$-clique take $S$ to be exactly the exceptional vertices it contains. The other vertices must be in distinct ordinary groups. There are only $r$ of those, so $S$ is nonempty. At most $r-D$ ordinary members can lie in rich groups. This leaves at least $p_*$ marked poor members whenever $p_*>0$. The corresponding case accepts. This direction uses no stability assumption about positive inputs.

Run all usable scales and accept if any one accepts or if none is usable. This is correct on both sides. Direct enumeration of $p_*\le c$ positions already proves the polynomial bound of Theorem 2 on the promised layer. We next remove the large enumeration cost for Theorem 1.

## 5. Four and five vertices with sparse conflicts

Only a bounded number of poor groups can occur after the cap test, since $D\le s+c-1$. All marked vertices in them can be listed by sorting records by group and flag. Their total number is $O(a)$, since each poor group contributes less than $g$. Include one forbidden pair for each missing cross edge between these marked vertices. An admissible selection has at most one vertex per group and contains no forbidden pair. Rows, labels and marks are all known by Section 4. The circuit will store lists of vertices and forbidden pairs with padding. Section 6 explains how to obtain them from a dense adjacency matrix.

Here and only here let $Q_0\ge2$ be a capacity bounding both list lengths. All labels fit in $O(\log(2m))$ bits. We suppress fixed powers of $\log(2m)$ by writing $\widetilde O$. Many independent lookups, prefix sums, duplicate elimination, degree counts, and joins of one record per key to its occurrences take $\widetilde O(u)$ gates for a total of $u$ records. This follows by sorting, scanning and restoring order as in Section 3. Lists can be padded to their capacities and extra slots masked. The number of groups is bounded throughout.

### Selection lemma

A selection of $p$ vertices, $1\le p\le5$, can be tested in $\widetilde O(Q_0^{\beta_p})$ binary gates with

$$
  (\beta_1,\beta_2,\beta_3,\beta_4,\beta_5)=(1,1,1.49,1.98,2.47).
$$

For $p=1$ test nonemptiness. For $p=2$ compare the number of cross pairs to the number forbidden. For $p\ge3$ let $W$ be a largest group of size $L_1$. Empty input gives a negative answer.

* If $L_1\le Q_0^{0.51}$, there are $O(Q_0^{0.51})$ vertices. Produce their pairwise compatibility matrix, with same-group entries zero. This costs near the square of the vertex count plus the input scan, by matching the keys of all possible pairs against the forbidden list. Enumerate $p-3$ positions and check they are compatible. Check for a triangle on their common compatible vertices using matrix multiplication. Namely, an allowed edge must have positive length-two walk count. Strassen multiplication takes $O(n^{\log_2 7})$ ring operations on $n$ vertices after padding. Performing it modulo a power of two greater than $n$ computes each final count exactly and costs only polylogarithmically many gates per ring operation. Including the compatibility masks, this case costs
$\widetilde O(Q_0+Q_0^{0.51(p-3+\log_2 7)})$.
* Otherwise call a vertex outside $W$ heavy if it has at least $L_1/(p-1)$ forbidden partners in $W$. There are at most $(p-1)Q_0/L_1=O(Q_0^{0.49})$ heavy vertices. Test for a selection of $p-1$ light vertices outside $W$. It always extends to $W$, since the union of its forbidden sets has size strictly below $L_1$. In addition, for each heavy vertex, fix it and test for a selection of $p-1$ vertices compatible with it outside its group. These cases are complete. A solution without a heavy vertex contains at least $p-1$ light vertices outside $W$. Each restriction takes $\widetilde O(Q_0)$ gates by filtering and batched lookups, and uses the original capacities.

The exponents follow by induction, using $\log_2 7<2.81$ and $\beta_{p-1}+0.49=\beta_p$ for $p=3,4,5$. The circuit includes both cases with their respective capacities. A case whose size guard fails need not return a meaningful value.

### The transition at four times the part size

For Theorem 1 we already know $p_*\le5$. The selection lemma for $p_*\le4$ uses $\widetilde O(a^{1.98})=O(m^2)$ gates. When $p_*=5$, $D=s+4$ and (3) gives

$$
       Q\le t-4a+U\le a^{4/5}+D L_1. \tag{4}
$$

If $L_1\ge a^{4/5}$, the heavy-vertex branch above has at most $4(D+1)$ heavy vertices. Use this branch directly, regardless of the cutoff in the selection lemma. Each subcase has just four vertices to select and capacity $O(a)$. If $L_1<a^{4/5}$, both lists have length $O(a^{4/5})$ by (4). Compact them to this capacity and use the five-vertex bound $\widetilde O(a^{(4/5)2.47})=\widetilde O(a^{1.976})$. The preliminary acceptance checks include violations of (3), so the capacity arguments remain valid on positive inputs.

The strict savings in both exponents absorb all fixed polylogarithmic factors, also when $a$ is much smaller than $m$. No selected tuple of unbounded length has been enumerated.

## 6. Gathering a sparse list in linear bit size

We need to turn a bit array of length $O(m^2)$ with at most $C_0 m$ ones into their labeled positions in $O_{C_0}(m^2)$ gates. A carry-save count detects overflow first, so the listing need only be correct below this cap. The following elementary nonuniform construction avoids charging a full address per input bit.

Split the array into contiguous blocks of length $\lceil m^{1/4}\rceil$. Mark nonempty blocks using OR. There are $O(m^{7/4})$ blocks and at most $C_0 m$ marked ones. Use a fixed bipartite multigraph from blocks to $\lceil m^{3/2}\rceil$ slots, with 32 choices per block, such that **every** set of $s\le C_0m$ blocks has more than $24s$ distinct neighbors. To see existence, choose each neighbor independently. With $b$ blocks and $v$ slots the union bound for each $s\ge1$ is at most

$$
 \binom bs \binom v{24s} (24s/v)^{32s}
 \le \left[(eb/s)e^{24}(24s/v)^8\right]^s.
$$

For large $m$, the bracket is $O_{C_0}(m^{-9/4})$ uniformly, and the sum is below one. Fix a successful choice independently of the input.

For any nonempty set of active blocks, more than half of their edges lead to slots with exactly one incident active edge. Indeed the number of such slots is at least twice the neighborhood size minus $32s$. At least half the blocks can therefore each choose their first such slot and become inactive. These choices cannot collide with later ones, since a singleton slot then has no incident active edge left. Repeating $O(\log m)$ rounds costs $O(m^{7/4}\log m)$ gates using counts saturated at two and fixed edge lists. This computes control bits alone.

Now send each assigned block and its address to its slot, once. The bit cost is $O(m^{7/4}(m^{1/4}+\log m))=O(m^2)$ via masks and ORs. At the slots expand all positions, discard zeroes and sort the $O(m^{7/4})$ labeled bits to compact the ones. All remaining polylogarithmic overhead is absorbed. With the count checked, truncate to the promised capacity. Applied to the potential forbidden-pair matrix in Section 5, the resulting records inherit the incident group labels by batched lookup.

## 7. Bounded part size and totalization

If $a$ is bounded, so is $t$. Equation (1) implies that all hidden parts have bounded size, and the number of present internal and missing external edges is bounded. Call a part damaged if an endpoint of any such edge lies in it. On a negative input the union of damaged parts has bounded size. Every other part is an isolated complete component of the closed complement.

Give each vertex the least label in its closed non-neighborhood. Compare the resulting equivalence matrix to the closed complement. Flag every row with any disagreement. Let $B'$ be the union of label classes containing a flag. On negatives no undamaged part contributes a flag or shares a label with a damaged part. Thus $|B'|$ is bounded by a constant determined by the size and error bounds in (1). Accept if this cap is exceeded. Otherwise every row outside $B'$ is exactly its own label class, even on positive inputs. Hence the maximum clique size in $G$ equals the number of outside classes plus the maximum clique size on $B'$. This last term uses a fixed finite truth table. All steps, including selecting $B'$ and testing its induced edges, take $O(m^2)$ gates by Section 3.

So far the circuits have only needed correctness at weight $w$. A global binary count and comparison wrap them to compute the total slice function within the same asymptotic size.

For the monotone version, use a sorting network of $O(N\log(2N))$ comparators, available by the Ajtai–Komlós–Szemerédi theorem. A self-contained comparator construction by bitonic merging instead gives $O(N\log^2(2N))$, also sufficient for the original transfer ceiling. Compute both required weight thresholds from the sorted bits. On the layer all final sorted bits have known complements. Run backwards through each comparator. If its inputs were $x,y$ and we have the complements $a',b'$ of $x\land y,x\lor y$, then
$\neg x=b'\lor(a'\land y)$ and $\neg y=b'\lor(a'\land x)$.
This takes constant monotone cost per comparator, using the forward wires. With both polarities for each primary input on the layer, both polarities of any binary truth table use constant monotone cost by a two-variable disjunctive representation. Combine the resulting layer answer $g$ as
$[e>w]\lor([e\ge w]\land g)$. This is exact even though the backwards complements were required to work only on the layer.

This completes both size bounds.

## 8. How much choice the layer can encode

Here is a converse showing why the last branch in Section 5 matters. Take $m=ra+1$, $2\le j\le r$. Start with $r$ independent groups of size $a$, all cross edges present. Add a vertex $z$ joined to all members of the last $r-j$ groups, but only to one designated vertex in each of the first $j$. Delete one edge between two designated vertices. The deficit is exactly

$$
               t=(j-1)(a-1).
$$

No $(r+1)$-clique is possible. Such a clique must use $z$ and one vertex in every group. The deleted edge blocks the only choices in its two groups. Deleting instead a cross edge between two non-designated vertices in the first two groups gives a positive input at the identical weight, for $a\ge2$. The negative example is not $r$-partite. The first two groups with $z$ contain a five-cycle. Choosing a neighbor of $z$ in each remaining group gives a clique of size $r-2$ complete to this cycle. For $j=5$, taking $S=\{z\}$ and $1<g<a$, we have $D=5,U=5,Q=1,p_*=5$ and equality in (3). In particular one cannot just truncate the number of poor choices to four at $t\le4a$.

More generally, designate $y$ vertices in each of the first $j$ groups, $1\le y\le a/2$, with $z$ joined exactly to these in those groups. For each pair of groups, assign arbitrary input bits to the $y^2$ cross positions among their designated vertices. In the same two groups put the complementary bits in a disjoint square among non-designated vertices. All remaining cross edges stay present. Then the graph is always at the deficit

$$
   t=(j-1)a-jy+\binom j2y^2.
$$

Indeed, adding $z$ increases the Turán number by $(r-1)a$, the actual degree added is $(r-j)a+jy$, and exactly $\binom j2 y^2$ former cross edges are missing. The clique test on this fixed layer is precisely the existence of one mutually adjacent designated vertex per group in the arbitrary $j$-partite input. This is a signed projection with no circuit overhead for binary gates other than a possible output polarity. With $y$ proportional to $\sqrt a$, even a small fixed fractional increase above $(j-1)a$ permits arbitrary instances of that scale. The construction gives a concrete boundary for the selection method. It gives no lower bound of its own on the circuit complexity of the resulting layer.

## 9. Prior work, checks and limitations

* Z. Füredi, [*A proof of the stability of extremal graphs*](https://arxiv.org/abs/1501.03129), gives the maximum-degree stability bound. The structural argument above includes a proof and adds the local minimization, intrinsic recovery, exact remaining budget and bounded selection.
* F. V. Fomin, P. A. Golovach, D. Sagunov and K. Simonov, [*Turán's Theorem Through Algorithmic Lens*](https://arxiv.org/abs/2307.07456), give linear-time compression to at most five times the edge deficit in vertices in the relevant range. The resulting exponential dependence on the absolute deficit does not itself give the bounds here when $a$ grows. The parameter here is the deficit relative to part size. We make no claim to resolve their general kernel-size questions.
* We use standard ingredients in the size arguments, including J. Misra and D. Gries, *Finding repeated elements* (1982), the sorting networks of K. Batcher (1968) and M. Ajtai, J. Komlós and E. Szemerédi (1983), and V. Strassen's seven-product matrix multiplication (1969). The merge proof and sparse-list argument are included to make the gate accounting explicit. The backwards sweep is the usual sorting-based simultaneous inversion idea of M. J. Fischer.
* An earlier internal analysis already gave a cubic-in-vertices monotone upper bound at the single exact extremal weight by testing induced triples and degrees. The linear Boolean bound, the extension below the threshold and the efficient treatment of five remaining choices are the distinctions here. Priority relative to all outside work is unconfirmed.

The [formal package](../../TruthMines/Results/TuranSlice/README.md) proves the finite stability statement, the exact negative criterion including (3), and the heavy-vertex reduction. The gate implementations, asymptotic choices, bounded-part fallback and converse constructions are written arguments. In the formal statements, pair costs are directed, so the parameter bounding the transversal obstruction is $4t$ and the left side of the budget inequality counts both orientations of $Q$.

The [regression checks](check.py) use exact integer arithmetic. They enumerate all 33,866 labeled graphs on two through six vertices, with 101,263 negative graph and threshold pairs and 402,614 tests of (3) in the applicable subcases. They include 72 paired examples at the deficit of Section 8, 901,888 finite checks of the heavy/light split, 1,200 frequency summaries and 16,200 group decodings. Directly assigning the minimum of a single closed row instead of voting gives 237 errors in those decoding tests. Small examples test individual mechanisms. They need not meet the sufficient asymptotic thresholds.
