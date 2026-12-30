# Two scales of expanding components

[Statements](README.md) · [Construction of one pair](partitions.md) · [Comparison at repeated sites](../local-carving/classification.md)

We use bits for all logarithms unless a base is displayed. Let $Q=2^w$, $q=Q^{105}$ as in the statement. We work with general circuits over arbitrary computation fields. We invoke [Zhu and Ren v2](https://arxiv.org/abs/2612.29936v2) (ZR), Theorem 2.1, Lemma 2.3, Proposition 2.4 and Theorem 5.1, via the [network and support comparison](../local-carving/classification.md#2-a-comparison-with-coincident-edge-sites). Scope and the order of taking closure are specified in [the three table models](../local-carving/README.md#1-the-classification).

## 1. Two scales

Choose a small absolute constant $\lambda>0$. Choose $m_1,m_2$ from the component orders $15(5^{3d}-1)$, $d\ge1$. Use the largest orders bounded respectively by
$$
 \lambda \sqrt w,\qquad \lambda w/\sqrt{\log w}
$$
for the two scales. There is a bounded ratio between successive orders, so both choices are within fixed factors for large $w$. Rounding down to similar dyadic thresholds before making the choices is harmless. At each order take the same two partitions in every copy, using [one good pair](partitions.md#4-expansion-and-words-of-tags). Their union of cliques has degree $\Delta=28$ and boundary at least $|U|/4$ on sets of size at most half the order.

Reserve $L_j=\lfloor n/(2m_j)\rfloor$ copies at scale $j$. On any unused multiple of fifteen slots use one fixed partition for every tag. In each copy, a tag selects one of the two partitions by a binary code. We need constant relative distance separately at both scales.

Put $k=\lceil\log T\rceil$. Write a tag as $k$ bits. Interpret these as the coefficients of a polynomial of degree less than $k$ over a field of order $D$, the least power of two at least $2k$. Evaluate on the whole field, and replace each value in binary coordinates by all its binary inner products with the $D$ binary vectors. For two tags the evaluations differ in at least half the places by the root bound. At a differing value, half the inner products differ. Repeat this length-$D^2$ word cyclically to fill each list of copies. Here $D^2=o(L_j)$ since $k=O((\log n)^{5/4})$ and $m_j=O(\log n)$. Thus any two tags differ on at least $L_j/8$ copies at **each** scale. The field can be built by elementary enumeration in time polynomial in $D$. This gives the claimed deterministic construction.

In a mixed sector (two different global tags), choose all components on which they differ at a given scale. Orient each such copy consistently, interchanging the two local symbol roles if needed. These are disjoint copies of the same pair. A group symbol has 105 registers, one for each unordered pair of distinct vertices in a group. Use the [paired-port map and pinning](../local-carving/classification.md#1-reductions-and-network-types) to obtain the state sum on the union of cliques in the chosen components, with each edge letter of size $Q$. The order of the maps matters in the presence of unwanted coefficients. Use the one-hot anchor first when needed. A generic nonzero scalar per original basis letter prevents cancellation in the port map. Valid words correspond bijectively to consistent port letters, since every register retains both endpoints. The port map acts on table indices, not on individual factors of a repeated power.

## 2. Support price with missing words

Here is a useful refinement of [comparison (7)](../local-carving/classification.md#2-a-comparison-with-coincident-edge-sites). Suppose we have $e=O(n)$ graph edges, $M'=Q^{e-\theta}$ valid nonzero words and support ratio $Q^\rho$. Put their ports at opposite unit vectors for every edge, possibly repeating vectors. Let $W$ be the width of the port sites and let $W_y$ bound the width of all suppliers within a type, including the origin. As before, width is $\sqrt{2\pi}$ times the expected maximum Gaussian height. If a list of at most $2^{H_0}$ network types achieves costs at most $2e-S$ in units of $w$ bits, with a common additive screen available at the suppliers, then
$$
 S\le 2\theta + W\big(2e/n^2+\log_Q(1+n^{-2})\big)
         +W_y(\rho+2\log_Q n+1/w)+W H_0/w.                       \tag{3}
$$
In particular **the missing-word term costs $2\theta$**, independent of the number of different sites.

Indeed, screen as in comparison (7). A random binary linear map applied to the port differences keeps all hits and for some choice leaves at most $M'/n^2$ errors. Its range costs at most $\rho+2\log_Q n+1/w$ and it is a sum of local contributions. The [shared test](../repeated-sites/aggregation.md#5-imposing-a-common-test) works also in characteristic two by degeneration. For each type it is inserted at the suppliers and the origin. Transfer to prime fields, normalization, and the limit in tensor powers are as in that comparison. The lower bound uses the uniform distribution on the actual screened support by [entropy after transfer](../repeated-sites/information.md#1-a-finite-comparison).

First take just the uniform law on the hits. Order the $e$ **edges** once and for all before sampling the Gaussian. Put $u_i=H(X_i\mid X_1,\ldots,X_{i-1})/w$ where $X_i$ is the letter on edge $i$. Their sum is $e-\theta$. For every edge subset $I$, $H(X_I)/w\ge\sum_{i\in I}u_i$ by dropping conditioning. Almost surely the positive-height ports contain one copy of every letter and they come first in the height order. Every prefix of these has entropy at least the corresponding sum of $u_i$. All later increments vanish on the hits. Summation by parts against the decreasing positive heights bounds the normalized weighted sum below by
$$
 \sqrt{2\pi}\sum_i |\langle G,z_i\rangle|u_i ,
$$
where $z_i$ is either site of edge $i$ and $G$ is a standard Gaussian vector. The expectation is $2(e-\theta)$.

For the uniform law on the screened support each positive prefix still has entropy at least $(1-n^{-2})$ times the hit entropy, by conditioning on membership. The total entropy on that law is at most $e-\theta+\log_Q(1+n^{-2})$. Thus the total contribution lost in the positive part is at most $e/n^2$ times the largest absolute height, and the negative part costs at most $(e/n^2+\log_Q(1+n^{-2}))$ times that height, in the same normalization. This proves (3) after expectation and the network upper bound. Equivalently one may apply ZR's ordered conditional-entropy inequality directly with these prefix lower bounds. No independence between heights on distinct edges is used.

## 3. Projected bound on the small components

Fix a mixed sector. Suppose initially
$$
 M_{\rm sec}\ge q^{2n/15} Q^{-\eta n/\sqrt w},\qquad
 R_{\rm sec}\le Q^{\eta n/\sqrt w},\qquad h\le\eta n/w^{1/4}.      \tag{4}
$$
Here $\eta>0$ is a sufficiently small absolute constant. Use the first scale in Section 1. At least a fixed positive fraction of all vertices are active in the retained graph. The number of active vertices is at most $n$, and the other positions still exist for coefficient selection. The [reductions](../local-carving/classification.md#1-reductions-and-network-types) give
$$
 \theta+\rho=O(\eta n/\sqrt w+n/w+1),\qquad
 h'\le h+O(\eta n/\sqrt w+n/w+1).
$$
Indeed the one-hot anchor costs at most $2^n$ in hits and $6^n$ in support inflation. A free coordinate in the omitted cylinder must obey all its incident equality tests on valid words, so the number of omissions is at most $2\log_q(6^nR_{\rm sec})$. The paired-port map needs no alphabet rounding. Pinning costs a factor of at most two in each support parameter. Size increases by $O(n)$ at most. Write $s'$ for the resulting size bound and $a=\log_Q s'$.

**Coordinates and motion.** Put $m=m_1$, $b=m/2$. Use the same oriented edge names for all copies. There are $\Delta m/2$ names. For a set $U$ of $t\le b$ active slots let $a_U$ be the sum of the corresponding port vectors. Each component of $a_U$ is the signed difference in multiplicities of two adjacent vertex roles. By coarea,
$$
 \|a_U\|_1=\sum_{j\ge1}|\partial\{v:\text{multiplicity of }v\ge j\}|
       \ \ge\ t/4,\qquad \|a_U\|^2\ge t/4 .
$$
Indeed every level has at most $b$ vertices and multiplicities are integers. This is the [repeated-copy formula](../local-carving/cuts.md#5-uncrossing-supports-of-repeated-copies).

Use the [ordered clean tree](../repeated-sites/aggregation.md#1-a-fixed-ordered-tree-before-any-bijection) at each positive exponent pattern. Record the role of every clean slot (with one additional inactive role), and [cut the tree](../repeated-sites/aggregation.md#2-placing-the-tree) into pieces of at most $b$ slots, cutting at most $2n/b$ edges. For a piece with nonempty active set $U$ put its supplier at
$$
 y_U=\frac{\mu}{\sqrt b}\frac{a_U}{\|a_U\|},\qquad
 \mu=\frac1{2\Delta}.
$$
Empty pieces stay at the origin. By [the tangent inequality (8)](../local-carving/classification.md#3-circuits-and-branching-programs) this saves at least
$$
 \frac{\mu}{2}\sqrt{t/b}-\frac{\Delta\mu^2t}{2b}
 \ \ge\ \frac{\mu t}{4b}
$$
on the port letters. Summed over clean active slots this is at least $c_0 n/b$ for fixed $c_0>0$. Cut tree labels cost at most $4\mu n a/b^{3/2}$. Repeated incidences cost $O(h'/\sqrt b)$ since each original port bundle has bounded register count, and at most $2h'$ repeated letters are needed. A repeated position delivers its output letters from the origin at baseline cost. Thus for $a\le c_1\sqrt b$ with $c_1$ small and $\eta$ small, the net saving before charging the position subsets is at least $c_0 n/(2b)$.

**Assignment cost.** The nonnegative multiplicities in one piece sum to at most $b$ across at most $m+1$ roles. Thus the set of possible suppliers has size $S_0\le 2^{O(b)}$ by stars and bars. The output width is $W=O(\sqrt{\log b})$ and $W_y=O(1)$ by the bound on the supplier norms and the Gaussian maximum inequality.

Sum the bijections to actual positions locally, conditional on the tree labels. For each supplier and active role with $k$ slots there, send a packet on **each port** of that role, giving a subset of $k$ clean positions of that role and the letters on that port. Require identical subsets at the supplier across these packets, and partitions of the clean positions at each receiving port, with the external letters enforced there. At a supplier, sum over the bijections respecting the indicated subsets, keeping the local weight of every original operation. For the inactive role use a single packet of subsets alone from each supplier to the origin and require a partition there. This implements the same check even if a constant fraction of the slots have no remaining output. Thus a full assignment occurs exactly once. The assignments at the suppliers are known for applying the additive test. Repeated powers are allocated after the local sums, by [the coefficient argument](../repeated-sites/aggregation.md#4-restoring-repeated-variables).

The [payload bound](../repeated-sites/aggregation.md#3-one-packet-on-each-link) over one role with $N_0$ positions is $N_0\log(e_{\rm nat} S_0)$ bits per port for the subsets, with $e_{\rm nat}$ the base of natural logarithms. Distances are at most two, and degrees are bounded. This costs $O(nb/w)$ in total beyond the letters themselves. It is charged on the packet links, without a width multiplier. The remaining type count obeys
$$
 H_0=O(n\log b+h'b)
$$
for exponent patterns, tree shape, the $m+1$ slot records and the repeated allocations among the $S_0$ sites. There is no choice of supplier per actual clean position on this list. These data can all be listed before choosing scalar tables for the network.

**Comparison.** The packet cost divided by $n/b$ is $O(b^2/w)=O(\lambda^2)$, so take $\lambda$ small. Now $W H_0/w=o(n/b)$ by $b=\Theta(\sqrt w)$ and $h'=O(n/w^{1/4})$. The remaining right side of (3) is $O(\eta n/\sqrt w)+o(n/b)$ since $\log_Q n=o(n/b)$. This contradicts the savings for small $\eta$. Hence
$$
 \log_Q s=\Omega(w^{1/4})                                        \tag{5}
$$
on the sector under (4). Indeed $\log n=o(w^{5/4})$, so the possible $O(n)$ increase in size does not affect the conclusion. All choices of screens and pinnings can be made on the limiting finite table, then fixed as linear maps when passing to the network closure.

## 4. The complete polynomial on a single larger component

For this paragraph assume we compute the full polynomial (possibly in closure), with arbitrary nonzero weights on its exact support. Choose a mixed tag sector and a differing component at scale two. Pin the other components to single valid words, using zero for all unwanted variables and one for each chosen variable outside that component. Because all monomials of the limiting polynomial have exactly one letter per block, the restriction is exactly a weighted state sum on that pair of partitions. The restriction commutes with taking closure. This inference would fail with uncontrolled coefficients outside the prescribed table.

Apply the paired-port map on the $m=m_2$ remaining indices. There are $e=\Delta m/2$ graph edges. Give each edge a separate coordinate, with opposite unit vectors for its two ends. The support is exactly the consistent assignments, so the limiting lower price is $2e$ by the same entropy calculation (no screen).

At the selected set-multilinear coefficients of the restricted circuit, use the balanced product decomposition. There are at most $2^m$ types indexed by subsets $U$ of size between $m/3$ and $2m/3$. Each type is a sum over at most $s$ labels of a product of two arbitrary functions on $U$ and its complement. For clarity, expand coefficients through the input gates. At a sum or difference follow the selected child, retaining the sign. At a product distribute the positions disjointly. Follow a largest child by number of positions, breaking ties by input order, until reaching the first node with at most $2m/3$ positions. This node has more than $m/3$ positions and thus is a gate for large $m$. Once its gate name and set $U$ are given, the tests along the preceding path use only $U$ and the outside choices. The inside contributes its unrestricted coefficient, independent of those choices. Summing all outside factors gives the other function. This also handles one-sided products and empty multipliers. Local changes of basis or port maps preserve this decomposition.

For each such $U$ the sum $a_U$ of its port vectors has squared norm $|\partial U|\ge m/12$. Move its supplier by $t/\sqrt m$ towards $a_U$, keeping the complement at the origin. The saving after the gate link is at least
$$
 t/\sqrt{12}-\Delta t^2/2-(t/\sqrt m)\log_Q s .
$$
Take a fixed small $t>0$. If $\log_Q s\le c_2\sqrt m$ with $c_2$ sufficiently small, this is bounded below by a fixed positive constant. The network-list cost is at most $O(m\sqrt{\log m}/w)=O(\lambda)$ because the logarithm of the type count is at most $m$. Taking $\lambda$ small gives a contradiction by the ZR comparison, proving
$$
 \log_Q s=\Omega\big(\sqrt w/(\log w)^{1/4}\big).
$$

## 5. Retention and size

The tag restriction in (5) is made by retaining only the variables of one ordered pair of tags in every block. It selects exactly the indicated subtable in all three models, including in closure. If (2) of [the statement](README.md) fails, the equal-tag sectors account for at most $T q^{2n/15}$ hits, so some mixed sector has more than $q^{2n/15}Q^{-cn/\sqrt w}$ hits. The total support bound gives
$$
 R_{\rm sec}\le T^2 Q^{2cn/\sqrt w}.
$$
Since $\log_Q T=o(n/\sqrt w)$, this violates (5) for $c$ sufficiently small and polynomial size in $N$. Indeed $\log N=o(w^{5/4})$. For the exact or arbitrarily reweighted target, every mixed sector has all hits and no errors, giving the stated size bound directly.

For $w=\Theta(\log n)$ and $T=n^{O(1)}$, use the [fixed-exponent tolerance of the width classification](../local-carving/README.md#1-the-classification). The graph in a mixed sector contains a constant fraction of the vertices in differing components of scale one. For any fixed carving-width cap $K_0$, each such component of order $m$ needs $\Omega(m)$ original hyperedges deleted to reach the cap. In fact restrict any layout to this component, suppressing unary nodes. A descendant set between a third and two thirds of the component contains at least $m/12$ crossing pairs. Each hyperedge accounts for at most 105 pairs, and at most $K_0$ crossing hyperedges can remain on that cut. Thus at least $m/(12\cdot105)-K_0$ deletions in the component are necessary. The aggregate lower bound is linear in $n$ uniformly in the tag pair. The classification supplies a fixed positive error tolerance, since otherwise choosing violating pairs on a subsequence would contradict it. The same sector-counting argument now gives (2) with exponent $\eta n$ and $h\le\eta n$, for $\eta$ sufficiently small depending on the size bound.
