# Rates for expanding graphs, grids and grouped squares

[Statements](README.md) · [Price comparison](classification.md) · [Choice of records](cuts.md)

All lower bounds below concern unrestricted binary arithmetic circuits and hold in the three table and closure models of the statement. A projection bound has no output degree requirement. Only the value model imposes an actual degree condition.

## 1. Expansion on small sets

Let $n$ count vertices and $q\ge n^\alpha$ for fixed $\alpha>0$. Put $w=\log_2 q$, $X=\min\{n,w\}$. Fix a degree bound $\Delta\ge1$ and $0<\epsilon\le1$. Set
$$
 D=2\Delta,\qquad m=\lceil 2(D+1)/\epsilon\rceil,\qquad
 \gamma=\frac{\ln(D+1)}{\ln(1+1/m)},\qquad
 \delta=\frac1{8+4\gamma}.
$$
Use the even integer $b=2\lfloor X^{2\delta}/2\rfloor$.

**Rate.** Suppose $|\partial U|\ge\epsilon |U|$ for all sets of at most $b$ vertices. For the valid words of this graph, write $\theta_0=\log_q(q^{|E|}/M)$ and $\rho_0=\log_q R$. If
$$
 \theta_0+\rho_0\le n X^{-1/3},\qquad h\le c n/\sqrt b,           \tag{9}
$$
for a sufficiently small fixed $c>0$, then
$$
 \log_q s=\Omega(X^\delta).
$$
The exponent is conservative. We can also start with a larger graph with a constant fraction of active vertices in a subgraph satisfying the displayed expansion condition for sets up to $b$. Indeed [pinning](classification.md#1-reductions-and-network-types) costs only constant factors in retention and inflation. Take $c$ small enough for this fraction.

**Record count.** Work first with graph letters of size $Q=2^{\lfloor w\rfloor}$ and $u=\log Q$, using the reduction of Section 1 of the comparison. Rounding and pinning add $O(n/w+1)$ to $\theta+\rho$ in base $Q$. The one-hot anchor adds $O(n/w)$ to these parameters and $O(nX^{-1/3}+n/w)$ to the degree allowance. The latter change is $o(n/\sqrt b)$. The additive $O(n)$ gates in this reduction are negligible on the asserted scale. We may thus use the positive-exponent model throughout.

Take $r=\lfloor\log_{1+1/m} b\rfloor+1$. By [approximate resolution](cuts.md#1-from-labels-to-imbalance) choose records with $B(U)\ge\epsilon|U|/2$ for all $|U|\le b$. The log of the number of records, hence also the log of the number of edge labels, is
$$
 O(L_b),\qquad L_b=b^\gamma\log(2b).
$$
A slot record must specify all incident directions, with an inactive flag if necessary. This still costs $O(L_b)$ bits because degrees are bounded.

**Placements.** Prune inactive slots as in the classification proof and cut the clean tree into connected pieces of at most $b$ slots using at most $2n/b$ cuts by [the cutting lemma](../repeated-sites/aggregation.md#2-placing-the-tree). For a piece with $t>0$ active slots $U$, put
$$
 y_U=\frac{\lambda}{\sqrt b}\frac{a_U}{\|a_U\|},\qquad
 \lambda=\frac{\sqrt{\epsilon/2}}{2\Delta}.
$$
An empty piece stays at zero. We have $\|a_U\|\ge\sqrt{\epsilon t/2}$. By (8) of the classification proof the decrease in port length is at least
$$
 \lambda\sqrt{\epsilon/2}\sqrt{t/b}-\frac{\Delta\lambda^2 t}{2b}
 \ \ge\ c_0\,t/b
$$
for a positive constant $c_0$. There are a linear number of active clean slots. Gate-edge charges are at most $4\lambda n(\log_Q s)/b^{3/2}$ and the repeated-position cost is at most $2D_0 h\lambda/\sqrt b$ with $D_0$ as in the comparison proof. Consequently, for small constants in (9) and $\log_Q s\le c_1\sqrt b$, every type saves $\Omega(n/b)$.

These placements have at most $2^{O(bL_b)}$ possible supplier sites, by listing at most $b$ slot records. Hence (6) of the comparison gives $H_0=O(nb L_b)$. The output width and the supplier width are both $O(\sqrt{L_b})$, the latter by the norm bound $\lambda/\sqrt b$. In (7) the term from network types relative to $n/b$ is
$$
 O\left(\frac{b^2 L_b^{3/2}}w\right)=o(1),
$$
since $(2+3\gamma/2)/(4+2\gamma)<1$. For the other terms use $\log_Q n=O(1)$ and
$$
 b\sqrt{L_b}=O(X^{1/4}\sqrt{\log X}).
$$
Multiplication by $X^{-1/3}+1/n$ tends to zero. Thus (7) contradicts the indicated savings, proving the rate. The calculation allows a fixed multiplicative constant on the first right side in (9). It also works for graphs obtained by the paired-register reduction with a fixed number of registers per letter, measuring $w$ at the register alphabet.

## 2. A sharper square-grid estimate

Let the graph be the square grid on $n=N^2$ vertices, with $n^\alpha\le q\le n^{\alpha'}$ for fixed $0<\alpha\le\alpha'$. With $w=\log_2 q$, the bound is
$$
 \boxed{\qquad \log_q s
    =\Omega\left((w/\log w)^{1/8}\right).\qquad}                   \tag{10}
$$
It holds with $\theta_0+\rho_0\le n/w^{4/5}$ and $h\le n/w^{2/5}$. In particular the alphabet may be $q=N$. The short square estimate of [Chapter II, Theorem II.3.3](https://hexagonmath.org/abs/2612.02958v3) gives the exponent $1/12$ by taking side $\lfloor w^{1/6}\rfloor$. The improvement in (10) comes from moving many pieces in repeated copies of one square.

Use the even integer $b$ rounded down from $c\sqrt{w/\log w}$ with $c>0$ small. Tile by disjoint whole squares of side $l=\lceil 2\sqrt b\rceil$ and keep just their internal edges by pinning. This retains $n-o(n)$ active vertices. The alphabet and one-hot reductions have lower-order costs as in Section 1. Name the oriented edges identically in all copies of the square. The number of edge labels and the number of necessary vertex records are $O(b)$.

A set of $t\le b$ slots has imbalance at least $\sqrt t$. Indeed, for a nonempty set of $s\le b$ vertices in a single square, if a row is full then all columns meet the set and at most $s/l$ are full. Thus at least $l-s/l\ge\sqrt s$ columns are mixed. A full column has the symmetric argument. Otherwise every occupied row and column is mixed, and the product of their counts is at least $s$. Each mixed line costs an edge. Apply this to every level set of the multiplicities in the square, using [the repeated-copy formula](cuts.md#5-uncrossing-supports-of-repeated-copies) and $\sum\sqrt{s_j}\ge\sqrt{\sum s_j}$.

Again cut the clean tree with capacity $b$. For a piece with $t$ slots let $p=\lceil\sqrt b\rceil$. Use the signs on the first $p$ nonzero coordinates of $a_U$, or all if fewer, in a fixed order. Divide this signed vector by $\sqrt p$ to get a vector $z$ of norm at most one. The selected absolute values sum to at least $\sqrt t$ by integrality and the preceding paragraph. Thus
$$
 \langle z,a_U\rangle\ge \sqrt{t/p}\ge t/(\sqrt2 b^{3/4}).
$$
Take $y_U=\lambda z/b^{3/4}$ with small absolute $\lambda>0$. Formula (8) in the comparison proof gives saving $\Omega(t/b^{3/2})$. The logarithm of the size of the supplier set is $O(\sqrt b\log b)$, since only signed lists of length at most $p$ are needed. The total gate cost is at most $4\lambda n(\log_Q s)/b^{7/4}$, and the repeat cost $O(h/b^{3/4})$. Assuming $\log_Q s\le c_1 b^{1/4}$ with $c_1$ small yields a net saving $\Omega(n/b^{3/2})$ before assignment costs.

**Packing the port labels.** Here it pays to avoid choosing a supplier explicitly for each clean position in the global type list. Fix the slot records as before. A record includes the precise role in the square, hence every port direction. At every supplier use a local sum over bijections to selected actual positions of each role. For a role having $M_v$ clean positions, if supplier $y$ serves $k_{yv}$ of them, send a packet on **each** of that role's port directions. Each carries a subset of $k_{yv}$ positions and the associated $Q$-valued letters on that port. The supplier chooses the **same subset** for every port of a role. At the output of each port require a partition and the correct letters. Each role has at least one port, so this enforces exactly one global bijection when the local sums are expanded. For inactive slots all positions can instead be assigned to suppliers explicitly if there are few enough, as checked below.

The [payload lemma](../repeated-sites/aggregation.md#3-one-packet-on-each-link) costs at most $O(n\sqrt b\log b)$ additional bits in total for the subsets. All lengths are at most two. This adds
$$
 O(n\sqrt b\log b/u)
$$
to the normalized price **without** an output width factor. Each supplier knows its actual positions for screening. The additional repeat labels still apply after the local sums. The number of inactive slots is $O(Nl)$ from the discarded strips of the tiling. Their explicit supplier choices cost $O(Nl\sqrt b\log b)$ bits, negligible compared to $n$. Other global choices take $O(n\log b+h\sqrt b\log b)=O(n\log b)$ bits, by (6) without the active assignment count. We keep a separate local gate table for every original occurrence when forming the product at the site, so coincidences alter no gate multiplicities.

Now $W=O(\sqrt{\log b})$, $W_y=O(1)$ by the sparse dictionary size and displacement. In (7), both the type term and the error terms are $o(n/b^{3/2})$. The extra packet cost relative to $n/b^{3/2}$ is $O(b^2\log b/w)=O(c^2)$. Choosing $c$ small proves (10).

## 3. A polynomial-alphabet grouped square

Let $n$ run through multiples of four, $Q=2^{\lceil\log n\rceil}$ and $T=\lfloor n^A\rfloor$ for any fixed $A>0$. Use the [tagged formula](../robust-carving/regrouping.md#1-a-single-read-once-formula)
$$
 \sum_{j=1}^T\prod_{B\in\mathcal P_j}\sum_{a\in[Q^6]}
                           \prod_{i\in B} X_{i,j,a},
$$
where each $\mathcal P_j$ partitions the positions into sets of order four. Give each ordered pair of letters in the grouped square its own variable, with coefficients the products of the two corresponding original coefficients. Both the original and the new variable counts are polynomial in $n$.

Choose the partitions as in the cited construction, so for any distinct pair the union of their four-cliques has at least $\beta n$ crossing edges on every set of order between $n/4$ and $3n/4$, where $\beta=1/128$. The elementary binomial estimate there gives failure probability exponentially small in $n$ for one random pair, so polynomially many tags are allowed. This is an existence statement, also satisfied by independent uniform choices with probability tending to one. The earlier exhaustive deterministic search is **not** polynomial time in the new variable count.

In a mixed sector the paired-register graph is this degree-six multigraph. It has a large induced subgraph expanding on all sets up to $b$ from Section 1. Indeed repeatedly remove sets of size at most $b$ with at most $\beta$ times their size in crossing edges in the current graph. If their union first reaches $n/4$ it has size at most $n/4+b\le n/2$. Its original boundary is at most the sum of the removed boundaries, at most $\beta n/2$, a contradiction. Keep the surviving edges by pinning. Applying Section 1 to any mixed sector gives
$$
 \log_Q s=\Omega((\log n)^\delta)
$$
for some $\delta>0$ even in projected closure. This applies to exact computation of the grouped square by restriction of the variables. It also applies on the one-hot promise with degree excess within (9), and allows the errors of (9) in the sector. Constants from the six-register conversion are fixed.

**Sharp retention up to the error term.** For every polynomial size bound there is $\eta>0$ such that, in the table models with $h\le\eta n$ and total support inflation $R\le Q^{\eta n}$,
$$
 \frac M{T^2 Q^{3n}}\le \frac1T+Q^{-\eta n}.                       \tag{11}
$$
The equal-tag sectors realize exactly $1/T$ with a polynomial-size formula by using one pair of symbols per group, and no errors.

For (11) use the fixed positive tolerance of Theorem 1. A binary layout has a descendant set between a third and two thirds of the leaves. In a mixed sector the balanced boundary condition implies that to reduce the carving width to any fixed $K$ one must delete at least $(\beta n-6K)/6$ hyperedges. This holds uniformly over tag pairs. Otherwise a counterexample sequence to the tolerance could be selected by choosing one pair per size. If (11) failed, some mixed sector would have at least $Q^{3n-\eta n}$ hits and its support ratio would be at most $T^2 Q^{2\eta n}$. These violate the tolerance for sufficiently small $\eta$, since $\log_Q T=O(1)$. Restriction to a sector is local in every table model. This proves the claim, including the closures.
