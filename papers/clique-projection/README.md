# How small a clique can carry simultaneous list distinctness?

31 December 2026

A signed projection of list collision onto clique has an unavoidable exponential cost in the ratio of record length to clique size. Testing a whole record at an edge saves a factor of that ratio. We prove both bounds and attain them in the range relevant to superlinear circuit lower bounds. At a specific growing clique size, the difference is between a linear ceiling on the signed transfer and a superlinear circuit lower bound on every interior regular degree class.

## 1. Results

In each of $t$ named lists there are $p=2^w$ records of $h=2w$ bits. All $L=tph$ input bits are independent. A collision is an equal pair of different records **in one list**. A map to a labeled graph on $m$ vertices is correct if it contains a $k$-clique exactly on collisions. Put $N=\binom m2$ and $v=h/k$. All logarithms are base two. Edge positions are fixed in advance, including the sets of input records on which they depend.

**Theorem 1 (cost of the map).** For every correct map, $k\ge 2$,

1. if every edge is a constant, an input bit or its negation, then $L\,2^v=O(N)$,
2. if every edge can compute an arbitrary Boolean predicate of at most $r$ records, with $r$ fixed, then $L\,2^v/(1+v)=O_r(N)$.

The bounds allow unbounded reuse of any record and impose no uniformity, weight or regularity condition. For tests of a prescribed pattern on at most $b$ bits of a single record, the interpolated bound is $L\,2^v/\min(b,1+v)=O(N)$ for $b\ge1$. The tests in this interpolation accept on a subcube, possibly empty. The complement of a multi-bit pattern test need not have that property.

**Theorem 2 (attainment).** Fix $0<\epsilon<1/8$ and take $m$ sufficiently large. Assume $w\to\infty$, $2^w\le m^{1/2}$,
$\epsilon m\le D\le(1-\epsilon)m$, $mD$ even, and

$$
 h^{2/3}\cdot 8 \le k \le \min(D,m/2)-\epsilon m.
$$

Both bounds above are tight to constant factors in maximum $L$ with these $m,w,k$, even if all graphs must be $D$-regular. The second construction uses just one record per position, and all output bits together can be prepared in $O(N)$ binary gates. Both statements allow the map designer to choose the number of lists. In this range the one-bit construction at $v\to\infty$ has exponentially small density. Thus an argument simply counting the essential bits misses the cost.

Here is a consequence for **unrestricted** nonuniform Boolean circuits with arbitrary binary gates, depth and fan-out. Use the published simultaneous-list bound, in the normalization of [Regular clique, Section 1](../regular-clique/README.md),

$$
 L w^\eta \le 32(s+1),\qquad 1\le t\le 2^{w^{1+\eta}},\qquad w\ge w_{\min}, \tag{1}
$$

for $s$ gates computing the complement of collision, with some fixed $\eta>0$. Fix any such $\eta$, decreasing it to a positive rational if desired. The same $\eta$ must be used for the gain and the batch range. Set

$$
 W=(2\log m)^{1/(1+\eta)},\quad A=\eta\log W,\quad
 k_*=\left\lceil\frac{2W}{A}\right\rceil,\qquad
 k_{**}=\left\lceil\frac{2W}{A+\log A}\right\rceil.
$$

**Theorem 3 (a separation of transfers).** At $k=k_*$ any detector of $k$-cliques on the $D$-regular promise of Theorem 2 needs $\Omega_\epsilon(N\log\log m)$ gates. Yet for every signed projection into any $m$-vertex graphs and every choice of $w,t$ allowed in (1), the quantity $Lw^\eta$ is only $O(N)$ at $k\le k_*$. Even for predicates of any fixed number of records this quantity is $O_r(N)$ at $k\le k_{**}$.

More precisely, for $0\le z=o(\log W)$ and
$k=\lceil 2W/(A+\log A-z)\rceil$, if $z\to\infty$ the same regular promise requires $\Omega_\epsilon(N2^z)$ binary gates. A diverging additive saving in the denominator suffices. These are bounds on what (1) alone can certify by a single substitution. They do not bound the true circuit complexity from above or preclude other lower-bound inputs, composition rules or nonlocal preprocessing.

## 2. Equality through a clique

Take two arbitrary $H$-bit words $x,y$. The graph has a $k$-clique iff $x=y$. Let $E$ be the **ordered** positions reading $x$, with both orientations included. On these positions the second word has no effect. Outside $E$ the first has no effect. Write $B=|E|$. Let $u\ge2$ be integral with $ku\le H$. Choose an integer $d\ge1$. For $d=1$ there is no further assumption. For $d>1$ let each first-word test accept a subcube of codimension at most $b$ or the empty set, with $(d-1)b<u$.

We claim
$$
 B > k\,2^{u-2} d . \tag{2}
$$

Mark a vertex if its row has at least $d$ positions in $E$. There are $P\le B/d$ marked vertices. For each word $x$ choose one $k$-clique $C_x$ accepting $(x,x)$. Its signature $S$ is the set of marked vertices it contains.

Fix one realized signature and one representative $x$. Collect in $T$ the tested coordinates of all first-word positions incident to **unmarked** vertices of $C_x$. When $d=1$ there are no such positions. Otherwise
$|T|\le (k-|S|)(d-1)b$. Every word $y$ with the same signature agrees with $x$ off $T$. To see this, mix the word $x$ on $T$ with $y$ outside $T$, calling the result $z$. The clique $C_x$ survives at $(z,x)$. Indeed, positions outside $E$ are unchanged. The low incidence tests retain all pins by the definition of $T$. A first-word edge inside $S$ accepts both $x$ and $y$, hence also $z$ by the subcube assumption, or simply because $z=y$ when $d=1$. Equality forces $z=x$.

Put $Q=2^{u-1}$. The signature has at most $Q^{k-|S|}$ preimages. Summing over sizes at most $k$ and bounding the resulting sum by the full binomial expansion gives
$$
 2^k Q^k \le 2^H \le Q^k (1+1/Q)^P .
$$
Since $(1+1/Q)^{Q/2}<2$, necessarily $P>kQ/2$. This proves (2). Counting only the vertices touching any first-word edge would lose the factor $d$. Charging the low incidences **only to unused slots** preserves that factor.


## 3. Choosing a record and its partner

Give each position a symmetric support of at most $r$ records. Among all $tp$ records choose one of minimum ordered incidence $B$. Thus $tpB\le r m^2$. Each of its positions can also touch at most $r-1$ other records.

If $(r-1)B\ge p-1$ then
$$
 tp(p-1)\le (r-1)r m^2. \tag{3}
$$
This alternative disappears at $r=1$. Otherwise a second record in the same list never shares a position with the chosen one. Vary those two records as $(0,x),(0,y)$ for $H=h-1$ data bits. Fill all other records by names with tag one, distinct within each list. This fits since $p\le 2^{h-1}$. The collision predicate is equality. Only positions incident to the chosen record may read $x$, and none of those can read $y$. For a pattern test fixing the other inputs leaves an empty test or a subcube. This proves the alternative of (2) with $tpB\le r m^2$. If $k$ is too large to apply (2), $B\ge H$ still holds. The answers at the positions reading $x$ must distinguish all $2^H$ possibilities by equality.

For $v\ge3$, let $u=\lfloor(h-1)/k\rfloor$. Then $u\ge2$ and $u=v-O(1)$. Use $d=u$ for literals, $d=\lceil u/b\rceil$ for pattern tests, $d=1$ for arbitrary predicates. In (3) we have $h2^v/(1+v)\le 2p$, since $v\le h/2$ and $2^v/(1+v)$ is increasing from $v=1$ on. For $v<3$ the elementary $B\ge H$ or (3) suffices because $h=O(p)$. These inequalities prove Theorem 1.

The separation step is necessary. A single edge allowed to inspect both words can test equality of any length at clique size two. It is the number of different possible partners in a list that makes this shortcut expensive.

## 4. Attaining the two costs

Index the lists by $[a]\times[c]$. Put the $h$ coordinates of a record into $q$ columns of $g$ blocks of $b$ bits each, padding with zeroes. Use $gqb\ge h$. The graph has the following independent sets.

* For each side $d\in\{0,1\}$ and each block index $l\in[g]$, one row class of $ap$ vertices labeled $(i,s)$, naming a first list index and a record.
* For each column $z\in[q]$, one choice class of $c2^{gb}$ vertices labeled $(j,Z)$, naming a second list index and a $gb$-bit string.

Different row classes are joined on equal $i$, with equal $s$ required on the same side and different $s$ required across sides. Different choice classes are joined on equal $j$. The edge from a row to a choice tests whether block $l$ in column $z$ of record $s$ in list $(i,j)$ equals block $l$ of $Z$.

A clique of size $2g+q$ uses each class once. Its row names select an ordered pair of different records and the columns force complete equality. Conversely each ordered colliding pair specifies a unique clique, including the zero padding. The number of vertices is
$$
 n=2gap+qc2^{gb}. \tag{4}
$$
Ignoring consistency between copies of one side would permit different witnesses for different blocks. For example take the three distinct words $10,01,00$, two one-bit row copies and one column. Allow one side to mix the first two records against the third, and the test can now accept.

Use the following two choices of parameters, with $U=\lceil h/k\rceil+1$ and $q=\lceil h/U\rceil$.

| case | $g$ | $b$ | cost per record bit, up to constants |
|---|---:|---:|---:|
| literal | $U$ | $1$ | $2^U$ |
| one record | $1$ | $U$ | $2^U/U$ |

In the range of Theorem 2, $k-2g-q-2\ge k/U-2U-3\to\infty$. Indeed $U\le h^{1/3}/8+2$ and $k\ge8h^{2/3}$. Let $M=\lfloor\epsilon m/16\rfloor$ and take
$$
 a=\lfloor M/(8gp)\rfloor,\qquad c=\lfloor M/(4q2^U)\rfloor .
$$
Both ratios tend to infinity uniformly as $p\le\sqrt m$ and $2^U=m^{o(1)}$. Then $n\le M/2$ and
$$
 L=acph=\Theta_\epsilon(m^2 b/2^U),
$$
since $Uq=\Theta(h)$. For the second row, compute the $2^U$ equalities of one column of one record by a binary tree of prefixes. Each child conjoins its prefix with one signed bit. Fewer than $2^{U+1}$ gates suffice, including any padded positions after absorbing constants and unary maps. The total over $acpq$ columns is $O(N)$. The first row just needs literals.

To check that regularity costs only a constant factor, use [Regular clique, Sections 3 and 4](../regular-clique/README.md). Pad to $M-2$ labels, adjoin a disjoint edge and apply the four-copy degree switches. This has $4M$ vertices of degree $2M$ and threshold $2g+q+2$. The fixed completion there applies with increase $\ell=k-(2g+q+2)$ tending to infinity and $k\le\min(D,m/2)-\epsilon m$. Under these hypotheses the extra vertices can never increase the clique number by more than $\ell$, and joining the added clique attains this increase. Every output position is a constant or a possibly complemented position of (4). One record per position is preserved, as is the literal condition in the first row. This proves Theorem 2. For a direct half-degree version, join the padding clique before applying the switches, under the exact size inequality in the formal claim.


## 5. Optimizing over the allowed lists

For the lower bound take $w=\lceil W\rceil$ and the one-record construction. Then $ac\le m^2\le 2^{w^{1+\eta}}$ and $p=m^{o(1)}$. Each stated $k$ in the lower bounds grows faster than $h^{2/3}$. In substituting into any detector, input negations are absorbed into the binary truth tables at their uses. One final gate can complement the answer. Thus (1) implies
$$
 s+O_\epsilon(N) \ \ge\ \Omega_\epsilon\big(Nw^\eta (1+v)2^{-v}\big).
$$
At $k_*$ we have $v=A+o(1)$, as rounding the threshold costs $O(A^2/W)$ in the ratio. Since $2^A=W^\eta$, the gain is $\Theta(A)=\Theta(\log\log m)$. At the other stated sizes $v=A+\log A-z+o(1)$, giving gain $\Theta(2^z)$. In both cases the gate cost of all preliminary tests is absorbed when the gain diverges.

For the converse, the designer is free to change $w,t$. Discard the cases $Lw^\eta\le m^2$. In the remaining cases
$$
 W^{1+\eta}\le w^{1+\eta}+w+1+(1+\eta)\log w,
$$
so $w\ge W(1-O(W^{-\eta}))$. Indeed for $w\le W$ one can bound $w^{1+\eta}$ by $w W^\eta$ and the remaining terms by $O(W)$. Write $y=w/W$. For $k\le\lceil2W/B\rceil$, with $B=A$ or $A+\log A$, we have
$v\ge C y$ for $C=B/(1+B/(2W))=B-o(1)$.

By Theorem 1, after division by $N$, the available quantity is bounded by a constant times
$$
 W^\eta y^\eta (1+Cy)^j 2^{-Cy},
$$
where $j=0$ at $B=A$ for literals and $j=1$ at $B=A+\log A$ for arbitrary tests on at most $r$ records. Here $(1+v)^j 2^{-v}$ is decreasing in the range under consideration. The display decreases in $y$ for $y\ge1/2$ once $C$ is large, since the derivative of its natural logarithm is at most $(\eta+j)/y-C\ln 2$. At $y=1-O(W^{-\eta})$ its value is $O(2^A (1+B)^j 2^{-B})=O(1)$. This proves Theorem 3 uniformly over the batch range.

## 6. Comparison and proof status

* [The matrix multiplication exponent is nine fourths, 24 November 2026](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/paper.pdf), Theorem 2.2, prints a smaller batch range. We use the published [manyList_full statement](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/LinearAlgebra/MatrixExponent/BatchDescent/Hard.lean#L20-L24), with the circuit conversion detailed in the preceding paper on regular clique. See also [Weis, 25 November 2026](https://github.com/danielweis/list-distinctness-circuits/blob/main/paper.pdf), Section 5. We checked the published statements. The external development was not rebuilt here.
* [Ren, 27 December 2026](https://arxiv.org/abs/2612.43459v1) treats three-colorability with a fixed degree vector. [Fischer, Künnemann, Redžić and Stieß, 2025](https://arxiv.org/abs/2505.17314v1) study regularity for partite hyperclique detection with parameter-dependent overhead. The [earlier regular clique construction](../regular-clique/README.md) transfers lists to clique by one row per side, with either one bit per choice or fixed alphabet size. Here the growing alphabet, row replication and converses give a tradeoff with matching exponential dependence. Priority beyond the sources checked is unconfirmed.
* The [formal development](../../TruthMines/Results/CliqueProjection/README.md) proves (2), the disjunction with (3), the general grid construction at half-degree and signed circuit substitution. The other degree completion, gate counts for growing alphabets, optimization and external input are written arguments. [Finite tests](check.py) cover 5,760 tables with exact clique multiplicities, 5,324 record and support cases, 444 weighted counts and 47,968 signature evaluations. Removing row consistency gives 24 errors among 64 inputs in the indicated experiment.
* The map bounds are combinatorial and unconditional. They do not invoke random-function properties or oracle separations. The circuit consequence uses a known unrestricted lower bound and thus does not demonstrate a way around natural proofs, relativization or algebrization for stronger goals. We obtain neither a full logarithmic gate factor nor a separation of complexity classes.
