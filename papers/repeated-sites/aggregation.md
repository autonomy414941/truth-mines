# Packing the assignments inside a network

[Statements](README.md) · [Comparison](information.md) · [Exact finite checks](check.py)

Use the notation of the statements. A network has an arbitrary local table at each vertex. Each edge carries one common label visible at its incident vertices. External indices have prescribed vertices. Multiply the vertex entries and sum over the internal labels. The same description allows parallel edges, including shared labels on several vertices.

Fix an even $b\ge16$ with $64b\le d$, and $0\le h\le d/2$. Assign each position a colour in $[J]$, $J=64b$, and put its $q$-dimensional output at the corresponding unit vector $e_c$. The colouring is arbitrary in this argument. We measure prices in units of $w=\log q$ bits, using ZR Theorem 2.1. A link of dimension $p$ between two sites has cost equal to its Euclidean length times $\log_q p$. All operations at one site are free. Let $a=\log_q s$.

**Network estimate.** For each model there is a fixed list of at most $2^H$ network types whose sums, one term per type, include the circuit outputs. Here
$$
 H=200d+2(h+d/(4b))\ell_b,\qquad
 \ell_b=\min\{64b,\log(1+2d/b)\}.                                 \tag{4}
$$
Each type costs at most
$$
d-\frac{d}{4b}+\frac{4ad}{b\sqrt b}+\frac{3h}{\sqrt b}
      +\frac{d(2+\ell_b)}{w}.                                     \tag{5}
$$
These bounds apply per copy to a grouped power of a type with joint vertex tables. In models 1 and 2 an additive mask can be included with one extra shared label on at most $2+2d/b$ sites of norm at most $1/\sqrt b$, as explained below. This is separate from (5).

## 1. A fixed ordered tree before any bijection

First fix the exponent pattern $\alpha$. It is positive in models 1 and 2. In model 3 it may contain $t$ zeros. For the moment assume $t<d/(4b)$. Treat every unused block as zero. Let $D'$ be the set of positions with exponent above one. Then
$$
|D'|\le h+t,\quad \sum_{i\in D'}\alpha_i\le2(h+t),\quad
n=d-t-|D'|\ge d-h-2t\ge2.
$$
Call the $n$ exponent-one positions clean. Work over the polynomial ring in **all** variables in $D'$. At first select just the desired clean coefficient with degree zero on all other clean variables.

We spell out the tree expansion since the way the leaf bijections are used is essential. At an operation gate take the coefficient at a nonempty set of clean positions. At a sum or difference follow either predecessor with its sign. At a product, the one-sided splits follow either side with the other side's empty coefficient as multiplier. This empty coefficient includes the full polynomial dependence on $D'$. If both sides are nonempty, the positions split disjointly and the two predecessors are ordered. Count their two occurrences separately even when their gate is the same.

For a set of at least two positions, stop at the first such two-sided split. An affine input contributes zero before one is reached. For fixed initial gate and splitting gate the sum of path multipliers is independent of the set and letters being split. Acyclicity makes the sums finite. For a singleton use its ordinary one-letter coefficient at the indicated gate or input.

Consequently there is a sum over plane full binary trees with $n$ slots, a bijection of the slots to the clean positions, and labels of dimension at most $s$ on tree edges. Each internal vertex chooses the splitting gate and requires that both outgoing edges carry that name. The incoming name and the side of its parent specify the initial gate, with the circuit output used at the root. The internal table gives the path multiplier. A singleton table reads the incoming label and the letter at the assigned position. This is the [clean tree expansion](../robust-carving/comparison.md#general-circuits) over the stated coefficient ring.

In particular, for one tree and fixed edge labels the summand has the form

$$
 U\prod_{i\ {\rm slot}} A_i(p_i,x_{p_i}),                          \tag{6}
$$

where $i\mapsto p_i$ ranges over **all** bijections and $U$ is a product of local internal factors independent of the bijection. Each $A_i$ is local given the incident label. Neither a table chosen separately for each subset nor an arbitrary central coefficient depending on the whole partition would suffice here. The gate names remain edge labels when summing the bijections.

## 2. Placing the tree

With $m=b/2$, keep the root component of each processed subtree open until its number of slots reaches $m$, then cut its parent edge. Joining the two open components adds fewer than $2m$ slots. A singleton obeys the same rule. Each cut accounts for at least $m$ different slots. There are at most $2n/b$ cuts and at most $1+2n/b$ components, all with at most $b$ slots. A cut to a dummy parent of the root is harmless. This is the **cutting** lemma.

For each component record a histogram of its slot colours. Its support $S$ is the set of present colours. Put the entire component at the supplier
$$
 y_S=\frac1b\sum_{c\in S}e_c.
$$
An empty component goes to zero. For each $c\in S$,
$$
 \|y_S\|^2\le1/b,\qquad
 \|e_c-y_S\|^2=1-2/b+|S|/b^2\le1-1/b .
$$
Thus the distance to every required output is at most $1-1/(2b)$ by the **palette** lemma. Multiple occurrences of a colour need no extra coordinates. An ordinary centroid could have norm one if all colours agree. Only the cut tree edges cost anything, at most $2a/\sqrt b$ each. The number $l$ of distinct component sites obeys
$$
 1\le l\le\min\{2^J,1+2d/b\}=2^{\ell_b}.
$$

For fixed histograms, $k_{uc}$ denotes the total number of slots of colour $c$ across the components at supplier $u$. Retain only consistent totals $\sum_u k_{uc}=N_c$, the number of clean positions of that colour.

## 3. One packet on each link

At each supplier, contract the tree labels internal to its site locally, keeping any incident remote labels. Between supplier $u$ and colour $c$ introduce one packet with

$$
 \binom{N_c}{k_{uc}} q^{k_{uc}}
$$

possible values. It carries a subset of exactly $k_{uc}$ clean positions of colour $c$ and one letter for each chosen position. At $e_c$ require the subsets to partition its clean positions and require equality to the external letters. Given its received subsets and their letters, the supplier sums (6) locally over bijections from its slots to their union, respecting the histogram **of each component**. Use all the internal factors located there and every singleton factor whose slot it owns.

To check the identity, expand all the products of sums. A global bijection fixes every component histogram, packet subset and local bijection uniquely. Conversely any surviving choice assembles into exactly one global bijection. Once a partition of the positions among sites is given the choices of bijections are independent over sites, conditional on the gate labels. This is the **regrouping** identity over a commutative semiring. That identity first fixes every slot colour. The sums over slot colours with a prescribed histogram are themselves local to the corresponding component sites. They therefore need no further terms in the network list. No averaging, factorial division or cancellation assumption is used.

The apparent charge of $\log d$ bits per selected position is unnecessary. With $N=N_c$ and $k_u=k_{uc}$ we have
$$
 \prod_u\binom{N}{k_u} q^{k_u}\le (e l q)^N .
$$
Indeed $\binom Nk\le N^k/k!\le e^{N/l} l^k$ by the exponential series. This **payload** bound even counts collections that fail the partition test. Omitting the tests themselves would give the wrong polynomial. Summing the logarithms and charging length at most one for the extra bits gives total packet cost
$$
 n-n/(2b)+d(2+\ell_b)/w.
$$

## 4. Restoring repeated variables

At this stage only the suppliers have factors in the polynomial ring on $D'$. For each $i\in D'$ allocate its exponent $\alpha_i$ among the $l$ suppliers by nonnegative counts. There is one term per allocation without a multinomial factor. At each supplier extract the coefficient of its whole allocated monomial, using degree zero for unmentioned variables. Introduce the external letter at the origin and share it by a label of dimension $q$ with each supplier having a positive allocation there. At the origin enforce equality to the external index. The number of such incidences is at most $2(h+t)$. This procedure is the coefficient formula for the product of local entries, applied **after** summing the bijections within a site.

The extra repeated-position links therefore cost at most $2(h+t)/\sqrt b$ and the delivery of these external letters costs $|D'|$. Each of the $t$ unused letters of model 3 has a constant all-ones factor directly at its own output. Thus, omitting the tree links and the packet overhead, the cost is at most
$$
 d-t-\frac{d-h-2t}{2b}+\frac{2(h+t)}{\sqrt b}
 \le d-\frac d{2b}+\frac{3h}{\sqrt b}.
$$
The coefficient of $t$ is nonpositive for $b\ge16$. If $t\ge d/(4b)$, use a single arbitrary table of the active positions at the origin and unused letters at their outputs, at cost $d-t$. This last case is needed only for model 3 and does not use a mask.

There are at most $2^{2d+h}$ exponent patterns by stars and bars. For each, fewer than $4^d$ plane shapes suffice. Each component histogram uses at most $J+b=65b$ bits by stars and bars. There are at most $1+2d/b\le3d/b$ components. The allocation count is at most $l^{2(h+t)}$, since assigning distinguishable copies surjects onto allocations. The sum of the logarithms is at most (4). The estimates of the preceding sections give (5).

All types can be specified before knowing the circuit. Signs, empty coefficients, actual gate choices, colour patterns **within** component histograms and all local sums enter vertex tables. Missing terms can be zero. Enlarging to arbitrary vertex tables after the identity therefore gives the required fixed finite list for ZR Lemma 2.3. On a power of a type, power every label dimension and allow an arbitrary joint vertex table. The same cost upper bound multiplied by the number of copies follows just by contraction.

## 5. Imposing a common test

In models 1 and 2 the suppliers know the positions and letters of the clean inputs they serve, from the packets. Every accepted collection partitions the clean positions. The origin knows the repeated letters. Suppose a zero-one mask on words is the test that the sum of prescribed local contributions in a finite elementary abelian group of order $P$ vanishes. Insert the test on the supplier vertices and the origin, evaluating each clean position's contribution at the site that serves it. On rejected collections the output checks are still zero. On accepted collections the test is independent of the assignment, so the result is the entrywise masked table.

By [the shared additive test](../functional-screening/README.md#4-one-shared-additive-test), one label of size $P$ suffices in the closure. Briefly, for exponent $p$ use characters in nonmatching characteristic. In characteristic $p$, for each coordinate and integer representatives $a_u$ of the local residues, use the removable limit at $z=0$ of
$$
 -z^{-(p-1)}\sum_{j\in\mathbb F_p}
       (1+jz)^{p-1}\prod_u (1+jz)^{a_u}.
$$
The lower powers vanish by the power sums. The constant term after division is $\binom{p-1+\sum a_u}{p-1}$ modulo $p$, equal to the desired indicator by the binomial formula in this characteristic. Put the common scalar at one site. Multiply over coordinates of the test. This is a degeneration of a single shared label, valid with any number of incident sites. The mask is a fixed linear map on the final table. Taking closures preserves the containment in the closure of the enlarged networks even when the test was selected using the limiting support.
