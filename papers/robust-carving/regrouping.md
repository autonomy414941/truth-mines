# What can be kept when grouping two copies of a read-once formula?

2026-12-30 · [Width theorem](README.md) · [Network estimate](comparison.md) · [Tests](check.py)

For a polynomial with one variable from each of n blocks, let F denote its coefficient table. Its **grouped square** has one block per original position, a new independent variable for each *ordered pair* of letters at that position, and coefficient
$$
(F\boxtimes F)((x_i,y_i)_{i=1}^n)=F(x)F(y).
$$

There is a monotone read-once formula with zero-one coefficients for which the grouped square requires superpolynomial arithmetic size over every field. The main point here is quantitative. We can specify the fraction of its support that a polynomial-size computation can retain, up to an exponentially small additive error, even when it can introduce a large number of spurious coefficients. We also give a lower bound at the scale of the square root of the number of blocks.

## 1. A single read-once formula

Take n growing through multiples of four, $Q=2^{n^2}$, $T=2^{\lfloor n/32\rfloor}$, and let $\mathcal P_1,\ldots,\mathcal P_T$ be the partitions constructed below. Each is a partition of the n positions into groups of order four. Each input letter is $(j,a)$ with $j\in[T]$, $a\in[Q^6]$. Use the polynomial
$$
\sum_{j=1}^T\prod_{B\in\mathcal P_j}
   \left(\sum_{a\in[Q^6]}\prod_{i\in B} X_{i,j,a}\right).          \tag{1}
$$
Its formula uses each variable exactly once. The tag j is global in every monomial. The grouped square has $N=nT^2Q^{12}$ variables. Its support is a disjoint union of $T^2$ sectors indexed by their two tags. Each sector has $Q^{3n}$ valid words.

In a sector with tags j and k, the two component symbols must be constant respectively on $\mathcal P_j$ and $\mathcal P_k$. This is the hypergraph of two partitions, with two separate hyperedges even if the same set is used twice. There are $n/2$ hyperedges of size four. Splitting each six-register letter among the six pairs of its group produces a multigraph $G_{jk}$ of degree six and $3n$ edges.

**Partition property.** If $j\ne k$ and $n/4\le |U|\le3n/4$, then $|\partial_{G_{jk}}U|\ge\beta n$, with $\beta=1/128$.

To prove existence choose independent uniform partitions. For one partition, every subset with fewer than $\beta n$ crossing pairs in its cliques is within Hamming distance $\beta n$ of a union of whole groups. Round each group to its majority. Its minority size is at most its number of crossing pairs. Thus for any fixed partition the number of such subsets of a given size r is at most
$$
2^{n/4+n H_2(\beta)},
$$
where $H_2$ is binary entropy. By permutation symmetry, the chance a given r-set is among them is at most this quantity divided by $\binom nr$. If the combined graph fails the property on U, each partition fails individually. By independence the expected number of bad r-sets for a pair is at most
$$
2^{n/2+2n H_2(\beta)}/\binom nr
\ \le\ (n+1)2^{n(1/2+2H_2(\beta)-H_2(1/4))}.
$$
The exponent coefficient is less than $-0.17$. Summing over sizes and pairs proves existence.

A deterministic choice is available. The failure bound for a random next partition against any **fixed** previous partition is the same by symmetry. Therefore one may greedily choose the lexicographically first partition passing all previous tests. Enumerating partitions and subsets takes $2^{O(n\log n)}$ time in total, polynomial in the number of variables here. This construction does not claim time polynomial in the bit length of a letter. Any finite initial exceptions may use a single tag.

## 2. A sharp retention threshold

For a table Y let M be the number of nonzeros at intended words of the grouped square, and R the ratio of total nonzeros to M. Fix any polynomial exponent A. There is a constant $\delta>0$ such that for large n and $s\le N^A$,
$$
R\le Q^{\delta n}
\quad\Longrightarrow\quad
\frac{M}{T^2 Q^{3n}}\le \frac1T+Q^{-\delta n}.                      \tag{2}
$$
We can take the ordinary projected coefficient table of a general arithmetic circuit with arbitrary degrees, the sum of coefficients on the same support through degree $n+h$, or the one-hot evaluation table of an output polynomial of actual degree at most $n+h$. For the latter two cases $h\le\delta n$. These assertions include the corresponding closures. The case of no hits is understood separately.

**Lower construction.** The same-tag sectors account for exactly $1/T$ of all valid words. Keeping them all, and no other words, is easy. In (1) for each j sum over pairs $(a,b)$ in place of a and use the grouped letter $((j,a),(j,b))$. The resulting formula has size $O(n T Q^{12})$. It works in all three models.

**Upper bound.** An opposite-tag sector is far from bounded carving width. A binary tree always has a descendant set of size between a third and two thirds of its leaves. Removing a hyperedge destroys at most six crossing pairs. Thus reaching any fixed width K in this sector requires at least $(\beta n-6K)/6$ deletions. By the [width theorem](README.md) with alphabet $Q^6$, the fixed size exponent imposes a positive tolerance uniform over all these sectors. To see uniformity directly, otherwise choose a violating pair at each of a subsequence of sizes and use the theorem on that sequence. Restricting input variables to a sector is an affine substitution that also selects the corresponding subtable in each output model, including in the closure.

If (2) fails, some opposite-tag sector has at least $Q^{3n-\delta n}$ hits. Its support ratio is at most $T^2Q^{2\delta n}$ from the global upper bound. Since $\log_Q T=o(1)$ these parameters violate that tolerance for sufficiently small $\delta$. This proves (2).

## 3. The size when a mixed sector is retained

There is also the following bound for any one opposite-tag sector in the coefficient models. Let $R_*$ be its support ratio. If the hit count is at least $Q^{3n-o(1)}$, then
$$
\log_Q(s R_*) +24h\ \ge\ (\sqrt\beta-o(1))\sqrt n.                \tag{3}
$$
In particular exact computation of the grouped square, even in projected closure, needs $Q^{\Omega(\sqrt n)}$ gates. The ungrouped formula has size $O(nTQ^6)$. This rules out even a polynomial upper bound in the number of *new* variables and the original formula size.

Here are details to fix the constants. Assume the left side is $O(\sqrt n)$, as suffices to rule out any violating subsequence. Split the mixed sector into paired ports as in [the comparison](comparison.md#1-starting-with-the-selected-table). There is no alphabet rounding. The register alphabet is Q, and a vertex originally reads two six-register symbols. The relative hit count can only improve and the support ratio can only decrease. Use the circuit tree expansion of that proof. Its log number of types is $O(n\log n)$, regardless of s. Choose a descendant subtree containing between one third and two thirds of the clean leaves. Since $h=O(\sqrt n)$ the set U of those leaves satisfies the partition property for large n.

Move precisely that subtree by distance $t/\sqrt n$ in direction $a_U/\|a_U\|$, using the notation of [Section 4](comparison.md#4-circuits-and-branching-programs). All its vertices move together. The port saving is at least $t\sqrt\beta-3t^2$. Only one tree edge crosses the move, at cost at most $(t/\sqrt n)\log_Q s$. The extra incidences cost at most $24ht/\sqrt n$. There are only two supplier sites of width $t/\sqrt n$. Use the global binary test in [comparison (3)](comparison.md#3-a-price-lower-bound-with-local-errors), with $\log_Q P\le\log_Q R_*+o(1)$. The network-sum cost tends to zero since $u=\log Q=n^2$. The resulting inequality for every fixed positive small t is
$$
t\sqrt\beta-3t^2
\le (t/\sqrt n)\big(\log_Q(s R_*)+24h\big)+o(1).
$$
Take the lower limit and then let t decrease to zero. This proves (3).

For exact recognition on all-present one-hot inputs with degree at most $n+h$ the conclusion of (3) with $R_*=1$ also holds. The [anchor reduction](../functional-screening/README.md#5-only-one-hot-inputs-are-needed) in the mixed sector costs $O(n)$ operations, at most $n/\log Q=o(1)$ logarithmic hit loss, and $\log_Q(6^n)=o(1)$ in the support ratio. Its omitted positions are consequently zero eventually by the cylinder bound. The size increase is negligible on the displayed scale.

## 4. Meaning of the counterexample

Ordinary multiplication of two disjoint copies of (1) produces a product of two separate variables per block. Grouping gives each pair a new independent variable. Restricting every new table of variables to an outer product recovers ordinary multiplication. Extending from these inputs can cost superpolynomial size, even for this special read-once source.

Related products are already known to be hard. [Arvind, Joglekar and Srinivasan](https://arxiv.org/abs/0907.4006) give a Hadamard construction of the permanent. [Ikenmeyer](https://arxiv.org/abs/2606.08363) studies Kronecker products with iterated matrix multiplication. [Chapter VII, Sections 16–17 of this manuscript](https://hexagonmath.org/abs/2612.02958v3) treats hardness of individual pairings and other products. The retention guarantee here concerns the sum of all same- and different-tag terms in one fixed formula squared, allows support errors in the final answer, and includes the Boolean promise subject to degree.

This example rules out a general cheap regrouping step of the sort discussed in [ZR, Section 8.4](https://arxiv.org/abs/2612.29936v2). The construction does not have the unique-completion property of the evaluation code. A conversion exploiting that property remains open.
