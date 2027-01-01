# A graph spectral point that fails lexicographic multiplicativity

**Answer to [Fritz, Problem 6.10 (Roberson)](https://arxiv.org/abs/1901.01090).**
There are a semiring-homomorphic graph invariant $f$ and a finite graph
$G$ such that

$$f(G\circ K_2) < f(G)f(K_2).$$

This is `TruthMines.Results.LexicographicSpectrum.roberson` in
[Solution.lean](Solution.lean) (specified as `Claim.roberson` in
[Statement.lean](Statement.lean)). The companion theorem
`strict_blowup` (`Claim.strict_blowup`) fixes an explicit 18-vertex
outer graph and works for **every** inner clique size $d\ge 512^{16}$. The invariant can depend on $d$.
The two-vertex version allows a different outer graph.

We use [GraphSpectrum](../../Core/Combinatorics/GraphSpectrum/Definitions.lean) with edges denoting
distinguishability, as in Fritz. The function takes nonnegative real
values on finite graphs, respects homomorphisms, takes $K_n$ to $n$,
adds on joins and multiplies on OR products. The lexicographic product
distinguishes a pair if the outer letters are adjacent, or they coincide
and the inner letters are adjacent. It is a subgraph of the OR product,
so the opposite strict inequality would be impossible.

## What this separates

* As Fritz observes immediately after Problem 6.10, a negative answer
  also rules out **both** proposals in Problem 6.1. His invariants from
  linear-like semiring families satisfy the multiplicativity identity
  by Theorem 4.15, and this identity is closed under pointwise limits.
  This consequence uses the cited theorem. The Lean proof of the
  strict inequality is self-contained.
* Complementing gives the failure of property (L) in
  [Vrana, §4.4](https://arxiv.org/abs/1903.01857).
  [Kripner et al., §1.3](https://hexagonmath.org/2610.00268v1)
  distinguish this question from their equality of Shannon capacities.
  The latter concerns a minimum over spectral points.
* For the separate question of monotonicity under fractional
  homomorphisms (Fritz's Problem 6.8), see the
  [pentagon counterexample](../FractionalSpectrum/README.md).

## Why the product conversion fails

Write $aX$ for the join of $a$ copies of $X$, and use OR powers.
Take $D$ to be the intersection graph of the 18 pairs of contexts
of [Cabello, Estebaranz and García-Alcaine, equations (1)–(9)](https://arxiv.org/abs/quant-ph/9706009).
An independent set uses disjoint pairs from nine contexts, so has
size at most four. Each letter also has a nonzero vector in four
dimensions, with adjacent letters orthogonal. [Contexts.lean](Contexts.lean)
checks both facts, including the coordinates. Put $H=D\circ K_d$.

For $p=15/16$, [Packing.lean](Packing.lean) proves

$$aD^k\longrightarrow bH^k
  \quad\Longrightarrow\quad a\big((18/4)^p\big)^k\le b(4d)^k.$$

1. A fibre in each source copy uses at most four letters per coordinate.
   Thus the image of each copy contains at least $(18/4)^k$ words.
2. Number the clones $(x,j)$ starting at zero. With $\xi$ a primitive
   $(18d)$-th root, set $z=\xi^{x+18j}$. Tensor the four-dimensional
   vector for $x$ with $(1,z,\dots,z^{d-1})$. At fixed $x$ the clones
   are orthogonal by the geometric series identity. Across **all**
   letters any $d$ rows are independent, by Vandermonde applied to
   the distinct phases in each of the four coordinates.
3. Use tensor words and separate direct summands for the $b$ copies.
   Any $N$ different image words contain at least $N^p$ independent
   vectors. Split by first letter and keep the $d$ largest fibres.
   Independence between fibres follows from step 2, and within each
   by induction. All the direct summands can be kept.
4. To check the count in step 3, normalize the fibre sizes to weights
   summing to one. Write $u$ for the smallest retained weight. For
   a retained weight $x$, Bernoulli's inequality at $x^{1/16}$ gives
   $16(x^p-x)\ge u^p(1-x)$. Since $du\le1$, we have $u^p\ge512u$.
   The total gain on the $d$ retained weights therefore covers the
   discarded mass, at most $18du$. Rescaling gives the required
   inequality on unnormalized fibre sizes.
5. The selected families from different source copies are mutually
   orthogonal by the homomorphism property. Add their dimensions.

## From the packing bound to a spectral point

The finite graph semiring, catalytic amplification and algebraic separation are provided by
[Core.Combinatorics.GraphSpectrum](../../Core/Combinatorics/GraphSpectrum/README.md).
The generic preorder separation is in
[Core.Algebra.SemiringSpectrum](../../Core/Algebra/SemiringSpectrum/README.md).

The shared separation argument follows the algebraic maximal-preorder route. Compare
[Fritz, Corollary 2.18 and Remark 2.19](https://arxiv.org/abs/1810.08667).
Work modulo mutual homomorphisms and set $X=(d-1)D$, $Y=H$.

If $cX+u\to cY+u$ for a nonempty graph $c$ and an arbitrary graph
$u$, use the same summand repeatedly. Amortizing $u$ and carrying a
common nonempty factor through all powers would give

$$ (100X)^k\longrightarrow B(101Y)^k $$

for one constant $B$ and all $k$. This contradicts the packing bound
since $(18/4)^p>4.09$ and $409(d-1)>404d$.

Extend the homomorphism preorder maximally while excluding all such
comparisons. It is total. Indeed, to force $a\le b$ allow comparisons
$v\le w$ witnessed by $v+tb+r\le w+ta+r$. If forcing either
direction fails, multiply the two offending comparisons by each
other's coefficients $t$ and add to cancel the new terms.
Rational lower cuts in this total preorder give a real-valued
semiring homomorphism with $f(Y)\le f(X)$. Since $f(D)\ge1$, this is
strictly below $df(D)$. Finally, repeated doubling of the clique
would propagate equality for size two up to $2^{144}=512^{16}$,
which yields the stated counterexample.
