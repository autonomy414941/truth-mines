# How geometric and analytic rank depend on tensor order

Let $T$ be a tensor over a finite field of size $q$. Write its order as
$s+1$, with $s\ge 1$ input blocks and a final output block. All dimensions
are arbitrary. Put $H(s)=(3s)^{4(1+\lfloor\log_2 s\rfloor)}$.

[Uniform.lean](Uniform.lean) proves

$$
 \mathrm{GR}(T)\ \le\ 57330\, H(s)\,(3.07)^s\,\mathrm{AR}(T).
$$

[Growth.lean](Growth.lean) bounds the overhead explicitly. For each
positive integer $k$ and $s\ge 2^{10+16k}$ we have
$(57330\,H(s))^k\le 2^s$. Thus the upper exponential rate is at most 3.07.

[Comparison.lean](Comparison.lean) puts this beside a lower bound of
$2^{s-1}$ for any uniform factor, even if analytic rank is rounded up.
The binary diagonal on $2^{s-1}$ coordinates has geometric rank at least
$2^{s-1}$ and analytic rank at most one. This elementary example rules out
an absolute factor in the upper inequality of
[Chen and Zhao, §7.3](https://arxiv.org/pdf/2607.21015#page=15).
The main advance here is the **upper exponential rate**. The precise
rate between 2 and 3.07 remains open.

## Comparison with previous bounds

[Chen and Ye, Proposition 4.4](https://arxiv.org/pdf/2409.04034#page=15)
compare the ranks with field-dependent constants.
[Moshkovitz and Zhu, Lemma 2 and Theorem 3](https://arxiv.org/pdf/2411.03412#page=1)
give a field-uniform transfer using a multiplication rank bound with
order dependence $\exp(O(s\log\log s))$. The other direction
$\mathrm{AR}\le s\,\mathrm{GR}$ is
[Baily and Lampert, Theorem 2.5(2)](https://arxiv.org/pdf/2410.00248v3#page=4).

There is a stronger benchmark from the literature on testers.
[Bshouty, Theorem 21](https://eccc.weizmann.ac.il/report/2012/011/download/#page=30)
and [Corollary 40](https://arxiv.org/pdf/1412.5889#page=35) give testers
of size $\mathrm{poly}(s)2^{c_qs}$ times the extension degree, with

$$
 c_q = \sum_{j\ge0}\frac{\log_2(q^{2^j}+1)}{q^{2^j}}.
$$

Via the [tester and multiplication equivalence](https://eccc.weizmann.ac.il/report/2013/011/download/#page=9)
and the transfer above, followed by a large-field point bound, this already
gives single-exponential growth. The worst base is
$2^{c_2}\simeq 3.16004657$. Our bound saves an exponential factor over
that construction in the uniform comparison. It is an asymptotic
improvement and the prefactor is large. The proof does not claim a better
factor for each field or for small orders. In particular use the
[sharp trilinear bound](../SharpBias/README.md) at order three.

## What is formalized

[Tensors.lean](Tensors.lean) writes the contraction as an explicit sum over
all tensor entries. The input coordinate types can depend on the block.
Bias is the probability that the contraction is zero on uniform independent
inputs, and analytic rank is minus its base-$q$ logarithm.

[Geometry.lean](Geometry.lean) expresses geometric rank at least $r$ by the
following codimension criterion. Every extension-field point of the zero
locus has coordinate transcendence degree at most $N-r$ over the ground
field, where $N$ is the total input dimension. Transcendence degree here is
rank in the algebraic matroid. This is the usual affine dimension criterion
via generic points of irreducible components. All fields and index types in
the final theorem live in Lean's first type universe, which accommodates
the fraction fields of the finite-variable coordinate rings. The Lean proof
starts from this criterion directly.

## Proof

1. **Large fields.** A generic graph plane of dimension $r$ meets the cone
   only at zero. A nonzero intersection point could be rescaled to recover
   one extra free parameter, contradicting the transcendence-degree bound.
   [Exact.lean](Exact.lean) and [Eliminate.lean](Eliminate.lean) use a folded
   Koszul complex and descent on the coordinate hyperplanes. On the plane
   the equations generate every form of degree above $(s-1)r$.
   Consequently a product above this threshold on the original zero
   locus can be rewritten with a residual coordinate as a factor.
   [Box.lean](Box.lean) first decreases total degree when a residual
   exponent reaches $q$ by Frobenius, and at fixed degree decreases the
   number of factors still to be rewritten. Interpolating on the ground
   points yields at most $q^{N-r}\binom{sr}{r}$ points. This suffices for
   $\mathrm{GR}\le 2\,\mathrm{AR}$ when $q\ge (3s)^2$.

2. **Transfer.** If $M$ slotwise additive tests detect a nonzero
   extension-field contraction, the extension bias is at least the
   ground bias to the power $M$. Indeed take $M$ independent copies
   and restrict the tuple in each slot to the joint test image.
   [Restriction.lean](Restriction.lean) proves that a translate of
   this restriction can only have smaller zero probability, by subtracting
   a point in each nonempty fiber. Averaging over translates gives the claim.

3. **Small fields.** The binary step uses a cubic extension.
   [SmallRules.lean](SmallRules.lean) multiplies five elements of
   $\mathbb F_8$ using 49 products of binary linear forms. For
   $z,t\in\mathbb F_8^\times$, take the five traces after multiplying
   the inputs by $z,z,t,t,z^3t^2$, respectively. Divide the resulting
   product by the product of those multipliers and sum over $z,t$.
   After expanding the traces the possible exponent differences are
   $0,1,3$. Pair sums omit 5 modulo 7. A last difference of 1 or 3
   would require a pair sum of 5 for the term to survive both sums.
   Only the identity term remains. This replaces the first layers of
   the successive quadratic construction. The next two extensions use
   respectively 9 products per 8 slots and 65 per 64 slots, reaching
   the field of size 4096.

4. **Remaining extension.** When necessary take an extension of size
   between $(3s)^2$ and $(3s)^4$. Write the inputs in a field basis
   and evaluate each slot at a common vector of indeterminates.
   [Multiplicity.lean](Multiplicity.lean) proves that a nonzero polynomial
   of degree at most $s$ has a nonzero Taylor coefficient of degree
   at most $s/q$ somewhere on the grid. In that part of the expansion,
   at most $s/q$ slots remain active. Freeze the others to the grid point,
   then recurse on the active slots. [Budget.lean](Budget.lean) bounds
   the sum over subsets with weights, giving at most $H(s)c^s$ tests,
   with $c=3$ for $q\ge3$ and $c=1.0025$ for $q\ge4096$.

In the binary case the four per-slot costs are bounded by
$2.178,1.3161,1.0675,1.0025$. Their product is below $3.07$.
Padding the three small-field blocks and the final factor of two from
the point bound account for $57330=2\cdot49\cdot9\cdot65$.
