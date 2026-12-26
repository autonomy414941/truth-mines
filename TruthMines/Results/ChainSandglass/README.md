# The Sandglass Conjecture on products of odd-sized chains

Let L be a product of finitely many nonempty finite chains of
cardinalities mᵢ. On each coordinate the join takes the maximum
and the meet takes the minimum. A pair F,G of subsets of L is
recovering if, over all a in F and b in G, the join determines a
and the meet determines b.

[Ahlswede and Simonyi (1994), Section 2](https://www.renyi.hu/~simonyi/sandglass.pdf#page=3)
conjecture that the largest product |F||G| is achieved by a full
sandglass (↑c,↓c). They proved this for two factors.
[Csákány (2000)](https://doi.org/10.1016/S1571-0653%2805%2980131-3)
proved it for three factors and for any fixed number of sufficiently
long chains.

**Theorem.** The conjecture holds whenever every mᵢ is odd. There
is no bound on the number of factors, and they may be of different
sizes. For mᵢ=2kᵢ+1 the maximum product is

    ∏ᵢ (kᵢ+1)².

[Solution.lean](Solution.lean) (specified in [Statement.lean](Statement.lean)) proves this as
`TruthMines.Results.ChainSandglass.odd_sandglass`. The middle point in
each coordinate gives the optimal center. The upper and lower
families have the same size, and each join and meet is exactly the
input it needs to identify.

## A more general upper bound

Suppose we require only that the join identifies a for fixed b and
that the meet identifies b for fixed a. This is the pairwise
cancellation condition used here. For any chain sizes,

    |F||G| ≤ ∏ᵢ ((mᵢ+1)/2)².

See `cancels_bound` in [Upper.lean](Upper.lean). A chain of size m
is represented as the ordered set of integers from 0 to d=m−1. When
m=2 for every coordinate, complementing the second input translates
the condition to ordinary cancellative pairs and this is the sharp
(9/4)ⁿ bound of [Fang and Huang](https://arxiv.org/abs/2609.01483).
For even m, the factor here exceeds the maximum single-coordinate
sandglass product by 1/4. The full conjecture for mixed or even
sizes remains open. The Boolean case illustrates the need to use
both recovery conditions in their stronger form, as
[Tolhuizen](https://doi.org/10.1109/18.841182) attained the
cancellative bound in exponential rate.

## Proof

A test on a chain consists of two letter weights r,s in [0,1] and
two subprobability distributions M(y,·), N(x,·) satisfying

    M(y,max(x,y)) N(x,min(x,y)) = r(x)s(y).

With a test at every coordinate, take products over the coordinates.
For fixed b, the join words are distinct, so the first probability
matrix has column sums at most one. For fixed a, the second has row
sums at most one. Their entrywise product is the outer product of
the two word weights. The [rectangular matrix inequality](../CancellativeDensity/Matrix.lean)
therefore bounds the product of the two partition functions by 1.
See [Projection.lean](Projection.lean).

Two kinds of tests suffice.

1. Restrict each side to one letter, independently.
2. Choose adjacent letters l,h=l+1 and a fraction t in [0,1].
   Give first letters up to l weight 1 and h weight t.
   Give second letters from h onwards weight 1 and l weight 1−t.
   The remaining weights are zero. When y=l, put mass t on h
   and 1−t on l in the join distribution. Use the same distribution
   for the meet when x=h. For y>l the join distribution is concentrated
   at y, and for x<h the meet distribution is concentrated at x.
   The remaining distributions vanish.

See [Test.lean](Test.lean) and [Cut.lean](Cut.lean). These tests
realize every pair of sums (u,m+1−u) with 1≤u≤m, including m=1.
See [Range.lean](Range.lean).

Now turn the weights into unit weights one coordinate at a time.
With the other coordinates fixed, denote by Aₓ,Bᵧ the total
weights of the two slices for each letter, omitting the current
coordinate. Suppose every test satisfies

    (∑ₓ r(x) Aₓ)(∑ᵧ s(y) Bᵧ) ≤ K.

Write A,B for the two maximal slice weights. The zero cases
are immediate. Set p=∑Aₓ/A and q=∑Bᵧ/B. Both lie in [1,m].
A singleton test gives AB≤K. Choose a test with

    u = (m+1+q−p)/2,     z = max(0,(p+q−m+1)/2).

At most (m−u)A is lost on the first side, and at most (u−1)B
on the second. Hence the retained weights are at least Az and Bz.
This gives ABz²≤K, and also ABz≤K by averaging the two estimates.
Consequently

    ABpq ≤ AB((p+q)/2)² ≤ AB(z+(m−1)/2)² ≤ K((m+1)/2)².

[Balance.lean](Balance.lean) and [Fiber.lean](Fiber.lean) check this
step. Induction gives the product bound with no rounding loss at
odd cardinalities.
