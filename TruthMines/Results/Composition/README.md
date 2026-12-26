# Separable codes for the compositional channel

In each test every item has one of $q$ labels. The observation records
the multiplicity of each label among the $h$ active items. Require
distinct vectors of histograms for all distinct $h$-subsets of the
$M$ items. Let $R(h,q)$ be the limsup of the largest $(\ln M)/n$
for $n$ tests. All logarithms are natural.

[D’yachkov, Polyanskii, Vorobyev and Shchukin, Sections II.D and III.F–G](https://arxiv.org/pdf/1701.06085#page=5)
call this channel the B–MAC and highlight the challenge of improving
the entropy bound. Their equation (18) for this channel is

$$
C(h,q)=\frac1h H(\mathrm{Multinomial}(h;1/q,\ldots,1/q)).
$$

[Solution.lean](Solution.lean) proves `compositional_gap` (specified in [Statement.lean](Statement.lean)), giving the uniform separation

$$
R(2q,q)\le 0.74 < 0.80 < C(2q,q)
\qquad (q\ge10000).
$$

Both numerical bounds are formalized. For each such alphabet the bound
$M\le\exp(0.74n)$ holds for every sufficiently large $n$. The threshold
may depend on $q$. The graph bound in equation (19) is useful for large
alphabets at fixed order. Here it gives $(q+1)\ln q/(2q+1)$.

## General bound

For every $h=2s\ge4$, $q\ge2$ and $t\ge0$, let $P$ be minus the log probability
that two independent batches of $s$ uniform letters have the same histogram.
Let

$$
S=2st(1-1/q)+\ln\sum_{\substack{d\in\{-s,\ldots,s\}^q\\\sum_i d_i=0}}
\exp\left(-t\sum_i d_i^2\right).
$$

[Solution.lean](Solution.lean) gives `compositional_rate`:

$$
R(2s,q)\le \frac{PS}{s(P+S)}.
$$

[Statement.lean](Statement.lean) defines `Separates` on finite subsets.
The theorem gives a uniform length threshold for each strictly larger
rate. For orientation, here are numerical evaluations with $t=q/(4s)$,
rounded to six decimal places. They illustrate the formula for smaller
alphabets beyond the uniform comparison above.

| Alphabet | Active items | Entropy bound | New bound |
| ---: | ---: | ---: | ---: |
| 3 | 4 | 0.620281 | 0.508442 |
| 3 | 10 | 0.346675 | 0.294146 |
| 3 | 40 | 0.121858 | 0.108236 |
| 4 | 8 | 0.561682 | 0.470467 |
| 8 | 16 | 0.686084 | 0.580745 |
| 16 | 32 | 0.758600 | 0.646505 |

For fixed $q$ and large $s$, the scale of the improvement can be seen
from the following asymptotic calculation. Write $d=q-1$ and
$L=\tfrac d2\ln(4\pi s/q)-\tfrac12\ln q$. The covariance matrix for
one uniform draw in the first $d$ counts is $I/q-\mathbf1\mathbf1^T/q^2$,
of determinant $q^{-q}$. The lattice local central limit theorem for
differences of batches gives $P=L+o(1)$, since the increments have twice
this covariance and their support contains zero and the coordinate
vectors. At $t=q/(4s)$ the Gaussian Riemann sum on the zero-sum lattice
of covolume $\sqrt q$ gives $S=L+d/2+o(1)$. Thus the bound has numerator
$L+d/4+o(1)$ over $2s$, compared with $L+d/2+o(1)$ from the multinomial
entropy. The latter follows from Stirling's formula in
$2s\ln q-\ln((2s)!)+q\mathbb E\ln(X!)$ for $X$ binomial with parameters
$2s,1/q$, expanding around its mean. These expansions and the small
table are explanatory. The Lean proof uses finite sums throughout.
The exact rate and the leading factor-of-two gap at fixed $q$ remain open.

## Counting histograms

Split the tests into a prefix of length $a$ and suffix of length $b$.
Represent a label by its incidence vector of length $q$. Take $s$
positive slots and $s$ negative slots. Let $Q$ count ordered assignments
to slots with the same two prefix histograms, allowing repetitions.
Use the Fourier representation of $Q$ as an average of absolute
$2s$-th powers from [EvenSums](../EvenSums/README.md).

1. Apply a common cyclic translation to the labels on each prefix row.
   These translations preserve histogram matches. Averaging the complex
   sum over all translations makes every item uniform on the full product
   of alphabets. Convexity, followed by splitting the uniform match count
   row by row, gives $Q\ge M^{2s}e^{-aP}$.
   See [Translation](Translation.lean) and [Collision](Collision.lean).
2. In each suffix row the signed vector $D$ of multiplicities has total
   zero. For any real function $w$ on the items the sum over prefix matches
   of $(\sum_j \pm w(x_j))^2$ is bounded above by its diagonal contribution.
   This follows from the same opposite-sign Fourier comparison as for
   binary words. Apply it separately to the entries of each incidence
   vector **centered at $1/q$**. Its squared length is always $1-1/q$.
   This bounds the sum of $\|D\|^2$ over matches by $2s(1-1/q)Q$.
   See [Centered](Centered.lean).
3. Over the suffix, use the affine lower tangent of the exponential of
   $t(2sb(1-1/q)-\sum_i\|D_i\|^2)$. The tangent sums to at least $Q$.
   On distinct entries bound it by the exponential and apply the colored
   packing of [SubsetSumPacking](../../Core/InformationTheory/SubsetSumPacking.lean). Give price zero to
   vectors outside the zero-sum lattice. This gives a contribution at
   most $(2s)^{2s} e^{bS}$. On repeated entries bound the tangent by
   $1+2sbt$ and absorb their count using the lower Fourier moment.
   See [Price](Price.lean) and [Packing](Packing.lean).

The resulting inequality has $M^s$ bounded by a constant times $e^{bS}$
plus a polynomial in $b$ times $e^{aP}$. Taking $a$ near $nS/(P+S)$
gives the claimed rate.

## Checking the gap at order 2q

[Histograms](Histograms.lean) and [Fiber](Fiber.lean) compute the number
of words with a given histogram $u$ of total $m$ as $m!/\prod_i u_i!$.
Let $T_m$ be the sum of the squares of these sizes.

* For the prefix, $P=\ln(q^{2q}/T_q)$. Put $k=\lfloor q/20\rfloor$.
  Retain just the histograms with $6k,q-11k,4k,k$ entries equal to
  $0,1,2,3$ respectively. Their number is another multinomial coefficient.
  Each retained fiber has size $q!/(2^{4k}6^k)$.
  [Head](Head.lean) verifies $P\le1.272q$.
* For the suffix take $t=\ln(9/7)$ and relax the zero-sum constraint.
  The one-dimensional cost is bounded by
  $(9/7)^2(1+2\sum_{i=1}^q(7/9)^{i^2})\le5.851$.
  [Suffix](Suffix.lean) verifies $S\le1.767q$.
  A prefix fraction of $0.5815$ suffices for the stated upper rate.
* For the entropy bound [Benchmark](Benchmark.lean) lower bounds Shannon
  entropy by collision entropy. By weighting each count $i$ by $5^i/(i!)^2$,
  [Generating](Generating.lean) obtains
  $5^{2q}T_{2q}\le ((2q)!)^2(17.1)^q$.
  Hence $\ln(q^{4q}/T_{2q})>1.6q$ in the stated range.

[Series](Series.lean) verifies both scalar sums by finite geometric tails.
[Factorial](Factorial.lean) bounds the logarithm of each factorial by
elementary induction, and [Logs](Logs.lean) checks rational logarithm
bounds by kernel reduction.
