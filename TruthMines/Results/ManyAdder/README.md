# Rényi entropy of sums of independent binary vectors

Let $X_1,\ldots,X_h$ be independent random vectors in $\{0,1\}^n$.
Their laws can differ and each law can correlate the coordinates arbitrarily.
Add over the integers in each coordinate. For every $h\ge1$ and $0\le a<1$,

$$
H_a(X_1+\cdots+X_h)\le nH_a(\operatorname{Bin}(h,1/2)).
$$

Independent uniform words attain equality. This proves the part below order
one of [Gu's Conjecture 5.4](https://arxiv.org/pdf/1809.07364#page=21),
which asks for identical input laws. The range $1<a<2$ is outside this proof.
For two summands the assertion is [Ajjanagadde and Polyanskiy's Conjecture 1](https://gajjanag.github.io/doc/allerton15_renyi.pdf),
proved by [He](https://doi.org/10.5281/zenodo.25193387).

The main declarations in `TruthMines.Results.ManyAdder` are `uniform_maximizes`
and `fair_entropy` in [Statement.lean](Statement.lean) and [Solution.lean](Solution.lean).
[Words.lean](Words.lean) defines the sum and the mass on its fibers.
`output_val` identifies each output digit with the ordinary sum of the bits.
The formalization uses nats, with log support size at order zero.

## Induction on word length

Assume $0<a<1$. Write $Z$ for the sum of the $a$-th powers of the fair
binomial probabilities. Denote the output mass at first digit $k$ and
remaining digits $s$ by $F_k(s)$. Set

$$
z_k=\left(Z^{1-n}\sum_s F_k(s)^a\right)^{1/a}.
$$

Let $p_i$ be the first-bit mean of user $i$ and $p$ their average.
For any $x,y>0$ the key bound is

$$
\sum_{k=0}^h z_k x^k y^{h-k}
\le \prod_{i=1}^h(p_i x+(1-p_i)y)
\le (p x+(1-p)y)^h .
$$

Indeed, reverse Minkowski for nonnegative functions moves the sum of the
weighted slices inside the $\ell^a$ functional. The combined slice is the
convolution on the remaining digits after weighting each input by $x$ for
first bit one and $y$ for first bit zero, then summing out that bit. The
normalizing factors multiply to the middle expression. Apply induction
to the normalized laws, then use arithmetic–geometric mean.
See [Minkowski.lean](Minkowski.lean), [Tilt.lean](Tilt.lean),
[Normalization.lean](Normalization.lean) and [Induction.lean](Induction.lean).

## Testing the generating polynomial

Write $b_k=\binom hk p^k(1-p)^{h-k}$. For $0<p<1$ the tangent to the
concave power function reduces $\sum z_k^a\le\sum b_k^a$ to

$$
\sum_k (b_k-z_k)b_k^{a-1}\ge0.
$$

Put $d=1-a$. Up to a constant and a geometric factor, the test weights
are $(k!)^d((h-k)!)^d$. Multiplication by either factorial power preserves
nonnegativity of the homogeneous polynomial on the positive quadrant.
To see this, integrate a rescaling of the first variable against
$t^{d-1}e^{-rt}\,dt/\Gamma(d)$ on the positive half-line. Rescaling
by $e^{-t}$ multiplies coefficient $k$ after integration by $(r+k)^{-d}$.
Take products of these operations and use

$$
m^k\prod_{j=1}^m\frac{j}{j+k}
=k!\prod_{j=1}^k\frac m{m+j}\longrightarrow k!.
$$

Apply the same argument to the second variable. This proves the tangent
bound. A small positive perturbation covers the two endpoints of $p$.
See [Moments.lean](Moments.lean), [Factorial.lean](Factorial.lean),
[Comparison.lean](Comparison.lean) and [Polynomial.lean](Polynomial.lean).

## Maximizing the scalar binomial power sum

This scalar step also follows from the more general joint concavity
theorem of [Wang](https://arxiv.org/abs/2609.27433).
Here is the direct argument used in Lean.

Take $1/2\le p<1$. Give $K$ probabilities proportional to $b_k^a$
and put $m=\mathbb E K\ge h/2$. Reindexing adjacent counts gives

$$
(1-p)^a\mathbb E K^a=p^a\mathbb E(h-K)^a.
$$

Consider $g(x)=(x/m)^a-((h-x)/(h-m))^a$. It is convex on $[h/2,h]$.
For each complementary pair of counts there is at least as much mass
on the upper side. The symmetric part of the pair averages to at least
$g(h/2)$ by concavity of the power function and $m\ge h/2$.
Replacing that part by mass at $h/2$ preserves the mean. The tangent at
$m$ now gives $\mathbb E g(K)\ge g(m)=0$.
Combining the two moment comparisons yields $m\le hp$, exactly the
sign needed for the binomial power sum to be nonincreasing on $[1/2,1]$.

See [Reflection.lean](Reflection.lean), [Pairing.lean](Pairing.lean),
[Balance.lean](Balance.lean), [Bias.lean](Bias.lean) and
[Scalar.lean](Scalar.lean). Thus $\sum z_k^a\le Z$, completing the
induction. [Uniform.lean](Uniform.lean) counts the words of each weight
and verifies attainment and full support.
