# An inverse-sixth-power gap for general sparse polynomials

For every integer polynomial $P$ with $k$ nonzero coefficients and $M(P)>1$,
[**sparse_polynomial_gap**](Polynomial.lean) proves

$$
M(P)\ \ge\ 1+\frac{1}{10^{19} k^6}.
$$

Here $M$ denotes Mathlib's Mahler measure after mapping coefficients to
$\mathbb C$. The degree and the coefficient heights are unrestricted.
Arbitrary cyclotomic cofactors, repeated roots and zero roots are allowed.

## Comparison

[Dobrowolski (2006), Theorem 1, p. 202](https://www.impan.pl/shop/publication/transaction/download/product/83526)
gives the gap $\exp(-a\,3^{\lfloor(k-2)/4\rfloor} k^2\log k)$ for an absolute
$a<0.785$. The [earlier general theorem in Truth Mines](../SparseMahler/README.md)
gives $2^{-32768k^4}$. The present bound is inverse polynomial in $k$.
It improves the asymptotic dependence in the general case. Known estimates
for small numbers of terms can be stronger, and the
[irreducible bound](../SparseLehmer/README.md) is stronger in its own setting.
Lehmer's question of a positive absolute gap remains open.

The difficulty with factoring a sparse polynomial is that neither the
number of terms in a factor nor the proportion of roots left after deleting
roots of unity is controlled by sparsity. We change the exponents of the
**whole polynomial**, keeping enough additive relations to preserve its
log measure to a chosen accuracy. The replacement can have completely
different irreducible factors.

## Proof

Write $H=\log M(P)>0$. If $H<1/(10^{19}k^6)$, take the last positive
integer $m$ with $10^4m^3H<1$. Then

$$
m\ge 10^5k^2,\qquad
\frac1{10^5m^3}\le H<\frac1{10^4m^3}.
$$

This choice lets us keep the approximation error smaller than $H$ without
assuming any prior lower bound for $H$.

### Compressing the exponents

Let $N=m^{50k}$. [Compression](Compression.lean) replaces the $k$ exponents
$a_i$ by distinct nonnegative integers at most $2(4N)^k$, preserving in
both directions every equality between two sums of $n\le N$ exponents,
with repetitions. This is a Freiman isomorphism of order $N$.

Suppose some coordinate $d$ is larger than the bound. Simultaneously
approximate $a_i/d$ by $b_i/q$ by putting the fractional parts of the
first $(4N)^k+1$ multiples into boxes of side $1/(4N)$. Then
$0<q<d/2$, $0\le b_i\le a_i$ and $|b_i-qa_i/d|\le1/(4N)$.
The coordinate with $a_i=d$ has $b_i=q$. Replace $a_i$ by $a_i-b_i$.
A difference $D$ of the two sums becomes an integer within $1/2$ of
$(1-q/d)D$, preserving both zero and strict sign. The sum of the
coordinates decreases.

Keep the coefficients fixed to obtain $Q$. Normalize both lists by dividing
by the same coefficient of largest modulus. On the unit circle let $f$ and
$g$ denote the normalized sums. Expanding powers and integrating each
frequency gives [exact matching](Moments.lean) of the means of $|f|^{2n}$
and $|g|^{2n}$ for $n\le N$.

### Logarithms and small values

Write $\langle\cdot\rangle$ for a uniform angular average and put
$w_u(x)=u^2/(u^2+x^2)$. For $0<s\le1$ we prove

$$
\left\langle w_{s^k}(|f|)\right\rangle \le 12ks.
$$

The [induction](SmallValues.lean) needs only one coefficient of modulus at
least one. Shift or reflect the frequencies to lie in $[0,d]$ with a term
at zero and the designated coefficient at frequency at least $d/2$.
Reflection conjugates the coefficients as well. For $k>1$ set $v=2f'/d$
with the derivative taken in the angle. This removes one term while keeping
the designated coefficient large. With $u=s^{k-1}$ we have pointwise

$$
w_{su}(|f|)\le w_u(|v|)+w_{su}(|f|)|v|/u.
$$

For either real component $F$ of $f$, the derivative has at most $2d$ zeros
in the open period unless identically zero, by
[clearing negative powers](FrequencyZeros.lean). Between these zeros,
the variation of $r\arctan(F/r)$ is at most $\pi r$. Its derivative is
$w_r(F)F'$. The [variation bound](Variation.lean) on both components gives
$\langle w_r(|f|)|v|\rangle\le12r$ after [normalization](Derivative.lean).
The induction follows with $r=su$.

Let $L_r(f)=\langle\log(r^2+|f|^2)\rangle$. [Halving](Halving.lean) $r$
costs at most $3\langle w_r(|f|)\rangle$. Grouping $k$ halvings at a time
and passing to the [integrable limit](Limit.lean) gives

$$
|L_{s^k}(f)-2\langle\log|f|\rangle|\le72k^2s.
$$

For $r=s^k$ and $A\ge r^2+k^2$ expand $\log(1-x)$ to order $N$ with
$x=1-(r^2+|f|^2)/A$. The [uniform error](Smooth.lean) is at most
$A^2/(Nr^4)$. The truncated means agree by moment matching. The common
coefficient used for normalization cancels, leaving the
[comparison](Relabel.lean)

$$
|H-\log M(Q)|\le 72 k^2s+\frac{A^2}{Ns^{4k}}.
$$

With $s=m^{-8}$ and $A=m^2$ the [error](Parameters.lean) is at most
$1/(10^6m^3)$. In particular $0<\log M(Q)<1/(100m^3)$. The compressed
degree satisfies $\log(1+\deg Q)\le m\log m/1000$.

### Applying a degree bound only after compression

We prove a [Dobrowolski estimate](Degree.lean) for these parameters.
Select an irreducible factor of positive log measure. In the case
$M(Q)<2$ it can be made monic with unit constant coefficient.
Whenever powering its conjugates identifies two of them, take the
[relative norm](NormDescent.lean) by multiplying within each fiber.
The distinct products form a smaller orbit. Counting repetitions preserves
log measure, so removing them gives a positive log measure no larger than
before.

For the resulting orbit of size $D$ and log measure $J$, take
$t=1/(100Dm^3)$ and the layers with exponents $a=1$ and primes
$m<a\le m^2\log m$. The layer points are powers of
$e^{-t}x/\max(1,|x|)^2$. For the logarithmic kernel
$-\log|1-u\overline v|$ the [discriminant estimate](DegreeOrbit.lean)
bounds the energy of a layer against itself by

$$
D\left(2aJ+Dat+\log(1+1/(at))\right).
$$

The degree bound makes the last term affordable in the
[prime quadratic form](../SparseLehmer/OrbitBound.lean). The off-diagonal
bounds come from nonzero integral resultants, with a saving of $D\log p$
between the original orbit and its $p$-th powers. Positivity forces
$J\ge1/(100m^3)$, contradicting the upper bound for $\log M(Q)$.
Finally $H\le M(P)-1$ gives the theorem.

## Sources and scope

* For small models of additive relations compare
  [V. Lev's discussion of Freiman isomorphisms](https://mathoverflow.net/questions/225773/freiman-isomorphic-sets).
* The small-value induction is a smooth adaptation of
  [W. Lawton, Theorem 1](https://arxiv.org/abs/1904.09373).
  See also [E. Dobrowolski (2017), Theorem 1.1](https://doi.org/10.4153/CMB-2016-066-x).
  For regularizing log measure in a quantitative version of the Boyd–Lawton
  theorem see [Brunault, Guilloux, Mehrabdollahei and Pengo, §4](https://arxiv.org/abs/2203.12259).
  Here the comparison takes place between two univariate sums with matching moments.
* The degree argument is in the tradition of Dobrowolski's 1979 theorem.
  Compare [Voutier's effective version](https://arxiv.org/abs/1211.3110).
  Our constants in the degree estimate are deliberately coarse.
* We reuse the [prime and energy arguments](../SparseLehmer/README.md)
  developed from the [Alpöge–Anonymous–Claude proof suite](https://math.mit.edu/~drew/alpoge-anon-claude/).
  In particular the separation of the Gram calculation from the local
  inequalities draws on the [original checked identities](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M43550.lean#L42-L54).
  The coarser kernel estimate used for the first moment in
  [FirstMode](../SparseMahler/FirstMode.lean) is used here at variable radii.
  Every proof ingredient is supplied by Truth Mines or its existing dependencies.
