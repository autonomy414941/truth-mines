# A singly exponential gap for general sparse polynomials

For every $P\in\mathbb Z[X]$ with $k$ nonzero coefficients and $M(P)>1$,
[**sparse_mahler_general**](Solution.lean) proves

$$
M(P)\ \ge\ 1+2^{-32768 k^4}.
$$

Here $M$ is Mathlib's Mahler measure after mapping coefficients to $\mathbb C$.
The bound is independent of degree, coefficient heights, reducibility,
multiplicities and the number or degrees of cyclotomic factors.

[Dobrowolski, Acta Arithmetica 123 (2006), Theorem 1, p. 202](https://www.impan.pl/shop/publication/transaction/download/product/83526)
gives the gap $\exp(-a\,3^{\lfloor(k-2)/4\rfloor}k^2\log k)$ with an absolute
$a<0.785$. The exponent in the new denominator grows polynomially in $k$.
This improves the asymptotic dependence for general polynomials. The older
bound is better for small $k$. The absolute gap in Lehmer's problem remains open.

The [inverse-cubic gap](../SparseLehmer/README.md) is much stronger on its own
class of monic irreducible polynomials. Factoring $P$ can lose all control of
the number of terms in an irreducible factor. Even the proportion of roots left
after deleting the roots of unity can be arbitrarily small at fixed $k$, as
in $(X^N-1)(X-2)$ for $N>1$. The key here is to find a **prefix** of $P$
with the same nontorsion roots, whose degree is at most a singly exponential
factor times their number.

## Proof

Removing powers of $X$ preserves both $k$ and $M$. For $1<M<2$ the leading
and constant coefficients then have absolute value one, and we can make $P$
monic by changing sign. Let $G$ be the monic product over all nontorsion
roots with multiplicities, and $g=\deg G>0$.

### A signed expansion for the roots of unity

Put $Q=k!$. An integral relation at a root of unity $z$ involving at most $k$
terms vanishes separately on each class of exponents $i$ with equal $z^{Qi}$.
This form of [Mann's theorem](Mann.lean) follows by induction on the order $r$
of $z$. If $r\nmid Q$, write $r=pq$ with $p$ prime and either $p\mid q$ or
$p>k$. The [rotations](PrimeRotation.lean) $z^{1+qt}$, $0\le t<p$, are
conjugates with at most one exception. An exception requires $p>k$, so an
exponent class modulo $p$ is empty. Fourier inversion then forces even the
exceptional evaluation to vanish. Separate the classes, remove the common
monomial in each and contract the exponents by $p$.

Mark each positive difference $d$ of support indices for which $z^{Qd}=1$.
No marks means no root. Otherwise put $b$ equal to the gcd of the marked
differences. The order $h$ of $z^b$ divides $Q$. Within each vanishing class,
shifting by its least exponent exhibits a relation at the primitive $h$-th
root $z^b$. Conjugacy thus transfers every relation on this support between
points having the [same marks and order](TorsionPattern.lean). Applying
$X\,d/dX-i$ for a support index $i$ drops that term and lowers the order
of vanishing at a nonzero root by one. This proves transfer of
[multiplicity](Multiplicity.lean) and bounds it by $k$.

Write $\mu_n$ for the set of $n$-th roots of unity. The exact order test
on $z^b$ expands by Möbius inversion into signed indicators of $\mu_{be}$
for $e\mid h$. Summing over $h\mid Q$ costs at most $Q^2 k$ in absolute
coefficient sum. Each of at most $k^2$ mark tests costs a factor of three.
Indeed, selecting between functions $f_0,f_1$ gives
$f_0+1_{\mu_n}(f_1-f_0)$ and intersections use the gcd. This yields a
[finite expansion](TorsionExpansion.lean) of the torsion multiplicity function
as $\sum_n c_n 1_{\mu_n}$ with $c_n\in\mathbb Z$ and

$$
\sum_n |c_n|\le B=3^{k^2}(k!)^2 k.
$$

### Locating a gap in the binomial exponents

Let $A_m$ sum $(x/|x|)^m$ over all roots of $P$ with multiplicities.
The [Descartes and Bessel argument](../../Core/NumberTheory/MahlerMeasure/AngularBessel.lean) bounds the
sum of $|A_m/m|^2$ over any finite set of positive indices by $64k^2$.
The contribution from torsion roots is $S_m=\sum_{n\mid m}n c_n$.
In particular $|S_m-A_m|\le g$.

Suppose $L\ge4g$ and an index $n\in[4BL,U)$ has $c_n\ne0$.
[Möbius inversion](DivisorModes.lean) gives $n\le\sum_{m\mid n}|S_m|$.
The part with $m<L$ is at most $BL\le n/4$ by counting multiples in the
formula for $S_m$. There are at most $n/L$ remaining divisors, so replacing
$S_m$ by $A_m$ there costs at most $n/4$. Thus the remaining $|A_m|$ sum
to at least $n/2$. By Cauchy–Schwarz and $\sum_{m\mid n}m^2\le2n^2$,
the sum of $|A_m/m|^2$ on $[L,U)$ is at least $1/16$.

Take $2048k^2$ consecutive intervals starting at $4g$ with endpoint ratio
$R=(k+2)(4B^2+1)$. One has sum below $1/16$. For its left endpoint $L$,
[every active index](AngularGap.lean) is either below $4BL$ or at least $RL$.

### Cutting the polynomial

The [root identity](Binomials.lean) gives

$$
P\prod_{c_n<0}(X^n-1)^{-c_n}=G\prod_{c_n>0}(X^n-1)^{c_n}.
$$

Modulo $X^{RL}$ the high factors contribute only signs. The two
[low products](LowFactors.lean), including $G$ on the right, have degrees
at most $W=(4B^2+1)L$. One of the $k+1$ blocks $[jW,(j+1)W)$, $1\le j\le k+1$,
contains no term of $P$. [Cutting](Truncate.lean) there turns the congruence
into an equality for the prefix $T$, since both sides now have degree below
$(j+1)W$. All binomials have measure one and only torsion roots. Hence
[the prefix](ShortWitness.lean) has at most $k$ terms, the same $g$ nontorsion
roots, $M(T)=M(P)$, and $d=\deg T\le 4R^{2048k^2}g$.

### A height bound that counts the nontorsion roots

For each nontorsion irreducible factor of $T$, let $h$ be its log measure
divided by its degree. Write $m=10k$. Suppose $10^{20}m^{16}dh\le1$.
For every $1\le r\le d$, take the orbit of **distinct** $r$-th powers of
the conjugates. Its size $D$ can drop, but equal fiber sizes give log measure
$H=Drh$. Applying the [irreducible bound](../SparseLehmer/Mahler.lean) with at
most $D+1$ terms gives $1\le10^{19}D^3 H$ and hence $D\ge m^4$.

For points $x$ of this orbit set $u_x=e^{-1/D}x/\max(1,|x|)^2$.
The first Fourier mode of the logarithmic kernel, the discriminant bound
off the diagonal and a cost of $\log(D+1)$ on the diagonal give

$$
\left|\sum_x u_x\right|^2\le D(2H+1+\log(D+1)).
$$

Replacing $u_x$ by the phase of $x$ costs at most $1+2H$ in the sum.
The resulting [first moment](FirstMode.lean) has absolute value at most
$8D/m$. Pull back along the power map. On the original orbit, pair
$x^i/\max(1,|x|)^d$ with the phase of $x^j$ by averaging against its conjugate.
The radial error averages at most $dh$, since the roots are units.
For $0\le i,j\le d$ the [pairing](Orthogonality.lean) therefore differs
from $\delta_{ij}$ by at most $9/m$. Pairing the relation $T(x)=0$ against
the phase for a [largest coefficient](Relation.lean) is impossible since
$9k/m<1$.

[Summation with multiplicities](FactorHeight.lean) gives
$g\le10^{20}(10k)^{16}d\log M(T)$. Substitute the degree bound and cancel
$g$. The [constants](Constants.lean) use $B\le2^{5k^2}$ and $R\le2^{15k^2}$.
Finally $\log M(P)\le M(P)-1$ gives the stated result.

## Sources and adaptations

The 2006 paper above supplies the comparison and the framework of separating
cyclotomic factors from a sparse polynomial. See its Lemma 1, its Lemma 2
quoting H. B. Mann (1965), and its use of Hajós' multiplicity lemma.
For quantitative equidistribution compare
[D’Andrea, Narváez-Clauss and Sombra, Theorem 1.2](https://arxiv.org/abs/1606.04299).
Here only a single mode on each powered orbit is needed.

This proof reuses the [sparse irreducible development](../SparseLehmer/README.md),
including its adaptation of exponent contraction and Gram estimates from the
[Alpöge–Anonymous–Claude release](https://math.mit.edu/~drew/alpoge-anon-claude/).
Compare the original
[exponent splitting](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M41683.lean#L95-L119),
[derivative calculation](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M82888.lean#L39-L46)
and [Gram identity](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M43550.lean#L42-L54).
The prime split here uses rotations in characteristic zero.
All ingredients are proved in Truth Mines or supplied by Mathlib.
