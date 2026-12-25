# A near inverse-square Mahler gap for sparse quotients

Let $P,Q\in\mathbb Z[X]$ with $M(P)>1$ and $M(Q)=1$. Suppose
$P/Q=A/B$ for $A,B\in\mathbb C[X]$ with $B\ne0$. Let $s$ count the nonzero
coefficients of $A$ and $B$ together, and put $k=2000+32(s+2)$.

[**sparse_presentation**](Solution.lean) (claims in [Statement.lean](Statement.lean)) proves

$$
M(P)>1+\frac{1}{80000\,k^2[8(1+\log k)]^6}.
$$

There are no restrictions on degrees, multiplicities or coefficient heights.
The equality means $PB=QA$. Both pairs may have common factors. For example,
setting $Q=B=1$ and $A=P$ gives the bound with $s=1+\#\mathrm{supp}(P)$.
The freedom to divide by $Q$ and to choose any presentation matters because
cancellation can turn a two-term numerator into an arbitrarily long polynomial.

## Comparison

For a general integer polynomial with $t>1$ terms and measure greater than
one, [Dobrowolski, Acta Arithmetica 123 (2006), Theorem 1, p. 202](https://www.impan.pl/shop/publication/transaction/download/product/83526#page=2)
gives the gap $\exp(-a\,3^{\lfloor(t-2)/4\rfloor}t^2\log t)$ with $a<0.785$.
The closest general result in this repository is
[**sparse_polynomial_gap**](../../SparseGap/Polynomial.lean), giving
$1/(10^{19}t^6)$ for arbitrary integer polynomials. Earlier results include
the [singly exponential bound](../../SparseMahler/README.md) $2^{-32768t^4}$
and the [inverse-cubic bound](../../SparseLehmer/README.md) for monic
irreducible polynomials. The new general bound has order
$t^{-2}(1+\log t)^{-6}$ and also applies to sparse rational presentations.

For a polynomial alone take $k=2000+32(t+3)$. The ratio of the new gap
to the inverse-sixth-power gap is
$10^{19}t^6/(80000k^2[8(1+\log k)]^6)$. It is about $0.91$ at $t=4$
and $3.33$ at $t=5$. Its logarithmic derivative with respect to $\log t$ is
$6-(32t/k)(2+6/(1+\log k))>0$. Thus the new gap is larger from five terms
onward in this comparison. Bounds for specific small term counts can be
much stronger. The absolute gap in Lehmer's problem remains open.

## Proof

Write $U_n$ for the sum of the $n$th powers of the roots of $P$ minus the
corresponding sum for $Q$. Write $A_n$ for the same difference with each
nonzero root $z$ replaced by $z/|z|$. All roots are counted with multiplicity.
The central estimate [angular_gap](AngularGap.lean) needs only

$$
32\sum_{n=1}^N |A_n/n|^2\le k^2
\qquad\text{for every }N.
$$

Indeed $A_n$ is also the difference of the angular sums of the two polynomials
in the sparse presentation. For a polynomial with $u$ terms, the squared
sum of its normalized angular modes is at most $\pi^2(u+1)^2$ by the
[finite Bessel estimate](../../Core/NumberTheory/MahlerMeasure/AngularBessel.lean). We remove powers of
$X$ and normalize the leading coefficient to apply it.

### Stop at the first costly binomial expansion

It suffices to handle $M(P)<2$. Then, after removing zero roots and adjusting
signs, both polynomials are monic. For positive $n$ write

$$
U_n/n=\sum_{d\mid n} e_d\,d/n.
$$

The $e_d$ are integers. To see the key point, compare the two reciprocal
polynomials, each with constant one. Their first differing coefficient,
at index $d$, gives a nonzero integer $e_d$ by logarithmic differentiation.
Multiplying one of the polynomials by $(X^d-1)^{|e_d|}$ cancels this term.
The measures stay unequal, so there is always a next index. The proof in
[Realize](Realize.lean), [Binomial](Binomial.lean) and [Escape](Escape.lean)
only constructs finite prefixes.

Put $R=k^8$, $L=1+\log R$, $T=k^2 L^2$. Stop at the first $N$ with
$E_N=\sum_{d\le N}e_d^2>T$. At most $T+1$ entries through $N$ are nonzero,
even if the last entry is very large.

### Compare ordinary and angular powers up to the stopping index

The matrix taking the exponents to $U_n/n$ has entries $1/r$ when $n=rd$.
Its inverse has entries $\mu(r)/r$. For either matrix the part with $r\le R$
has absolute row and column sums at most $L$. For $r>R$ the sum of squares in
each row and each column is at most $2/(R+1)$. Restrict one side to the support
of the exponents to bound the tail by its Frobenius norm. In the forward
direction this gives $\sum_{n<N}|U_n/n|^2\le4L^2T$.
See [Dilation](Dilation.lean), [Schur](Schur.lean), [Euler](Euler.lean)
and [Crossing](Crossing.lean).

To compare the two sequences, reflect exterior roots of $P$ into the disk
using the [Blaschke factors](../../Core/NumberTheory/MahlerMeasure/RootFilter.lean) with product $B_0$.
For each folded root $b=ru$, $0<r\le1$ and $|u|=1$, take the factor

$$
\frac{1+r}{2}\frac{1-uX}{1-bX}.
$$

It is the average of 1 and a rotated Blaschke factor. Its multiplication
contracts the squared coefficient norm on every prefix. Let $D$ be the
product of these factors. With $m=4(M(P)-1)$, both $B_0$ and $D$ have
squared constant term at least $1-m$, using the product of the original
root moduli and the bound on their exterior product. The logarithmic
derivatives give the formal series identity

$$
B_0D\sum_{n\ge1}(U_n-A_n)X^n=B_0XD'-DXB_0'.
$$

The contribution of $Q$ cancels since all its nonzero roots are roots of
unity. See [Radial](Radial.lean) and [Transfer](Transfer.lean).

If $20000mL^4T\le1$, extracting coefficient $n$ and applying Cauchy–Schwarz
to the earlier coefficients gives

$$
|(U_n-A_n)/n|^2\le 16m+8m\sum_{j<n}|(U_j-A_j)/j|^2
\le (10L)^{-2}\qquad(1\le n\le N).
$$

The [comparison](Comparison.lean) uses only the forward estimate **before**
the crossing. Now invert on the support of $e$ through $N$. The near part
costs at most $L$ in operator norm on angular data and at most $1/10$ per
index on the error. The far part uses the forward bound through $N$ in
terms of $E_N$ itself, with a small enough coefficient to absorb it.
[Threshold](Threshold.lean) obtains $E_N\le T$, a contradiction.
Thus $1<20000mL^4T$ and $L\le8(1+\log k)$ gives the stated result.
