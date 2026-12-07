# A smaller upper bound for the integer Chebyshev constant of the unit interval

**Theorem.** The integer Chebyshev constant of the unit interval satisfies
$$
                   t_{\mathbb Z}([0,1]) < 0.42263465.
$$
The witness is a single integer polynomial of degree 2,000,000,000,000,052. Compared with the November 2026 public certificate $0.422640947$, the upper endpoint decreases by 0.000006297. Compared with the bound $0.422684697505$ in Theorem 1 of Niedbala Giraudin, it decreases by 0.000050047505. The certificate consists of the integer multiplicities and coefficient lists in [product.json](product.json). [November certificate](https://github.com/elder-plinius/V3R1T4S/pull/961) · [Niedbala Giraudin, Theorems 1–2](https://arxiv.org/html/2610.00386v3)

A second certificate proves that every nonconstant product from the full November library, with arbitrary nonnegative integer multiplicities, has normalized norm **greater than 0.42264094674**. The new bound therefore requires a change of factors.

## Reusable core & next barrier

An integer polynomial supplied as a product can have enormous degree, while the cost of checking its normalized norm depends mainly on the degrees of its *distinct* factors. On each short interval we retain the signed linear term of each log-factor until the terms are added. Opposite slopes then cancel near a maximum of the product. A separate absolute bound handles a factor that can vanish in that interval. The checker rebuilds a cover of the entire interval from the factor file.

One can reuse the same checker with different factors or exponents. Further upper bounds require a witness with smaller normalized supremum. The exact value remains open. The published lower bound is $0.422228600019$. [Niedbala Giraudin, Theorem 2](https://arxiv.org/html/2610.00386v3)

## From the product to the constant

Let $a_n$ be the infimum of the supremum norm on $[0,1]$ among nonzero integer polynomials of degree at most $n$. Since $a_{n+m}\le a_n a_m$, $t_{\mathbb Z}=\lim_n a_n^{1/n}=\inf_n a_n^{1/n}$. For the list of pairs $(e_j,R_j)$ in the certificate, put
$$
  W(w)=\prod_j R_j(w)^{e_j},\qquad
  P(x)=W(x(1-x)),\qquad D=2\sum_j e_j\deg R_j .
$$
Each coefficient list is in descending order. Positive multiplicities and nonzero leading coefficients give $\deg P=D$. The image of $[0,1]$ under $x(1-x)$ is exactly $[0,1/4]$. Consequently $t_{\mathbb Z}\le\|W\|_{[0,1/4]}^{1/D}$. It suffices to prove the uniform strict inequality
$$
        \sum_j e_j\log|R_j(w)| < D\log U,\qquad U=0.42263465 .
$$
We use $\log 0=-\infty$. Compactness and continuity of $|W|$ give the strict inequality for the supremum.

## Construction and comparison

Niedbala Giraudin's Theorem 1 uses a 92-factor polynomial in $w$. On November 6, sfbmtud posted a 213-factor product with a stronger upper bound, together with exact interval checks. We used the latter factors as a starting library. Of the 236 polynomials in the present product, 143 occur in that 213-factor object and 93 are absent from it. The multiplicities were optimized for the present product. These counts compare explicit coefficient lists and carry no assertion of priority for individual factors. [October construction, §2](https://arxiv.org/html/2610.00386v3#S2) · [November factor file](https://github.com/sfbmtud/V3R1T4S/blob/74568a11672fa9160ebd71d326416f9fdf01ef51/known-knowns/integer-chebyshev-constant-unit-interval/2026-11-06-sfbmtud-b68801ee/object/candidate.json)

We used the dual masses of a sampled minimax linear program to score candidate factors by their mean log modulus per degree. Numerical discovery included weighted lattice reduction in the coordinate $1/w-6$. A second construction formed products of equal degree from library members, paired products with similar vectors of log moduli at the dual nodes, and factored their short integer linear combinations over the rationals. We repeated the process using factors selected by the updated linear program. The final nonnegative degree weights were converted to integer multiplicities. The certificate can be verified without repeating the search.

## Why changing the November multiplicities cannot suffice

The 213 atoms in [library-obstruction.json](library-obstruction.json) are pairs of integers $(n_i,m_i)$. Set $w_i=n_i/2^{52}$ and $M=\sum_i m_i$. For each of the 213 polynomials $R$ of the November witness the verifier proves
$$
   \sum_i m_i\log |R(w_i)| > 2M\deg(R)\log(0.42264094674).
$$
Each polynomial evaluation has exact integer numerator and denominator $2^{52\deg R}$. All masses are positive, and all nodes belong to $[0,1/4]$. A negative control adds a linear polynomial vanishing at the first atom and checks that its log-mean inequality fails.

Multiply the inequalities by the proposed nonnegative multiplicities and add. The maximum of the log product is at least its weighted mean. Since the library is finite, the smallest of its 213 normalized means also strictly exceeds the threshold, giving a uniform separation. Together with the November upper bound this locates the infimum over that library in an interval of width $2.6\times10^{-10}$. The separation applies only to products of the specified factors.

For identification, the SHA-256 of the November release's unmodified factor file is `b68801eed7ca3043a7b817aa6567d92b6d73519c3be888936589519de71055ce`. Extracting its descending coefficient lists in order gives the library in the obstruction file. The verifier checks the digest of those lists. [November factor file and provenance](https://github.com/sfbmtud/V3R1T4S/blob/74568a11672fa9160ebd71d326416f9fdf01ef51/known-knowns/integer-chebyshev-constant-unit-interval/2026-11-06-sfbmtud-b68801ee/object/candidate.json)

## Exact interval certificate

Divide $[0,1/4]$ into 256 equal blocks. In block $b$, write $w=(2b+1+y)/2^{11}$ with $-1\le y\le1$. Exact integer Horner substitution gives all coefficients of $2^{11d}R(w)$ for a degree-$d$ factor. Choose an integer $a$ and write $R=2^a G(y)$, rounding each coefficient of $G$ to an integer within one unit. The checker retains 105 significant binary places in the largest coefficient. Every error bound below concerns this rescaled polynomial $G$.

On a dyadic subcell put $y=u+ht$, where $|t|\le1$, $h=2^{-k}$, and $u$ is dyadic. Integer Horner evaluation of the rounded coefficients and their derivative gives integers $v,s$ approximating $G(u),G'(u)$. Each multiplication by $u$ rounded down incurs error less than one, and $|u|\le1$. Thus the value error is at most $E=2(d+1)$ and the derivative error is at most $E'=(d+2)^2$. The latter includes at most $\sum_{j=1}^{d}j$ from coefficient rounding and $d$ from evaluation. With rounded coefficients $b_j$, a bound on $\|G''\|_\infty/2$ over the full block is
$$
                   C=\sum_{j=2}^d \tbinom j2(|b_j|+1).
$$
Taylor's theorem now gives $|G(u+ht)-v-sht|\le r$, where $r=E+\lceil E'h\rceil+\lceil Ch^2\rceil$.

* If $|v|>\lceil|s|h\rceil+r$, $G$ has the sign of $v$ on the cell. From $\log(1+z)\le z$ for $z>-1$ we get $\log|G|\le\log|v|+(sh/v)t+r/|v|$.
* Otherwise $|G|\le |v|+\lceil|s|h\rceil+r$ gives a constant bound across the cell.

The terms $a\log 2$ from rescaling are included with their signs. For all affine bounds the same $t$ occurs. The maximum of the sum of their linear terms is the absolute value of the sum of their slopes. In units of $2^{-58}$ the code rounds each slope down and adds one unit per copy, valid for either sign of $t$. A cell closes only when its resulting upper bound lies strictly below a lower bound for $D\log U$. Bisection covers both closed halves of every cell that remains. An unresolved cell at the depth limit raises an error.

### Integer logarithms

The verifier uses only integer arithmetic. For $L=2048$, it tabulates lower and upper bounds for $\log(j/L)$, $L\le j\le2L$. The increments are $\log(1+1/j)$. The alternating series through the sixth and fifth powers gives lower and upper bounds respectively, rounded outward after scaling by $2^{58}$. The last table entry encloses $\log 2$.

For any integer $n>0$, put $k=\lfloor\log_2n\rfloor$, $j=\lfloor Ln/2^k\rfloor$, and $z=Ln/(2^kj)-1$. Then $0\le z<1/L$ and
$$
     z-z^2/2\le\log(1+z)\le z-z^2(1/2-1/(3L)).
$$
Adding bounds for $k\log2+\log(j/L)$ gives the enclosure for $\log n$. The same integer routine encloses the logarithm of the rational target by subtraction.

## Replay

Run from this directory with Python 3.

~~~sh
python3 -E -B -O verify_product.py
~~~

The checker certifies 3,937 terminal dyadic intervals, reaching depth 19 relative to $[0,1/4]$. As negative controls it rejects a claimed normalized norm $<0.49$ for both $w$ and $w(1-4w)$. Their exact normalized norms are $1/2$, attained at an endpoint and in the interior respectively. Both certify at $0.51$. At the dyadic point $w=186394909299/2^{40}$ the checker also proves that the normalized norm of this particular witness exceeds $0.42263464$. This last comparison concerns the witness alone.

The starting November coefficient data are credited to sfbmtud, with the earlier inputs credited in that release to David Niedbala Giraudin and predecessors. This certificate changes both the factor selection and the multiplicities. Reused contributor data retain the source attribution and CC BY 4.0 license indicated in the original release. [Source data license](https://github.com/sfbmtud/V3R1T4S/blob/74568a11672fa9160ebd71d326416f9fdf01ef51/known-knowns/integer-chebyshev-constant-unit-interval/2026-11-06-sfbmtud-b68801ee/LICENSE-DATA) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
