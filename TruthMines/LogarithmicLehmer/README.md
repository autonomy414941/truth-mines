# Lehmer's problem with a bounded positive logarithm

Write $M$ for multiplicative Mahler measure. For nonzero integer polynomials
$P,Q$ put

$$
h(P,Q)=\frac{1}{2\pi}\int_0^{2\pi}
\max\{\log |P(e^{it})|-\log |Q(e^{it})|,0\}\,dt.
$$

This is the average positive part of the logarithm of the modulus of $P/Q$.
Values at the finitely many zeros and poles do not affect it.

[**logarithmic_gap**](Gap.lean) proves that for every real $L$ there is
$\delta(L)>0$ such that for **all** $P,Q\in\mathbb Z[X]$,

$$
M(P)>1,\qquad M(Q)=1,\qquad h(P,Q)\le L
\quad\Longrightarrow\quad M(P)>1+\delta(L).
$$

Thus any sequence along which $M(P)$ approaches one from above must
have $h(P,Q)$ tending to infinity, even allowing a different correction
$Q$ of measure one at every step. Multiplication of the numerator by
factors of measure one is also allowed. There are no restrictions on
degree, signature, multiplicities, or the sizes and number of coefficients.

## What this adds

[Lehmer's question](https://arxiv.org/abs/math/0701397) asks for an
absolute gap. For a monic polynomial with constant term of modulus one,
$h(P,1)$ is exactly the height used by
[Soundararajan, *Equidistribution of zeros of polynomials*, p. 2](https://arxiv.org/pdf/1802.06506#page=2).
His discrepancy bound describes the locations of roots. Here an upper
bound on that height gives a positive gap for the Mahler measure.

[Lalín and Sinha, p. 293](https://dms.umontreal.ca/~mlalin/higherlehmerfinal.pdf#page=37)
highlight the variance of $\log|P|$ for reciprocal noncyclotomic polynomials.
In particular that variance must diverge along any hypothetical counterexample
sequence, since a bounded variance and a bounded mean would bound the positive
first moment by Cauchy–Schwarz. The theorem only needs the first moment.
It leaves the absolute problem open. The proof gives no useful numerical
value for $\delta(L)$.

The [sparse presentation bound](../AngularLehmer/README.md) depends on a
term count, and [uniform rationality](../UniformCantor/README.md) starts
from a quotient of power series of bounded square norm. Neither input
is assumed here. The step connecting these results to the logarithmic
integral is a uniform construction of such a quotient.

## Proof

Reverse $Q$ and adjust the sign to get $D$ with $D(0)=1$ and the same
boundary modulus as $Q$. This is possible since $M(Q)=1$ forces leading
coefficient $\pm1$. Now $F=P/D$ has an integral expansion at zero.

For $d=\max(\deg P,\deg Q)$ take
$T=X^d(P(X)P(1/X)+Q(X)Q(1/X))$. On the circle
$|T|=|P|^2+|Q|^2$, so [Height](Height.lean) gives

$$
\log M(T)\le\log 2 + 2\log M(Q) + 2h(P,Q)\le\log 2+2L.
$$

Replace each factor $X-b$ with $|b|<1$ by $1-\bar b X$ to obtain $R$.
It has the same boundary modulus and $|R(0)|=M(T)$. Let $J$ be the
reverse of $D$ divided by its leading coefficient, so $J(0)=1$ and
$|J|\le |D|$ on the circle. Both $|PJ|$ and $|DJ|$ are bounded there
by $|R|$. See [Reflection](Reflection.lean), [Outer](Outer.lean)
and [Envelope](Envelope.lean).

### Division with boundary zeros

If $|Y|\le|R|$ on the circle, every prefix of $Y/R$ has squared
coefficient norm at most one. To see this without any assumptions about
roots on the circle, prescribe a prefix length $N$ and a tolerance $u>1$.
Construct a multiple $A$ of $R$ agreeing with 1 through degree $N$ and
having squared coefficient norm at most $u$.

For each factor $X-b$ with $|b|\ge1$, multiply the current polynomial by

$$
1-\frac{1}{m}\sum_{j=1}^m b^{-d_j} X^{d_j}.
$$

This vanishes at $b$. Choose the exponents successively large enough
that all new translates avoid the prefix and all earlier translates.
The squared coefficient norm increases by a factor at most $1+1/m$.
Choosing $m$ sufficiently large at each step gives the desired bound.
This construction works with multiplicities. Polynomial Parseval gives
$\|Y(A/R)\|_2^2\le\|A\|_2^2$. The prefix on the left equals the prescribed
prefix of $Y/R$. Since $u>1$ was arbitrary the bound follows.
See [Approximation](Approximation.lean) and [Bound](Bound.lean).

### Back to integers

Take $G=R(0)PJ/R$ and $H=R(0)DJ/R$. Then $H(0)=1$, $FH=G$ and the
combined squared norm is at most $2\exp(2(\log 2+2L))$ by
[Witness](Witness.lean). Uniform rationality gives integer polynomials
$U,V$ with $V\ne0$, $PV=DU$ and combined coefficient length bounded
in terms of $L$. This bounds the number of terms in that presentation
regardless of cancellation. Apply the sparse presentation theorem and
take the minimum of the finitely many resulting positive gaps.
