# Division and the two boundary calculations

We use the notation of [the pole comparison](README.md). The conclusions concern the standard positive centrally normalized test, with the same overall positive constant suppressed in every term.

## Why the tail is positive, diffuse and nonzero

In characteristic zero let $t=\log\|m\|$ be the twisted log modulus. The radial measure in [Fesenko (2010), §§36, 42–43 and 45](https://ivanfesenko.org/wp-content/uploads/2021/10/a2.pdf#page=57) is $dt$. The standard calculation on $\Re s>2$ is
$$
 I(s)=\xi(s)+\xi(2-s)+\omega(s),\qquad
 \xi(s)=\int_{t\ge0} e^{st} a(t)\,dt .
$$
Here $a(t)$ integrates $f(m\alpha)$ over the twisted norm-one subgroup. Write $\eta$ for the same upper integral with the extra weight $|\alpha|$, the ordinary modulus. By the remark after Proposition 45 (pp. 66–67) the integrated first term $\omega^{(1)}$ of the split in §58 is $-\xi(2-s)+\eta(2-s)$. Thus the relevant inner-boundary integral satisfies
$$
 \omega^{(2)}(s)=I(s)-\xi(s)-\eta(2-s).
$$
The identities after continuation are for integrated terms. No separate continuation of the integrand at every radius is required.

Here are details on positivity and convergence so the moment hypothesis can be checked independently of formal manipulations of a boundary measure.

* In §40 the local tests are positive multiples of indicators, their translates by scaling, and archimedean Gaussians. At a split node the specific diamond modification of §37 is again a positive multiple of an indicator, as on p. 51. The integrals defining $a$ and its weighted variant in §43 use positive residue Haar integrals for these functions. This argument uses positivity only for these tests on the norm fibres, with no positivity assumption on arbitrary lifted functions or on a difference over the boundary.
* If the ordinary log moduli of the vertical and horizontal pieces of $m\alpha$ are $v,w$, then $t=v+w/2$, and $m$ lies on a horizontal section with ordinary log modulus $2t$. Hence $\log|\alpha|=-v$. For real $\sigma>3$, the full radial integral with the extra weight is consequently the product with vertical exponent $\sigma-1$ and horizontal exponent $\sigma$. The product converges absolutely by §40, using §43 for disintegration. Both upper integrals therefore converge absolutely at every real argument by comparison on $t\ge0$ with a larger $\sigma$. No uniform bound on $|\alpha|$ is needed.
* The unweighted upper integral is nonzero. If it vanished at 1, the full nonnegative measure on the log line would be supported on $t\le0$, so $I(\sigma)$ would be nonincreasing for real $\sigma>2$. In fact the first calculation tends to infinity as $\sigma\to+\infty$. The Dirichlet parts tend to 1, the exponential factors have at most linear logarithmic growth, and the horizontal gamma factors grow faster by Stirling, with $h\ge1$. This also avoids any pointwise choice of a strictly positive representative of $a$.

It follows for either integrated boundary that the subtracted term is
$$
 T(s)=\int_{\mathbf R} e^{(s-1)t}\,d\mu(t)
$$
for a nonzero finite positive measure with no atoms and with all exponential moments. Use $e^t a(t)\,dt$ on the positive half-line and reflect the corresponding upper measure for $\xi$ or $\eta$ on the negative half-line. [Statement/Boundary.lean](Statement/Boundary.lean) uses Mathlib's complex moment-generating function. Only an open interval of exponential moments around zero is needed.

## Division before splitting

The vertical function $V$ is bounded away from zero on $\Re s=4$. Indeed the Euler bounds for both Dedekind factors and the elliptic denominator, $|1-q^{1-s}|\le2$, and $|C^{1-s}|=C^{-3}$ give this directly. [Vertical.lean](Vertical.lean) proves the exclusion by Riemann–Lebesgue, with an arbitrary complex integrable density in the log modulus. This gives an analytic obstruction to retaining the continuous-scale calculation even with a different density. It agrees with the reason for including a horizontal curve given in §40, p. 50. A discrete transform or a distributional identity is a different question.

## Division after splitting

Let $N=l+2u-2(J+\rho+1)>0$. The integral $I$ vanishes to order at least $N$. Hence $\omega=I-T$ has $\omega(1)=-\mu(\mathbf R)<0$. Division by $H$ now produces an exact pole of order $l$. The actual quotient $V$ has order at least $N-l$. If $(\omega+B)/H$ has order at least that of $V$, then $B-T$ must vanish to order at least $N$. To have the same principal part as $V$, its order must be at least $l$, since
$$
       (\omega+B)/H-V=(B-T)/H .
$$
The same argument works for $\omega^{(2)}$ with the second choice of tail.

If $B-T$ vanishes to order at least $m$, the matrix
$$
       (B^{(i+j)}(1))_{0\le i,j<\lceil m/2\rceil}
$$
is the Hankel matrix of the moments of $\mu$. Its quadratic form is the integral of the squared modulus of the polynomial of the input coefficients. A nonzero polynomial has only finitely many real roots, so the matrix is nonsingular. This proves the two full-rank conclusions in [Moments.lean](Moments.lean) and [Boundary.lean](Boundary.lean).

In particular an exponential polynomial $\sum_j P_j(s-1)e^{t_j(s-1)}$ with nonzero polynomial blocks must have $\sum_j(1+\deg P_j)\ge\lceil m/2\rceil$, even for complex exponents and weights. Otherwise the polynomial $\prod_j(X-t_j)^{1+\deg P_j}$ gives a nonzero kernel vector, using its coefficients padded with zeros. Replacing $X$ by differentiation annihilates the correction and all its derivatives. In the cofinal fields this requires at least $Dh$ for the order bound and at least $2Dh$ for the principal part. The derivative matrix bound is the formal conclusion. This application to exponential polynomials is an elementary written consequence.
