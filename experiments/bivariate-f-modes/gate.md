# Modes of the El-Bassiouny–Jones bivariate F distribution

## The open question and its conditional counterpart

El-Bassiouny and Jones, *Statistical Methods & Applications* **18** (2009), 465–481, introduce a four-parameter bivariate F law in (2). In §2.2, p. 5 of the accepted manuscript, they write “Hence, we conjecture unimodality when $n_2>2$.” Their stationary equations give the second coordinate of any interior mode. The open issue is the number of roots for the first coordinate. In §2.6, p. 9, they also describe the generalized F conditional following (7) as a distribution “which we believe must be monotone or unimodal”. These are two different assertions about the same model. [Author manuscript, §§2.2, 2.4, 2.6](https://oro.open.ac.uk/22505/1/bivariate_F.pdf) · [Journal record](https://doi.org/10.1007/s10260-008-0103-y)

**Gate result.** The joint density has a unique interior mode exactly when both numerator degrees exceed two. It decreases strictly along every segment from this mode. The conditional in (7) can have exactly two modes, even with integer degrees of freedom and a unique interior joint mode. The same one-variable kernel gives the sharp answer to the dependence question raised after Theorem 2.3. The density is totally positive of order two (TP2) exactly when the denominator degrees coincide or differ by at least two.

## Reduction to one profile

Write $a=n_1/2$, $b=n_2/2$, $c=\nu_1/2$, $e=(\nu_2-\nu_1)/2$, with $a,b,c>0$ and $e\ge0$. Use the linear coordinates $x=n_1F_1/\nu_1$, $y=n_2F_2/\nu_2$. Set $U=a+c$, $C=U+e$, $M=C+b$. In (2), the fraction of the larger denominator contributed by the shared gamma variable has the beta law with parameters $(c,e)$, independently of the total denominator. Conditioning on both, integrating out that total, and absorbing the factor $t^a$ into the beta weight gives, up to a positive constant,

$$
 f(x,y)=x^{a-1}y^{b-1}\mathbb E(1+y+Tx)^{-M},\qquad
 T\sim\operatorname{Beta}(U,e).
$$

For $e=0$ use $T=1$. Put $w=1+y$, $z=x/w$ and $h(z)=\mathbb E(1+zT)^{-M}$. The **original** density evaluated at $(x,y)$ has the factorization

$$
 f(x,y)=J_{a-1}(z)\,y^{b-1}(1+y)^{-(b+c+e+1)},\qquad J_s(z)=z^s h(z).
$$

There is no Jacobian in this evaluation. Equation (8) of the source already identifies the underlying conditional scale. The second factor peaks at $y_*=(b-1)/(c+e+2)$ if $b>1$. It strictly decreases for $b\le1$.

## One crossing and the joint mode

For $s\le0$, $J_s$ strictly decreases. For **every** $0<s<U$, $J_s$ increases and then decreases, with one simple zero of its derivative. To see the endpoint behavior, set $q=z/(1+z)$. In the beta integral the substitution $v=(1+z)t/(1+zt)$ yields

$$
 h(z)=(1+z)^{-U}\mathbb E(1-qT)^b .
$$

Thus $J_s$ tends to zero at both ends for $0<s<U$, and $J'_s>0$ near zero. For $e=0$ the identity still holds with $T=1$. Gauss's equation for $h={}_2F_1(M,U;C;-z)$ gives

$$
 z(1+z)J_s''+[C-2s+(M+U+1-2s)z]J_s'
 +\left[(M-s)(U-s)+\frac{s(s+1-C)}{z}\right]J_s=0 .
$$

This equation also follows from the coefficients $h_{j+1}/h_j=-(M+j)(U+j)/((C+j)(j+1))$ at zero and real analyticity on the positive axis. [Gauss differential equation](https://dlmf.nist.gov/15.10.E1)

The bracket multiplying $J_s$ is either positive throughout or changes sign once from negative to positive. After division by $z(1+z)$, the integrating factor for $J'_s$ is positive. Its product with $J'_s$ therefore either strictly decreases or first increases and then strictly decreases. It must cross zero because $J_s$ is positive and vanishes at both ends. The crossing lies in the strictly positive-bracket region, so $J_s''<0$ there.

For $a,b\ge1$ the maxima of the two factors give a unique finite joint mode on the closed quadrant, using the continuous boundary values. Its $z$ coordinate is zero if $a=1$, and its $y$ coordinate is zero if $b=1$. Both are positive precisely for $a,b>1$. On any straight segment from the mode, $y$ is affine and $z=x/(1+y)$ is fractional linear with derivative of constant sign. Each coordinate moves monotonically away from its maximizing value and at least one moves strictly. This gives strict radial descent on the part of the segment with positive density, and star-shaped positive superlevel sets. In particular two separated modes cannot be hidden on opposite sides of a stationary point.

If $a<1$ or $b<1$, the corresponding open axis has an infinite transverse density limit at every positive value of the other coordinate. There is no finite mode or interior stationary point. The original integral is strictly decreasing in $x$ whenever $a\le1$, and in $y$ whenever $b\le1$. If the corresponding exponent is positive the density instead increases from zero near that axis with the other coordinate fixed. This distinguishes the mixed cases in the unrestricted four-parameter model from the coordinatewise decreasing case $a,b\le1$.

## A bimodal conditional with integer degrees

Take $(n_1,n_2,\nu_1,\nu_2)=(40,50,40,41)$ and $F_1=x=100$. Then $b=25$, $U=40$, $e=1/2$, and $y=50 F_2/41$. For positive integral $b$, define

$$
 P(y)=\sum_{j=0}^b {b\choose j}\frac{(e)_j}{(C)_j}x^j(1+y)^{b-j}.
$$

The transformed beta integral gives the conditional density up to a constant as $y^{b-1}P(y)w^{-b-e}(w+x)^{-U-b}$. All factors are positive at $y>0$. Multiplying its log derivative by $yw(w+x)P$ gives the polynomial

$$
 Q=[(b-1)w(w+x)-(b+e)y(w+x)-(U+b)yw]P+yw(w+x)P'.
$$

At $y=16,24,36,50$ the signs of $Q$ are respectively $+,-,+,-$. In ascending powers its 28 coefficients have signs $+^{11},-^{9},+^{6},-^{2}$. Descartes' rule permits at most three positive roots counting multiplicity, and the three disjoint intervals supply three. The first and third roots give strict conditional modes. The signs persist for an open interval of conditioning values. In the opposite direction the conditional in (8) has the single profile $J_{a-1}$ at a positive scale.

## The dependence boundary

For a positive smooth density, TP2 means every ordered two-by-two rectangle minor is nonnegative. Equivalently, $\partial_{xy}\log f\ge0$, by integrating on rectangles and then shrinking them. With $L(v)=\log h(\exp v)$ one has $\partial_{xy}\log f=-L''(\log z)/(xw)$. Thus TP2 is equivalent to concavity of $L$.

If $e=0$, $h=(1+z)^{-M}$ gives the claim immediately. For $e\ge1$ substitute $s=U$ into the differential equation. The bracket becomes $U(1-e)/z\le0$, so the integrating factor times $J'_U$ is nondecreasing, and positive near zero. Hence $R(z)=-zh'(z)/h(z)$ lies strictly between zero and $U$. For each $0<s<U$, the one-crossing proof says that $s-R(z)$ changes sign exactly once from positive to negative. It follows that $R$ strictly increases, since it takes each of its levels only once and starts at zero. This gives concavity of $L$.

For $0<e<1$, $J_U=q^U\mathbb E(1-qT)^b$ has a positive finite limit as $q\uparrow1$. Its derivative in $q$ is negative near one. Indeed, if $e+b>1$, differentiation and the beta integral give the one-sided limit

$$
 U\mathbb E(1-T)^b\;\frac{e-1}{e+b-1}<0.
$$

Dominated convergence applies to the differentiated integrand using $1+(1-T)^{b-1}$; when $e+b\le1$ one has $b<1$ and $\mathbb E[T(1-qT)^{b-1}]\uparrow\infty$, so the limit of the derivative is $-\infty$. A concave function of $v$ with a negative derivative somewhere cannot have a finite limit at $+\infty$. Applied to $\log J_U(e^v)=Uv+L(v)$ this rules out TP2. The positive quadrant dependence proved in the source still holds throughout the parameter space.

## Prior literature and reproduction

The three raw searches in this directory cover the joint conjecture, conditional assertion and total positivity. All ten venues returned successfully in each search. The two OpenAlex matches in the joint search are related papers on beta-generated laws and copulas. The Zenodo matches have unrelated subjects. Screening the titles of all 29 records returned by the OpenAlex citing-works query identified related constructions. Sarabia, Prieto and Jordá distinguish their shared-parameter TP2 model from their second, El-Bassiouny–Jones model. Koutoumanou, Wade and Cortina-Borja study Frank, Gumbel and Joe copulas. Sarabia and coauthors' later equation (15) extends the gamma construction to several dimensions. I found no resolution of either modality claim or the sharp TP2 boundary in these searches. [OpenAlex citing records](https://openalex.org/works?filter=cites:W2003916383) · [Sarabia et al. (2014)](https://doi.org/10.1186/2195-5832-1-15) · [Koutoumanou et al. (2017)](https://doi.org/10.15446/rce.v40n2.59404) · [Multivariate GB2 families](https://doi.org/10.3390/math9010072)

Carlson and Gustafson establish strict total positivity for a hypergeometric mean under a positive excess condition. The excess in our Euler integral is $C-M=-b<0$. Simon studies the convolution kernel of a beta times a gamma, involving Tricomi's confluent function. These distinctions matter when comparing the dependence result. [Carlson and Gustafson](https://doi.org/10.1137/0514030) · [Simon](https://arxiv.org/abs/1207.6464)

Run `python3 -E -B -O gate.py` in this directory. It constructs the conditional score over the rationals, checks its three positive roots by signs and Descartes' rule, tests the conjugated equation on fractional parameters, and exercises both sides of the TP2 boundary. The parameter-uniform conclusions use the analytic argument above.
