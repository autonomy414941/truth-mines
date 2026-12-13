# An asymptotic for squareful triples

Let $N(B)$ count ordered positive integer triples $a+b=c\le B$ with
$\gcd(a,b)=1$ in which every prime divisor of any entry divides that entry
at least twice. For every $0<\delta<1/288$ we prove

$$
N(B)= C\sqrt B + O_\delta(B^{1/2-\delta}),\qquad C>0.
$$

See [`browning_van_valckenborgh`](BrowningVanValckenborgh.lean),
[`power_saving`](Asymptotic.lean) and [the precise count](Triples.lean).
This settles the asymptotic question in
[Browning and Verzobio, p. 2](https://arxiv.org/pdf/2608.24512#page=2).
They record the previous upper bound
$N(B)\ll_\eta B^{3/5-\eta}$ for $\eta<3/1555$ due to
[Heath-Brown](https://arxiv.org/abs/2601.07817).

## The coefficient and a stronger statement

Every positive squareful integer has a unique representation
$d x^2=d^3u^2$ with $d$ squarefree and $x=du$. Label the three entries
by their respective $d_i$ and put $T=d_0d_1d_2$. Let $N_d(B)$ be the
count for that label. [`label_limit`](Asymptotic.lean) identifies
$C_d$ with the limit of $N_d(B)/\sqrt B$. The explicit definition uses
[a finite sum of primitive lattice densities](ConicMain.lean) for a
rational parametrization of the conic. We prove that $C=\sum_d C_d$,
that the moments $\sum_d T^\sigma C_d$ converge for
$0\le\sigma<1/2$, and, more strongly, that

$$
\sum_d T^\sigma\left|N_d(B)-C_d\sqrt B\right|
\ll_{\delta,\sigma} B^{1/2-\delta}
\qquad(\sigma\ge0,\ \delta>0,\ \sigma+144\delta<1/2).
$$

Thus [`variation`](Variation.lean) allows even a height-dependent
selection of labels. Labels with non-squarefree or non-coprime parts
contribute zero. The triple $9+16=25$ witnesses positive mass.

## The constant in Conjecture 1

[Browning and Van Valckenborgh, Conjecture 1 and equation (13)](https://arxiv.org/pdf/1106.4472#page=5)
predict a specific constant. We prove their formula term by term in
[`coefficient_predicted`](BrowningVanValckenborgh.lean).
Only labels for which $T$ is squarefree contribute. Write

$$
P(d,r)=\prod_{\substack{p\mid d\\p>2}}
\frac{1+\left(\frac{r}{p}\right)}{1+1/p}
$$

using the Legendre symbol. Then

$$
C_d=\frac{\sigma_2(d)}{\pi\sqrt{T^3}}
  P(d_0,d_1d_2)P(d_1,d_0d_2)P(d_2,-d_0d_1).
$$

The [factor at two](DyadicFactor.lean) is as in their Lemma 2.
For odd $T$ it is one except when $d_0\equiv d_1\equiv-d_2\bmod 4$,
when it vanishes. For even $T$ it equals two if the two remaining
signed coefficients among $d_0,d_1,-d_2$ sum to zero modulo eight,
and zero otherwise. The proof uses the convergent series $C=\sum_d C_d$.
Its numerical evaluation is outside the result.

## Proof

* **Large labels.** Write $R=\operatorname{rad}(abc)$. Since
  $\operatorname{rad}(d_ix_i^2)\le x_i$, we have $R^2T\le abc\le c^3$.
  Thus $T\ge D$ forces $R/c\le\sqrt{B/D}$. The uniform
  [ratio estimate](../AbcCounting/README.md) bounds all these triples
  together by $O_\epsilon(B^{1/2+\epsilon}/\sqrt D)$. This is where
  the new estimate for primitive additive triples enters.
* **Uniformity for a single conic.** Use the form
  $q(x,y,z)=d_0x^2+d_1y^2-d_2z^2$. Simultaneous approximation and an
  [integral reflection](Descent.lean) give a small primitive isotropic
  vector $P$ whenever the conic is soluble. Reflect $P$ in an integral
  direction $(u,v,0)$ and divide out the content. The resulting
  [parametrization](Parametrize.lean) uses primitive slopes modulo sign,
  including the tangent. The content divides $G=2TP_z^3$, so the content
  and all three divisibility tests are fixed on residue classes modulo
  $GT$. For each class we count primitive directions in an ellipse by
  mesh comparison and Möbius inversion. After accounting for the axes
  and signs this gives [a uniform estimate](Uniform.lean)
  $N_d(X^4)=C_d X^2+O(T^{14}X^{3/2})$ for $X\ge1$.
* **Summation.** Set $B=Y^{144}$. For $T\le Y$ there are at most
  $Y^3$ labels, giving total unweighted error $O(Y^{-1})$ after
  division by $\sqrt B$. For each block $D\le T\le 2D$ above $Y$,
  compare the predicted mass with the count at the auxiliary height
  $(2D)^{144}$. The single-conic estimate now applies to the whole
  block, while the ratio estimate controls the counts at both heights.
  Summing [the weighted estimates](Weighted.lean) over dyadic blocks
  proves the asserted range of exponents.

## Evaluating the conic densities

Put $A=d_0^3$, $D=d_1^3$, $E=d_2^3$. For a label with $T$ squarefree,
the conic in the authors' variables is $Ax^2+Dy^2=Ez^2$.
The primitivity condition is $\gcd(d_0 x,d_1 y,d_2 z)=1$. At each
coefficient the ratio of the two remaining coordinates is a root of a
quadratic congruence. A [triple of local roots](RootLattice.lean)
defines a lattice of index $T^3$ on which the signed diagonal pairing
divided by $T^3$ is integral and unimodular.

* A [short basis argument](ShortFrame.lean) for the corresponding
  positive definite form gives a nonzero vector of signed norm $0$ or
  $\pm1$. The [integral reduction](StandardFrame.lean) produces a frame
  for the standard form $u^2+v^2-w^2$. No rational point is assumed.
* In this frame use both Pythagorean charts. Each primitive solution
  with $z>0$ has [two primitive preimages](Slopes.lean), differing by
  sign. The four choices of signs for nonzero $x,y$ and the negligible
  axes give a combined factor of eight. Summing over the common divisor
  of the two slope coordinates introduces
  [the part of $\zeta(2)$ coprime to $2T$](CoprimeZeta.lean).
* The height in each chart cuts out an [ellipse](ChartDisk.lean) of
  area $\pi\sqrt{B/T^3}$. At each odd prime dividing $T$, the unit
  condition excludes [a single line](Tangent.lean) modulo $p$.
  If $2\mid T$ [one chart survives](AtTwo.lean).
  Comparing the two evaluations of the slope count gives a
  [finite root formula](RootFormula.lean).
* [Prime-cube lifting](LiftRoot.lean) and [the Chinese remainder
  theorem](RootCRT.lean) give the odd Legendre factors. For odd $T$ a
  [modulo four obstruction](OddObstruction.lean) forces the root count
  to vanish in the exceptional case. For even $T$ the four unit square
  roots of one modulo eight combine with the parity factor $1/2$.
