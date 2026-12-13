# An asymptotic for squareful triples

Let $N(B)$ count ordered positive integer triples $a+b=c\le B$ with
$\gcd(a,b)=1$ in which every prime divisor of any entry divides that entry
at least twice. For every $0<\delta<1/288$ we prove

$$
N(B)= C\sqrt B + O_\delta(B^{1/2-\delta}),\qquad C>0.
$$

See [`power_saving` and `asymptotic`](Asymptotic.lean),
[`constant_pos`](Constant.lean) and [the precise count](Triples.lean).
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

[Browning and Van Valckenborgh, Conjecture 1 and (2)–(3)](https://arxiv.org/pdf/1106.4472)
predict the asymptotic with a specific constant. In their coordinates
each label gives the conic $d_0^3u_0^2+d_1^3u_1^2=d_2^3u_2^2$ with
$\gcd(d_0u_0,d_1u_1,d_2u_2)=1$. Taking $u_2>0$ fixes the projective sign.
The four sign choices on the first two nonzero coordinates account for
their factor $1/4$. The axes have bounded count for each conic.
The limit above gives the fixed-conic interpretation of their sum.
The local formula (13) and its numerical evaluation require separate
verification.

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
