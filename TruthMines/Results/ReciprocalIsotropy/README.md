# Sharp two-sided strong polarization and conditional fourth moments

Let $v_i$ be finitely many unit vectors in a real Euclidean space, with
no two parallel, and let $w_i>0$ sum to one. Write

$$
X_i=\langle v_i,x\rangle,\qquad U=\sum_i\frac{w_i v_i}{X_i},\qquad
H=\|U\|^{-2},\qquad Z_i=\frac{\sqrt{w_i}}{X_i\|U\|}.
$$

The sampling measure is standard Gaussian or ordinary surface measure on
the unit sphere. Both give zero mass to the exceptional hyperplanes.
On the sphere $H$ is the squared cosine between $x$ and $U$, since
$\langle x,U\rangle=1$. The normals can be linearly dependent and need
not span the space.

## Two-sided strong polarization

Call a unit vector $x$ **critical** if all $X_i$ are nonzero and $U(x)=x$.
These are the spherical critical points of $\sum_i w_i\log|X_i|$.
For the weighted strong polarization sum

$$
P(x)=\sum_i \frac{w_i^2}{X_i^2}
$$

there are critical directions $x,y$ with

$$
\boxed{P(x)\le 1\le P(y),\qquad (1-P(x))(P(y)-1)\ge 4\Lambda.}
$$

The quantity $\Lambda$ is the sum of squared planar forces defined below.
The constant **4 is best possible**. For two nonorthogonal normals of
inner product $g$, $\Lambda=w_1w_2g^2/(1-g^2)>0$ and every such
straddling pair gives equality, for all positive weights.

In particular, $\min_{\|x\|=1} P(x)=1$ precisely when every planar
force vanishes, with the minimum taken over regular directions.
If $0<m\le\min_i w_i$, there is a critical point with

$$
P(x)\le 1-\max\{0,2\sqrt\Lambda(m-2\sqrt\Lambda)\}.
$$

See [Strong.lean](Strong.lean) for these conclusions,
[Sharpness.lean](Sharpness.lean) for the two-normal family, and
[Statement.lean](Statement.lean) and [Solution.lean](Solution.lean) for the optimal universal constant.

## Exact fourth moments and variance

Write $\eta_i=Z_i/\sqrt{w_i}$. Let $Q$ be **any** symmetric array with
zero diagonal, and consider

$$
D_Q=\sum_{i,j}w_iw_j Q_{ij}\eta_i\eta_j .
$$

This has mean zero even conditionally on $H$. For each distinct plane
spanned by a pair of normals, let $B$ be the set of all indices in that
plane and $m_B=\sum_{i\in B}w_i$. Define

$$
d_{ij}=\frac{v_j-\langle v_i,v_j\rangle v_i}{1-\langle v_i,v_j\rangle^2}
\quad (i\ne j),\qquad
F_{iB}=\sum_{j\in B\setminus\{i\}}w_j Q_{ij} d_{ij},\qquad
\Lambda_Q=\sum_B \frac{\sum_{i\in B} w_i\|F_{iB}\|^2}{m_B}.
$$

For either sampling measure and every integer $n\ge0$,

$$
\boxed{\displaystyle \int D_Q^2 H^n =
  \frac{2(2n+1)}{n+1}\Lambda_Q \int H^n .}
$$

In particular the variance is exactly $2\Lambda_Q$ under probability
normalization. For $Q_{ij}=\langle v_i,v_j\rangle$ off the diagonal
write $\Lambda=\Lambda_Q$. Then $D_Q=1-PH$.
In an oriented plane the corresponding vector
$F_{iB}$ points along the perpendicular to $v_i$ with scalar coefficient
a weighted cotangent sum. Thus the formula resolves the mean square
polarization defect into the separate contributions of all planes.

See [Variance.lean](Variance.lean) for the integral laws and
[Forces.lean](Forces.lean) for the geometric quantities. The more
detailed pair formula in [Pairing.lean](Pairing.lean) also shows that
the fourth moment for two off-diagonal pairs is zero unless they have
a common index and lie in a common plane.

### Conditioning and the critical limit

For $t$ uniform on $(0,1]$ independent of $x$, the entire conditional
second moment of $D_Q$ is specified by

$$
\mathbb E[D_Q^2 f(H)] + 2\Lambda_Q\mathbb E[f(tH)]
=4\Lambda_Q\mathbb E[f(H)] .
$$

This holds for all bounded Borel $f$ under either probability law.
[Averaging.lean](Averaging.lean) and [Conditional.lean](Conditional.lean)
give the identity as an equality of finite measures. On the circle,
$H$ has density $p(h)=1/(\pi\sqrt{h(1-h)})$ on $(0,1)$. The density
of $tH$ is $\int_h^1 p(s)\,ds/s=2(1-h)p(h)$. Thus for the Gram array
$\mathbb E[(1-PH)^2\mid H]=4\Lambda H$, recovering the variance in
[CirclePolarization](../CirclePolarization/README.md) at total mass one.

On the unit sphere $H\le1$, with equality at exactly the regular
critical points on the regular locus. For $0<a<1$, the event $H>a$
has positive probability and $\Pr(tH>a)\le(1-a)\Pr(H>a)$. Hence the
conditional variance of $D_Q$ on that event is at least
$2(1+a)\Lambda_Q$. Its conditional mean is zero, so the product of
its positive and negative extrema on $H\ge a$ bounds this variance
above. Compactness as $a\uparrow 1$ gives two critical points with
$D_Q(x)\ge0\ge D_Q(y)$ and $-D_Q(x)D_Q(y)\ge4\Lambda_Q$.
See [Band.lean](Band.lean), [Tail.lean](Tail.lean) and
[Spread.lean](Spread.lean).

### Quantitative stability

On the regular locus $|1/(PH)-1|\le 2\sqrt{\Lambda}/m$.
Using the moment formula at $n=1$ gives the leading correction with
a uniform error bound for both measures,

$$
\left|\int \frac{1}{P}-(1+3\Lambda)\int H\right|
\le \frac{6\Lambda^{3/2}}{m}\int H .
$$

See [Pointwise.lean](Pointwise.lean) and [Stability.lean](Stability.lean).
The latter also gives the corresponding bound for $H^n/(PH)$.

### How the fourth moment is determined

1. A weighted common rotation gives vanishing for **four independent**
   projections. The product of two cotangent differences has zero
   angular average at every level of the score. Two invariant oriented
   areas cancel the numerators. A translation argument controls the
   four singular factors before averaging.
2. Varying one weight and differentiating the conditional second
   moments gives the projection of each vector contraction
   $\sum_l w_l v_l \int\eta_i\eta_j\eta_k\eta_l H^n$ on each of the
   three normals. For an independent triple these projections vanish
   and the contraction lies in the span of the triple.
3. [Localization.lean](Localization.lean) turns this vector identity
   into individual vanishing whenever **three** normals are independent.
   Expand the fourth vector using a three-dimensional alternating
   bracket. A cyclic sum of the resulting identities is a sum of squares,
   with all cross terms zero by the contractions.
4. Only two-dimensional spans remain. Partial fractions there give the
   pair formula. Contracting twice with the array gives the sum of force
   squares, without any generic-position assumption.

## Conditional matrix identity

For either measure, $H$ has the law of $\langle u,x\rangle^2$ for every
unit vector $u$. In addition,

$$
\int Z_i Z_j f(H) = \delta_{ij}\int f(H)
$$

for every Borel test integrable under that law. This states conditional
isotropy of the reciprocal coordinates given $H$. The integrability of
the left side follows from a uniform bound on the $Z_i$ for the given
arrangement. The main declarations are
`Arrangement.gaussian_isotropy`, `Arrangement.surface_isotropy` and
`Arrangement.Z_integrable` in [Sphere.lean](Sphere.lean).

## Matrix polarization

For any real matrix $Q$ of trace one, put
$P_Q=\sum_{ij}Q_{ij}\sqrt{w_iw_j}/(X_i X_j)$. For every Borel $\varphi$
concave on a convex set containing the positive reals and almost all
values of $P_Q$, with both integrands integrable,

$$
\int\varphi(P_Q)\leq \int\varphi(\langle u,x\rangle^{-2}).
$$

For a strictly concave test, equality holds precisely when
$P_Q=\|U\|^2$ at **every** regular point. This is sharp for every
arrangement since $Q_{ij}=\sqrt{w_iw_j}\langle v_i,v_j\rangle$ attains
equality. The diagonal $Q=\operatorname{diag}(w_i)$ gives the weighted
strong polarization sum $P=\sum_i w_i^2/X_i^2$.
See `Arrangement.matrix_polarization` and `Arrangement.polarization` in
[Polarization.lean](Polarization.lean).

For the diagonal case on the sphere, the **sole integrability assumption**
is on the one-direction model. The left side is automatically integrable
and, for a strictly concave function on the positives, equality is
equivalent to vanishing of every planar force. See
[Angular.lean](Angular.lean).

For an indefinite matrix, the integrability hypothesis can be restrictive.
For example, with two orthogonal normals and $Q=\operatorname{diag}(2,-1)$,
both the positive and negative parts of $P_Q$ have infinite first moments.
Any nonconstant concave function on the real line grows at least linearly
in absolute value in one of the tails, ruling out such a test here.

The proof uses $\int(P_Q H-1) f(H)=0$. Localizing a supporting slope in
[Comparison.lean](Comparison.lean) avoids assuming that $P_Q$ or $H^{-1}$
have finite first moments.

## Argument and related results

* [Pillai and Meng](https://arxiv.org/abs/1505.01957) and
  [Liu](https://arxiv.org/abs/2609.00603) give the scalar laws underlying
  this problem. We use a related common rotation of two independent
  Gaussians. The angular cotangent quadrature from
  [CirclePolarization](../CirclePolarization/README.md) yields regression
  against the score $\langle U(x),y\rangle$. Dividing differences of
  ratios by an invariant oriented area extracts the off-diagonal entries.
  Gaussian regression gives the diagonal entries. Bounded windows and
  moment determination recover conditioning on $H$. Polar integration
  transfers the matrix identities to surface measure.
* [Martínez and Ortega-Moreno](https://arxiv.org/abs/2607.24566), Lemma
  4.3, give closely related identities on the **discrete** inverse branches
  of $x\mapsto x-sU(x)$. Indeed, take their $t_i=s w_i$, $s>0$,
  working on the span if necessary. The image squared norm is
  $\|x\|^2-2s+s^2/H$. Integrating their (11) and (13) with respect
  to a standard Gaussian in the image variables gives
  $\mathbb E[e^{-s^2/(2H)}]=e^{-s}$ and
  $\mathbb E[(X_i X_j)^{-1}e^{-s^2/(2H)}]=\delta_{ij} e^{-s}/(s w_i)$.
  Differentiating the first identity gives
  $\mathbb E[H^{-1}e^{-s^2/(2H)}]=e^{-s}/s$.
  Uniqueness of the Laplace transform after a fixed positive tilt then
  gives conditional isotropy, with the spherical case following by
  radial separation. We therefore treat this second moment as a tool.
  The fourth moments require additional information about products of
  two pairs. The cited paper's interpolation formula also suggests
  studying these products via its degree-two component.
  [Ouimet and Greaves](https://arxiv.org/abs/2609.20234), Section 2,
  use that change of variables to bound a diagonal Laplace transform.
  The proof here uses no inverse-branch interpolation.
* [Galicer, Ortega-Moreno and Pinasco](https://arxiv.org/abs/2606.02567)
  prove existence of a direction with $P\le1$.
  [Martínez and Ortega-Moreno](https://arxiv.org/abs/2607.24566)
  classify the unweighted equality case by Coxeter systems.
  [Ambrus](https://arxiv.org/abs/2607.26048), Corollaries 5 and 7, gives
  weighted and matrix inequalities at a suitable direction. Here the
  sharp product bounds the departures on both sides at logarithmic
  critical points. The continuous fourth moment law simultaneously
  controls the distributions over all directions.
