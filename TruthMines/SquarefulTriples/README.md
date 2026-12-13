# A two-term asymptotic for squareful triples

Let $N(B)$ count ordered positive integer triples $a+b=c\le B$ with
$\gcd(a,b)=1$ in which every prime divisor of any entry divides that entry
at least twice. We prove

$$
N(B)=C\sqrt B + K B^{5/12}+O(B^{7/20}),\qquad C>0>K.
$$

See [`signed_secondary`](SignedSecondary.lean) and [the precise count](Triples.lean).
In particular $N(B)<C\sqrt B$ for all sufficiently large $B$, and the
exponent $5/12$ for the error in the one-term estimate is optimal.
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
\frac{3}{8\pi}\frac{B^{5/12+\sigma/6}}{\log B}
\le E_\sigma(B):=\sum_d T^\sigma\left|N_d(B)-C_d\sqrt B\right|
\ll_{\varepsilon,\sigma} B^{5/12+\sigma/6+\varepsilon}
$$

for all sufficiently large $B$. The [lower](LowerVariation.lean) and
[upper](SharpVariation.lean) bounds give the exact exponent
[`error_exponent`](ErrorExponent.lean),

$$
\lim_{B\to\infty}\frac{\log E_\sigma(B)}{\log B}=\frac5{12}+\frac{\sigma}{6}.
$$

The upper bound allows a height-dependent selection of labels. The
absolute values in the lower bound matter. Cancellation could reduce
the signed error in $N(B)$.
Labels with non-squarefree or non-coprime parts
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

## First power saving and control of the tails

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
  gives [a first estimate](Variation.lean) of order $B^{1/2-\delta}$
  whenever $\sigma+144\delta<1/2$ and $\delta>0$.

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

## The optimal exponent in total variation

* **Uniform lattice estimate.** At radius $X=B^{1/4}$, first count
  all points of any finite-index subgroup of the slope plane.
  Suppose every integral solution of the cubic-coefficient conic with
  $z>0$ has height at least $R^4$. On a [reduced basis](QuadraticReduction.lean)
  the ellipse meets $O(1+X/R)$ rows and columns. Along each row
  the points alternate in parity with at most one unmatched point.
  Applying this twice compares the whole ellipse at $2X$ to its
  even-even part, an exact copy of the ellipse at $X$. This gives
  [a doubling error](DiskDoubling.lean) at most $24X/R+3$.
* **Transfer to positive points.** Inclusion-exclusion over
  [forbidden lines](ForbiddenLines.lean) costs at most a factor two
  per prime. The number of root choices is also $O_\varepsilon(T^\varepsilon)$.
  Below the first point the admissible count vanishes, absorbing the
  additive constant. [Möbius inversion](SlopeMobius.lean) to primitive
  slopes costs a harmonic sum. [Telescope](Telescope.lean) to the
  known limiting density and remove the axes to obtain
  [a uniform estimate](FiberError.lean)
  $$|N_d(X^4)-C_d X^2|\ll_\varepsilon T^\varepsilon X^{1+\varepsilon}/R.$$
* **Balance.** Take $R=1$. Below $D=B^{1/6}$ the
  [number of labels](LabelGrowth.lean) is $O_\varepsilon(D^{1+\varepsilon})$.
  Above $D$, apply the first estimate with weight just below $1/2$,
  gaining a factor $D^{\sigma-1/2+\varepsilon}$.
  [Both bounds](WeightedCut.lean) give the claimed exponent.
* **Lower bound.** For odd primes $2B^{1/6}<p\le 4B^{1/6}$ the label
  $(p,1,1)$ has [no positive points](PrimeGap.lean). Indeed $p^3$
  divides one of $z-y,z+y$, and both are at most $2\sqrt B$.
  Yet [its coefficient](PrimeMass.lean) is at least $1/(2\pi p^{3/2})$.
  Summing these missing terms by the prime number theorem proves the
  lower bound.

## The exact exponent away from the axes

Remove the two families of labels $(a,1,1)$ and $(1,b,1)$. Write
$E_\sigma^\circ(B)$ for the sum of absolute errors over the remaining
labels, again weighted by $T^\sigma$. For $0\le\sigma<1/2$ we prove
$$
\frac{B^{1/3+\sigma/3}}{(\log B)^4}
 \ll E_\sigma^\circ(B)
 \ll_{\sigma,\varepsilon} B^{1/3+\sigma/3+\varepsilon}.
$$
[The limit of the logarithmic exponent](OffAxisExponent.lean) is therefore
$1/3+\sigma/3$. In particular any secondary term of order $B^{5/12}$
in the total signed count can only come from the two excluded families.

* **Small integral points.** Away from the axes any solution of the
  diagonal conic with $z>0$ has $xy\ne0$. Let $G$ be the common divisor
  obtained by taking the gcd of the three summands, with largest summand
  $H=c^3z^2$. The [content is a square](RawContent.lean) since a prime of
  odd minimal valuation would divide at least two of the coprime labels.
  Dividing by $G=g^2$ gives a primitive ABC triple $u+v=w$ with exactly
  the original squarefree labels. If $u=a m^2$ then $gm=a|x|$, and
  similarly for $v=b n^2$ and $w=c l^2$. Hence
  $\operatorname{rad}(uvw)\mid gmnl$, giving the
  [ratio bound](OffAxis.lean)
  $\operatorname{rad}(uvw)/w\le\sqrt{H/T}$.
* **Averaging the error.** On $D/16\le T\le D$ it follows by the ABC
  ratio count that [at most](SmallPointCount.lean)
  $O_\varepsilon(D^\varepsilon R^2/\sqrt D)$ labels have a point
  of height below $R^4$ when $1\le R\le D^{3/4}$. At the endpoint
  the estimate agrees with the trivial count of all labels.
  [Summing inverse minima](MinimumSum.lean) in the uniform conic
  estimate gives $O_\varepsilon(D^{1/4+\sigma+\varepsilon}X^{1+\varepsilon})$
  for $B=X^4$. [Balance with the tail](OffAxisVariation.lean) at
  $D=B^{1/3}$.
* **Discreteness.** Put $B=X^{12}$. Colour an edge between primes
  $2X<p\le4X$ and $4X<q\le8X$ by $p\bmod4$ and the Legendre symbols
  in both directions. Two common-neighbour counts produce
  $\gg(X/\log X)^4$ [monochromatic rectangles](FourPrimes.lean).
  Each gives a distinct label $(p_1p_2,q_1q_2,1)$. Its
  [local signs](RectangleSigns.lean) are all positive, and the
  expected count lies [between](IntegralGap.lean) $1/(262144\pi)$
  and $1/2$. Integrality forces an error at least this large.

## Why the first correction is negative

Let $H_0(t)$ count coprime positive pairs $(m,n)$ with $m+n\le t$
where both entries are odd and squareful. Let $H_1(t)$ have the same
conditions on $n$, with $2m$ squareful in place of the conditions on
$m$. This forces $m$ even. For the axis count $A(B)$ with both the
second summand and the sum square, [the exact identity](AxisBijection.lean) is

$$
2 A(B)+1=H_0(2\sqrt B)+2H_1(\sqrt B)\qquad (B\ge1).
$$

Indeed $z^2-y^2=(z-y)(z+y)$. For opposite parities the factors are
odd and coprime. For odd $y,z$ divide each factor by two. The resulting
numbers are coprime and of opposite parity. If the even number is
$m$, squarefulness of $4mn$ is equivalent to squarefulness of $2m$
and of $n$. The factor 2 on $H_1$ allows both orientations. The
diagonal of the [symmetric count](OrderedFactors.lean) consists of
$(1,1)$ alone.

Here is the arithmetic estimate behind this identity.

1. Let $F_d(t)$ count positive squareful multiples of a squarefree $d$ up
   to $t$. Count $x^2 y^3$ by the [hyperbola method](HyperbolaGrid.lean)
   and [sieve](GridMobius.lean) for squarefree $y$. This gives
   $F_1(t)=a t^{1/2}+b t^{1/3}+O(t^{1/5})$. The
   [signs](SievedEstimate.lean) $a>0>b$ follow from bounds on the
   constant terms of the power sums with exponents $3/2$ and $2/3$.
2. For $p\nmid d$ the [prime recurrence](PrimeRecurrence.lean) is
   $F_{pd}(t)=F_d(t/p^2)+F_d(t/p^3)-F_{pd}(t/p^3)$.
   Thus the multiplier for a term with exponent $r$ is
   $w_r(p)=(p^{-2r}+p^{-3r})/(1+p^{-3r})$. For odd $d$, the counts
   for the two parity classes come from $F_d(t)-F_{2d}(t)$ and
   $F_{2d}(2t)$. The [uniform bounds](ParityEstimate.lean) allow a
   factor of $2p^{-2/3}$ per prime in the main coefficients and the
   crude counting bound, and $10p^{-2/5}$ in the error.
3. For $p=2,3$ and a set of integers with counting function $F$,
   the [moment identity](MomentSlices.lean) is
   $\sum_{m\le t}(t-m)^{1/p}=t^{1/p}\int_0^1 F(t(1-u^p))\,du$,
   with the sum over that set. Apply it to the two terms in the
   count of possible second entries. The [pair estimate](PairEstimate.lean)
   has a positive leading term of order $t$, two negative mixed
   terms of order $t^{5/6}$ and an error of order $t^{7/10}$.
   The mixed terms each contain one factor of $b$.
4. To impose coprimality, sum with the Möbius function over odd common
   divisors. The [error is summable](PairWeights.lean) because each
   common prime costs at most $20p^{-16/15}$. Each mixed coefficient
   acquires the same [strictly positive multiplier](JointMass.lean).
   Excluding primes below an increasing cutoff leaves a series tending
   to 1. Restoring one odd prime multiplies it by
   $1-w_{1/2}(p)w_{1/3}(p)>0$.

Consequently [each $H_e$](PrimitiveEstimate.lean) has a second coefficient
$k_e<0$ at exponent $5/6$. The global
[secondary coefficient](AxisExpansion.lean) is
$K=2^{5/6}k_0+2k_1$. The two axes intersect in the Pythagorean
label $(1,1,1)$. Its error and the [off-axis error](OutsideEstimate.lean)
are both $O(B^{7/20})$. [Combining](CombinedEstimate.lean) the three
estimates and using uniqueness of the leading coefficient gives the
[claimed expansion and limit](SignedSecondary.lean).
