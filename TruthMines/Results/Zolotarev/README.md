# Sharp projection exponent for Zolotarev distances

The Results entry points in `TruthMines.Results.Zolotarev` are [Statement.lean](Statement.lean) and [Solution.lean](Solution.lean).

The namespace is `TruthMines.Zolotarev`. The main statements are
[comparison](Upper.lean), [sharpness](Sharpness.lean) and
[order_lower](OrderLower.lean).

## Result and comparisons

Let $p\ge1$ be an integer. Write $\zeta_p$ for the supremum of the absolute
gap of expectations over smooth real tests on $\mathbb R^d$ with every
order-$p$ coordinate partial derivative bounded by one. Write $D$ for any
common upper bound on the one-dimensional $\zeta_p$ of the projections
onto unit vectors. For probabilities with $\mathbb E|X|^q,\mathbb E|Y|^q\le1$,
where $q>p$ is real, we prove

$$
 \zeta_p(\mu,\nu)\le
 \frac{(C\sqrt d)^p}{p!}
 \left(p!\frac{q}{q-p}D\right)^\alpha,\qquad
 \alpha=\frac{2p}{2p+d}.
$$

The constant $C$ is absolute, simultaneously for all $d,p,q$. For the
smaller class with the operator norm of the $p$th derivative bounded by one,
the factor $d^{p/2}$ can be omitted. The proof gives a large explicit $C$.

* For every $d\ge2$ and $p\ge1$, **every sufficiently small $D>0$**
  admits two unit-ball laws satisfying the projected bounds and a smooth
  test giving a gap at least $c_{d,p}D^\alpha$. Its derivative even obeys
  the operator norm constraint. Thus the exponent is optimal for every
  such $d,p,q$, including the compactly supported case.
* To test uniformity in $d,p$, take $D_p=2/(2p)^p$. For **every** $d,p\ge1$
  there are unit-ball examples with projected bounds $D_p$ and a coordinate
  test giving gap exactly $d^{p/2}D_p$. For $q\ge2p$ this matches the
  displayed bound up to the base of an absolute exponential in $p$.
  The two lower bounds address different regimes. No uniformity in $d,p$
  of the small-$D$ constants or optimality of the singularity as $q\downarrow p$
  is asserted here. For $d=1$ the projection onto $1$ already tests the full law.

[Bobkov and Götze, Theorem 1.2](https://arxiv.org/abs/2506.17745)
give the exponent $2p/(2p+dq/(q-p))$ under these moment hypotheses. Their
Corollary 1.3 gives $\alpha$ with prefactor $(Cd)^p$ on the unit ball.
The exponent above improves their finite-moment power for every $q>p$
and the uniform dependence on dimension and order improves the compact
estimate. The main new case is $p\ge2$. The order-one power follows from
the [Cramér–Wold package](../CramerWold/README.md) and its sharpness for
max-sliced $W_1$ is due to
[Niles-Weed and Shkrob, Theorem 1.1](https://arxiv.org/abs/2608.13374).
Their idea of oriented thin stacks with randomized translations informs
the lower construction. We use higher differences, shears of a single
stack, and a smooth separating test. A Wasserstein lower bound by itself
does not check the projected higher-order constraints. Conversely the
[Fourier transport result](../FourierTransport/README.md) bounds a power
of Wasserstein distance and does not give the present upper bound for
higher-order smooth-test discrepancies.

### Exact Lean conventions

* `Coordinate f p` uses the iterated Fréchet derivative evaluated on
  **every** $p$-tuple of coordinate unit vectors, allowing repetitions.
  `Smooth f p L` uses its multilinear operator norm. Both require
  $C^\infty$ smoothness, as permitted by the equivalent test convention
  in Bobkov and Götze, equation (2.1).
* `Projected μ ν p D` means $0\le D$ and, for every unit vector $e$,
  every real $L$ and every smooth $g$ of order-$p$ derivative norm at most
  $L$, the absolute gap on $g(\langle x,e\rangle)$ is at most $LD$.
  This homogeneous formulation includes the case $L=0$. Under the
  moment assumption it is equivalent to the usual common supremum bound
  by scaling, with arbitrary multiples allowed for tests with zero derivative.
* `Moment` includes integrability. Theorems are pointwise bounds for
  every test and existence of witness tests. No choice of a maximizing
  direction or full test is needed. The proofs of moment cancellation
  and anchoring below also establish the needed integrability.
  The examples are probabilities for the Borel structure on Euclidean
  space with almost sure norm at most one.

## Proof of the upper bound

1. **Subtract lower jets.** [Projection](Projection.lean) tests a norming
   real functional of the complex exponential to obtain the Fourier
   bound $|\Delta\varphi(\xi)|\le D|\xi|^p$. In
   [Cancellation](Cancellation.lean) all moments below $p$ agree on
   each line. Differentiating a diagonal polynomial and using symmetry
   yields agreement of the mixed moments. [Anchor](Anchor.lean)
   subtracts homogeneous polynomials in descending order without changing
   the gap. A test with operator norm bound $L$ then satisfies
   $\|D^i f(x)\|\le L|x|^{p-i}/(p-i)!$ for $0\le i\le p$.
2. **Localize with exponential cost.** Repeated moving averages give a
   [one-variable window](Windows.lean) with derivatives through order $p$
   bounded by $(2p)^j$. Composing with $|x|^2/R^2$ gives a radial cutoff
   with derivative bounds $(16p/R)^j$ on the relevant ball. Combining
   the jet factorials with the product rule costs at most an absolute
   constant to the power $p$ in the derivative norm.
3. **Recover a shell from positive smoothing radii.** For a smooth
   localized test vanishing outside $8R$ and on balls of radius $R$
   about points of norm below $a$, set
   $M_a=\mu\{|x|\ge a\}+\nu\{|x|\ge a\}$. For any $s>0$,
   [Local.price](Patch.lean) bounds the gap by

   $$
   2048^p L\left(\frac{R^p s}{p!}M_a +D s^{-d/(2p)}\right).
   $$

   Average directional Plancherel estimates over a ball to control
   $|\xi|^p\widehat f$ in $L^2$. A sub-ball of fixed relative radius
   captures a fixed fraction of $|\xi|$ in the inner product.
   The resulting exponential in $d$ is absorbed by scaling the smoothing
   radius. With step $r=128R s^{1/p}/p$, bound the smoothed gaps at
   $jr$, $p\le j\le2p$, by Fourier inversion and Cauchy–Schwarz.
   One common rotation works at all these radii even under a spherical
   mean-square characteristic-function bound. When $2pr\le R$,
   the $p$th finite differences of the gaps are bounded by $Lr^p M_a$.
   [Extrapolation](Differences.lean) back to zero costs at most $8^p$.
   The size bound alone suffices when $2pr>R$.
4. **Sum with the moment weight.** More generally let $W$ be nondecreasing
   with $W(1)=1$ and assume each expectation of
   $|X|^pW(\max(1,|X|))$ is at most two, with integrability. Put
   $w_i=W(2^i)$, $u=d/(2p)$ and

   $$
   F=\sup_{n\ge0}\min\left\{w_n^{-1},
   \left(p!D\sum_{i=0}^n w_i^{-u}\right)^{1/(1+u)}\right\}.
   $$

   [Projected.weighted](Upper.lean) gives $C^p L F/p!$ for $D>0$.
   Use [the stopping rule](../WeightedFourier/README.md) at the first
   $k$ with $Fw_k\ge1$. Telescope the lower shells with $R=2^i$ and
   $s=Fw_i$. The spatial charges sum using the moment bound and the
   spectral ones use $p!D\sum_{i<k}w_i^{-u}\le F^{1+u}$.
   With $W(r)=r^{q-p}$ for $r\ge1$, the series is geometric.
   [Coordinates](Coordinates.lean) uses $L=d^{p/2}$ for coordinate tests.

## Matching small-distance examples

These are actual measures tested against every scalar smooth function.
Fix $d\ge2$, write $p=k+1$, and take a small $h>0$. For an integer $m$
put $R=mh$. Take $N=m^{d-1}$ normals $v=(1,j_2/m,\ldots,j_d/m)$ with
$0\le j_\ell<m$. The vectors $mv$ are one-separated.

* Start with the [alternating layers](../SlicingSharpness/Bands.lean)
  with axial step $h$ and transverse smoothing scale $R$. Apply
  $n=k+d+1$ mixture steps after the initial difference. The
  [shear](Shear.lean) maps a first-coordinate level $b$ to
  $\langle x,v\rangle=b-R$. The first law places mass at least
  $2^{-n}$ on the central face and the other lies above height $h$.
  Both fit inside a ball of radius $A_{d,p}R$.
* For a unit direction $\theta$ with $a=\theta_1\ne0$, the first $p$
  differences give a projected test bound $Lh^p$. Each remaining step
  allows a transverse translation of norm $1/|m\theta/a-mv|$ to
  implement the axial shift in projection. The unit-ball noise estimate
  and the trivial bound give [attenuation](Aperture.lean) by at most
  $(d+2)/(1+|m\theta/a-mv|)$ per step. If $a=0$ the difference vanishes.
  The powers $d+1$ are [summable](ApertureSum.lean) over the separated
  normals uniformly in the direction. Thus the uniform mixture has
  projected gaps at most $C_d L h^p/N$, regardless of the translations.
* Give each stack an independent center uniform in the half-unit ball.
  The thickened first face fits in a slab of radius $(A_{d,p}+1)R$
  and half-thickness $h/2$ in its height coordinate. Its volume is
  $O_{d,p}(R^d/m)$ by packing $m$ disjoint translates. The
  [first moment method](Placement.lean) selects centers with cross
  contributions at most $O_{d,p}(NR^d/m)$ after averaging.
* A maximal separated net of the translated first faces gives a
  [smooth detector](Detection.lean) by summing rescaled bumps. Its
  local multiplicity is at most $5^d$, its value on every first face
  is at least one, and any contribution from the second law comes
  from a crossing of different stacks. Scaling gives a test of derivative
  norm at most one with gap at least $c_{d,p}h^p$ if $NR^d/m$ is small.
* Since $NR^d/m=N^2h^d$, choose the last integer $m$ with
  $N^2h^d\le\kappa^d$ for small fixed $\kappa$. Then $R\le\kappa$,
  $N\asymp_{d,p}h^{-d/2}$, and the projected bound is
  $O_{d,p}(h^{p+d/2})$. [GridExamples](GridExamples.lean) inverts
  this estimate for any sufficiently small prescribed $D$.

The separate [diagonal calibration](Witness.lean) uses the two normalized
parts of an order-$p$ binomial difference with step $1/p$ along the unit
diagonal. The polynomial $(x_1+\cdots+x_d)^p/p!$ has every order-$p$
coordinate partial equal to one, and evaluates the difference exactly.
