# Sharp dependence on the moment in quantitative Cramér–Wold recovery

The Results entry points in `TruthMines.Results.RadialProjections` are [Statement.lean](Statement.lean) and [Solution.lean](Solution.lean).

The main theorems are [upper](Upper.lean) and [lower](WeakLower.lean) in
`TruthMines.RadialProjections`. Fix dimension $d\ge2$ and an integer $p\ge1$.
Let $\mu,\nu$ be Borel probability measures on $\mathbb R^d$ and $D>0$.
Let $\zeta_p$ use smooth tests with every coordinate partial derivative
of order $p$ bounded in absolute value by one. Put
$\alpha=2p/(2p+d)$.

Suppose that in **every unit direction** the one-dimensional projected
laws have $\zeta_p$ distance at most $D$. For each of the two outputs
$\zeta_p(\mu,\nu)$ and $W_p(\mu,\nu)^p$, the worst case has the following
order, with constants depending **only on $d,p$**.

| Assumption on each law | Range | Sharp order |
|---|---|---|
| $\mathbb E\lVert X\rVert^q\le1$ | $q\ge p$ | $\displaystyle\left(\frac{D}{D+(q-p)/q}\right)^\alpha$ |
| $\Pr(\lVert X\rVert\ge R)\le R^{-q}$ for every $R>0$ | $q>p$ | $\displaystyle\frac q{q-p}\min(D,1)^\alpha$ |

These comparisons hold jointly for **all** real $q$ in the indicated
ranges and **all** $D>0$. In the first row the power law saturates at
$D$ of order $(q-p)/q$. In particular a bounded $p$-moment alone allows
both outputs to stay bounded away from zero at arbitrarily small
projected error. In the second row the amplification $q/(q-p)$ persists
even when $D$ is much smaller than $(q-p)/q$.

The *same table* holds with the projected constraint replaced by either
of the following weaker bounds, where $\varphi$ denotes the characteristic
function and $\theta$ has uniform probability measure on the sphere.

$$
\sup_{r>0}\frac{\sup_\theta
 |\varphi_\mu(r\theta)-\varphi_\nu(r\theta)|}{r^p}\le D,\qquad
\sup_{r>0}\frac{(\mathbb E_\theta
 |\varphi_\mu(r\theta)-\varphi_\nu(r\theta)|^2)^{1/2}}{r^p}\le D.
$$

The upper bound only needs the second spectral condition. For each row
one pair obeying the strongest, projected condition gives both lower
bounds. No hypothesis matching lower moments needs to be added.

## Comparison

[Bobkov and Götze, Theorem 1.2](https://arxiv.org/abs/2506.17745)
give the power $2p/(2p+dq/(q-p))$ for ordinary moments with $q>p$.
Their [first-order question](https://arxiv.org/abs/2412.10276) deals
with the Wasserstein projection problem. The [Zolotarev package](../Zolotarev/README.md)
gives the stronger upper exponent $\alpha$, with the factor
$(q/(q-p))^\alpha$, and unit-ball examples proving exponent sharpness for
fixed $q>p$. Compact examples cannot force the growth of that factor.
For $p=1$, the [Cramér–Wold package](../CramerWold/README.md) exhibits the
cost of the moment at one projected scale in each class. The
[weighted Fourier theorem](../WeightedFourier/README.md) gives sharp
transport bounds for spectral data, with examples controlled in Fourier
space only.

The main advance here is the **uniform joint lower bound** under all
projected test constraints, through the transition and down to arbitrarily
small $D$, for every order. A heavy radial tail gains a large $p$-moment
in the full space. The difficulty is to hide **all** of that gain from
every projected test while preserving the sharp small-error exponent.
Merely adding rescaled compact examples incurs a projected cost at each
scale. The construction below instead cancels the leading radial term
on each of many thin patches and detects a fixed fraction of the full
moment by one smooth function.

## Exact statements in Lean

* `Moment` includes integrability. `Tails μ q 1` uses the non-strict
  radial superlevel sets in the table. `momentRate` and `weakRate`
  are precisely the functions displayed there. The budget $D$ is an upper
  bound. There is no requirement that an example attain it with equality.
* [Projected](../Zolotarev/Projection.lean) bounds the absolute expectation
  gap for every scalar smooth test with derivative bound $L$ by $LD$,
  including $L=0$. This is the homogeneous form of the unit-test bound.
  The two spectral hypotheses are [Uniform and Angular](../../Core/Analysis/TransportDual/Fourier/Basic.lean).
  `Projected.uniform` and `Uniform.angular` give the implications.
  Angular averaging uses Haar rotations of a fixed frequency vector.
* [Recovers](Recovery.lean) bounds every coordinate test and supplies an
  actual probability coupling of cost at most the same quantity.
  [Attains](Examples.lean) gives one coordinate test whose expectation
  gap is at least the claimed amount and at most the cost of **every**
  probability coupling. Both statements include the relevant integrability.
  The use of a supremum over tests and an infimum over couplings in the
  table is shorthand for these quantified bounds.
* The upper theorem holds also in dimension one. Sharpness here is for
  $d\ge2$ only. At $p=1$ the familiar identification of the smooth
  Lipschitz supremum with Wasserstein distance uses standard smoothing
  and Kantorovich duality. The coupling bounds themselves require no
  such identification.

## How the examples work

**A common radial multiplier.** Let $R\ge1$ have Pareto index $s>p$
and put $Tg(x)=\mathbb E g(xR)$. For a scalar test after subtraction of
its lower Taylor polynomial, $|g(x)|\le L|x|^p$. Although
$\mathbb E R^p=s/(s-p)$ can diverge, [Pareto](Pareto.lean) gives

$$
 |Tg(ax)-a^pTg(x)|\le 2L |x|^p,\qquad 0\le a\le1.
$$

Indeed the part above the cutoff $R=1/a$ scales by $a^s$. The discarded
part and the cost of replacing $a^s$ by $a^p$ are each controlled by
$(a^p-a^s)s/(s-p)\le1$. Reflecting the measures and exchanging their roles
on the reflected half for odd $p$ selects the parity of $x^p$. On **any**
interval $[-A,A]$ this part of $Tg$ differs from a single monomial
$c x^p$ by at most $2LA^p$ ([Parity](Parity.lean)). Only the coefficient
$c$ is allowed to be large.

**Geometry of the patches.** Write $d=n+2$. Use $m^d$ labels
$(j,\ell)$ with $0\le j<m^2$ and $\ell\in\{0,\ldots,m-1\}^n$.
Set $k=p+d+1$ and $h=1/(64(3k+2)m^2)$. In each patch use the two
[alternating distributions](../SlicingSharpness/Bands.lean) of a
$(k+1)$st difference in the first coordinate, starting at $1$ with
step $h$, with independent lateral noise at each of the $k$ recursions.
Map their points $x=(x_0,x_1,x')$ to the unique $y$ with

$$
 y_1=1+hm^2x_1,\qquad y'=y_1\ell/m+hmx',\qquad
 \langle y,(1,j/m^2,\ell/m)\rangle=x_0-1.
$$

See [Grid](Grid.lean) and [Rays](Rays.lean). Average over the labels,
include the reflected half, and multiply by the independent scalar $tR$,
where $t>0$. This gives the two [sample laws](Projections.lean).
The oriented layers in [Niles-Weed and Shkrob](https://arxiv.org/abs/2608.13374)
and the [higher-order compact construction](../Zolotarev/README.md)
motivate this approach. Here the unequal spacings and the placement of
the front faces on linear hyperplanes serve two purposes.

1. For a fixed projection direction with nonzero first coordinate the
   labels give [focus vectors](Centers.lean) separated by at least one.
   A patch with focus $w$ projects inside $[-A,A]$ before radial scaling,
   with $A\le C h(1+\lVert w\rVert)$ by [Field](Field.lean). The finite
   difference kills the large monomial. Extend the bounded residual
   by clipping it and iterate the lateral translation estimate $k$
   times ([Mask](Mask.lean)). It gives the decay
   $(1+\lVert w\rVert)^{-k}$ in addition to the size $O(L A^p)$.
   This leaves a summable exponent $d+1$. Zero first coordinate gives
   exact cancellation. Restoring $t$ and averaging the labels, the
   [projected cost](Projections.lean) is at most
   $C_{d,p}\,t^p h^p/m^d$.
2. Each front point stays at distance at least $c_d h$ from the
   **entire positive ray** through every point of the opposite layers.
   Near coincidence first forces comparable second coordinates, then
   equal $\ell$ by the transverse spacing, then contradicts the height
   formula whether or not the slopes agree. Reflection to the opposite
   side is harmless because the second coordinate is bounded away from
   zero. See [Transverse](Transverse.lean), [Separation](Separation.lean)
   and [Carriers](Carriers.lean).

**A single witness.** Detect the union of front faces swept out under
dilations in $[1,2]$ using smooth bumps of radius comparable to $h$.
For $v=t2^i$, sum copies $v^p f(x/v)$ up to a finite scale capturing half
of $\mathbb E R^p$. At most five scales contribute derivatives at a point
by the second-coordinate restriction. After normalization this gives
a test with order-$p$ derivative operator norm at most one and gap
at least $c_{d,p}\, t^p h^p s/(s-p)$ ([Normalization](Normalization.lean)).
Ray separation makes all its lower derivatives, including its value,
vanish almost everywhere for the second law. Taylor's estimate at the
second point bounds the test difference by the $p$th power of the
distance for every coupling ([Flat](Flat.lean)).

**Parameters.** Let $B$ be the uniform bound on the patch norms and
write $(tB)^p=b$. For $0<z\le1$ with $bz\le D$, choose $m$ minimal with
$z m^{2p+d}\ge K_{d,p}$ for a sufficiently large constant.
[Rounding](Rounding.lean) and [Examples](Examples.lean) ensure the
projected budget and a full gap at least $c_{d,p}\,b\,s/(s-p)\,z^\alpha$.

* For [ordinary moments](MomentLower.lean) take
  $s=2q-p+qD$, $b=(s-p)/(2s)$ and $z=D/(D+(q-p)/q)$.
  Thus $s>q$ even at $q=p$, $b^{q/p}s/(s-q)\le1$, and the radial
  factor $b\,s/(s-p)$ is exactly $1/2$.
* For [weak tails](WeakLower.lean) take $s=q$, $b=1$ and $z=\min(D,1)$.
  The Pareto tail is admissible and the full radial factor is $q/(q-p)$.

## Upper bound

[Pairing](Pairing.lean) controls each fixed compactly supported smooth
test by $O(D)$ under the angular hypothesis. Apply this to a cutoff of a
homogeneous polynomial of degree $j<p$ and scale both laws by $t$.
The bound scales as $t^p$ while the polynomial contributes $t^j$.
Dominated convergence as $t\downarrow0$ gives exact cancellation of the
lower moments ([Homogeneous](Homogeneous.lean)). This allows the anchored
weighted estimates for smooth tests to be used under angular data.

[Recovery](Recovery.lean) rescales both this estimate and the weighted
transport bound. For an $r$-moment at most $M\ge1$, $r\ge p$, take
$t^p=1/(2M)$. The power-weight modulus at the smaller scale is bounded
by one for every $r$ and also by $C_{d,p}(D r/(M(r-p)))^\alpha$ for $r>p$.
Undoing the scaling costs $2M$. For ordinary moments use $r=q$, $M=1$.
For weak tails, integration of the tail gives $r=(q+p)/2$ and
$M=2q/(q-p)$. [Saturation](Saturation.lean) and [Upper](Upper.lean)
check both parameter ranges with a single constant.
