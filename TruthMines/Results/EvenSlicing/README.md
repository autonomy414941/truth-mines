# A dimension-free sliced transport endpoint in even codimension

The Results entry points in `TruthMines.Results.EvenSlicing` are [Statement.lean](Statement.lean) and [Solution.lean](Solution.lean).

Fix $d$ and an even integer $m$ with $0<m<d$. Set $p=m+1$.
For Borel probabilities $\mu,\nu$ on the closed Euclidean unit ball define

$$ S_{d,m}(\mu,\nu) =
\int W_1(P_\#\mu,P_\#\nu)\,dP, $$

where $P$ projects onto a Haar-random $(d-m)$-dimensional subspace,
with no rescaling. Then

$$ W_p(\mu,\nu)^p \le C^p S_{d,m}(\mu,\nu). $$

**One absolute constant $C$ works simultaneously for every $d$ and $m$.**
There is no assumption on densities, supports within the ball, or moments beyond
bounded support. The proof makes no attempt to minimize $C$.

## Exact scope

* `endpoint` in [Endpoint.lean](Endpoint.lean) quantifies $C$ before both
  dimensions, the discarded subspace and the measures. The statement takes
  any $m$-plane $V$, applies a Haar rotation $g$, and projects onto $V^\perp$.
  Rotating back is an isometry, so these coordinates give the usual average.
* `full μ ν p` and `sliced μ ν V` in the shared [Core sliced transport interface](../../Core/Analysis/TransportDual/Sliced.lean)
  use the continuous Kantorovich dual. For displacement cost $c$, the test is
  any pair of continuous functions $a,b$ with
  $a(x)+b(y)\le c(|x-y|)$. The payoff is the sum of their expectations.
  For projected costs the expectations are taken after projection.
  Identification with the infimum over couplings uses standard compact-space
  duality externally.
* The exponent $1/p$ after taking roots has the usual small-mass obstruction.
  For $\mu=\delta_0$ and $\nu=(1-t)\delta_0+t\delta_e$ with $|e|=1$,
  the full cost is $t$ and each projected cost is at most $t$. This contextual
  observation is independent of the formal upper bound.

## Comparison with previous results

[Carlier, Figalli, Mérigot and Wang, Theorem 3.1](https://arxiv.org/abs/2510.16465)
prove $W_1\le C_{d,k} S_{d,d-k}^{1/(d-k+1)}$ for projections of rank $k$.
Here the full distance has order $d-k+1$, and the constant after taking
roots is uniform. For $k=1$ this gives the log-free endpoint for odd $d$
in the $q=r=1,\ p=d$ case of
[Zighem, Remark 3.6](https://arxiv.org/abs/2612.02888).

For **fixed dimensions**, [Zhang, Theorem 4.4](https://hexagonmath.org/2611.01367v1)
already gives a compactly supported smooth approximating test with bounded
$C^{m,1}$ norm at order $p=m+1$. Combining this with equation (27) of
Carlier et al. gives the fixed-dimensional estimate in even codimension.
Those bounds allow dimension-dependent constants. The issue addressed here
is to keep the $p$th root of the total loss bounded even as both parameters grow.
[Niles-Weed and Shkrob, Theorem 1.5](https://arxiv.org/abs/2608.13374)
obtain a different comparison for countable closed target supports under
an additional condition and with a complexity factor.

## Proof

### A local inverse at a single scale

Write $\omega_m$ for the volume of the Euclidean unit $m$-ball. Define
$\mathcal R f(x)=\mathbb E_g\int_V f(x+g^{-1}z)\,dz$ and let $M_s$ be the
spherical average at squared radius $s$. For $m=2j$ and $h=r^2/j$ put

$$ T_r=\frac{\sum_{i=0}^j(-1)^i\binom ji M_{ih}}
{\omega_m j! h^j\,\mathbb E |P e|^m},\qquad S_r=\mathcal R T_r, $$

with $e$ a fixed unit vector. The operators $S_r$ are positive probability
averages supported within distance $r$ of the evaluation point.

To see positivity, translate away the component of a spherical shift parallel
to the fiber. Average over the remaining rotations to obtain a radial function
of $|z|^2+ih|Pe|^2$. Radial integration in $2j$ dimensions gives $j$ iterated
tail integrals. The alternating difference evaluates a positive multiple of
the original radial function at a point in the required interval, by iterated
mean value. [Differences](Differences.lean), [Radial](Radial.lean),
[Disintegration](Disintegration.lean) and [Reconstruction](Reconstruction.lean)
give this argument for continuous compactly supported tests.
[LocalMean](LocalMean.lean) uses local cutoffs to extend the averages to
all continuous functions.

The estimate $\mathbb E |P e|^m \ge 2^{-m}4^{-(m+1)}$ comes from integrating
over a fixed $(m+1)$-ball. Every projection retains a unit vector in its span,
so it retains norm at least $1/2$ on a sub-ball of radius $1/4$.
This gives the bound $64^p/(\omega_m r^m)$ on the local operator norm of
$T_r$. See [Moment](Moment.lean) and [Normalized](Normalized.lean).

### Adapting the scale to the dual gap

Normalize a dual pair as $u,-v$ with $\min v=0$.
Take the upper envelope $L$ of $u(a)-(4|x-a|)^p$ and the lower envelope $U$
of $v(b)+(4|x-b|)^p$. Include an extra site at the exterior of the open
ball of radius three with both values zero. Put $D=U-L$, $F=(U+L)/2$.
Both vanish outside this ball. At any active pair of sites with distances
$s,t$ we have $(2s)^p+(2t)^p\le D$. In particular, if $D(x)\le(2R)^p$
and $|x-y|\le R$, the changes in $D$ and $F$ are bounded by
$272^p R^m |x-y|$. See [Gap](Gap.lean) and [Drift](Drift.lean).

Set $r_i=256^{-i}$ and for $0\le i\le N$ clip
$D/(256r_i)^p-1$ to $[0,1]$ to get $H_i$. Thus $H_0=0$.
Set $H_{N+1}=1$. Define

$$ a_i=S_{r_{i+2}} H_{i+1}-S_{r_i} H_i,\qquad
G_N=\sum_{i=0}^N T_{r_{i+1}}(F a_i). $$

The two cancellations in [Partition](Partition.lean) are

$$ \sum_i S_{r_{i+1}}a_i=1,\qquad
\sum_i T_{r_{i+1}}a_i=0. $$

They follow from $S_r S_s=S_s S_r$ and $T_r S_s=T_s S_r$ on compact
tests, with constants handled separately. [Support](Support.lean) and
[Overlap](Overlap.lean) prove $0\le a_i\le1$ and show that for each $x$
**at most two indices** have $a_i$ nonzero somewhere within $2r_{i+1}$
of $x$. Where $a_i$ is nonzero and $i<N$, we have $D\ge(8r_{i+1})^p$.
Positivity therefore yields

$$ u-(4r_{N+1})^p\le\mathcal R G_N\le v+(4r_{N+1})^p $$

on the unit ball, including points where $D=0$.

### A Lipschitz bound without counting all scales

For a difference at $x,y$ of length at most $r_{N+1}$, subtract the same
constant $F(x)$ from $F$ in every term using the second cancellation.
On a contributing scale $r=r_{i+1}$, local variation of $F$ is bounded
by a universal constant to the power $p$ times $r^m$ times displacement.
The weight has Lipschitz bound $544^p/r$. Together these give the needed
$r^m$ in the product difference, canceling the $r^{-m}$ loss of $T_r$.
Only two scales contribute. Bisection extends the bound to all distances.
This proves $\omega_m\,\mathrm{Lip}(G_N)\le C_0^p$ uniformly in $N$.
See [Piece](Piece.lean) and [Synthesis](Synthesis.lean).

The support of $G_N$ lies in the ball of radius four. Integrating a rotated
copy over the fiber ball of radius five gives a projected test with Lipschitz
constant at most $5^m C_0^p$. Its rotation average on the unit ball is exactly
$\mathcal R G_N$. [ProjectedTest](ProjectedTest.lean) and
[Comparison](Comparison.lean) integrate the dual test, let $N$ tend to
infinity and take the supremum.

The common Haar action and dual definitions live in
[Core/MeasureTheory/OrthogonalHaar](../../Core/MeasureTheory/OrthogonalHaar.lean) and
[Core/Analysis/TransportDual](../../Core/Analysis/TransportDual.lean). They are also used by the
Rado lattice covering and planar slicing developments, respectively.
