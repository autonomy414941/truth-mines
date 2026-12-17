# A local six-cycle with common unit-distance exclusions

This note gives a local countermodel to a possible extension of the final
angular argument in [The Euclidean plane is not five-colorable](https://github.com/openai/math/tree/main/preprints/The-Euclidean-plane-is-not-five-colorable-September-23-2026).
A small central disk together with a thin annulus around its unit circle
admits a six-coloring, proper off a plane-null cut set, in which the origin
has exactly the transition graph C6 and all six interface arcs have the
common-exclusion property of that paper's Section 7. Thus these local data
alone cannot rule out the six-cycle branch of an analogous argument for the
Hadwiger–Nelson six-versus-seven problem. The construction does not color the
whole plane or the intervening gap, or prevent nonlocal constraints from
excluding this branch.

## Definition

Identify the plane with the complex numbers. Labels are modulo 6, let
$k=\pi/3$, and put $a_j=jk$. Choose a sufficiently small annulus thickness
$\eta>0$ and a smaller central disk radius $\rho>0$. Set
$\beta(r)=\arccos(r/2)$. On the thin annulus $1-\eta<r<1+\eta$:

- If $r>1$, set $e(r)=k-\beta(r)$. On the band
  $|\theta-a_j|<e(r)$ use $j+5$; on
  $a_j+e(r)<\theta<a_{j+1}-e(r)$ use $j+4$.
- If $r<1$, set $b(r)=\beta(r)-k$. On
  $a_j-b(r)<\theta<a_{j+1}-b(r)$ use $j+1$.

In the central disk, for $q=h e^{i\phi}$ with $0<h<\rho$, put
$\alpha(h)=\arcsin(h/2)$. Use label $l$ when
$$
3\pi/2+lk+\alpha(h)<\phi<3\pi/2+(l+1)k+\alpha(h).
$$
All angles are taken modulo $2\pi$. Assign the excluded boundaries
arbitrarily; the resulting assertion is properness off their union, which
has plane measure zero.

## Properness on the annulus

For radii $r,s$ close to one the unit-distance angular separation is
$$
d(r,s)=\arccos\frac{r^2+s^2-1}{2rs}.
$$
This is decreasing separately in both radii in a neighborhood of $(1,1)$
and $d(1,s)=\beta(s)$. The function
$G(r,s)=d(r,s)-\beta(r)-\beta(s)+k$ is zero on $r=1$ and on $s=1$.
Direct differentiation gives $G_{rs}(1,1)=8/(3\sqrt 3)>0$.
Thus in a small square around $(1,1)$, the sign of $G$ off those lines
is the sign of $(r-1)(s-1)$, by integrating the mixed derivative.

Consider angular distances of points of the same label:

- For two outer radii, two core intervals have angular separation at most
  $k-e(r)-e(s)=\beta(r)+\beta(s)-k<d(r,s)$. A core at $r$ and
  its matching band at $s$ have separation at least
  $k+e(r)-e(s)\ge\beta(s)>d(r,s)$. The two bands of that label are
  centered at the same angle and all their mutual separations are small.
- For two inner radii the separation is at most $k+|b(r)-b(s)|$,
  which is at most $\max(\beta(r),\beta(s))<d(r,s)$.
- For one inner and one outer radius, the matching core and inner sector
  are nearly antipodal (their minimum separation tends to $2k$).
  For the matching band and inner sector the minimum separation is
  $\beta(r)+\beta(s)-k>d(r,s)$.

Hence no same-label pair off the cuts is at unit distance. These estimates
hold once the annulus is sufficiently thin.

## Properness between disk and annulus

By rotational covariance take the label to be zero. The three parts of
its annular region tend as $r\to1$ to the inner sector $[5k,6k]$, the
outer core $[2k,3k]$, and the outer band at $k$, respectively. Parameterize
each angular interval between its endpoints by a fixed fraction; the
resulting angle $\theta(r)$ has uniformly bounded derivative in $r$.
For any sufficiently small central point $q=h e^{i\phi}$ the function
$$
r\longmapsto |r e^{i\theta(r)}-q|^2
$$
is strictly increasing, since its derivative is $2r+O(h)$ uniformly
in the angular fraction. Thus it suffices to compare the extremes at
$r=1$.

When $\phi\in [3\pi/2+\alpha(h),3\pi/2+k+\alpha(h)]$, the dot
product $q\cdot e^{i\theta}$ is at least $h^2/2$ for all
$\theta\in[5k,6k]$, for small $h$. Hence the reference points for
the inner sector are at distance at most 1. For the outer core the
angles are antipodal to the inner sector, giving distance greater
than 1. At angle $k$ the dot product is at most $h^2/2$ (equality at
the upper endpoint of the interval for $\phi$), so the reference
point for the outer band is at distance at least 1. Strict radial
monotonicity now excludes all unit distances between the disk and
the same label in the open annular pieces. Inside the disk there
are no unit distances at all if $2\rho<1$.

## The transition and exclusion data

The central interface $K_l$ between labels $l-1$ and $l$ is the compact
arc parametrized by $0\le h\le\rho$ at angle
$3\pi/2+lk+\alpha(h)$. It starts at zero, meets the central disk
boundary, and is an arc of the unit circle centered at $e^{ilk}$.
Every point of this arc is approached by open regions of both colors.
The transition graph at zero in the normalization of Definition 6.1
of the cited preprint is exactly C6: a transverse small translation
across a smooth interior segment in any small ball gives transition
area bounded below by a positive constant times the translation
length for adjacent labels. For nonadjacent labels, a small
translation can cross between them only within a constant times its
length from the origin, since the intervening sector keeps an angular
width bounded below; this contributes quadratic area and hence no
edge.

Write $\Delta(K)$ for the open set on which the distances to the
connected set $K$ straddle 1. Take $\rho<\eta$, so every such
$\Delta(K_l)$ lies in the annulus. If it met the essential support
of either adjacent label there, openness gives a point $p$ of that
label in an open colored piece of $\Delta(K_l)$. By connectedness
there is $q\in K_l$ with $|p-q|=1$. Move $q$ into a nearby open piece
of its adjacent color and translate $p$ by the same displacement.
This is a unit edge of one color in the domain, a contradiction.
Thus the full common exclusion, not just its one-sided consequence,
holds on this local domain.

At every compact angular subinterval of $(a_j,a_{j+1})$, the limiting
inner and outer colors at radius one are $j+1$ and $j+4$,
respectively. These give the two circle trace labels there, and no
other label can occur in any circle trace approaching that compact
angular subinterval. The ordered interface tangent signs are the
rotating three-positive/three-negative pattern of the Section 7
angular setup.

## Comparison and scope

The input being tested is the common-exclusion conclusion of Section 7
of the cited preprint, with six labels rather than the paper's five.
Its extraction uses global hypotheses; our construction only shows
that the resulting local six-cycle data are consistent. It does not
address other cycle lengths, or the existence of a plane six-coloring.

[Sokolov and Voronov, Proposition 6 and Theorem 1](https://arxiv.org/html/2502.01958v1)
use a condition excluding unit-circle boundary arcs. The present
construction has exactly such arcs at the central interfaces and along
the central unit circle, so it is not in their restricted class and
does not challenge their result. This is an analytic draft, not a
Lean formalization; early review is requested for the precise
local-to-global obstruction and comparison with earlier local models.
