# Robbins' optimal expected rank exceeds 2.28

Let $v_n$ be the infimum of expected rank when one of $n$ independent
uniform scores must be selected on arrival, with full information and
no recall. The rank of the smallest score is one. We prove

$$
V=\lim_{n\to\infty}v_n > 57/25.
$$

[Gnedin and Carreira](https://arxiv.org/abs/2612.20230) give a comparison
with the hyperbolic threshold 2 and a lower bound of 2.2202.
[Meng, Theorem 1](https://hexagonmath.org/pdf/2612.02716v1) reports
$2.23227310955923<V\le 2.3127350390849$ using a forced low region and
Poisson resolvents for the lower bound. We use the same reference rule
and two different devices to limit the loss from comparison. One is a
time-dependent allowance in the continuation value. The other exploits
the conditional arrival times of the two smallest scores so far.
The result is deterministic. [Simulation-based estimates](https://hexagonmath.org/abs/2611.01462)
place the optimum near 2.306. Its exact value remains open.

**Verification boundary.** This file gives the probabilistic reduction.
[Quadrature](quadrature.md) explains the finite upper bound and the
rounding in `replay.cpp`. The checker uses only integers, including for
the Poisson distributions. The [Lean modules](../../TruthMines/Results/RobbinsRank)
prove the policy inequality, the finite-grid crossing argument behind
height interpolation, and several other deterministic comparisons
identified below. The Poisson process arguments, passage to continuous
score grids, integration of the bounds and the integer replay are
outside the kernel.

## The strip model

Use a unit Poisson process on $[0,1)\times[0,\infty)$ with points
$(t,y)$ in chronological order. A rule chooses one on arrival almost
surely. Its loss is one plus the number of points of smaller height on
the entire strip. The infimum of the expected loss is $V$ by
[Gnedin and Carreira, Theorem 5.2](https://arxiv.org/pdf/2612.20230).
Here is also the argument for the direction needed, following the
embedding in [Meng, Section 2](https://hexagonmath.org/pdf/2612.02716v1).

Write $V_*$ for the strip infimum. Take a subsequence realizing the
finite liminf, which we can assume is bounded, and near-optimal rules
with bounded risks. Read the first $n$ points below
$H=n+n^{3/4}$, dividing their heights by $H$. If still active at
$1-\delta$ for $\delta=n^{-1/4}/4$, switch to the rule accepting the first
point with $(1-t)y\le2$. Needing this switch requires fewer than $n$
points below $H$ before the switch, of probability $\exp(-\Omega(\sqrt n))$.
The switch has negligible expected cost by Cauchy–Schwarz. Indeed its
conditional cost is $7/3+\sum P(\delta y_i)$ over past points, for the
integrable function $0\le P\le1$ below, with second moment of the cost
$O(\delta^{-2})$ by Poisson summation.

For this comparison extend the arrivals below $H$ beyond time 1 to
define $n$ uniform marks regardless of the switch. For their selected
value $X$ and its rank $R$, $\Pr(nX>z)\le\Pr(2R>z)+e^{-z/8}$ on
$0\le z\le n$, by the binomial lower tail at height $z/n$. Hence
$n\,\mathbb EX\le 2\mathbb ER+8$. When the finite rule selects before
the switch, its loss in the strip is at most $R$ plus the number of
later marks beyond the first $n$ and below $X$. Their expected
contribution is at most $\mathbb EX\,\mathbb E(N-n)_+=O(n^{-1/4})$
for $N$ Poisson of mean $H$, by independence of marks and times.
Thus $V_*\le\liminf v_n$. We work throughout with the strip infimum,
denoting it by $V$.

Use $v=1/(1-t)$, logarithmic time $u=\log v$, scaled height $x=y/v$
and $\rho=v-1$. Arrivals have intensity $du\,dx$. Existing heights
$w_i=y_i/v$ move at velocity $-w_i$ in logarithmic time. At each fixed
time they form a Poisson process of intensity $\rho\,dw$ before any
conditioning. The conditional expected rank at a point $x$ is
$1+x+N(x)$, with $N(x)=\#\{i:w_i<x\}$.

## Two forced decisions

Modify a rule at the first opportunity where either of the following
holds, if it has survived that long.

* If the point is a record and $x\le B=3/2$, accept it.
* If exactly one earlier point is lower and $x\le1$, accept it.

If the original rule would reject, its continuation pays at least $V$
among future points, which after rescaling form a fresh strip. In
addition, each existing point of height $w$ contributes at least $e^{-w}$
in expectation, since with this probability no future point is lower.
This applies also to the point being rejected. The increase in cost is
therefore bounded by $(L-V)_+$, where

$$
L=\max(1+3/2-e^{-3/2},\,3-2e^{-1})<57/25.
$$

See `guard_constants`. The conditional comparison uses independent future
increments at the first override, which can equivalently be applied at
an inserted point by the Poisson summation formula. There is at most one
override. Taking a sequence of rules tending to the infimum, the infimum
of modified costs is at most $\max(V,L)$. A common lower bound strictly
above $57/25$ for modified rules will suffice.

## Comparison with an allowance

The reference rule accepts the first point with $x\le2$. Its future
selected height in current scaled units has tail

$$
 P(w)=\begin{cases}1-w/3 & w\le 2,\\ 4/(3w^2)&w>2.\end{cases}
$$

Indeed the remaining time fraction at acceptance has density $2s$ on
$[0,1]$ and the new scaled height is independent uniform on $[0,2]$.
Integrating the tail gives 2. The reference cost on a fresh strip is
$7/3$. The point and future lower points cost 2 on average. For a stop
at remaining time $s$ and scaled height $x$, earlier lower points have
conditional mean $\int_s^1(x/s-2/r)_+\,dr$ by independence outside
the acceptance region. Averaging this against $s\,ds\,dx$ for
$0<s<1$, $0<x<2$ gives $1/3$.

Let $J=7/3+\sum_i P(w_i)$ be the reference continuation cost. The
margin for rejecting the current point and switching to that rule is

$$
D(x)=4/3+P(x)-x+\sum_i \big(P(w_i)-\mathbf 1_{w_i<x}\big).
$$

Follow $J-C(v)$ until stopping, with $C(v)=v(av+z)$ continuous and
piecewise quadratic. The constants for each interval are the integers
`a,z` in `spans` divided by $384000$. Beyond 256 continue the last
piece, $C=v/40$. In particular $C(1)=3/320$. Write

$$
 U=2C-\frac{dC}{du}=vz,\qquad
 \phi(x)=v(d-|x-2|)_+ .
$$

Here $d$ is the corresponding `d` in `spans` divided by $10^5$.
The checker verifies continuity, $C\ge0$, $0\le d<0.3$ and
$d^2/2\le z$. Thus each half of $\phi$ integrates to at most $U$.

With decision $A(x)$ equal to one for acceptance and zero for rejection,
the instantaneous expected change per unit $u$, up to stopping and
replacing the potential by the stop cost then, is

$$
 U-\int_0^\infty \big(A(x)-\mathbf 1_{x\le2}\big)(D(x)-C)\,dx .
$$

To check it, rejection adds $P(x)$ and acceptance adds $P(x)-D(x)+C$.
The continuous change of $J$ cancels the reference drift since
$-wP'(w)=2P(w)-(2-w)_+$, $\int P=2$, and the constant part of
$\int_0^2 D(x)\,dx$ is 2. The summation formula for the Poisson process
integrates the jumps, testing the decision on an inserted point.

Since $D$ decreases in $x$, positive gains over the reference can
occur on only one side of 2. On that side use the entire allowance to
subtract $\phi$. The drift is bounded below by minus the integral of

$$
F(x)=\left[\sigma(D(x)-C)-\phi(x)\right]_+,\qquad
\sigma=\begin{cases}-1& x\le2,\\ 1&x>2.\end{cases}
$$

This is `policy_comparison` in Lean. In quadrature we use the appropriate
one-sided value at 2 for each of the two integrals.

First make the comparison on any compact time subinterval starting at
zero. All the sums and continuous changes there are integrable since
$P$ and $wP'$ are integrable in height. Along a stopped path the
potential is dominated there by the sum at the right endpoint plus a
constant. The acceptance term is integrable for finite-risk rules.
To let the right endpoint tend to 1, let $M(y)$ count points up to
height $y$ on the whole strip. There is an integrable $Z\ge0$ such that
$y/2-Z\le M(y)\le 2y+Z$ for all $y$, by Poisson exponential tails on
integer heights and monotonicity between them. The selected height $Y$
is therefore integrable, and integration by parts gives $J\le 7/3+4v+Z$.
Given survival to the endpoint, the absence of future points below $v$
has probability $e^{-1}$. Hence the probability of survival to the
endpoint is at most $e\Pr(Y\ge v)=o(1/v)$. The expected surviving
potential tends to zero, including the $O(v)$ allowance. Infinite-risk
rules need no lower bound argument.

## The two smallest past heights

Let $E$ at a fixed time require that the lowest previous point arrived
with scaled height greater than $B$ and the second lowest with scaled
height greater than 1. Surviving modified rules satisfy $E$ almost surely.
The lowest was a record on arrival. The second lowest then had at most
one smaller predecessor. Consequently the loss in the comparison above
is bounded by

$$
I=\int_1^\infty\frac{dv}{v}\int_0^\infty
      \mathbb E[\mathbf 1_E F(x)]\,dx .
$$

Given the previous heights at any positive time, the two selected
arrival times are independent uniforms on the past time interval.
Writing the two fractions of that interval measured back from the
present as $b,b'$, their conditions are exactly that the first two
order statistics exceed

$$
 \theta=\frac{B}{1+\rho b},\qquad \zeta=\frac{1}{1+\rho b'}
$$

respectively. This follows by scaling the physical heights back to their
arrival times. We may thus average the ordinary Poisson process over two
independent $[0,1]$ variables. There must be a void below $\theta$, and
at most one point in $[\theta,\max(\theta,\zeta))$.

The [quadrature proof](quadrature.md) bounds $I$ above by
$43732294691/10^{12}+1/10000$. We obtain

$$
 \max(V,L)\ \ge\ 7/3-3/320-I\ >\ 57/25.
$$

As $L<57/25$, this proves the claimed lower bound.
