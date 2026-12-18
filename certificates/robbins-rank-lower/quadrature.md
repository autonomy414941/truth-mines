# Upper quadrature for the comparison loss

Use the notation of the [probabilistic reduction](README.md). Write
$f(z)=z_+$, $h(x)=4/3+P(x)-x$ and $g_x(w)=P(w)-\mathbf 1_{w<x}$.
For fixed $v,b,b'$ let $W$ be the Poisson sum of $g_x$ with intensity
$\rho$ on $[\theta,\infty)$. Put

$$
 m(x,\theta)=\int_\theta^\infty g_x(w)\,dw
 =2-x+\theta^2/6-(\theta-x)_+ .
$$

This formula uses $\theta\le 3/2$. Integrability of $P$ makes all
the Poisson sums below absolutely convergent almost surely.

## Conditioning and restoring centered jumps

The void below $\theta$ has weight $\exp(-\rho\theta)$. For $x\le1$
drop the second order-statistic constraint. For $x\ge1$ put
$\alpha=\rho(\zeta-\theta)_+$. The additional constraint has probability
$p_2=(1+\alpha)e^{-\alpha}$. Conditional on it, the count in the
affected interval is Bernoulli with mean $\alpha/(1+\alpha)$, with a
uniform location if present.

All jumps there are $-w/3$, apart from irrelevant endpoints. For the
expectation of a convex function we can replace the Bernoulli count by
a Poisson count of the same mean. Indeed the expected function for $k$
independent such jumps lies above the line through its values at 0 and
1. For the positive part this follows pointwise by summing the separate
losses for downward shifts (`joint_loss`), and for upward shifts use
$f(z)=z+f(-z)$. Now add the missing **centered** independent Poisson
jumps to restore the full intensity, using Jensen's inequality. Relative
to $W$ this gives a deterministic increase of the mean by

$$
 \delta=\frac{\alpha}{1+\alpha}\rho\,\frac{(\zeta^2-\theta^2)_+}{6}.
$$

Thus after the void weight, on $x\ge1$ an upper bound is

$$
 p_2\,\mathbb E f\left(\sigma(h(x)+W-C(v))-\phi(x)+
                         \mathbf1_{\sigma=1}\delta\right).
$$

On the left we dropped the nonpositive shift. At 1 we may use the
larger bound with only the void constraint for the endpoint of either
interval. The shift and weights are independent of $x$ on each piece.

## Interpolation over height

Fix $v,b,b'$ for now. Interpolate in distance $s=|x-2|$ on a segment
of width $H$ within one side, with breaks at $d$ and at $x=1$.
Use the appropriate one-sided formula on each piece.

Condition on all points outside the segment and the number $n$ inside.
The distances of the inside points are independent uniforms on the
part above the lower cutoff in height. At fraction $t$ of the segment
the argument of the positive part has the form

$$
 z(t)+\sum_{i=1}^n q_i - \sum_{i=1}^n D_i(t).
$$

Here $q_i$ is $1-P(w_i)$ on the left and $P(w_i)$ on the right, and
$D_i$ indicates that the point's distance has been crossed. Thus $q_i$
decreases with distance. Each crossing has probability at least $t$
since on the left only a far portion may have been removed, while on
the right all points have height at least 2. The deterministic $z$
includes the contribution from outside points. It is convex on the
segment, since $h$ is linear on the left and convex on the right.
Its increase from start to finish is at most $R=vH$ inside the triangle
and at most $R=0$ outside.

Here is the bound used for the trapezoids. With $X=\sum q_i$, the
expected positive part at $t$ is at most

$$
 (1-t)\mathbb E f(z(0)+X)+t\mathbb E f(z(1)+X-n)
       +t(1-t)R\,\mathbf1_{n>0}.
$$

For $n=0$ use convexity. For $n>0$, increasing $q_i$ increases the loss
from a downward shift. Replacing the crossing indicators by independent
Bernoulli variables of parameter $t$ therefore increases the expectation
or leaves it unchanged. To see it one variable at a time, condition on
all the others. The conditional loss $f(y+q_i)-f(y+q_i-1)$ is nonnegative
and is largest for the fraction that crosses. Replace the sum of the
new indicators by $n$ times one Bernoulli variable using the convex
chord on $[0,n]$. Taking the chord also in $z$ leaves the cross term
$t(1-t)$ times the increase from $z(0)$ to $z(1)$ in the loss
$f(z+X)-f(z+X-n)$. This increase is at most $R$ by monotonicity and
the unit Lipschitz bound. These steps for independent uniform finite
grids are `inside_panel` in Lean. Equally spaced lower distance endpoints
give crossing fractions at least $t$. Passage to uniform locations is
ordinary Riemann convergence for each fixed $n$, with finitely many
coordinate hyperplanes of discontinuity.

Since $\Pr(n>0)\le \rho H$, integrating in $t$ gives an error in the
**mean** of at most $\rho v H^2/6$ on the triangle and zero elsewhere.
The code uses $r(r-1)$ for $\rho v$ on a time panel $[l,r]$. The
endpoint estimates and this correction are weighted by the void
probability. We may drop $p_2\le1$ on the correction.

## Averaging the two arrival times and the time panel

Each line of `grid.txt` refers to one band $[2^i,2^{i+1}]$ in $v$,
starting with $i=0$. Its seven integers give the number of equal time
panels, number of equal pieces in $b$, groups of those pieces sharing
one Poisson law, lattice denominator $J$, two height mesh parameters
used by `distances`, and a certified limit in units of $10^{-12}$.
The second fraction $b'$ uses 256 equal pieces.

On a time panel $[l,r]$ and a piece $[a_0,a_1]$ in $b$ use

$$
 \theta_-=\frac B{1+(r-1)a_1},\qquad
 \theta_+=\frac B{1+(l-1)a_0}.
$$

The analogous bounds for $\zeta$ have numerator 1. In `cutoffs` use
$\alpha_-=(l-1)(\zeta_--\theta_+)_+$ and
$\alpha_+=(r-1)(\zeta_+-\theta_-)_+$. Bound $p_2$ above at $\alpha_-$
and $\delta$ above using $\alpha_+,r-1,\zeta_+,\theta_-$.
For the right side, interpolate the positive part at this upper shift
by its chord between adjacent members of $0,1/4,1,4,64$. The weighted
chord coefficients are averaged over $b'$.

At a fixed height node choose the smallest $\theta_-$ of the group,
called $y$. Add independent centered jumps to dominate $W$ by the
Poisson sum of rate $r-1$ above $y$ plus the mean adjustment

$$
 (v-1)m(x,\theta)-(r-1)m(x,y).
$$

Bound $\sigma m(x,\theta)$ above over $[\theta_-,\theta_+]$ by taking
$\theta$ nearest $x$ for $\sigma=1$, or taking the worse endpoint for
$\sigma=-1$. This leaves a fixed Poisson law and a quadratic in $v$ in
the positive part. Interpolate at $l,r$ after adding $|a|(r-l)^2/4$
at both endpoints for the possible chord error of $- \sigma C(v)$.
See `time_chord`.

Finally the void weight including the time measure is at most

$$
 w(v)=\frac{1}{v}\exp\left(-\frac{B(v-1)}{1+(v-1)a_1}\right).
$$

It is decreasing and log-convex, hence convex. Integrate its chord
against the nonnegative affine upper bound just obtained. The result
per unit width is bounded by the endpoint average of that affine bound
times $(2w(l)+w(r))/3$ (`weighted_chord`). This also works for the
constant interpolation error. `cutoffs` includes a factor $l$ in the
weight, removed by `panel` on multiplying by $(r-l)/l$.

## Integer Poisson calculation

The weight of a jump of size $k/J$ under unbiased rounding to its two
neighboring lattice points is $J$ times the second difference at $k/J$
of the function $t\mapsto (p-t)_+$ for a jump of magnitude $p$.
Such independent rounding is an upper comparison by conditional Jensen.
The rounded nonzero jumps have finite total intensity since their
probability is at most $J$ times the original magnitude. Poisson
marking yields independent counts of the resulting jump sizes. These
statements also follow by truncating the height and passing to the
limit in mean absolute error.

For $T(z)=\int_z^\infty P$, use $2-z+z^2/6$ below 2 and $4/(3z)$
above. Define the call $A(z,t)=\int_z^\infty(P(w)-t)_+\,dw$.
For $t>0$ this is zero if $z\ge m_t=P^{-1}(t)$, and otherwise
$T(z)-T(m_t)-t(m_t-z)$. At $t=0$ use $T(z)$.
Put $z=\max(x,y)$ for the group's lower cutoff $y$. The two integrated
calls before multiplying by rate are

$$
 A(z,t),\qquad
 (1-t)(z-y)-T(y)+T(z)+A(y,1-t)-A(z,1-t).
$$

The second expression integrates $(1-P-t)_+$ on $[y,z]$. For negative
$\sigma$ interchange the two. Increase the intensity of positive jumps
and decrease that of negative jumps when rounding rates.

Here are the precision details for `replay.cpp`.

* The unit is $1/S=10^{-12}$ except for internal probability arithmetic.
  `up` and `down` are directed signed divisions. The square root is
  floored. `score` and `tail` round down. Flooring $m_t$ misses at most
  one unit of the integral. The difference of two floored tails has
  absolute error less than one unit. Rounding down the subtracted
  product adds less than one unit in the opposite direction to the
  missing integral. Hence the error of `call` is at most two units.
  The two integrated calls have errors at most eight units each.
  Add or subtract 32 units on the second differences before scaling.
* `mean_floor` rounds down, and the adjustment in `node` uses the
  appropriate upper or lower endpoint for each sign. `upper_exp`
  bounds $e^{-t}$ by $(1+t/2^{20})^{-2^{20}}$, rounding up.
* For intensities of integer jumps $\lambda_k$ (jump size $k$ before
  division by $J$), the probabilities of the sum satisfy
  $p_0=\exp(-\sum\lambda_k)$ and
  $j p_j=\sum_{1\le k\le\min(j,J)} k\lambda_k p_{j-k}$, by differentiating
  the generating function. `lower_exp` uses an alternating Taylor
  lower bound through degree 15 on $[0,1/4]$ with directed Horner steps,
  followed by repeated squaring down. `Law` then uses only lower bounds
  with a common binary exponent for its last $J$ probabilities. Right
  shifts discard mass. Only the resulting lower probabilities in units
  of $2^{-48}$ are retained.
* Put all missing mass at zero in each of the two independent laws.
  This can only increase the positive part for the subtracted law.
  For the added law, include the missing first moment, computed from
  $\sum k\lambda_k$ minus the retained first moment (`omitted`).
  Hence the stopping index of the recurrence has no tail assumption.
  `Hinge` evaluates the resulting positive parts at integer offsets by
  cumulative sums of the subtracted law's probability and first moment.
  Interpolation between integer offsets is exact before upward rounding.
  The manifest makes signed overflow fatal. Narrowing of large arithmetic
  results uses range checks.

The checker recomputes all eight upper numerators, enforces their limits,
then checks the total against the claimed bound. The two negative
controls coarsen the grid, one testing a band limit and the other the
final inequality.

## Infinite tails

For a Poisson sum over $w\ge\theta$ of jumps $g=g_x(w)$, the log
moment generating function at $\lambda$ is
$\rho\int_\theta^\infty(e^{\lambda g}-1)\,dw$. Use
$f(z)\le e^{\lambda z}/\lambda$ for $\lambda>0$. We drop the second
order-statistic condition in both tails.

**Heights above 6.** Take $\lambda=3$. On $[2,x]$ the integrand is at
most $-3/4$. Above $x$ it is at most $4P(w)$ since $P(x)\le 1/27$.
The remaining part is nonpositive. Hence the integral is at most
$-3(x-2)/4+16/(3x)\le-1$. Since $h(x)\le 3/2-x$, the total for $x\ge6$
is at most $e^{-27/2}/9$ after integrating over $\rho\ge0$ and $x$.

**Times $v\ge256$ and $0\le x\le6$.** Take $\lambda=2/5$.
For $|u|\le 2/5$ the Taylor series gives $e^u\le1+u+3u^2/5$
by bounding the tail from the quadratic term by a geometric series.
The integral of $g^2$ on the full half-line is $28/27-x+x^2/3$
for $x\le2$ and at most $10/27+x-2$ thereafter.

On the left use $-h(x)\le1/3$ and
$m(x,\theta)\ge\min(2-x,7/8)$. On the right use $h(x)\le0$,
$m(x,\theta)=2-x+\theta^2/6$ and retain the factor $e^{-\rho\theta}$.
Using $C=v/40$ and $d\ge 11/50$, the resulting log moment bound,
including the void factor on the right, is at most $-\rho/25$
on both sides. See `late_left` and `late_right` for the inequalities.
Thus this tail costs at most

$$
 6\cdot\frac52\int_{255}^\infty \frac{e^{-\rho/25}}{1+\rho}\,d\rho
 \le \frac{375}{256}e^{-255/25}.
$$

The sum of the two tail estimates is below $1/10000$ by `combined_tails`.
