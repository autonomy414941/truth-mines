# Symmetry breaking in Green's autoconvolution problem

Let $E_p(f)=\int_{\mathbb R}(f*f)^p$ on probability densities supported
in $[-1,1]$. For every finite real $p>2$,
[the theorem](Solution.lean) gives one such density $f$ and $\gamma>0$ with

$$
E_p(f)+\gamma\le E_p(g)
$$

for every even probability density $g$ on the same interval. In particular,
restricting to even densities strictly raises the infimum. The gap may depend
on $p$. No existence or regularity of an optimizer is assumed.

[Green's Problem 35](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf)
asks for the minimum possible norm, with interval length one. Affine change
of interval and taking $p$-th powers preserve the strict comparison.
At $p=2$, averaging a density with its reflection can only improve the
objective by Plancherel. See [White](https://www.cambridge.org/core/journals/canadian-mathematical-bulletin/article/an-optimal-l2-autoconvolution-inequality/8D109D51F271CC78EBDA2C99FB35612D)
and [Bondarenko, Ortega-Cerdà and Seip, after Corollary 1.3](https://arxiv.org/pdf/2610.19132#page=3)
for work on that exponent. [Eriksson, Theorems 2–3 and Conjecture 6](https://airr.science/papers/ARR-2026-5YJ0WYFSFD8AS88F/)
reports a separation for $p\ge4$ even against signed symmetric competitors,
and an instability under additional regularity and endpoint assumptions
for $p>2$. The new range here is **unconditional separation for all
$2<p<4$** for nonnegative densities. The numerical infima, signed problem
and endpoint regularity conjecture are outside the claim.

## Proof

Write $c$ for the infimum of $E_p$ over bounded probability densities on
$[-1,1]$. We have $c>0$ by the support and mass of the convolution.
[Truncation](Truncation.lean) shows that any even density of finite energy
can be replaced by a bounded even one with arbitrarily small upward error.
It uses almost-everywhere integrability of the convolution fibers.
Thus it suffices to rule out bounded even densities arbitrarily close to $c$.

Suppose such densities exist. For arbitrarily large $n$, put $d=1/n$
and take an even bounded $a$ with $E_p(a)\le c+d$. Let $F$ be its average
over translates by $[-d,d]$, put $G=F*F$ and $M=\int F^2$. Then
$E_p(F)\le c+d$ and $F$ has support radius $1+d$. For any bounded probability
density of support radius $R>0$, [dilation](Dilation.lean) gives the bound

$$
E_p\ge cR^{1-p}\ge c-c(p-1)(R-1).
$$

All implicit constants below may depend on $p$.

### Why $M$ must grow

[Paired variations](Average.lean) give, for $|h|\le F$,

$$
E_p(F+h)+E_p(F-h)\le 2E_p(F)+2p\int G^{p-1}(h*h)
 + C_p\int G^{p-2}(|h|*F)^2.
$$

This follows by expanding the convolutions and using a
[quadratic power bound](Power.lean). If $M\le K$, the increase is
$O_{p,K}(\|h\|_1^2)$ by $G\le M$ and Cauchy–Schwarz.

Remove the outer strip of width $t$ at both ends, of total mass $m$.
If $m\le1/2$, renormalization gives $F+h$ with $|h|\le F$ and
$\|h\|_1\le4m$, while $F-h$ is also a probability density. Its support
radius is at most $1+d$ and that of $F+h$ is at most $1+d-t$.
The dilation bound therefore forces $m\gg_{p,K}\sqrt t$ when $t$ is
small and dominates $d$. This also holds if $m>1/2$.
The mass of the thinner strip of width $\lambda t$ is at most
$\sqrt{2K\lambda t}$. Choosing $\lambda>0$ sufficiently small leaves
a fixed positive contribution to $\int F^2$ in each disjoint difference
of successive strips. This [contradicts any fixed bound](Divergence.lean)
as $d$ tends to zero.

### Using the peak

Reflection and [comparison with the half-width average](Smoothing.lean)
give $M/4\le G(x)\le M$ throughout $|x|\le d$.
On each positive grid cell $I_i$ of length $d$ take

$$
u_i=\mathbf1_{I_i}\min\left(\frac{1}{4d}\int_{I_i}a,4M\right),
\qquad v_i(x)=u_i(-x),\quad w_i=u_i+v_i.
$$

Every $x\in I_i$ sees the whole cell in its averaging window.
Consequently $\sum w_i\le F/2$. Also $\sum w_i\le4M$.
[The cap estimate](Cells.lean) charges the mass lost to clipping against
$\int F^2/M$ and gives $S=\sum_i(\int u_i)^2\ge d/256$.

Process the cells in order. With $g$ the current density, add one of
$\pm(u_i-v_i)$, choosing the sign with smaller energy.
[Throughout the process](Iterate.lean) we have $F/2\le g\le 2F$.
The variation bound still holds with the linear term weighted by
$(g*g)^{p-1}$ and the remainder bounded using $G^{p-2}$.
The term $-2u_i*v_i$ is entirely in the central interval, where
$g*g\ge M/16$. The other two terms $u_i*u_i+v_i*v_i$ are charged
as errors. Thus the [combined saving](Exchange.lean) is at least

$$
b_p M^{p-1} S - \int G^{p-2} P,\qquad b_p>0,
$$

where $P$ sums positive multiples, depending only on $p$, of
$M(u_i*u_i+v_i*v_i)$ and $(w_i*F)^2$.
[Its integral](Penalty.lean) is $O(MS)$ and
[its supremum](Peaks.lean) is $O(dM^3)$. For the latter, same-side
autoconvolutions are supported in disjoint doubled cells. For the other
term use $(w_i*F)^2\le(\int w_i)(w_i*F^2)$ before summing.

Splitting at $G=\varepsilon M$ bounds the error by

$$
O\left(\varepsilon^{p-2} M^{p-1} S +
\varepsilon^{-2} d M E_p(F)\right).
$$

Choose $\varepsilon$ small first. Since $p>2$, the remaining saving
eventually exceeds every fixed multiple of $d$ as $M$ grows.
The final density has the original enlarged support and energy at least
$c-c(p-1)d$, so the available saving is only $O(d)$.
[This contradiction](Separation.lean) gives the strict gap.
