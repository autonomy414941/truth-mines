# Two simultaneous neighbourhoods in diagonal Ramsey bounds

[The last theorem in Certificate.lean](Certificate.lean) proves that, for every
sufficiently large integer $k$,

$$R(k,k)\le \left\lfloor (623/200)^k\right\rfloor.$$

[Statement.lean](Statement.lean) states the threshold directly for simple
graphs on $n$ vertices. It uses $b^k<n+1$, equivalent to $\lfloor b^k\rfloor\le n$.
The base $623/200$ equals $3.115$. The two colours are adjacency in the graph and in its complement.
This improves the upper bound in [Erdős problem 77](https://www.erdosproblems.com/77).
The existence and value of the limit of $R(k,k)^{1/k}$ remain open.

## Background and main step

[Lu and Wang](https://arxiv.org/abs/2609.14525) use bounds conditional on the
density within one set while making blue choices and keeping a second set
fixed. [Zhao, Booth-Clibborn and Schwahn](https://github.com/w2ll2am/diagonal-ramsey)
develop a weighted two-set approach. [Chen, Fan and Wang, Theorem 1](https://arxiv.org/abs/2612.04894)
give $R(k,k)\le\lceil C e^{1.236948 k}\rceil$, hence the eventual base
$3.4451$. Their Claim 2.4 uses an initial run of blue choices before the
fixed-weight argument of Claim 2.2.

This proof builds two cliques at once. There is one set of active vertices
and a separate set of common neighbours for each colour. At a maximizer of
a joint functional, each pivot gives two clique moves and several
inequalities for the common-neighbour correlations. A positive semidefinite
argument combines these inequalities. Optimizing the two density thresholds
keeps the row factors nearly constant on a set carrying almost all of the row mass. This
allows the Gram argument to use one polynomial of degree 18 for both possible edge colours.
We use the two-colour argument both on the diagonal and at unequal orders. See
[Two simultaneous neighbourhoods](#two-simultaneous-neighbourhoods).

The terminal bounds for the two sets of common neighbours come from a
second idea. The new rule [Weighted.raise](Weights.lean) allows the density
inside the first set to help **throughout** the induction, even after red
choices have changed the second set. A bound for the same pair of sets with
a smaller row weight controls concentration at the new weight. This gives
a lower bound on the blue mass of an available pivot. We can repeat the
argument, using different internal density estimates at successive weights.

### Why keep the other colour?

In a red step a pivot can leave very few active rows. The number of
columns it leaves in the red common neighbourhood matters too. At a
maximizer we can test the remaining rows against the red columns of
that pivot. This test is especially strong when the red neighbourhoods
of the surviving rows overlap heavily with the pivot's. The edge colour,
however, could always select the test with the smaller overlap.

The free choice of weights in the *other* neighbourhood helps here.
Tilt the blue columns partway towards the blue neighbours of the same
pivot, even on a red step. Think of $x,y$ as the scaled red and blue
covariances of two rows. In the limit the two tests respond like
$e^{x+\theta y}$ and $\lambda e^{y+\phi x}$, where $\phi,\theta$ are the partial
tilts and $\lambda$ weights the blue move. A large positive covariance now
helps in both tests. We need a lower bound for the average of their
minimum. A polynomial below both responses gives this bound, because
the two covariance matrices are positive semidefinite. The proof below
works at finite powers and controls the errors with three additional
tests in which no clique is extended.

For example, the last diagonal interval covering red threshold $p=0.5$
uses $\tau\approx3.1805$, $\sigma\approx3.1408$, $\lambda=1$ and
$\theta=\phi=0.28$. At this threshold the two move bounds are about
$0.41134$ and $0.40874$, against a lower bound near $0.82017$ for their
sum. The proof checks the full interval and accounts for the errors in
using finite powers.

## Simultaneous estimates

Use natural logarithms. A finite list $\Gamma$ proposes bounds

$$\log |S|\le A k+B\ell+C,\qquad (A,B)\in\Gamma,$$

for nonempty induced sets avoiding a red $K_k$ and a blue $K_\ell$.
We impose all of them, in both colour orientations, with the same $C$.
The proof first works on any host satisfying those bounds. In particular,
include the diagonal pair $(U,U)$, $U=0.568108$, so the one-colour induction
can use that pair too. We prove that each bound improves on such hosts.
For 39 of the proposed pairs we use one common neighbourhood. For the
other 27, including $(U,U)$, we use two.

A density estimate $(p,u,v)$ gives $\log |S|\le uk+v\ell+C-L$ for sets
whose number of **ordered blue edges** is at most $(1-p)|S|^2$.
Here $L$ is any fixed saving, valid for all sufficiently large $C$, uniformly
over hosts and clique orders. The density convention in [Graph.lean](Graph.lean)
counts the missing diagonal in our favour. At least one of the two colours
meets its threshold for any complementary pair $p,1-p$.

## The one-colour weighted induction

Let $X,Y$ be two sets, possibly overlapping. Forbid a red $K_k$ in their
union, a blue $K_m$ in $X$ and a blue $K_\ell$ in $Y$. Write $A_{iy}$ for the
red adjacency indicator, zero also on the diagonal. Choose small $\rho>0$
and then small $\varepsilon>0$. Put

$$d=p-\rho/2,\quad j=1+\rho,\quad s=1-\varepsilon w,\quad h=1-\varepsilon j.$$

For nonnegative row and column weights of total mass one on each side set

$$P(X,Y)=\sum_{i\in X,\ y\in Y}\mu_i^s\nu_y^h(A_{iy}-d).$$

The estimate at row weight $w>0$ and costs $a,b,c$ is

$$P(X,Y)\le |Y|^{\varepsilon(j-1)}
 \exp\big(\varepsilon(ak+bm+c\ell+(1+w)C-L)\big).$$

For arbitrary weights multiply the right side by the two total masses
raised to $s$ and $h$. Require $b\ge0$ and a global bound $(a,c)$ on $Y$,
which can come from interpolating two members of the family.

[Game.lean](Game.lean) inducts on $k+m+|Y|$. If the estimate fails,
maximize $P$ on the two probability simplices. Write $W(U,V)=P(U,V)/P(X,Y)$
using the same maximizing weights. The entries may be signed. Varying
the weights on just one subset and differentiating at the maximum gives
the exact marginals $W(U,Y)=\mu(U)$ and $W(X,V)=\nu(V)$
in [Optimum.lean](Optimum.lean).

Applying the inductive estimate after deleting columns gives
$\nu(T)\le (|T|/|Y|)^{(j-1)/j}$. In particular very heavy columns carry
little total mass. A positive row sends at least a fraction $d$ of the
$\nu_y^h$ weight to its red neighbours by the marginal identity.
[Columns.lean](Columns.lean) converts this to at least $p-\rho$ of the
original $\nu$ mass, uniformly as $\varepsilon$ tends to zero.
Also, by the global bound on $Y$, the ratio $|Y|^{1-h}/P(X,Y)$ is
arbitrarily small for large $C$. This controls a single pivot row.

### Raising the weight

At the first weight we permit every positive row as a pivot.
Suppose the weighted estimate holds at $w_0<w$ with costs $a_0,b_0,c$
and we have a density estimate $(r,u,v)$. Take

$$a\ge a_0+(w-w_0)u,\qquad b\ge b_0+(w-w_0)v.$$

In a failure at $w$, use the old bound on $S\subseteq X$ with the
*same* column weights and row weights $\mu_i^{s/(1-\varepsilon w_0)}$.
The row marginal and the power mean inequality give, for nonempty $S$,

$$\mu(S)^w\le e^{L-L_0}
 \left(\frac{|S|}{\exp(uk+vm+C)}\right)^{w-w_0},$$

where $L_0$ is the fixed saving in the old bound. Thus every set meeting
the density threshold $r$ has arbitrarily small row mass, by choosing
$L_0$ large enough before taking $C$ large.

For any $Q<1-r$, choose $0<\eta<1$ with $Q\le(1-\eta)(1-r)$ and make
this mass at most $\eta$. Suppose every positive row has blue mass less
than $Q$. Take a largest subset $S$ of the positive rows meeting the
threshold $r$, allowing the empty set. At least $1-\eta$ of the mass is
outside $S$. Averaging blue degrees into $S$ over that mass gives a new
positive row with at most $(1-r)|S|$ blue neighbours in $S$. Adding it
preserves the density inequality, a contradiction. This step uses symmetry
of the graph. See [Concentration.lean](Concentration.lean) and
[Graph.lean](Graph.lean).

### The two choices

Take an available pivot. Write $R,B$ for its red and blue neighbours in
$X$, $V$ for its red neighbours in $Y$, $q=\mu(B)\ge Q$, and
$t=\nu(V)\ge p-\rho$. Passing to $(R,V)$ reduces $k$ by one. Passing
to $(B,Y)$ reduces $m$ by one. For the latter test multiply the column
weights on $V$ by $(1-z+z/t)^{1/h}$ and the others by $(1-z)^{1/h}$,
where $0<z<1$. Put

$$Z(t,z,h)=t(1-z+z/t)^{1/h}+(1-t)(1-z)^{1/h}.$$

[Moves.lean](Moves.lean) obtains

$$W(R,V)\le e^{-\varepsilon a}(1-q)^s t^h,$$

$$(1-z)q+(z/t)W(B,V)\le e^{-\varepsilon b}q^s Z(t,z,h)^h.$$

Multiply the first by $z$ and the second by $t$. The left sides sum to
$t(z+(1-z)q)$ up to the negligible pivot row, by the column marginal.
For a contradiction it suffices to bound the sum on the right strictly
below this value with a uniform gap.

[Tradeoff.lean](Tradeoff.lean) takes upper tangents to the row powers at
$1-y,y$ for $0<y<1$, bounds the column cost using $t\ge p-\rho$, and
divides by $t$. At $\varepsilon=0$ the two sides agree. As $\rho$ tends
to zero the derivative of the upper bound at zero tends to

$$
\begin{aligned}
 F(q)={}&z(1-q)(-a-\log p-w\log(1-y))\\
       &+q(-b+D(p,z)-w\log y)+w(1-z)(y-q),\\
 D(p,z)={}&(p+(1-p)z)\log(1-z+z/p)+(1-p)(1-z)\log(1-z).
\end{aligned}
$$

The majorant is affine in $q$ even before taking the derivative.
Thus $F(Q)<0$ and $F(1)<0$ suffice. Continuity and then differentiation
at the two endpoints give the required uniform gap. The first weight
uses $Q=0$. Every later weight can use the cutoff proved above.

## Closing the terminal estimates

[Projection.lean](Projection.lean) sets $X=Y=S$ and $m=\ell$. Unit weights
give the density estimate $(p,a/(1+w),(b+c)/(1+w))$. The fixed saving
absorbs the density slack, and the missing diagonal costs at most $|S|$
in the unweighted sum.

[Closure.lean](Closure.lean) handles the global lines proved by the
one-colour argument. At high red density, interpolate the density estimate
with a global line, giving the density estimate a strictly positive share.
At low red density use a blue neighbourhood of size greater than
$(1-p)|S|$ when $e^{-B}<1-p$. The old global bound on that neighbourhood
uses blue order $\ell-1$.

Once the two-colour bounds also improve, finiteness gives a common
decrement and a common lower threshold for $C$.
For any host start at a trivially large constant and iterate down to a
uniform constant. This discharges the assumptions on the entire family.

## Two simultaneous neighbourhoods

The main induction uses terminal estimates on $Y$ and $Z$ from the
family above. The sets $X,Y,Z$ may overlap. The forbidden cliques are

| Vertex set | Colour | Order |
| --- | --- | --- |
| $X\cup Y$ | red | $k$ |
| $X\cup Z$ | blue | $m$ |
| $Y$ | blue | $\ell$ |
| $Z$ | red | $n$ |

At a pivot in $X$, a red step takes red neighbours in both $X,Y$, leaves
$Z$ alone and decreases $k$. A blue step takes blue neighbours in both
$X,Z$, leaves $Y$ alone and decreases $m$. See [Descent.lean](Descent.lean).
The proof allows different parameters on the two sides. Write $A,B$ for
the red and blue indicators on $X\times Y,X\times Z$ respectively.

For the global estimates fix lower thresholds $p,q\ge 0.16$ with $p+q=0.9999999$.
Choose positive $\tau,\sigma$ and two global lines $(a,c),(b,c')$,
possibly interpolated. Put $u=\tau a$ and $z=\sigma b$.
These choices can vary by interval of degrees and by target line.

Take $\eta=10^{-6}$, $J=\tau+\eta$, $K=\sigma+\eta$ and a sufficiently large integer $H$. Set
$h=1-J/H$, $h'=1-K/H$. In our choices $J,K\le 5.63$. For probability weights $\nu,\omega$ on $Y,Z$
and thresholds $d=p+\delta$, $e=q+\gamma$, $0<\delta,\gamma\le 1$, write

$$
\begin{aligned}
 a_i &= \sum_{y\in Y}\nu_y^h(A_{iy}-d), &
 b_i &= \sum_{z\in Z}\omega_z^{h'}(B_{iz}-e),\\
 S &= \sum_{i\in X}(a_i)_+^H(b_i)_+^H .
\end{aligned}
$$

We prove

$$
 (\delta\gamma)^H S\le |Y|^\eta |Z|^\eta
 \exp\big(uk+zm+\tau(c\ell+C)+\sigma(c'n+C)+z-\log(10^{-5})\big).
$$

For arbitrary nonnegative weights multiply this bound by the two total
masses raised to $hH$ and $h'H$, respectively. The terminal estimates
$(u/\tau,c)$ applied to $Y$ and $(z/\sigma,c')$ in reverse colours to
$Z$ show that $|Y|^J|Z|^K$ is at most $10^{-5}e^{-z}$ times the
displayed bound. This pays for a single row, even after tilting its columns.

Induct on $k+m+|Y|+|Z|$. In a failure, maximize $(\delta\gamma)^H S$
over the two probability simplices and the two increments in $[0,1]$.
Both increments must be positive. Give the rows probabilities
$\mu_i=(a_i)_+^H(b_i)_+^H/S$. All formulas with row denominators
are used only on the support of $\mu$.

### Column tests and centering

Replace $\nu$ by $\nu f^{1/h}$ and $\omega$ by $\omega g^{1/h'}$ for
nonnegative functions $f,g$. Write
$D_i(f)=\sum_y \nu_y^h(A_{iy}-d)f_y/a_i$ and similarly $D'_i(g)$ for
the blue columns. Maximality yields

$$
 \mathbb E_\mu (D_i(f))_+^H (D'_i(g))_+^H
 \le (\mathbb E_\nu f^{1/h})^{hH}(\mathbb E_\omega g^{1/h'})^{h'H}.
$$

With $f$ supported on red neighbours of the pivot in $Y$, restricting
the expectation to red neighbours in $X$ gains a factor $e^{-u}$ on
the right, by induction. The expectation is taken without renormalizing.
The blue step is analogous. Restricting $f$ to a proper subset $T$ of
$Y$ also gives a deletion test with factor $(|T|/|Y|)^\eta$ and all
rows retained. See [Joint.lean](Joint.lean) and [Perturb.lean](Perturb.lean).

Applying the unrestricted test with $g=1$ and using the power mean
inequality, then differentiating at $f=1$, gives the marginal identity
$\mathbb E_\mu D_i(f)=\mathbb E_\nu f$. The deletion test with
$f=1_T$ then implies $\nu(T)\le (|T|/|Y|)^{\eta/J}$.

Put $M=\sum_y\nu_y^h$, $\xi_y=\nu_y^h/M$, $m_i=\mathbb E_\xi A_i>d$,
$t_i=\mathbb E_\nu A_i$, $r_i=m_i/(m_i-d)$.
For pivot $v$ and tilt $f=1+w(A_v/m_v-1)$,

$$
\begin{aligned}
 D_i(f)&=1+w T_{vi}/H, &
 T_{vi}&=R_{vi} r_i,\\
 R_{vi}&=\frac{H\,\mathrm{Cov}_\xi(A_v,A_i)}{m_v m_i}, &
 \Delta_v&=\frac{H(t_v-m_v)}{m_v}.
\end{aligned}
$$

Analogously write $U_{vi}=P_{vi}s_i$ for the blue response. Both $R,P$
are Gram matrices. It is important to control the difference between
the two column measures at scale $1/H$.

Use the additional test $f_*=M\nu^{1-h}$. Then
$\mathbb E_\xi f_*=1$, $\mathbb E_\nu f_*\ge1$ by Cauchy–Schwarz,
and $D_i(f_*)=1+r_i\Delta_i/H$. The deletion bound implies
$\mathbb E_\nu x^\alpha\le3$ and $\mathbb E_\nu x^{-\alpha}\le2$ for
$x=|Y|\nu$ and $\alpha=\eta/(2J)$. These moments give the uniform estimate

$$
 (\mathbb E_\nu f_*^{1/h})^{hH}\le
 \exp\big(15H(2(1-h)/\alpha)^2\big).
$$

The exponent tends to zero as $H$ grows. Indeed,
$\mathbb E_\nu f_*^2=(\mathbb E_\nu x^{h-1})^2\mathbb E_\nu x^{2(1-h)}$.
Bounding the logarithm with $\log t\le t-1$ cancels the first-order
terms in $1-h$. [Moments.lean](Moments.lean) proves this with explicit
inequalities. Write $E_H(t)=(1+t/H)_+^H$. We have
$\mathbb E_\mu r_i\Delta_i\ge0$, so $E_H(t)\ge 1+t$ for all $t$ and
$E_H(t)\ge(1+t/2)^2$ for $t\ge0$ force the mean absolute value of
$\Delta_i$ to be small. See [Correlation.lean](Correlation.lean)
and [Average.lean](Average.lean).

### Why the row factors are nearly constant

Changing $\delta$ to $(1+t)\delta$ is allowed for $|t|\le1/8$.
Indeed a positive row forces $p+\delta<1$ and we have $p\ge0.16$.
By [Threshold.lean](Threshold.lean), maximality gives

$$
 \mathbb E_\mu\big((1+t)(1-t y_i)\big)_+^H\le1,
 \qquad y_i=\frac{\delta}{m_i-d}.
$$

If $|y_i-1|>10^{-9}$, one of $t=\pm10^{-10}$ gives a base of at
least $1+10^{-20}$. For $H\ge10^{36}$ the resulting power is at
least $10^{16}$. Hence very little mass is exceptional. In particular
$r_i=1+(d/\delta)y_i$ is close to the common factor $r=1+d/\delta$.
Applying this on both sides, together with the preceding centering
estimate, gives a set $F$ of active rows of mass at least $1-10^{-10}$
with both centering errors at most $10^{-6}$ and

$$ |r_i-r|\le 10^{-9}r,\qquad |s_i-s|\le 10^{-9}s,\qquad s=1+e/\gamma. $$

### Combining the two clique moves

Use a full tilt $w=1$ in the colour of the clique move and a partial
tilt in the other colour. Let $\phi$ be the red partial tilt on a blue
move, and $\theta$ the blue partial tilt on a red move. Use a multiplier
$\lambda$ on the blue move. Each degree interval uses a row of this table.

| $\phi$ | $\theta$ | $\lambda$ | Price limit $L_0$ |
| --- | --- | --- | --- |
| 0.28 | 0.28 | 1 | 0.82014314850 |
| 0.21955234 | 0.272047 | 1.36926654 | 0.896 |

For unequal clique orders the two moves can have very different costs.
Giving the cheaper move a larger multiplier permits a larger limit on
the weighted sum. This is useful because a terminal estimate for
unbalanced orders enters even the proof for equal orders.

The full tilt is supported on neighbours of the appropriate colour.
[TiltCosts.lean](TiltCosts.lean) bounds the logarithmic costs by

$$
 L(p,J)=-J\log p+10^{-6},\qquad D_*(p,J,w)=J D(p,w)+2\cdot10^{-6}.
$$

For $w=-0.19$ nonnegativity follows from $p\ge0.16$ and the cost is
at most $J\log(1.19)+10^{-6}$. The blue tests use $q,K$.
The endpoint checks in [FinalPrices.lean](FinalPrices.lean) ensure

$$
 e^{-u+L(p,J)+D_*(q,K,\theta)}+\lambda e^{-z+L(q,K)+D_*(p,J,\phi)}\le L_0 .
$$

Fix $v\in F$. On a red edge put $(t,u')=(T_{vi},U_{vi})$ and
$(\alpha,r_0)=(\theta,1)$. Otherwise, including on the diagonal, use
$(t,u')=(U_{vi},T_{vi})$ and $(\alpha,r_0)=(\phi,\lambda)$.
Set $B_H(a,b)=E_H(a) E_H(b)$. The total of $\mu_i r_0 B_H(t,\alpha u')$
for $i\in F$ is at most $L_0+10^{-5}$. Indeed the single row $i=v$ costs
at most $10^{-5}$ times the weighted blue price, by the terminal bound.
Three unrestricted tests each give an upper bound of $10^5$ on the sum
with weights $\mu_i$ of $B_H$ with arguments $(T,-0.19U)$, $(-0.19T,U)$
and $(-0.19T,-0.19U)$ respectively, without swapping according to colour.

### A positive semidefinite bound

Let $x,y$ denote $R_{vi}r,P_{vi}s$ in the same order as $t,u'$.
Thus $|t-x|\le10^{-9}|x|$ and $|u'-y|\le10^{-9}|y|$.
For red edges the following table specifies the coefficients of
$C_0+A_0x+A_1y+K_0(x+y)xy$ where $K_0(s)=B_0(1+ws)^{16}+D_0$.

| $\lambda$ | $C_0$ | $A_0$ | $A_1$ | $B_0$ | $w$ | $D_0$ |
| --- | --- | --- | --- | --- | --- | --- |
| 1 | 0.820173149 | 0.463936364 | 0.463936364 | 0.493534787 | 0.010245403 | 0 |
| 1.36926654 | 0.896035 | 0.582216 | 0.403636 | 0.487749 | 0.009215 | 0.00052 |

On blue edges and on the diagonal swap $A_0,A_1$. This exactly cancels
the swap in $x,y$, giving **one polynomial in the two Gram entries**
on all pairs. The pointwise inequality in [Response.lean](Response.lean) is

$$
\begin{aligned}
 C_0+A_0x+A_1y+K_0(x+y)xy
 &\le r_0 B_H(t,\alpha u')+10^{-11}\big(B_H(t,-0.19u')+B_H(-0.19t,u')\big)\\
 &\qquad +10^{-11} B_H(-0.19t,-0.19u').
\end{aligned}
$$

Here is one way to find the coefficients, separate from their verification.
Ignore the small error terms and look on the two coordinate axes for
straight lines below both $e^{x+\theta y}$ and $\lambda e^{y+\phi x}$.
For the first row the lines have the same slope $e^l$. The tangencies
have a common intercept when $l=1+\log(\theta)/(1-\theta)$. The
intercept is $e^l(1-l)$.

For the second row, place the negative contacts at $(-a,0)$ and $(0,-b)$.
Tangency to the first exponential at the former and to the second at the
latter gives slopes $e^{-a},\lambda e^{-b}$ and requires
$C=e^{-a}(1+a)=\lambda e^{-b}(1+b)$. For $t>0$ let $h(t)\in(0,1)$ satisfy
$e^{h(t)}(1-h(t))=e^{-t}(1+t)$. The two positive contacts, with the
opposite exponentials, give

$$
 \phi=e^{-a-h(b)}/\lambda,\qquad \theta=\lambda e^{-b-h(a)} .
$$

Taking $a=0.54$ and $b=1.22$ gives the unequal tilts and multiplier in the
table up to rounding. These four contacts give an ideal intercept near
$0.89743$. We allow a little loss in the intercept and adjust both slopes
to make the inequality hold away from the axes too.

The term involving $xy$ vanishes on the axes. Varying its coefficient
with $x+y$ helps fit the transverse derivatives near the contacts.
A positive multiple of an even power of $1+w(x+y)$ with $w>0$ has
nonnegative coefficients and stays nonnegative on the whole real axis.
For fixed $w$, each point in the plane gives two linear constraints on
$C_0,A_0,A_1,B_0,D_0$. One can propose coefficients by linear programming,
adding points of small slack as needed.

For the proof on $[-1024,1024]^2$ we bound the right side from below by

$$
 \rho\left(r_0 e^{x+\alpha y}+10^{-11}e^{-0.19(x+y)}\right),\qquad
 \rho=0.99999 .
$$

[Enclosure.lean](Enclosure.lean) subdivides just the sum coordinate
$s=x+y$. On each interval $[a,b]$ enclose $k_0=K_0(s)$ between the
maximum of the endpoint values and a lower bound, $K_0(a)$ if
$1+wa\ge0$ and $D_0$ otherwise. For a chosen tangent point
$t_0$, take rational lower bounds $0\le c_0\le\rho r_0 e^{t_0}$ and
$y_0\le\rho\,10^{-11}e^{-0.19b}$. With $d_0=x-y$, the tangent bound
$c_0(1-t_0+x+\alpha y)$ leaves a quadratic to check,

$$
\begin{aligned}
 W+\frac{V}2d_0+\frac{k_0}4 d_0^2&\ge0,\quad V=c_0(1-\alpha)-(A_0-A_1),\\
 W&=c_0\left(1-t_0+\frac{1+\alpha}2s\right)+y_0-C_0-\frac{A_0+A_1}2s-\frac{k_0}4s^2.
\end{aligned}
$$

At the four corners in $(s,k_0)$ the certificate checks
$W\ge0$ and $4k_0W\ge V^2$.
These imply the inequality for every $d_0$, including when $k_0=0$.
The quadratic is affine in $k_0$ and concave in $s$ for fixed $k_0$,
so the entire interval follows. Outside the square, with
$M=\max(|x|,|y|)$, one of the four responses has two nonnegative
arguments, one at least $0.18 M$. Its contribution is at least
$10^{-11}10^{13} M^{18}$, whereas the polynomial is at most $5M^{18}$.

Sum the inequality on $F\times F$ with weights $\mu_v\mu_i$.
After removing the constant, every monomial of the common polynomial
has nonnegative mean by the Schur product theorem.
[Kernels.lean](Kernels.lean) gives the Gram argument directly. Divide
both sides by $\sum_{v\in F}\mu_v>0$. The left side is at least
$C_0(1-10^{-10})$. The right side is at most
$L_0+10^{-5}+3\cdot10^{-6}$. This contradicts $C_0\ge L_0+2\cdot10^{-5}$.

### Returning to ordinary degrees

In [TwinProjection.lean](TwinProjection.lean) take $Y=Z$ equal to the
entire induced set of order $N$ and use uniform column probabilities.
Suppose at least $\varepsilon N$ rows have red and blue degrees at least
$vN,wN$ respectively, with $p<v$ and $q<w$. Choose positive increments
so $d<v$ and $e<w$. Use these rows as $X$.
Then $S\ge\varepsilon N^{1+J+K}((v-d)(w-e))^H$. The bound for $S$
gives $\log N\le U_1 k+V_1 m+C-L$ for any fixed $L$ and all
sufficiently large $C$, provided

$$u+\sigma c'\le (1+\tau+\sigma)U_1,\qquad
 z+\tau c\le (1+\tau+\sigma)V_1.$$

[Symmetry.lean](Symmetry.lean) uses convexity of $D(p,\theta)$ and
$-\log p$ to check the weighted sum of move prices just at the two endpoints
of each interval. For endpoints $(p,q),(r,s)$ with $p<r$ and the same
sum $0.9999999$, use a finite subdivision of mesh at most $10^{-8}$.
This proves the bound whenever $v=p+10^{-8}$ and $w=s+10^{-8}$.
At each split one child retains at least half the rows. The strict
overlap absorbs the missing diagonal for large $N$.

The bound can now be interpolated with any global line to reach the
target $(A,B)$, provided the degree estimate receives a positive share.
Indeed, one can start with an arbitrarily large fixed saving $L$.
[Intervals.lean](Intervals.lean) checks these interpolations and joins
consecutive intervals. For the resulting outside cutoffs $v,w$, check
$e^{-A}<1-w$ and $e^{-B}<1-v$. A neighbourhood step and induction
on $k+m$ then force all degrees into the covered range in any counterexample.
See [Bands.lean](Bands.lean).

All these global lines improve on every host satisfying the proposed
bounds. They participate in the common decrease of $C$ alongside the
one-colour estimates. In particular we may use the diagonal pair
inside their proofs, with no numerical assumption about Ramsey numbers.
The diagonal estimate gives
$\log |S|\le 2Uk+C$ for an absolute $C$. Since
$2U=1.136216<\log(623/200)$, for large $k$ even $|S|+1$ is less
than $(623/200)^k$.

### Finding the global lines

Here is a search method for the two-colour part of the certificate.
Given the current list of estimates, take the lower convex hull of all
coefficient pairs in both orientations. For each trial $a$ take the least
$c$ supported by the hull, using interpolation between adjacent vertices.
Do the same for $b,c'$. To reach the next line $(A,B)$ after $(A',B')$,
with $A>A'$ and $B<B'$, set $x=(B'-B)/(A-A')$. Search for a projection
onto $(U_1,V_1)=(A+t/x,B-t)$ with $t\ge0$. This choice ensures that
$(A,B)$ lies between the projection and $(A',B')$.

For given $a,b,t$, imposing equality in the two projection inequalities
leaves a linear system

$$
 \begin{pmatrix}a-U_1 & c'-U_1 \\ c-V_1 & b-V_1\end{pmatrix}
 \begin{pmatrix}\tau\\ \sigma\end{pmatrix}
 =\begin{pmatrix}U_1\\ V_1\end{pmatrix}.
$$

Keep positive solutions and minimize the larger of the two endpoint
prices, divided by the price limit, over $a,b,t$ and the two choices
of tilts. This lets one find the next right endpoint by bisection.
The outside cutoffs require covering slightly more than
$[1-e^{-B},e^{-A}]$. To find a suitable family, vary $A$ at each $B$
and repeat with the new hull. Neither optimality nor convergence of this
search is needed. The final list is a self-contained witness.

For the one-colour part, a useful starting point for the search at
$Q=0$ comes from setting $F(0)=F(1)=0$ and making $F(y)$ stationary
in $z$ with $a,b,w,y$ held fixed. This gives

$$
\begin{aligned}
 w&=\frac{z\,\partial_z D(p,z)}{(1-y)(1-z)},\\
 a&=-\log p-w\log(1-y)+w y(1-z)/z,\\
 b&=D(p,z)-w\log y-w(1-y)(1-z).
\end{aligned}
$$

With $c$ read from the hull at $a$, vary $y,z$ to minimize
$(ax+b+c)/(1+w)$ at a trial ratio $x$ of clique orders.
For each subsequent increase of weight, try $y=Q$ with $Q$ just below
one minus the density threshold of the row being cited. Vary the
increase while maintaining both endpoint tests. For example, an interior
minimum of $F(Q)$ in $z$ satisfies
$\partial_z D(p,z)=(1-Q)(a+\log p+w\log(1-Q))/Q$.
The actual witnesses leave strict slack in both tests.

For the exponential comparison, a useful tangent parameter at the
midpoint $s$ of a proposed interval comes from minimizing the difference
between exponential and polynomial in $d_0=x-y$. For $k_0=K_0(s)>0$,
solve the increasing equation

$$
 k_0 d_0+\rho r_0(1-\alpha)
 \exp\left(\frac{(1+\alpha)s+(1-\alpha)d_0}{2}\right)=A_0-A_1 .
$$

Use the exponent as a trial $t_0$ and adjust the interval width until
the four corner tests succeed. On the far negative tail the term
$10^{-11}e^{-0.19s}$ alone suffices on suitable intervals.

## Checking the certificate

Run the following commands at the repository root.

```sh
lake build TruthMines.Results.DiagonalRamsey.Certificate
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/Results/DiagonalRamsey/*.lean
```

[Checker.lean](Checker.lean) proves the rules used by [Witnesses.lean](Witnesses.lean).
The 39 one-colour lines use 156 local density claims and 390 tests of the tradeoff.
Global references have the colour orientation in the low bit.
Each local block lists its conclusion followed by its dependencies in
reverse order. The first term uses a global interpolation as its anchor.
Each jump cites a later row of the block, so local dependencies are acyclic.
Only the global lines use the simultaneous argument.

[Rates.lean](Rates.lean) checks the strict endpoint tests in integer
arithmetic. Each term contains $w,a,b,y,z$ and five one-sided logarithm
bounds in that order. The bounds are upper estimates for $-\log p$,
$-\log y$, $-\log(1-y)$, $\log(1-z+z/p)$ and a lower estimate for
$-\log(1-z)$. The scale is $10^{11}$. [Fixed.lean](Fixed.lean) checks
each exponential comparison by starting with the tangent at zero on an
argument divided by $16^{11}$, then raising to the sixteenth power eleven
times, rounding down. All witness checks use Lean kernel reduction.
The 27 two-colour lines use 96 intervals. Each segment supplies the right
endpoint, one of the two sets of tilt and price parameters (including
bounds for $-\log(1-\theta)$ and $-\log(1-\phi)$),
the two column parameters $\tau,\sigma$, the costs $a,b$, the two
terminal interpolations, the projected slopes, a global reference and
a mixing fraction, and the two endpoint tests. The last tests contain
the logarithm and exponential bounds used to check the move prices.

[Grids.lean](Grids.lean) gives 231 intervals for the equal weights and
141 and 347 intervals for the two orientations with unequal weights.
Each pair contains a right endpoint and a tangent parameter, both in units
of $10^{-5}$. [Certificate.lean](Certificate.lean) checks that the intervals
cover $[-2048,2048]$ and that all four corner tests succeed on each.
No numerical optimizer or external data file is required.

### Independent replay

After the build, the Lean toolchain also provides the following checks.
The first replays the modules. The second exports just the final theorem
and its dependencies for Nanoda to type-check independently. It prints
the statement and the definition of `EventualUpper` and rejects any
axiom outside the three listed below.

```sh
lake env leanchecker-paranoid -v TruthMines.Results.DiagonalRamsey
lake env leanexport TruthMines.Results.DiagonalRamsey.Certificate -- \
  TruthMines.Results.DiagonalRamsey.diagonal_ramsey > .lake/ramsey.export
cat > .lake/ramsey.json <<'JSON'
{
  "export_file_path": ".lake/ramsey.export",
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "pp_declars": ["TruthMines.Results.DiagonalRamsey.diagonal_ramsey",
                 "TruthMines.Results.DiagonalRamsey.EventualUpper"],
  "pp_to_stdout": true,
  "print_success_message": true
}
JSON
lake env nanoda_bin .lake/ramsey.json
```
