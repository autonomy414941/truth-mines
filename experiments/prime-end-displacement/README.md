# Hyperbolic displacement at a prime end and the plane fixed-point problem

Let a continuous map carry the tail of one hyperbolic geodesic ray of a
simply connected domain back into the domain. How far can it move points
of the ray if it has no fixed point in the ray's cluster set? For a
nondecreasing bound $b$ on the displacement, the
sharp test is the divergence of

$$
                       \int^\infty \frac{dt}{b(t)^2}.
$$

Here $t$ is hyperbolic arclength. The map may fold the ray, move it to
another curve, or fail to preserve the rest of the domain. The converse
realizes each convergent bound on an invariant spiral domain.

## Reusable core & next barrier

Hyperbolic segments with disjoint unit neighborhoods and a uniform
positive physical separation of endpoints consume disjoint amounts of
conformal area, each at least a constant divided by one plus its length.
Packing these segments along one ray gives the integral test. A maximal
inequality also treats displacement that oscillates arbitrarily with depth.
For degree $-2$ branched covers, the three fixed prime ends in
Blokh and Oversteegen's alternative must **each** violate every
divergent displacement bound. We use this to prove fixed points for
covers with finite weighted distortion energy near a forward-invariant
nonseparating continuum. A distribution bound on the distortion also
suffices and allows infinite energy.

The spiral homeomorphism rotates the entire principal circle through a
half-turn. Its displacement obeys the prescribed convergent bound, and
it has a fixed point elsewhere in the continuum. For general continuous
self-maps the open question is how to control the displacement at an end of a minimal
counterexample, or supply such a comparison when the map takes exterior
points across the continuum.

## The sharp ray theorem

Let $U$ be the sphere minus a nondegenerate nonseparating plane
continuum. Use its Poincaré metric $d_U$ of curvature $-1$.
Let $\gamma$ be a unit-speed geodesic ray and $P$ its cluster set at
infinite time (the principal set of its prime end). Let
$F:\gamma([T,\infty))\cup P\to\widehat{\mathbb C}$ be continuous in the
subspace topology, with tail images in
$U$. Distances in the sphere outside the hyperbolic metric can be
taken chordally. The identification of the principal set with the radial
cluster set is classical. [Pommerenke, Sections 2.4–2.5](https://doi.org/10.1007/978-3-662-02770-7)

A *gauge* is a nondecreasing function $b:[1,\infty)\to[1,\infty)$.
Call it *regular* if $b(2t)\le D b(t)$ for some constant $D$ and
$b(t)=o(t)$.

**Theorem 1.** The following are equivalent for a gauge $b$.

1. $\int_1^\infty b(t)^{-2}\,dt=\infty$.
2. Whenever $d_U(\gamma(t),F\gamma(t))=O(b(t))$ in the setting
   above, $P$ contains a fixed point of $F$.

When the integral converges, there are a nonseparating plane continuum
and a sphere homeomorphism preserving it, its complementary domain and
a prime end, with displacement $O(b(t))$ along the ray. For a regular
gauge the displacement can be made comparable to $b(t)$ on the ray tail. Its action on the principal set is conjugate to a half-turn of a circle.
The homeomorphism can be chosen to fix infinity.

For large $t$, the bound $b(t)=\sqrt{t\log t}$ forces a fixed point, while
$b(t)=\sqrt t(\log t)^{1/2+\epsilon}$, for each $\epsilon>0$,
allows a fixed-point-free principal set. A single such example also
makes $\int^\infty (1+L(t))^{-p}\,dt$ diverge for every $p<2$, so the
exponent in (2) is sharp. For bounded displacement,
**every** point of $P$ is fixed.

### Area consumed by one displacement

Work in a disk uniformization $\phi:\mathbb D\to U$. On a fixed
collar of the unit circle its values are bounded in the plane. Indeed
the preimage of a sufficiently small spherical neighborhood of infinity
is relatively compact in the disk, since infinity lies in $U$.
Consequently the image area of the collar is finite by univalence.

For a hyperbolic geodesic segment $J=[z,w]$ of length $L$ whose
unit neighborhood $N_1(J)$ lies in the collar, we have an absolute
constant $C$ with

$$
 |\phi(z)-\phi(w)|^2 \le C(1+L)\operatorname{area}\phi(N_1(J)).
 \tag{1}
$$

Split the segment into at most $2L+1$ subsegments of length at most
one half (round up if needed). For each, integrate the derivative
along the segment in a disk automorphism chart centered at its
midpoint. The mean value inequality for $|\phi'|^2$ on a fixed
larger chart disk bounds its squared image diameter by a constant
times the image area of the hyperbolic ball of radius one half there.
Use equal subsegment lengths, at least one quarter if $L\ge1/2$.
The balls have bounded overlap because their centers are spaced along
one geodesic. Cauchy–Schwarz gives (1). This local length–area estimate
is a standard conformal-mapping ingredient. [Beardon and Carne](https://arxiv.org/pdf/0711.0219)

### Packing for a regular gauge

If $P$ has no fixed point, compactness and continuity give a common
positive lower bound on the physical displacement along the tail.
For a regular gauge an elementary packing argument suffices.
For $M=2^j$ set $B=2+C_0b(2M)$, with $C_0\ge1$ large enough to
bound the displacement on $[M,2M]$. Choose centers between $M+B$
and $2M-B$, spaced $3B$ apart. Since $B=o(M)$, their number is
at least $cM/B$ for large $j$. Each unit tube for (1) is contained
in the ball of radius $B$ centered on the ray at that time. The
balls have disjoint interiors, within and across the dyadic blocks,
by the reverse triangle inequality for distance from the ray origin.
They eventually lie in the collar. Equation (1) charges at least
$c'/B$ in area per center. Finite total area implies

$$
               \sum_{j\ \mathrm{large}}\frac{2^j}{b(2^{j+1})^2}<\infty .
$$

Comparison on dyadic intervals (or an index shift) gives convergence
of the integral. Along any sequence of times tending to infinity with bounded
displacement, the tubes have bounded length and escape every compact
set. Their image areas tend to zero, so (1) and continuity fix every
cluster point of that sequence.

### A necessary condition on the actual displacement

There is a stronger obstruction which needs no regularity of a gauge.
Write $L(t)=d_U(\gamma(t),F\gamma(t))$. If $P$ has no fixed point, then

$$
                   \int^\infty \frac{dt}{(1+L(t))^2}<\infty .
                   \tag{2}
$$

Thus a bound $L(t)\le b(t)$ on a measurable set of times $E$ already
forces a fixed point if $\int_E (1+b(t))^{-2}dt=\infty$. This one-sided
criterion allows arbitrary measurable $b$. For instance, displacement
$O(\sqrt t)$ suffices on any set $E$ with $\int_E dt/t=\infty$. The proof gives
the following estimate even when $P$ contains fixed points.

$$
 \int^\infty
 \frac{\operatorname{chord}(\gamma(t),F\gamma(t))^2}{(1+L(t))^2}\,dt
 <\infty ,
$$

where $\operatorname{chord}$ is spherical chordal distance.

To see this, take the ray origin as origin of hyperbolic radial depth
$\rho$ in the disk. For all sufficiently large integers $k$, let $a_k^2$
be the image area of the shell $|\rho-k|\le 2$, and put $a_k=0$ for
the remaining integers. The enlarged shells have bounded overlap
in the finite-area collar, so $a\in\ell^2(\mathbb Z)$.

Discard $L(t)\ge t/2$, which costs only $O(\int^\infty t^{-2}dt)$
in the chordal estimate. For the other times take the segment of length
$L(t)$ joining the two points in the uniformizing disk. Split it as
in (1). A piece with midpoint in $k\le\rho<k+1$ has image chord at
most $C a_k$ by the local estimate. Every shell contains only a bounded
number of midpoints. Indeed, on the complete geodesic parametrized
by signed distance $s$ from the foot of the origin, the hyperbolic
right-triangle formula is $\cosh\rho(s)=\cosh\rho(0)\cosh s$.
Thus $\rho(s)=\rho(0)+|s|+O(1)$ uniformly. The spacing of midpoints
gives the bound on both sides of the foot, also when the segment
consists of just one piece.

Put $n=\lfloor t\rfloor$ and $h=\lceil L(t)\rceil+2$. The segment
lies at depths between $t-L(t)$ and $t+L(t)$. Summing its chords
and dividing by $1+L(t)$ bounds the resulting ratio by a constant
times the centered discrete maximal function

$$
              Ma(n)=\sup_{j\ge 0}\frac{1}{2j+1}
                             \sum_{|k-n|\le j} a_k .
$$

Indeed the sum from the segment is at most a constant times the sum
on $[n-h,n+h]$, whose length is $O(1+L(t))$.

For any finite collection of indices with
$Ma(n)>\lambda$, choose witnessing intervals and select disjoint
ones greedily in decreasing order of length. Their triples cover the
collection. Each witness has average of $a\,1_{a>\lambda/2}$ greater
than $\lambda/2$. Hence $\#\{Ma>\lambda\}\le
(6/\lambda)\sum_{a_k>\lambda/2}a_k$. Integration against
$2\lambda\,d\lambda$ gives $\sum_n Ma(n)^2\le24\sum_k a_k^2$.
Integration over the unit intervals of $t$ proves the chordal
estimate. The positive lower bound on chordal displacement in the
fixed-point-free case yields (2), hence the divergent half of Theorem 1
for every nondecreasing gauge. In fact the bound by $CMa(n)$
is uniform in the part of each unit time interval where $L(t)<t/2$.
On the rest the normalized chord is $O(1/n)$. Consequently, in the
fixed-point-free case,

$$
       \sum_{n\ \mathrm{large}}
       \sup_{n\le t<n+1}\frac{1}{(1+L(t))^2}<\infty .
$$

Thus even one sample in each of any collection of distinct unit time
intervals forces a fixed point when its reciprocal-square sum diverges.

### A regular minorant for every convergent gauge

For a gauge with $\int_1^\infty b^{-2}<\infty$, set

$$
 g(t)=\inf_{1\le s\le t}\frac{t}{s}b(s),\qquad
 h(t)=\min\{g(t),t^{3/4}\}.
$$

Then $1\le h\le g\le b$. Both $g$ and $h$ are nondecreasing. When $t$
increases to $t'$, old candidates for $g$ increase and new ones are
at least $b(t)\ge g(t)$. Also $g(t)/t$ is nonincreasing, so $h(2t)\le
2h(t)$, and the power cap makes $h=o(t)$. For $2^j\le t<2^{j+1}$,
group the candidates for $s$ according to $2^k\le s<2^{k+1}$ to get

$$
 g(t)^{-2}\le 4\sum_{k=0}^j 4^{-(j-k)}b(2^k)^{-2}.
$$

Integrating over each block and summing the geometric series gives
$\int_1^\infty g^{-2}\le 8\sum_{k\ge0}2^k b(2^k)^{-2}<\infty$.
For $k\ge1$ each summand is at most twice the integral of $b^{-2}$
on the preceding dyadic block. Since $h^{-2}\le g^{-2}+t^{-3/2}$,
$h$ is a regular minorant with convergent integral. A construction
with displacement comparable to $h$ therefore obeys the original bound.

### Spiral realization for regular gauges

Now let $b$ be a regular gauge with convergent integral. Replace it
by its linear interpolation at dyadic points, still
denoted $b$. Doubling gives comparability with the original gauge,
and $0\le b'(t)=o(1)$ a.e. on the tail. Extend it positively as a
constant to the left of $1$. Use a new angular variable $u$ with
$u(1)=0,\ du/dt=1/b(t)$, and set $w(u)=1/b(t(u))$.
Sublinearity gives $u\to\infty$. The precise cost of a bounded spiral
is

$$
 \int_0^\infty w(u)\,du=\int_1^\infty \frac{dt}{b(t)^2}<\infty .
$$

Moreover $(\log w)'(u)=-b'(t(u))=o(1)$. Thus $w$ is uniformly
comparable at bounded angular separations, with ratios tending to one.

Let $R(v)=1+\int_v^\infty w(a)\,da$, strictly decreasing from
infinity to one. For $t>1,\ |y|<1$, define

$$
        Q(t,y)=R(u(t)+y)\exp(iu(t)).
$$

The half-strip maps injectively onto a spiral domain $V$. Equal angles
differ by $2\pi n$, and equal radii require equal $u+y$, which
forces $n=0$. The chart is quasiconformal up to a choice of
orientation. In orthonormal radial and tangential coordinates its
two columns are

$$
 (-w(u+y)w(u),\ R(u+y)w(u)),\qquad(-w(u+y),0).
$$

Both singular values are comparable to $w(u)$ by the determinant
and norm bounds, also on the bounded initial part.

Choose a smooth increasing diffeomorphism $h:\mathbb R\to\mathbb R$
equal to the identity for $v\le 3$ and to $v+\pi$ for $v$ large,
with derivative bounded above and away from zero. For $r=R(v)>1$
define a sphere homeomorphism by

$$
 H(re^{i\theta})=R(h(v))\exp(i(\theta+h(v)-v)).
$$

Set $H(z)=-z$ on the closed unit disk and fix infinity. These formulas
agree continuously at radius one, also for the inverse. In the strip
the angular coordinate becomes $u'=h(u+y)-y$ and $y$ stays fixed.
For each $y$ this reparametrizes the entire half-line and fixes its
initial part. Hence $V$ is invariant in both directions. On the
tail the strip map is $(t,y)\mapsto(T(t),y)$, with
$u(T(t))=u(t)+\pi$. Integration gives

$$
 T(t)-t\asymp b(t),\qquad
 T'(t)=b(T(t))/b(t)\longrightarrow1 .
$$

On the bounded transition strip the map and its inverse have bounded
derivatives a.e., so this is a quasiconformal self-homeomorphism of
the half-strip.

The central half-line is a hyperbolic geodesic by reflection symmetry,
and on its tail hyperbolic arclength is comparable to ordinary length
(the boundary distance there is one). A quasiconformal bijection of
hyperbolic disks is a quasi-isometry. The image of the central ray
under $Q$ therefore has bounded hyperbolic Hausdorff distance from a
geodesic ray in $V$, by stability of quasi-geodesics. Matched points
have parameters $t\asymp s$, where $s$ is geodesic arclength.
[Gehring–Osgood, Theorem 3](https://doi.org/10.1007/BF02798768) ·
[Gouëzel–Shchur, Theorem 1.1](https://arxiv.org/abs/1810.04579)

The central displacement in $V$ is comparable to $b(t)$ by applying
the quasi-isometry bounds to the two central points. Since $H|_V$
is also a quasi-isometry, moving to matched geodesic points changes
this displacement by at most a constant. Monotonicity and convergence of the integral give $b(t)\to\infty$,
and doubling gives $b(t)\asymp b(s)$. The end is fixed. Matched points
have physical distance tending to zero by (1), applied now in the
bounded domain $V$. The cluster set of the central curve, and thus
of the geodesic, is the entire unit circle. The center of that circle
is a fixed point of the map on the complementary continuum.

Finally move a point in the fixed initial part of $V$ to infinity
by a Möbius transformation. The sphere complement of the resulting
simply connected domain is a nondegenerate nonseparating plane
continuum. Conjugacy preserves the hyperbolic estimates and the action
on the principal set. This proves the convergent half of Theorem 1.

## Degree minus two and weighted distortion

**Theorem 2.** Let $Y$ be a nonseparating plane continuum, and let
$f$ be a proper topological branched covering of the plane of degree $-2$
with $f(Y)\subset Y$. Suppose it is orientation-reversing
quasiregular on a bounded neighborhood $N$ of $Y$, with maximal
infinitesimal dilatation $K_f(z)$, the ratio of its larger to smaller
singular value at regular differentiability points. Suppose $K_f=1$ a.e. on $Y$
and

$$
           \int_{N\setminus Y}\frac{(K_f(z)-1)^2}
                         {\operatorname{dist}(z,Y)^2}\,dA(z)<\infty .
 \tag{3}
$$

Then $f$ has a fixed point in $Y$. In particular it suffices that
$K_f(z)-1\le C\operatorname{dist}(z,Y)$ a.e. near $Y$. Being
antiholomorphic near $Y$ suffices, without a regularity condition
elsewhere. In that special case reflection gives a local anticonformal
diffeomorphism at the fixed end and hence bounded displacement. The
antiquadratic polynomial case also follows from classical Julia-set
arguments described in the [source comparison](sources-and-audit.md).

### From a physical energy bound to hyperbolic displacement

We record the local estimate used in the proof. In a conformal
upper-half-plane coordinate at a fixed boundary point $0$, let $g$
be a local quasiconformal homeomorphism of closed half-neighborhoods
fixing $0$ and preserving the real boundary. Either orientation is
allowed. Reflect across the real line. If, in a small disk $B_R$,

$$
              \int_{B_R}\frac{(K_g(w)-1)^2}{|w|^2}\,dA(w)<\infty ,
 \tag{4}
$$

then $d_{\mathbb H}(ir,g(ir))=O(1+\sqrt{\log(R/r)})$.

Choose a smaller fixed outer radius $R$ so the reflected map is
quasisymmetric on a neighborhood of the closed disk. This change
adds a constant to the logarithmic depth. Write $A(r,R)$ for the
round annulus. With modulus normalized to $\log(R/r)$, the image
modulus $m'$ satisfies

$$
 |m'-\log(R/r)|\le \frac1{2\pi}\int_{A(r,R)}
                    (K_g(w)-1)|w|^{-2}\,dA(w).
 \tag{5}
$$

For the upper bound, use the curves separating the boundary circles.
Their 2-modulus is $m'/(2\pi)$ in the image, and
$1/(2\pi|w|)$ is admissible before mapping. The quasiconformal
modulus inequality gives the upper bound. For joining curves their
image 2-modulus is $2\pi/m'$. Use $1/(|w|\log(R/r))$ to get
$m'\ge m^2/(m+E)\ge m-E$, where $m=\log(R/r)$ and $E$ is the
right side of (5). Cauchy–Schwarz bounds $E=O(\sqrt m)$ under (4).

Local quasisymmetry on a smaller fixed disk keeps the maximum and
minimum of $|g|$ on the radius-$r$ circle within a bounded factor.
Squeezing its image annulus between concentric annuli then gives
$m'=\log(1/|g(ir)|)+O(1)$ with the outer radius fixed. Furthermore
$\operatorname{Im}g(ir)\asymp |g(ir)|$. To see the lower bound,
compare $ir$ with the preimage on the real line of the nearest real
point to $g(ir)$. This preimage is at least $r$ away from $ir$,
whereas $0$ is exactly $r$ away. Quasisymmetry gives the bound.
The hyperbolic path from $ir$ vertically to $i|g(ir)|$ and then
to $g(ir)$ now gives the claimed estimate.

### Applying the degree-two alternative

Assume $f$ has no fixed point in $Y$. Blokh and Oversteegen give a
fully invariant, indecomposable continuum $X\subset Y$. In the
complementary domain of its filled hull $T(X)$ the map induces a
covering of the prime-end circle of degree $-2$ with three fixed
ends, each having principal set $X$. Since $Y$ is full, $T(X)
\subset Y$. Blokh and Oversteegen explicitly establish
continuous extension of the uniformized map to the prime-end circle in
the concluding argument of Section 5. By Lemma 3.1(3), $T(X)$ is
a pullback of itself. Every pullback of $T(X)$ maps onto it and
hence meets $f^{-1}(X)=X$. Since $X$ is connected, there is only
one pullback. Lemma 3.1(2) then puts the unique finite critical value
and its preimage in $T(X)$. The exterior map is unbranched in a collar.
[Blokh–Oversteegen, Lemma 3.1 and Theorem 5.2](https://arxiv.org/pdf/0904.2944)

Choose a global conformal bijection $\psi:\mathbb H\to
\widehat{\mathbb C}\setminus T(X)$ so that one fixed end corresponds
to $0$. Take its vertical ray $ir$ towards $0$ and write
$g=\psi^{-1}f\psi$ near the end. Shrink the half-disk at $0$ so that its
physical image lies in $N$. This is possible because the impression,
which contains all cluster values there, lies in the boundary of $T(X)$.
The map $g$ is quasiregular in the open half-disk and continuous up
to the real line. Continuity at $0$ makes its image bounded after further
shrinking. Reflection sends the two sides into distinct sides and
preserves the orientation-reversing sign on both. The reflection is locally
quasiregular because its Dirichlet integral on either side is finite by
bounded multiplicity, bounded image and bounded distortion. Matching
continuous traces glue the two Sobolev maps across the diameter.
The reflected map is locally one-to-one at the end. Indeed its only
preimages of the real line locally are on the diameter, where it is a
local homeomorphism. A branch of order $k>1$ has $2k$ incident half-arcs
over a line through its value by the branched-power local model.
Thus the reflected map is quasiconformal there.

For $z=\psi(w)$ in this half-disk, put $A=T(X)$ and choose $a\in A$
with $|z-a|\ge\operatorname{diam}(A)/2$, using the endpoints of a
diameter. The diameter is positive because a fully invariant singleton
would be fixed. The map $p=1/(\psi-a)$ is univalent and holomorphic on the
entire half-plane, including at the pole of $\psi$.
For finite boundary points of its image the inversion formula yields

$$
 \frac{\operatorname{dist}(z,A)}{|z-a|\operatorname{diam}(A)}
 \ \le\ \operatorname{dist}(p(w),\partial p(\mathbb H))
 \ \le\ 2\operatorname{Im}(w)|p'(w)|.
$$

The second inequality follows from monotonicity of conformal radius
applied to the largest Euclidean disk centered at $p(w)$ in the
image. Consequently $\operatorname{dist}(z,A)\le
4\operatorname{Im}(w)|\psi'(w)|$.
Since $\operatorname{dist}(z,Y)\le\operatorname{dist}(z,T(X))$
and $\operatorname{Im}(w)\le |w|$, change of variables transfers (3)
to (4) on the upper half-disk. Conformal invariance of dilatation gives
$K_g=K_f\circ\psi$ a.e., so the part mapping into $Y$ contributes zero. Reflection doubles the
bound. The local estimate now gives $O(1+\sqrt t)$ displacement
at hyperbolic depth $t$. The integral in Theorem 1 diverges for
this gauge, yielding a fixed point in $X$, a contradiction.

### A distribution bound allowing infinite energy

Theorem 2 also holds if (3) is replaced by the following bound for all
sufficiently small $\lambda>0$. On $N\setminus Y$ let
$d\nu=dA/\operatorname{dist}(z,Y)^2$, and set $q=K_f-1$. Require

$$
        \nu\{q>\lambda\}\le C\lambda^{-2}\log(e/\lambda).
        \tag{6}
$$

Keep $K_f=1$ a.e. on $Y$. This includes weak $L^2(\nu)$ excess distortion,
and Chebyshev's inequality gives (6) under (3).

Indeed, the upper half of the annulus $A(r,R)$ has logarithmic area
$\pi m$, with $m=\log(R/r)$. The change-of-variables inequality above
shows that, off $Y$, the pushforward of its measure $|w|^{-2}dA(w)$
is bounded by $16\nu$. The contribution on $Y$ vanishes. More generally,
define the nondecreasing function

$$
 B(m)=1+\int_0^{\|q\|_\infty}\min\{m,\nu\{q>\lambda\}\}\,d\lambda .
$$

Integrating the measures of the level sets and using (5) gives
$L(t)=O(B(t))$, since $t=m+O(1)$ along a vertical ray and
$B(2m)\le 2B(m)$. Thus $\int^\infty dm/B(m)^2=\infty$ is itself a
sufficient condition expressed entirely in physical coordinates.
Under (6) the integral of $K_g-1$ against logarithmic area is bounded,
up to fixed constants, by

$$
  m\delta + \int_\delta^{\lambda_0}
       \lambda^{-2}\log(e/\lambda)\,d\lambda + O(1)
   =O\!\left(m\delta+\delta^{-1}\log(e/\delta)+1\right).
$$

Here $\lambda_0<1$ is fixed in the range of (6). The larger levels
cost $O(1)$ since $K_f$ is essentially bounded, and reflection doubles
the estimate. Take $\delta=\sqrt{\log(2+m)/m}$ for large $m$.
Equation (5) and local quasisymmetry now bound the displacement by
$O(\sqrt{t\log(2+t)})$. The divergent side of Theorem 1 again
gives the fixed point.

To distinguish the distortion hypotheses, take $Y$ to be the closed
unit disk and $f(re^{i\theta})=\rho(r)e^{-2i\theta}$. Set $\rho=r^2$
inside the disk. For $s=r-1$ in a small outer collar prescribe
$r\rho'/\rho=2(1+\sqrt{s\log(e/s)})$ with $\rho(1)=1$, and extend
$\rho$ increasingly and properly to infinity. The two principal
stretches are $\rho'$ and $2\rho/r$, so $q=\sqrt{s\log(e/s)}$ there.
The level $q=\lambda$ occurs at $s\asymp\lambda^2/\log(e/\lambda)$.
Since the radial density of $\nu$ is comparable to $s^{-2}ds$, the
tail in (6) has exactly the stated order. This cover has infinite
energy in (3) and even $\sup_{\lambda>0}\lambda^2\nu\{q>\lambda\}=\infty$.

### What a counterexample would require

Even without (3), the necessary condition (2) holds on each of the three
rays of a hypothetical fixed-point-free example. In particular, on
**each** of those rays,

$$
       \limsup_{t\to\infty}
         \frac{d_U(\gamma(t),f\gamma(t))}{b(t)}=\infty
       \quad\text{for every divergent-test gauge }b .
$$

The spiral construction proves optimality for a single end in the
general ray theorem. The three-end constraint and indecomposability
remain additional restrictions in the branched-cover problem.

See [the literature and audit](sources-and-audit.md) and the
[registry search](prior-work.md).
