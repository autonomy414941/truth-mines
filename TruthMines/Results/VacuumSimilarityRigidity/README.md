# First-order rigidity of vacuum similarity limits

[Solution.lean](Solution.lean) proves one statement,
[`Claim.noNonflatTangent`](Statement.lean). It excludes a mechanism for
forming a naked singularity from smooth vacuum data. The obstruction
applies even if just one interior patch of a proposed nonflat asymptotic
profile recurs along a subsequence of scales.

## Formal result

Work in any smooth Lorentzian four-manifold of signature $(-,+,+,+)$,
with the Levi-Civita connection $D$ and $\mathrm{Ric}=0$. The assumptions
on the physical region and rescaling charts are in
[Statement/Region.lean](Statement/Region.lean).

* In an open region $U$ of a chart, let $T$ be a unit timelike observer.
  Take smooth positive functions $h,s$ with $h\le 1$. Require both
  $V-T$ and $\nabla s$ to be future causal relative to $T$, where
  $V=\nabla h$ and the cone includes zero.
* For all future causal $X$, require
  $h\,|D_XT|\le c\,[-dh(X)]$ with $0\le c<1/12$. Since $D_XT$ is
  orthogonal to $T$, this is exactly the pair of causal inequalities
  in `SlowVariation`. The rate may be unbounded toward the singularity.
* A smooth cutoff $0\le\phi\le1$ has $1-\phi$ compactly supported
  inside the chart. For every $a>0$, the set in $U$ with $\phi>0$
  and $s\ge a$ is relatively compact in $U$. This rules out an
  uncontrolled influx from the side. The fields $T,\phi$ are smooth
  on the ambient manifold, which may itself be an open spacetime
  containing the region and a collar of its regular base.
* Consider any pairwise disjoint images of a closed unit coordinate
  ball in $U\cap\{\phi=1\}$, with smooth charts defined across the
  balls. In an orthonormal frame starting with $T$, the coordinate
  frame $B$ and its inverse have entries bounded by $C\ell$ and
  $C/\ell$ respectively, with $\ell^4\le\sqrt{|\det g|}$. Here $C$
  is uniform, while $\ell>0$ can depend on both point and patch.
  This amounts to bounded eccentricity in the positive definite
  metric $g+2T^\flat\otimes T^\flat$.

Every strong $L^2$ limit $A$ of the chart Christoffel symbols is flat in
distributions in the open ball. In particular, if the metrics after
constant positive rescalings converge in $C^1$ to a nondegenerate $C^2$
metric, its full Riemann curvature vanishes pointwise. For a smooth
comparison spacetime the same conclusion is also proved for its
intrinsic curvature operator. The equation is imposed only on the
physical spacetime. There is no hypothesis of self-similarity,
convergence of curvatures, or regularity at a putative singular vertex.

## Proof in Lean

Use the physical Bel–Robinson tensor $Q$, its vacuum conservation law
and its dominant property. Set $J=Q(\cdot,T,T,T)^\sharp$ and
$E=Q(T,T,T,T)$. The key is to control the error with the same flux
that differentiating the weight supplies, even for an unbounded boost
between $V$ and $T$.

$$
\operatorname{div}(hJ)\ge (1-12c)Q(V,T,T,T)\ge (1-12c)E.
$$

[DirectionalEstimate.lean](DirectionalEstimate.lean) traces in a frame
$Z,e_i$ with $Z=V/\sqrt{-g(V,V)}$. The rate hypothesis has the same
right hand side for $Z$ and $Z\pm e_i$. Taking sums of future vectors
first in the differentiated slot and then testing with $Z\pm e_i$ in
the flux slot gives the estimate for each of four directions and
three differentiated copies of $T$.

[PositiveBulk.lean](PositiveBulk.lean) and
[UniformEnergy.lean](UniformEnergy.lean) cut off the current by
$\phi f(s/a)$, with $f$ nondecreasing from zero to one. The derivative
of $f$ has good sign. On any compact subset of $U\cap\{\phi=1\}$ the
integral of $E$ costs at most $\int |d\phi(J)|\,d\mathrm{vol}_g/(1-12c)$.
This pays for arbitrarily many disjoint patches at once.

[ZoomEnergy.lean](ZoomEnergy.lean) and
[CoordinateEstimate.lean](CoordinateEstimate.lean) turn this into
vanishing curvature in rescaled coordinates. Three frame factors and
one inverse cost $\ell^2$ per mixed curvature component. Squaring costs
exactly the four powers of length in the volume density.
[WeakLimit.lean](WeakLimit.lean) passes both products in
$\partial_i A_j-\partial_j A_i+A_iA_j-A_jA_i$ against compactly
supported $C^1$ tests. [MetricTangent.lean](MetricTangent.lean)
recovers the connection from the rescaled metric jets and
[FiniteProfile.lean](FiniteProfile.lean) recovers classical curvature.

## Connection with the vacuum naked singularity problem

[Shlapentokh-Rothman, §4.5 questions 1–2](https://doi.org/10.5802/crmeca.284)
asks about stability of the known examples and formation from smooth
data. [Theorems 1.1 and 1.3 and Remark 1.2](https://arxiv.org/abs/2204.09891)
give a nonflat self-similar interior, with only finite transverse
regularity at the incoming cone. The low regularity of those initial
data alone says little about what a *limit* of smooth collapse can be.
The [exterior result](https://arxiv.org/abs/1912.08478) prescribes the
past cone. The [stability theorem for a spherical scalar
field](https://arxiv.org/abs/2605.16235) concerns a different equation.
For comparison, the energy inequality of
[Burtscher, Grant and LeFloch, Theorem 2.4](https://arxiv.org/abs/1105.0168)
controls slice energies by the time integral of a spatial supremum
for the foliation normal. Here $T$ need not be a normal. The
directional estimate allows transverse derivatives too large for a
perturbative supremum on the caps.

The following application and examples are mathematical context.
The Lean theorem starts at the geometric hypotheses above.

In a marked collapse cone consider rescaled first-order control all
the way to the incoming face. In the regular affine gauge near that
face write
$$
g=-4\,du\,dw+4F\,du^2+\gamma_{AB}(d\theta^A-b^Adu)(d\theta^B-b^Bdu),
\qquad r=-u,\quad q=-w/r\in(0,1).
$$
Set $L=\partial_u+b+F\partial_w$, $R=\partial_w$, $T=(L+R)/2$,
$h=\sqrt{-u}+\sqrt{-w}$ and $s=uw$. Sufficient collar bounds are
$$
 |F|\le\delta q,\qquad
 r\left(|D_LT|+\sqrt q\,|D_RT|
       +q^{1/4}\sup_{e}|D_eT|\right)\le\delta,\qquad 16\delta<1/12,
$$
where $e$ ranges over unit angular vectors. Indeed a future vector
$X=aL+dR+Y$ has $a,d\ge0$ and $|Y|\le2\sqrt{ad}$. Then
$-dh(X)\ge(a+d/\sqrt q)/(4\sqrt r)$ and
$h|D_XT|\le4\delta(a+d/\sqrt q)/\sqrt r$.
Also $-Ls=r(q+F)$ and $-Rs=r$. At small scales the two future
conditions hold. An angular derivative of size $1/r$ in a thin layer
is compatible with these bounds. Uniform smallness of the transverse
shear would exclude precisely the behavior of interest.

To compare with the interior construction, take $w=\hat v$, using
the notation of Theorem 1.1. At $u=-1$, put $z=-v$ and denote the
original shift by $\beta$. Write $A=d_\theta w$ and $B=\partial_u w$
at fixed original $v$. Then
$b=\beta-2A^\sharp$ and $F=B+\beta\cdot A-|A|^2$. Differentiating
the inverse screen metric as well as the shift gives
$$
 b_w=-4\eta^\sharp+4\chi_R^\sharp(A^\sharp),\qquad
 F_w=2(\partial_u+\beta)\log\Omega-4\eta\cdot A
                  +2\chi_R(A^\sharp,A^\sharp),
 \qquad \chi_R=\tfrac12\partial_w\gamma .
$$
Here $\eta$ is the original torsion in the convention of that paper.
The point of this change is the cancellation of the unweighted angular
lapse derivative. On $0<z\le1/2$, (525) of Lemma 16.1 permits small
power losses $a$, say $1/32$, for the finitely many derivatives used
here. In particular $q\lesssim z^{1-a}$ and
$|A|+|B|\lesssim\epsilon z^{1-3a}$ by integrating the lapse.
The displayed cancellations give $|b_w|+|F_w|\lesssim\epsilon$.
The angular gradient of $F$ obeys the same bound by the change
$\partial_\theta|_w=\partial_\theta|_v-A\partial_w$.
For $\chi_L=\tfrac12(\mathcal L_Lg)|_{\rm angular}$ the flat terms
cancel in $\chi_L+\chi_R$, leaving $O(\epsilon z^{-3a})$.
The Koszul formula places this last term only in the angular row
of $DT$, where $q^{1/4}$ absorbs it. Thus the collar test allows
the large shear in this family at sufficiently small amplitude.

On the compact core one can use the regular central coordinates
of §17 and the flat choices $s=(t^2-|x|^2)/4$,
$h=\sqrt{-t+2\sqrt s}$, $T$ the normalized coordinate time vector.
Small first-order perturbations preserve the strict inequalities
there. Interpolate on fixed overlaps close to the flat model.
Use a past cutoff at a regular base, including its rim. The product
$s$ tends to zero both at the vertex and on the side. This explains the
role of a common smooth marking with small first-order errors through
the face, in the affine gauge with $F=0$ on it. Convergence only on
compact subsets away from the face leaves an uncontrolled layer.

A nonflat patch can be chosen off the axis and face. Indeed, if the
interior were flat, the incoming screen Jacobi matrices would be
affine in affine parameter and vanish at the regular center. Their
logarithmic derivatives would be scalar, contrary to the nonzero
incoming shear in Theorem 1.1(5a). A sufficiently separated sequence
of homothetic rescalings of a small ball around a curved point gives
disjoint patches with bounded observer eccentricity under the marked
convergence. This contradicts the formal result.

## Examples and scope

For a curved regular example use the vacuum plane wave
$$
 g=-2\,du\,dv+(-u)^{2p}dx^2+(-u)^{2q}dy^2,\quad
 p=(1+m)/(1+m^2),\quad q=mp,\quad m=-99/100 .
$$
Here $p(p-1)+q(q-1)=0$ while $p(p-1)\ne0$.
Center $t=(u+v)/\sqrt2$, $X=((v-u)/\sqrt2,x,y)$ by translation at
an event with $u=-1$. Use $0<-t<b$, $|X|<2(-t)$,
$T=\partial_t$, $h=-2t$, $s=t^2-|X|^2/4$. For small $b$, the
spatial eigenvalues lie in $[1/2,2]$, $\nabla h=2T$, $\nabla s$
is timelike and $DT$ is bounded, giving the rate condition. Take a
compact bump for $1-\phi$ equal to one near the base. Ordinary small
balls of radii $2^{-n}b/32$ centered at $t=-2^{-n}b/4$, $X=0$ give
disjoint regular zooms with a flat limit.

In contrast, on $0<-v<-u<1/16$ the same wave has a nonflat
homothetic limit under $(u,v,x,y)\mapsto
(\rho u,\rho v,\rho^{1-p}x,\rho^{1-q}y)$.
Here $h=\sqrt{-u}+\sqrt{-v}$ gives the observer rate with
$c=2\max(|p|,|q|)<1/12$ for the same $T$, but the timelike side
admits incoming flux. Past null rays at fixed $u$ can reach it
with $s$ nondecreasing, violating compact containment for a base
cutoff. The extra geometric condition on the sides matters.

The result gives no genericity theorem, classification of strong-field
profiles or completeness of future null infinity. Weak convergence of
connections alone would also leave a possible quadratic defect.
