# No nonflat first-order tangent under directional control up to an incoming face

[Solution.lean](Solution.lean) proves one obstruction,
[`Claim.noNonflatTangent`](Statement.lean). The first-order bounds hold on
the **whole** late vacuum region, including between scales. On
**one** patch, even repeated visits to a fixed open
neighborhood of a nonflat profile are impossible. The bound allows a
large transverse derivative in a thin characteristic layer. Below
we compare this regime with the known vacuum naked singularities.

## What Lean proves

Let $g$ be any smooth Lorentzian metric in four dimensions with signature
$(-,+,+,+)$, Levi-Civita connection $D$ and $\mathrm{Ric}=0$. Work on an
open region $U$ of a chart with a smooth observer $T$, unit timelike there,
and smooth functions $0<h\le1$ and $s>0$. Use the closed future cone
defined by $T$. Here are the [region and chart hypotheses](Statement/Region.lean).

* A smooth cutoff $0\le\phi\le1$ has $1-\phi$ compactly supported inside
  the chart. For each $a>0$ the set in $U$ where $\phi>0$ and $s\ge a$
  is relatively compact in $U$. Thus $s$ cuts off the sides too. The
  fields $T,\phi$ are smooth on the ambient spacetime, which can consist
  of the open region and a neighborhood of its regular base.
* Fix $0\le c<1/12$. In the core, $\nabla h-T$ and $\nabla s$ are future
  causal and $h|D_XT|\le c[-dh(X)]$ for every future causal $X$. The
  norm is spatial, since $D_XT\perp T$. Equivalently the two vectors
  $c[-dh(X)]T\pm hD_XT$ are future causal.
* On an open incoming collar, the proof **derives** these three tests.
  Use $u\le w<0$, $r=-u\le1/16$, $q=-w/r$ and a null pair $L,R$ with
  $g(L,R)=-2$. Put $T=(L+R)/2$, $h=\sqrt{-u}+\sqrt{-w}$ and $s=uw$.
  The coframe equations are $R^\flat=-2\,du$ and
  $L^\flat=-2(dw-Fdu)$. With $\delta=c/16$ the bounds are
  $$
  |F|\le\delta q,\quad r|D_LT|\le\delta,\quad
  r\sqrt q\,|D_RT|\le\delta,\quad
  r q^{1/4}|D_eT|\le\delta|e|\quad(e\perp L,R).
  $$
  Taking an empty collar recovers the coordinate-free version.
* Consider any pairwise disjoint images of the closed unit ball inside
  $U\cap\{\phi=1\}$ under inverse charts, smooth across each closed ball.
  In an orthonormal frame starting with $T$, the coordinate frame matrix
  $B$ and its inverse have entries bounded by $C\ell$ and $C/\ell$,
  respectively, with $\ell^4\le\sqrt{|\det g|}$. Here $C$ is uniform
  and $\ell>0$ may depend on point and patch. This amounts to bounded
  eccentricity in $g+2T^\flat\otimes T^\flat$.

There exists a positive radius $d(A)$ for every array of $L^2$ connection
coefficients on the unit ball. It is independent of the spacetime, $c$
and $C$. If infinitely many of the chart Christoffel arrays lie within
$d(A)$ of $A$ in the maximum of the component $L^2$ distances, then
$A$ is flat in distributions on the open ball. In particular every strong
$L^2$ limit is flat. The metric versions follow from this obstruction.
If the metrics after positive constant
rescalings converge in $C^1$ to a nondegenerate $C^2$ metric, its full
Riemann curvature vanishes pointwise. In a smooth comparison spacetime
this is also expressed as vanishing of the intrinsic curvature operator.
There is no field equation for the limit, self-similarity hypothesis or
curvature bound in the statement.

### Proof map

[CausalRate.lean](CausalRate.lean) and [CollarControl.lean](CollarControl.lean)
write $X=aL+dR+Y$ with $a,d\ge0$ and $|Y|\le2\sqrt{ad}$. They give
$$
 -dh(X)\ge (a+d/\sqrt q)/(4\sqrt r),\qquad
 h|D_XT|\le 4\delta(a+d/\sqrt q)/\sqrt r .
$$
Also $-Ls=r(q+F)$ and $-Rs=r$. The factor $q^{1/4}$ exactly matches
the geometric mean of the two null weights.

Take the physical Bel–Robinson tensor $Q$, $J=Q(\cdot,T,T,T)^\sharp$,
$E=Q(T,T,T,T)$ and $V=\nabla h$. The key estimate is
$$
 \operatorname{div}(hJ)\ge (1-12c)Q(V,T,T,T)\ge (1-12c)E .
$$
[DirectionalEstimate.lean](DirectionalEstimate.lean) traces in a frame
$Z,e_i$ with $Z=V/\sqrt{-g(V,V)}$. The rate test has the same right hand
side for $Z$ and $Z\pm e_i$. Apply dominance with both signs in the
differentiated slot and polarize again with $Z\pm e_i$ in the flux slot.
This pays for four directions and three copies of $T$ using exactly the
flux gained from $dh$, even for an unbounded boost relative to $T$.

[Current.lean](Current.lean) uses vacuum conservation.
[CompactDivergence.lean](CompactDivergence.lean) and
[UniformEnergy.lean](UniformEnergy.lean) multiply by $\phi f(s/a)$,
where $f$ increases from zero to one. The derivative of $f$ has good
sign. On any compact subset of $U\cap\{\phi=1\}$ the integral of $E$
costs at most $\int |d\phi(J)|\,d\mathrm{vol}_g/(1-12c)$.

[ZoomEnergy.lean](ZoomEnergy.lean) sums over disjoint patches.
[CoordinateEstimate.lean](CoordinateEstimate.lean) turns this into
strong $L^2$ decay of each mixed curvature component. Three frame factors
and one inverse cost $\ell^2$, whose square matches the four powers in
the volume density. [TestFormula.lean](TestFormula.lean) and
[WeakLimit.lean](WeakLimit.lean) pass both products in
$\partial_i A_j-\partial_j A_i+A_iA_j-A_jA_i$ against compactly supported
$C^1$ tests. Given a nonflat target $A$, fix a test with nonzero
curvature pairing. Continuity gives a radius $d(A)>0$ on which the
absolute value of this pairing is at least $d(A)$, while the zoom
pairings tend to zero. This proves the fixed-radius exclusion.
[MetricFormula.lean](MetricFormula.lean) and
[MetricTangent.lean](MetricTangent.lean) identify the limiting connection
from the first jets and recover classical curvature.

The private check `ConeExample.flat_example` in [Solution.lean](Solution.lean)
verifies all hypotheses jointly in Minkowski space. It uses a
[spherical null collar](FlatCone.lean) reaching the incoming face, a
[regular center and base](FlatConeRegion.lean) and
[disjoint zooms](FlatConeZooms.lean) meeting the collar at every scale.

## Application to the published interiors

The rest of this file gives the **paper comparison** with a particular
family. Lean includes the affine collar argument above. The estimates
for the named solutions and their matching to the hypotheses are external
to the formal theorem.

[Shlapentokh-Rothman, §4.5, questions 1–2](https://doi.org/10.5802/crmeca.284)
asks about stability of the known vacuum examples and formation from
smooth data. Write [SR](https://arxiv.org/abs/2204.09891) for the interior
construction and [RSR](https://arxiv.org/abs/1912.08478) for the exterior.
SR, Theorems 1.1 and 1.3 and Remark 1.2, give a self-similar interior
with limited transverse regularity at the past cone. This regularity by
itself leaves open whether the interior can be a limit of smooth collapse.
RSR, Remark 1.5, concerns exterior perturbations fixing the past cone.
[Zheng, §1.4.1](https://arxiv.org/abs/2605.16235) distinguishes that
question from interior stability and treats the spherical scalar field.

**Marked formation scenario excluded.** Fix the angular cutoff and
regularity parameters in SR, Definition 18.4, then take the amplitude
$\epsilon$ sufficiently small. For this fixed model there is a positive
tolerance such that a smooth vacuum cone cannot stay within that
tolerance of the interior on every sufficiently late annulus in the
following marking.

1. Use a common marking of the late open cone in a spacetime chart.
   Use smooth physical coordinates corresponding to the model atlas,
   with regular Cartesian coordinates at the center and the affine
   gauge below at the incoming face. Use a smooth positive scale
   $\tau$ tending to zero at the missing vertex, equal to $-(u+w)$
   in the collar and comparable to minus the local time in the core.
   Closed bands $0<a\le\tau\le b$ in the parameter space are compact
   after adjoining the face. Require a smooth physical extension of
   the metric and the marking through the rim on a band about the
   regular past base. Elsewhere only the one-sided traces in item 2
   are needed at the face.
2. On every sufficiently small annulus $1\le\tau/\lambda\le2$, use
   lengths in units of $\lambda$. The pulled-back metrics divided by
   $\lambda^2$ and the overlap maps are within the tolerance of their
   model values in $C^1$ on the closed chart pieces. In the collar
   require **exact** null alignment, including $F=0$ on the marked face. The pieces are
   restrictions of the common marking, with the usual scale changes,
   so the local fields below are defined through the annulus boundaries.
3. The tolerance serves two purposes. On the whole late cone it
   preserves the inequalities for the observer and weights. On one
   curved interior subpatch it puts the connections within the fixed
   $L^2$ radius from the theorem. For this second use, visits along
   any sequence of scales tending to zero suffice. There is no
   convergence assumption.

### Transverse control

Write $w=\hat v$ in SR and
$$
 g=-4\,du\,dw+4F\,du^2+\gamma_{AB}(d\theta^A-b^Adu)(d\theta^B-b^Bdu),
 \quad R=\partial_w,\quad L=\partial_u+b+F\partial_w .
$$
Here $q=w/u$ lies in $(0,1)$ away from the axis. Set $P=(L-R)/2$ and
$\chi_N=(\mathcal L_N g)|_{\rm angular}/2$. Directly by Koszul,
$$
\begin{aligned}
 D_RR&=0,&D_RL&=b_w/2,&D_L L&=F_w L-2\nabla_\gamma F,\\
 D_LT&=F_w P-b_w/4-\nabla_\gamma F,&D_RT&=b_w/4,\\
 D_eT&=-\gamma(b_w,e)P/4+\tfrac12(\chi_L+\chi_R)^\sharp e .
\end{aligned}
$$
Thus only the angular row pays for the large transverse shear.

By homothety work at $u=-1$, with $z=-v\in(0,1/2]$, original shift
$\beta$, $L_0=\partial_u+\beta$ and $w=-\int_v^0\Omega^2\,dv'$.
Put $A=d_\theta w$ and $B=\partial_u w$ at fixed original $v$. The
change of variables gives $b=\beta-2A^\sharp$ and
$F=B+\beta\cdot A-|A|^2$. SR, Lemma 3.1, gives
$\beta_w=-4\zeta^\sharp$ and $\eta=\zeta+d_\theta\log\Omega$.
Using $A_w=2d_\theta\log\Omega$ and
$(\gamma^{-1})_w=-2\gamma^{-1}\chi_R\gamma^{-1}$ gives
$$
 b_w=-4\eta^\sharp+4\chi_R^\sharp(A^\sharp),\qquad
 F_w=2L_0\log\Omega-4\eta\cdot A+2\chi_R(A^\sharp,A^\sharp).
$$

Here are details about uniformity in $\epsilon$. Use SR (525), also
valid in the adjusted angular coordinates by the proof of Proposition
18.3. Constants can depend on the fixed seed and angular parameter.
For the finitely many angular derivatives needed, take the power losses
small enough to use $a=1/32$. With $\sigma$ round,
$$
\begin{aligned}
 &\Omega^{\pm2}\lesssim z^{-a},\quad
 |\Omega^2-1|+\|d_\theta\log\Omega\|_{C^2}\lesssim\epsilon z^{-a},\\
 &\|\gamma-(1-z)^2\sigma\|_{C^2}+\|\beta\|_{C^2}
      +\|L_0\log\Omega\|_{C^1}+|\eta|\lesssim\epsilon,\\
 &|\chi_R^\sharp-(1-z)^{-1}I|+|\beta_v|\lesssim\epsilon z^{-a}.
\end{aligned}
$$
For the first line split off $\kappa\log z$ from $\log\Omega$
and absorb $|\log z|$ in the spare power, using $\kappa=O(\epsilon^2)$.
In the second use the metric and shift rows, the bound for
$\Omega\underline\omega=-L_0\log\Omega/2$ and the undifferentiated
$\eta$ estimate. In the third use the trace row and multiply the
$\Omega\hat\chi$ estimate by $\Omega^{-2}$, and use the $\zeta$ row
for $\beta_v$. Consequently $z^{1+a}\lesssim q\lesssim z^{1-a}$.
Integration, with $\partial_u\log\Omega=L_0\log\Omega-\beta\cdot
d_\theta\log\Omega$, bounds $A,B$ and their first angular derivatives
by $O(\epsilon z^{1-3a})$. Both vanish on the face, as does $F$.
The cancellations above give $|F_w|+|b_w|\lesssim\epsilon$.
Changing angular derivatives by $-A\partial_w$ also gives
$|\nabla_\gamma F|\lesssim\epsilon$.

In the expression for $2\chi_L$ the change of cut gives
$$
 -2\gamma-z\partial_v\gamma+(F-B-b\cdot A)\partial_w\gamma
 +\mathcal L_b|_v\gamma
 -A\otimes(b_w)^\flat-(b_w)^\flat\otimes A .
$$
Adding $\partial_w\gamma$ cancels the round terms. The bounds above
give $|\chi_L+\chi_R|\lesssim\epsilon z^{-3a}$, hence the required
small weighted rate since $3a<(1-a)/4$. Even a shear of order
$\epsilon^{-1}$ very close to the face is compatible with this estimate.

For nearby smooth metrics the three rescaled rate tests persist by
uniform first-order closeness in this gauge, with slack in $c$.
The remaining relative estimate follows by integrating $|r F_w|\le
\delta$ from $F=0$ at $w=0$. A constant negative error in $F$ would
break $-Ls=r(q+F)\ge0$ arbitrarily close to the face. Ordinary closeness
without null alignment is insufficient.

### Center, overlaps and compactness

On a fixed middle annulus away from both the face and the axis, use
$t=u+v$, $x=(v-u)\theta$. Take the normalized coordinate time vector
and the flat expressions $s=(t^2-|x|^2)/4$, $h=\sqrt{-t+2\sqrt s}$.
Near the axis use the same expressions in the wave coordinates $\xi$
of SR §17. We verify smallness of the connection in that chart.

On $t=-1$, Lemma 17.2 and (610) give $O(\epsilon)$ errors in
$W^{1,\infty}$ for the original metric and $W^{2,p}$ for the coordinate
map, for a fixed $p>6$. By homogeneity the passage to $\xi^0=-1$ uses
$y\mapsto \xi'(-1,y)/(-\xi^0(-1,y))$ where $\xi'$ is the spatial triple.
This map is close to the identity in $C^1$ with $O(\epsilon)$ second
derivatives in $L^p$. The transformed metric is homogeneous of degree zero
with $W^{1,p}$ error $O(\epsilon)$ on a smaller fixed ball. In (617),
replace time derivatives using homogeneity. On the section the principal
coefficients are
$g^{ij}+g^{0i}y^j+g^{0j}y^i+g^{00}y^iy^j$
in the new spatial variables. Shrink the ball so these are close to the
identity. The remaining terms, linear and quadratic in first derivatives,
are $O(\epsilon)$ in $L^{p/2}$. Localize the smooth solution of Lemma 17.4
with a fixed cutoff and apply the Euclidean second derivative estimate to
the metric difference from the constant metric. The small principal error
times the localized Hessian is absorbed on the left. This gives
$O(\epsilon)$ in $W^{2,p/2}$ and hence in $C^1$ on a smaller ball.

Interpolate the two scalars and the observers on fixed interior overlaps
using smooth cutoffs in similarity variables. Renormalize the interpolated
observer. In scaled units the formulas agree for the flat model. For
rescaled errors of size $\nu$ the scalar differences in $C^1$ and the
observer differences in $C^0$ are $O(\epsilon+\nu)$, by (610) and the
integral formula for $w$. Each observer has covariant derivative of that
order on the overlap in its own coordinates. The extra derivative term
is $d\chi\otimes(T_1-T_2)$ with $|d\chi|=O(1)$. Normalization preserves
the bound by metric compatibility, since the squared length stays near
$-1$. This argument uses only first derivatives of the transitions.
On the compact core $-dh$ and $-ds$ have strict positive margins on
normalized future directions in the flat model. Thus the core test
holds for small $\epsilon,\nu$ and late scales, since $h$ scales like
$\sqrt\tau$, $dh$ in a unit frame like $1/\sqrt\tau$ and $|DT|$ like
$O(\epsilon+\nu)/\tau$. In particular $\nabla h-T$ is future there
and $h\le1$ after decreasing the base scale.

Restrict to $0<\tau<b$ with $b$ small. Choose $\phi=0$ near the
base, $\phi=1$ for $\tau<b/2$, extending $1-\phi$ by a compact bump
in the base band. The observer extends smoothly across the rim there
by the regular marking. Away from the band one may restrict the ambient
manifold to the open cone. In the core $s\asymp\tau^2$ and in the collar
$s=r^2q$ with $r\asymp\tau$. A positive lower bound on $s$ therefore
keeps a set off both the vertex and the side. With $\phi>0$ its closure
lies in a compact band inside the domain. **This is where the model
itself fails** as a smooth physical example. Its regularity across the
base rim is only $C^{1,s}$ in the transverse coordinate. Removing the
rim would lose the compact smooth base estimate.

### Contradiction on one patch

If the off-axis interior were flat, screen Jacobi matrices on the
incoming cones $v<0$ would be affine in affine parameter. At the center
$u=v$ the parameter has a finite limit since $\Omega$ tends to one.
The angular variation of the shift flow is bounded there by (575)
while the sphere scale tends to zero, so the matrices vanish at that
end. Moving to affine sections adds only multiples of the generator.
The logarithmic derivative would be scalar wherever the screen matrix
is invertible. This contradicts the limiting incoming shear in SR,
Theorem 1.1(5a). Take a closed coordinate ball about a curved point
away from the axis and face. Its scale lies in $[\alpha,\beta]$ with
$\alpha>0$. Passing to successive scale ratios below $\alpha/\beta$
makes the physical images disjoint. On this compact patch the normalized
observer metric has eigenvalues in a common interval $[m,M]$, $m>0$,
by uniform closeness and boundedness of the constructed observer. The physical
frame singular values lie in $[\lambda\sqrt m,\lambda\sqrt M]$.
Taking $\ell=\lambda\sqrt m$ gives both matrix bounds and the determinant
bound. On this patch the Christoffel formula is uniformly continuous
on a compact neighborhood of the model first jets with determinant
away from zero. A constant change of units leaves it unchanged. Choose
the tolerance small enough that the maximum component $L^2$ distance
to the model connection $A$ is less than $d(A)$. The theorem gives
distributional flatness of $A$. Since the model is $C^N$ with $N\ge2$
here, that forces zero classical curvature, a contradiction.

## Why the slice criteria do not yield this comparison

[VacuumShrinkingEndContinuation](../../VacuumShrinkingEndContinuation/Main.lean)
on the same repository proves the stronger conclusion of actual continuation
to an interior point of the maximal development. It requires a controlled
ADM chart on the shrinking cone and a small logarithmic average of
$(\tau H(-\tau))^2$, where $H$ is the **full slice maximum** of the
norm of the covariant derivative of the slice normal
(see [Defs.lean](../../VacuumShrinkingEndContinuation/Defs.lean),
`windowDeformationMax4`). It allows spikes in time. The present pointwise
test allows large rates in particular directions on **every** slice and
the observer need not be a normal. The two hypotheses serve different
purposes. The following calculation checks the difference on the model
in its natural marking, without asserting gauge-independent failure of
any extension criterion.

### A direct check of the large transverse layer

RSR, Remarks 1.4 and 5.1, discuss inverse-amplitude shear. For the
comparison we need only
$M_\epsilon=\|\widehat\chi_R\|_\infty\to\infty$ on $u=-1,w=0$.
Here is an argument from the SR face equations that avoids requiring
a sharp asymptotic. Fix the smooth angular cutoff $a(\theta)$ of
Definition 18.4, zero on a polar cap and one on the belt.
By (644)–(646), passing to a subsequence for the bounded rotation
constant, the shift divided by $\epsilon$ tends in $C^1$ to
$Z=f(\theta)\partial_\varphi$ with $\sin\theta\,f'=a$.
The screen metric tends to the round metric in $C^2$,
$\Omega\underline\omega=O(\epsilon^2)$, $\eta=O(\epsilon)$,
$\Omega^{-1}\mathrm{tr}\chi=2+O(\epsilon)$. Write
$KX=\mathcal L_X\sigma-(\mathrm{div}_\sigma X)\sigma$,
identifying one-forms and vectors by the round metric.

Suppose $M_\epsilon$ stayed bounded along this sequence. The face
values $S_\epsilon=\Omega^{-1}\hat\chi$ then have a weak limit $S$
after extraction, bounded and round trace free. By (221) the incoming
trace and trace-free parts there are $-2+\mathrm{div}_\gamma b$ and
$K_\gamma b/2$. Divide the vacuum equation (240) on the face by
$\epsilon$. Since $\mathrm{div}_\sigma Z=0$, this gives
$\eta/\epsilon\to\eta_1=\mathrm{div}_\sigma(KZ)/4$ in distributions.
In particular the transport of $\eta$ disappears by integration by
parts. Applying the same procedure to (676) gives
$$
 \mathcal L_Z S_{AB}-(KZ)^C{}_{(A}S_{B)C}
        =(K\eta_1)_{AB}-(KZ)_{AB}/2 .
$$
Here the limits at the face are taken first at fixed amplitude. The
terms with $v\partial_v$ vanish by (525) for $\eta$ and (675) for the
outgoing shear. The coefficient of the last term follows from the
factor $-1/4$ and the outgoing trace limit $2$. No bound on angular
derivatives of $S_\epsilon$ uniform in $\epsilon$ is needed.

In the round orthonormal frame $KZ$ has only mixed entries $a$, and
$\eta_1$ has only azimuthal component $(a'+2\cot\theta\,a)/4$.
Write $S_{11}=P$, $S_{12}=Q$. The mixed left hand side is
$f\partial_\varphi Q-aP$. Averaging over $\varphi$ gives
$$
 a''+\cot\theta\,a'-4\csc^2\theta\,a=-4a\,\overline P.
$$
On a compact interval from inside the polar cap to the equator the
coefficients are bounded. Uniqueness for this linear ODE with zero
initial value and derivative forces $a=0$, contradicting the belt.
This proves the claimed divergence of $M_\epsilon$. The weight estimates
above tolerate it in a shrinking angular-rate layer near $q=0$.

Use time $u+w=-\tau$ in the collar. Its unit normal is
$N=(L+(1+F)R)/(2\sqrt{1+F})$ and the lapse is $(1+F)^{-1/2}$.
On the face the angular block of $DN$ is $(\chi_L+\chi_R)/2$.
The incoming shear is $O(\epsilon)$ at unit scale by (221). Thus
$\tau H(-\tau)\ge c_0 M_\epsilon-C\epsilon$ with $c_0>0$ independent
of amplitude. For the physical metric choose the tolerance in item 2
to keep half the positive lower bound on every sufficiently late
slice, using the one-sided limits at the face. In particular
the logarithmic average cannot be small as $\epsilon\to0$ in these
charts, whose zeroth-order bounds stay uniform. A large rate localized
at the face cannot be discarded by taking the spatial supremum.

The [Burtscher–Grant–LeFloch inequality, Theorem 2.4](https://arxiv.org/abs/1105.0168)
uses a one-sided spectral bound. On the same slices its root
is large too. At the face the angular trace is $O(\epsilon)/\tau$
and the remaining diagonal entry is $O(\epsilon)/\tau$ by the formulas
for $D_LT,D_RT$ and $F_w$ above, using $LF=0$ there. The two angular
eigenvalues have opposite large parts. For the lapse $n$ and second
fundamental form $k$ this gives an eigenvalue of
$\Lambda=\mathrm{tr}(nk)I-2nk$ of size at least
$(c_1 M_\epsilon-C\epsilon)/\tau$ at a shear maximum. The polynomial
(2.8) is nonpositive at $\lambda_{\max}(\Lambda)$ and positive for
large arguments. Hence its largest root is at least this large.

For other continuation criteria compare
[Klainerman–Rodnianski, Theorem 1.1](https://arxiv.org/abs/0801.1709)
and [Wang, Theorem 1.1](https://arxiv.org/abs/1004.2938) in CMC gauge
(uniform or time-integrable slice bounds), [Parlongue, Theorem 1.1.4](https://arxiv.org/abs/1004.4309)
in maximal gauge (time integral of the square) and
[Parlongue, Theorem 3.5.1](https://arxiv.org/abs/1107.0473)
in a local time-harmonic foliation (time-integrable bound and a surviving
open set). None of those gauges or bounds is supplied by the collar
test. [Andersson](https://arxiv.org/abs/math/0307286) assumes an
integral curvature bound in a CMC problem. The superenergy identities
are classical ([Senovilla, §§4, 6](https://arxiv.org/abs/gr-qc/9906087)),
as is continuity under strong connection convergence
([LeFloch–Mardare, Theorem 3.5](https://arxiv.org/abs/0712.0122)).
The advance here is obtaining the spacetime bound from directional
rates through the incoming layer and applying it to similarity limits.
A finite spacetime budget alone does not provide the commuted
slice estimates in the continuation argument.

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

At the singular end $0<-v<-u<1/16$ the same wave has a nonflat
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
