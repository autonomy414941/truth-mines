# Quadratic transport from planar projections of order arbitrarily close to one

Let $\mu,\nu$ be arbitrary Borel probability measures on the closed unit
disk. Write $\mu_z$ for the image by $x\mapsto\langle x,z\rangle$ and
$dz$ for normalized arc length. With $0<t<1$, put

$$
D(z,t)=|F_{\mu_z}^{-1}(t)-F_{\nu_z}^{-1}(t)|,\qquad
\Phi(s)=s\log(1+s).
$$

Use the **joint** Luxemburg norm on direction and quantile,

$$
L=\inf\{h>0:\ \mathbb E_{z,t}\Phi(D(z,t)/h)\le 1\}.
$$

Then, for an absolute constant $C$ and every real $q>1$,

$$
\boxed{W_2(\mu,\nu)^2 \le C L
 \le C (2+1/(q-1))\, SW_q(\mu,\nu).}
$$

Here $SW_q=(\int_{S^1} W_q(\mu_z,\nu_z)^q\,dz)^{1/q}$. In particular
the critical exponent $1/2$ holds **without a logarithmic loss** for
every $1<q<2$. The charge defining $L$ grows more slowly than every
power $s^q$ in this range. There is no claim here at $q=1$.

## Comparison with previous bounds

[Zighem, *Sharp comparisons of Wasserstein distances with their
sliced variants*](https://arxiv.org/abs/2612.02888), Remark 3.6,
gives the supremal exponents for mixed orders. In the plane the
critical ambient order is two for every pair of projected and angular
orders. The estimate there has a logarithmic factor at criticality.
Section 5 raises the endpoint question. Proposition 4.5 shows the
optimality of exponent $1/2$ even using the largest projected
$W_\infty$, by adding a small atom at the center of the uniform
circle law.

[Weiming Zhang, *The sharp inverse Hölder exponent for the averaged
sliced Wasserstein distance*](https://hexagonmath.org/2611.01367v1),
Theorems 1.2 and 5.3, already proves $W_{1+d/2}^{1+d/2}\lesssim_d SW_2$
in every dimension. The quadratic theorem in
[Endpoint.lean](Endpoint.lean) is a separate proof for $d=2$.
Zhang also proves sharp *equal-order* estimates below order two.
Our extension keeps the full quadratic cost while reducing the
projected order. Both the $SW_2$ estimate and the equal-order estimates
leave this mixed case open. For example, from $\delta_0$ to
$(1-\varepsilon)\delta_0+\varepsilon\delta_1$ one has
$SW_q\asymp_q\varepsilon^{1/q}$ and $L=O(\varepsilon\log(1/\varepsilon))$,
whereas $SW_2\asymp\sqrt{\varepsilon}$. Bounded support gives
$W_2^2\le 2^{2-q}W_q^q$ for $q<2$, which with the equal-order estimate
gives only the power $q/2$ of $SW_q$ on the right.

The joint norm uses one scale for the entire product probability space.
[Tran and Nguyen, *Sliced Orlicz-Wasserstein*](https://arxiv.org/abs/2609.32847),
Definition 1, use a Luxemburg norm on each line followed by an angular
power mean. Their Proposition 1 bounds the sliced metric from above
by ambient Orlicz transport.

## What Lean checks

In the namespace `TruthMines.Results.PlanarSlicing`, the main claims are specified in
[Statement.lean](Statement.lean) and proved in [Solution.lean](Solution.lean):

- `Claim.endpoint` (proved as `endpoint` in [Solution.lean](Solution.lean), via
  [Endpoint.lean](Endpoint.lean)): the planar quadratic critical endpoint $W_2^4 \le C SW_2^2$.
- `Claim.modular` (proved as `modular` in [Solution.lean](Solution.lean), via
  [Modular.lean](Modular.lean)): at **every** $h>0$, $W_2^2\le C_0(h+\mathbb E[D\log(1+D/h)])$.
- `Claim.logarithmic_endpoint` (proved as `logarithmic_endpoint` in [Solution.lean](Solution.lean),
  via [Luxemburg.lean](Luxemburg.lean)): the first inequality with $C=2 C_0$.
- `Claim.logTransport_le_power` and `Claim.power_endpoint` (proved as `logTransport_le_power`
  and `power_endpoint` in [Solution.lean](Solution.lean), via [Powers.lean](Powers.lean)):
  the second inequality and the combined bound. All constants are explicit and independent of
  the measures.

The types `Disk` and `Segment` are the closed complex unit disk and the
real interval $[-1,1]$ with Euclidean distance. On either compact
space [Statement.lean](Statement.lean) (via `TruthMines.Core.Analysis.TransportDual`) defines the cost for a charge $c$ as

$$
\sup_{a(u)+b(v)\le c(d(u,v))}
\left(\int a(X(x))\,d\mu(x)+\int b(X(y))\,d\nu(y)\right)
$$

over **all continuous pairs**. The quantity `full` uses $X$ equal to the
identity and charge $d^2$. The map in `projectionCost` is clipped for
parameters off the unit circle, and `project_unit` proves that it is the
ordinary projection for every unit direction. [Uniform.lean](Uniform.lean)
pushes uniform angle to the circle. The integrands defining `slicedCost`
are measurable and bounded. The charges used here are $d\log(1+d/h)$
and $d^q$. The infimum in `logTransport` ranges over $h>0$ for which
the first sliced cost is at most $h$.

Identification with the coupling and quantile formulas uses classical
Kantorovich duality on compact spaces and optimality of the monotone
coupling for convex increasing functions of the displacement. These
identifications, the literature examples and optimality of the exponent
are external to the formalization.

## Proof

### One function between two potentials

Given a pair $(a,b)$ in the full dual, set $c=\max b$. Make an
obstacle $B$ equal to $\min(4,c-b)$ on the disk, four on the buffer
$1<|x|<4$, and zero beyond it. Form the two envelopes

$$
L(z)=\inf_y\{|z-y|^2+B(y)\},\qquad
F(x)=\sup_z\{L(z)-2|x-z|^2\}.
$$

Then $a+c\le F\le c-b$ on the disk. Globally $0\le F\le4$,
$F=0$ for $|x|\ge4$, $F$ is 10-Lipschitz and

$$|F(x+d)+F(x-d)-2F(x)|\le 4|d|^2.$$

For the upper second difference use two trial points $u\pm v$ in
the supremum, compare their midpoint with the test at $x$, and use
$L(u+v)+L(u-v)\le2L(u)+2|v|^2$. The remaining cost is bounded by
$2|v|^2-4|d-v|^2\le4|d|^2$. See [Difference.lean](Difference.lean).

### A bounded plane density

Fix $0<h\le1$. With expectation over the circle, put

$$
g(y)=\frac{\mathbb E_z F(y+hz)-F(y)}{h^2}.
$$

By symmetry and the second difference estimate, $|g|\le2$.
All plane densities are integrated on $|y|\le5$ against area.
By translation and the circular mean of the logarithm,

$$
h^2 \int g(y)\log|x-y|\,dy =
\int F(x-u)K_h(u)\,du,\qquad
K_h(u)=\log\max(h,|u|)-\log|u|.
$$

The kernel is nonnegative almost everywhere, supported in $|u|\le h$
and has mass $h^2 M$ for a fixed $M>0$. This recovers $MF(x)$ within
$10hM$ after division by $h^2$. Even replacing $\log|x-y|$ by
$\log(h+\sqrt{h^2+|x-y|^2})$ costs only $O(h)$, by the local
integrability of $|x-y|^{-1}$ in the plane. Denote the resulting
regularized potential by $T(x)$. See [Recovery.lean](Recovery.lean)
and [Reconstruction.lean](Reconstruction.lean).

### The angular energy estimate

Define $R(t)=\frac12\log(h^2+t^2)+\log 2$ and
$P(t)=h/(h^2+t^2)$. The angular average of $R(\langle w,z\rangle)$
is $\log(h+\sqrt{h^2+|w|^2})$. Consequently $T(x)$ is the angular
average of $A_z(\langle x,z\rangle)$, where

$$
A_z(t)=\int g(y)R(t-\langle y,z\rangle)\,dy.
$$

The key estimate, uniform in $h$, $g$ and $x$, is

$$
\mathbb E_z |A'_z(\langle x,z\rangle)|^2 \le (20\pi)^2.
$$

Here the prime denotes integrating the explicit slope $R'(t)=t/(h^2+t^2)$
under the integral. The proof uses an analytic function of **direction**.
For a displacement $w$ set $r=\sqrt{h^2+|w|^2}$, $D=r+h$ and

$$
Q(z)=\frac{D^2+(z\overline w)^2}{2D},\qquad
H(z)=\frac{z\overline w}{rQ(z)}.
$$

$Q$ has no zeros on the closed disk. On the boundary, with
$t=\langle w,z\rangle$, one has $|Q|^2=h^2+t^2$,
$\Re H=R'(t)$ and $|\Im H|\le P(t)$. The mean value formula for
$\log|Q|$ proves the ridge identity. For two displacements the product
of their $H$ functions has mean zero since both vanish at zero.
Taking real parts equates the angular integrals of the products of
the real parts and of the imaginary parts. Expand the square and
use this identity with $w=x-y$ for each factor. Each imaginary part
can now be integrated absolutely using
$\int_{|y|\le5} P(t-\langle y,z\rangle)\,dy\le10\pi$.
See [Conjugate.lean](Conjugate.lean), [Energy.lean](Energy.lean)
and [Ridge.lean](Ridge.lean).

### Quadratic comparison at a fixed scale

The scalar remainder satisfies

$$
h\,|R(u)-R(v)-(u-v)R'(v)|
\le (u-v)^2(P(u)+P(v)).
$$

Integrating and using Young's inequality gives

$$
h(A_z(u)-A_z(v))
\le (1+40\pi)(u-v)^2+h^2|A'_z(v)|^2 .
$$

This is a continuous dual pair on each line. Crucially, the square
depends only on the second endpoint. Its angular average can be
estimated under the *fixed* measure $\nu$ by the energy bound.
Thus $h\int T\,d(\mu-\nu)\le (1+40\pi)SW_2^2+(20\pi)^2h^2$.
Combining the uniform reconstruction with the original dual constraints
and taking the supremum yields

$$
hM W_2^2 \le (1+40\pi)SW_2^2+C' h^2 .
$$

Choose $h=W_2^2/(4+2C'/M)$ when $W_2>0$. The error is absorbed on the
left. See [LineTest.lean](LineTest.lean), [Average.lean](Average.lean)
and [Comparison.lean](Comparison.lean).

### Exponential moments and a variable comparison scale

Keep the bounded density $g$ fixed. The function

$$
J_x(z)=\int g(y)H_{x-y}(z)\,dy
$$

is analytic in the disk, continuous up to the boundary and zero at
zero. On $|z|=1$, its real part is $A'_{z,h}(\langle x,z\rangle)$
and its imaginary part has absolute value at most $20\pi$ by the
Poisson estimate above. Thus each $\exp(\pm J_x/60)$ has real part at
least half its modulus on the boundary. Both means equal one. This gives
the scale-independent estimate

$$
\mathbb E_z \exp\left(|A'_{z,h}(\langle x,z\rangle)|/60\right)\le4 .
$$

See [AnalyticField.lean](AnalyticField.lean) and
[Exponential.lean](Exponential.lean).

A quadratic remainder alone would still require an average quadratic
cost. Instead, for each pair $u,v$ let $d=|u-v|$ and $s=h+d$.
The derivatives of $R_h$ in $h$ and of $R'_h$ in $\log h$ are bounded
in absolute value by $P_h$. This gives, uniformly in $z$ on the circle,

$$
|A_{z,s}-A_{z,h}|\le20\pi d,\qquad
|A'_{z,s}-A'_{z,h}|\le20\pi\log(1+d/h).
$$

Apply the Taylor bound at scale $s$, so $d^2/s\le d$. Return to
scale $h$ using these two estimates. With $a=|A'_{z,h}(v)|$,
$b=d\log(1+d/h)$, the increment is at most
$80\pi d+20\pi b+da$. Use $d\le h+b$ and
$da\le60b+60h\exp(a/60)$ to obtain

$$
A_{z,h}(u)-A_{z,h}(v)
\le (100\pi+60)b+h(80\pi+60\exp(a/60)).
$$

This is again a continuous dual pair. The exponential depends only
on the second endpoint at the **original** scale, so its angular
average under $\nu$ costs at most four. The $O(h)$ error in recovering
$MF$ is also uniform. Taking the supremum proves the modular estimate.
See [Scale.lean](Scale.lean), [LogLine.lean](LogLine.lean) and
[LogTest.lean](LogTest.lean).

Finally, if $SW_q\le h$ and $h>0$, then
$d\log(1+d/h)\le h+(1+1/(q-1))h(d/h)^q$.
[ChargeComparison.lean](ChargeComparison.lean) transfers this
pointwise comparison through the dual suprema and the angular integral.
Increasing the scale to $(2+1/(q-1))h$ can only decrease the charge,
so this larger scale is admissible in the Luxemburg infimum.
