# Quadratic sliced transport at the planar critical exponent

Let $\mu,\nu$ be arbitrary Borel probability measures on the closed
unit disk. Write $\mu_z$ for the image by $x\mapsto\langle x,z\rangle$
and $dz$ for normalized arc length. Then

$$
W_2(\mu,\nu)^4\le C\int_{S^1} W_2(\mu_z,\nu_z)^2\,dz.
$$

In particular $W_2^2\le\sqrt C\,SW_2$. Taking a supremum in place
of the angular average also gives the max-sliced comparison.

[Zighem, *Sharp comparisons of Wasserstein distances with their
sliced variants*](https://arxiv.org/abs/2612.02888), Theorem 1.1,
determines the supremal exponents. At $p=(d+2)/2$ the proof carries a
logarithmic loss. Section 5 asks whether it is necessary. The theorem
here removes it for **$d=2$, $p=2$**. Proposition 4.5 in the same paper
already shows optimality of the resulting exponent $1/2$ by adding an
atom at the center of the uniform circle law.

## What Lean checks

In the namespace `TruthMines.PlanarSlicing`, see
[Endpoint.lean](Endpoint.lean) for `endpoint` and `endpointCost_pos`.
The types `Disk` and `Segment` are the closed complex unit disk with
Euclidean distance and the real interval $[-1,1]$. On either compact
space the definition in [Dual.lean](Dual.lean) is

$$
\operatorname{cost}(\mu,\nu,X)=
\sup_{a(u)+b(v)\le d(u,v)^2}
\left(\int a(X(x))\,d\mu(x)+\int b(X(y))\,d\nu(y)\right)
$$

over **all continuous pairs**. Thus `full` is $W_2^2$ using $X$ equal to
the identity. The projection in `projected` is clipped for parameters
off the unit circle and `project_unit` proves it is the ordinary
linear projection on every unit direction. [Uniform.lean](Uniform.lean)
defines the probability law by uniform angle. The function integrated
in `sliced` is measurable, nonnegative and at most four. The statement
is `full μ ν ^ 2 ≤ endpointCost * sliced μ ν` with the same positive
finite constant for all pairs. The identification with the coupling
definition uses classical Kantorovich duality for a continuous cost
on compact spaces. That identification, the max-sliced corollary
and the existing sharpness example are external to the formalization.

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

### One scale suffices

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
