# Nonlinear equation, crossing and regularity

## 1. An equation without spurious stationary solutions

Use the real, cyclic and reversal invariant spaces of
[Fredholm](Fredholm.md). Take an integer $s\ge 9$ and work near
$(z_k,0)$ in $(z,u)\in\mathbb R\times H^s$. When evaluating formulas
at a specific $z$, undo the bundle identification of
[Spaces §2](../RingPerturbations/Spaces.md) and write $\tilde g=g_z+u$.
Use the equation to $H^{s-2}$ defined by the pairing with a test $w$
$$
   \langle w,\mathcal F(z,u)\rangle =
          2\int w_{ab}\,\tilde g^{ac}\tilde g^{bd}
                      \mathsf G(\tilde g)_{cd}\,d\mu_{\tilde g}
                       +(D_z w,D_z u)_{0,z}.                        \tag{1}
$$
Here $\mathsf G$ is the Einstein tensor, $D_z$ the **background**
positive adjoint of $\mathcal K_z$, and the test is real. Use fixed
positive order-zero pairings in the identified bundles to realize
the output. As in Spaces, integration is per unit stationary time.
We have $\mathcal F(z,0)=0$ and $\partial_u\mathcal F(z,0)=L_z$ in
the dual pairing. Differentiating the density and the raised indices
makes no contribution to this linearization because the background
is vacuum.

The map is real analytic. Here are details of its definition and the
Sobolev estimates.

* Use the adapted polar disc of Spaces §1 at the bifurcation surface.
  On its punctured part the Einstein expression in (1) is exactly
  the complex tensor formula with $du_0=i\,d\theta$, including the
  density with the square root chosen to agree at $u=0$ and the
  stationary normalization. The inverse change on the test in the
  sesquilinear convention incorporates $\mathcal R^*$ there.
  The coefficients on the disc are smooth, the determinant in
  regular charts stays nonzero, and the output is an ordinary smooth
  differential expression followed by a bounded order-zero
  identification, which may reflect the test. It respects the
  reality condition. This also follows by checking on the punctured
  part and passing to the disc by continuity. There is no singular
  polar boundary term in (1).
* At infinity use components $\rho u,\rho w$ on the cylinder. Physical
  derivatives each cost $\rho^{-1}$. The background coefficients
  in Cartesian frames are constant up to $O(\rho^{-2})$ with
  scaled derivatives, and the undifferentiated perturbation costs
  $\rho^{-1}$. Thus $\rho^3\mathsf G(\tilde g)$ is an order-two
  expression mapping to cylindrical $H^{s-2}$, vanishing at zero,
  with bounded smooth multipliers, by the vacuum background and
  Sobolev multiplication. This is the needed power since the density
  costs $\rho^4$ and the test $\rho^{-1}$ in cylinder variables.
* All these estimates are in uniform charts, with Sobolev multiplication
  available even at full dimension five on the disc. Matrix inversion
  and the density are analytic by convergent series around the background
  on a sufficiently small neighborhood. The explicit ring coefficients,
  horizon parameters and bundle identifications are analytic in $z$
  locally in the uniform multiplier norms of any required finite order.
  One can use the analytic fixed-$h$ parametrization in
  [Crossings §2](../RingSpectrum/Crossings.md) and the same fixed
  interpolation cutoffs. In particular at the tip the adapted expressions
  have already had their vanishing powers removed for every $z$.
  The real tensor $g_z+u$ is Lorentzian and $dt$ remains temporal in
  the exterior by the same smallness. Near the disc center use the
  bounded coframe $dr,r\,du_0$ and regular section coframes for this
  signature and time test, i.e. measure the perturbation in this
  rescaled orthonormal-type frame.

For sufficiently small $u$ one still has the isomorphism
$$
      D_z\mathcal K_{\tilde g}:H^2\longrightarrow L^2,\qquad
      (\mathcal K_{\tilde g} b)_{ij}
          =\tilde\nabla_i b_j+\tilde\nabla_j b_i .                  \tag{2}
$$
Indeed this is a small operator-norm perturbation of (1) of Fredholm,
by the same smooth disc formulas and scaled end estimates. Taking
$w=\mathcal K_{\tilde g}b$ annihilates the first term of (1) by the
contracted Bianchi identity. Initially use smooth tests $b$ of compact
spatial support, regular on the disc. To see that there is no tip
term one can cut out $r<\epsilon$ in the divergence identity and
take the limit. In regular disc frames the flux density is bounded
times $r$ in polar coordinates and the complex substitution is valid
for these invariant contractions. Time divergences vanish. Extend
by $H^2$ density, using the continuous pairing at $H^1$ test order.
Thus (2) forces $D_z u=0$ at any zero of (1). The remaining equality
gives the full vacuum equation, since all stationary component tests
away from the tip may be projected to the symmetries by invariance
and the contraction is nondegenerate. In the polar variables the
equation extends across the center by regularity.

## 2. A real kernel line and bifurcation

The allowed angular characters $(j,l)$ have $j$ divisible
by $k$, and $hj+l=0$, so they are the multiples of $(k,-hk)$, with
the reflection pairing the two signs. To analyze the kernel one can
first omit reversal and take each Fourier projection of the full
equations $Eu=Du=0$. The mean projection still satisfies reversal.
It is zero by [Mean](Mean.md). By
[RingThreshold](../RingThreshold/First.md) the modes with absolute
multiplier at least two have zero kernel, and the positive fundamental
mode has a one-dimensional complex kernel. On this last line
simultaneous reversal followed by physical conjugation acts as an
antilinear involution. Its fixed set has real dimension one, and adding
the conjugate mode gives precisely the real invariant kernel. Denote
a nonzero element by $u_*$.

By Fredholm §3 the range has codimension one and is the nullspace of
pairing with $u_*$. Moreover
$$
      \langle u_*,L'_{z_k}u_*\rangle <0                             \tag{3}
$$
by [Sign (12)](../RingPerturbations/Sign.md) applied to the two
characters. The fixed bundle identifications, including any derivatives
of the identifications, are those used for the form derivative. Any
change of trivialization contributes zero on a kernel pair.

For completeness, split the domain into $\mathbb R u_*$ and a closed
complement and take a bounded projection in the target onto the range.
Use the analytic implicit function theorem on the projected equation
for $u=\epsilon u_*+w(z,\epsilon)$ with $w$ in the complement.
The complementary linear map is an isomorphism by Fredholm §3.
We get $w(z,0)=0$ and $\partial_\epsilon w(z_k,0)=0$. Pair the
remaining equation with $u_*$ and divide by $\epsilon$, extending
analytically at zero. Its value at $(z_k,0)$ is zero and its $z$
derivative there is exactly (3), since the mixed derivative of $w$
is acted on by $L_{z_k}$ and killed by the pairing. A second implicit
function theorem gives an analytic curve
$$
     z=z(\epsilon),\quad z(0)=z_k,\qquad
     u=\epsilon u_*+O_{H^s}(\epsilon^2).
$$
There is also a sign symmetry. Translation by $\pi/k$ in $\phi$
preserves the class since it conjugates reversal to reversal times
a cyclic element. It is an involution on the class and sends $u_*$
to $-u_*$. Choose invariant splittings by averaging. Uniqueness
in the two implicit function theorems gives $z(-\epsilon)=z(\epsilon)$
and identifies the two metrics by this translation. In particular
$z'(0)=0$.

## 3. Interior and horizon regularity

For fixed $k$, the timelike span persists for small $\epsilon$. On
compact sets off the horizon use openness, at infinity use $T$, and
near the bifurcation surface use $T+\Omega_\psi(z)V$ in the rescaled
normal frame. On the regular stationary charts the joint system of
vacuum, $D_z u=0$ and $\mathcal L_V u=0$ is elliptic. In fact the
linearized principal Einstein kernel at a nonnull covector consists
precisely of the symmetrized products with that covector, independent
of the metric. The background positive gauge removes exactly these.
For the continued metric on the polar disc the real part of its inverse
is positive for a sufficiently small disc and perturbation, so one
needs no $V$ equation there. The complex vacuum and gauge equations
hold there on the full regular charts. They can be split into real
and imaginary components.

Here are details on using elliptic regularity for these mixed orders.
Use physical bundle coordinates, with the interpolation identification
undone. Locally compose the second-order equation with the formal
adjoint of its linearization at the unknown. Add the first-order
equations composed with a positive second-order operator with scalar
principal symbol and then their formal adjoints. Take analytic local
positive structures in these expressions. The resulting order-four
system has symbol the sum of the positive symbol squares of the
joint equations, the first-order ones multiplied by $|\xi|^2$.
For example the leading Einstein coefficients depend only on the
metric and the point. When differentiated onto the other factors
their derivatives introduce only lower orders in the unknown.
In the adjoint the first- and zeroth-order coefficients of the
linearization depend on first and at most second derivatives of
the unknown respectively. Thus there are no extra fourth-order
terms. This is a strongly elliptic quasilinear system, analytic in
the point and jets. The original regularity suffices for the
classical equation. Interior elliptic bootstrapping and analytic
regularity for nonlinear elliptic systems
([Morrey, Part I, Amer. J. Math. 80 (1958), 198–218](https://doi.org/10.2307/2372830))
give real analyticity. The smooth cutoff used to compare Banach
spaces at different $z$ does not occur in the physical equations.
Uniform interior estimates on scaled end boxes applied to
$\rho u$ also give $\partial^i u=O(\rho^{-1-i})$ in physical
Cartesian coordinates to every order. For this last assertion one
may bootstrap on unit boxes with a smaller concentric box at each
step, since the scaled equations for $\rho u$ have uniform ellipticity
and bounded smooth coefficients on bounded jets. On the far end $T$
alone is timelike.

Substitute $r\cosh u_0,-i r\sinh u_0$ for the two Euclidean Cartesian
normal variables, including the same substitution on differentials.
As in [Solutions §1](../RingPerturbations/Solutions.md), convergence
near the section and rotation invariance give a regular boost-invariant
metric agreeing on the exterior. Reality, the Lorentzian signature,
the two commuting isometries and vacuum follow by continuation and
openness. More explicitly, invariant analytic coefficients in the two
null variables are power series in their product, times the monomials
needed to balance the fixed tensor weights. Thus shrinking the product
interval and using a finite cover of the compact section extends the
metric along the full branches. The boost generator is
$T+\Omega_\psi(z)V$, with nonzero surface gravity $\kappa(z)$.
