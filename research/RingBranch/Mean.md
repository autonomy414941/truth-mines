# The invariant character at fixed temperature and angular velocities

Fix a subextremal balanced doubly spinning ring, $0<b<a<1$, and use
[the spaces and gauge](../RingPerturbations/Spaces.md). Take real tensors
invariant by $T$, both rotations and the simultaneous reversal
$$
                 I:(t,\phi,\psi)\longmapsto(-t,-\phi,-\psi).
$$
The scale and $(a,b)$ here are fixed. In particular the disc condition
uses the **background** surface gravity and angular velocities.

**Claim.** Every such solution of $Eu=0,\ Du=0$ in $H^1$ is zero.
The proof only needs smoothness in the polar variables (with the usual
return to a boost at the bifurcation surface) and, on the end in Cartesian
frames, $\partial^j u=O(\rho^{-1-j})$ for each fixed $j$. These follow
from [Fredholm](Fredholm.md), or directly from the joint elliptic
estimates for the fixed zero character. The proof concerns the actual
linearized equation. Nonlinear uniqueness at fixed rod lengths would
not by itself imply the claim.

## 1. Two sets of four data

By reversal there are no base-orbit terms in the metric or in $u$.
Write $\Lambda$ for the orbit Gram matrix, $b_0$ for the Riemannian
base metric, $f$ for the axial Gram matrix, and $A=f^{-1}g(m,T)$ for
the two angular shifts, where $m$ lists the two axial fields. On the
open base put
$$
 R=\sqrt{-\det\Lambda},\qquad dZ=*_{b_0}dR,\qquad
 d\chi_i=\star_g(m_1^\flat\wedge m_2^\flat\wedge dm_i^\flat).
$$
Use compatible signs for all comparisons. The canonical Weyl coordinates
$(R,Z)$ map the open base to $R>0$. The orbit vacuum equation gives
$\Delta_{b_0}R=0$ by taking the trace. The twist equations are closed by
the Killing identities and vacuum. We use the reduction in
[Hollands and Yazadjiev §4, in particular (37), (42)–(47), (52)](https://arxiv.org/abs/0707.2775)
on the background. The Weyl coordinate map here is also explicit in
[Chen, Hong and Teo (CHT), (2.14), (2.19)](https://arxiv.org/abs/1108.1849).
The corresponding **first variations** $\dot R,\dot Z,\dot\chi$ exist
without integrability of $u$ into a family. Differentiate the determinant
and both differential equations, including the Hodge stars. The right
sides of the latter equations are closed by the linearized equations.
The open base is simply connected.

In the order of CHT Fig. 2 the rods are an infinite $\phi$ axis, a
horizon, a finite $\phi$ axis and an infinite $\psi$ axis. Use the two
differences of consecutive endpoint $Z$ values and the two differences
of $\chi_i$ across the horizon as linear data, meaning their first
variations. Each $\chi_i$ is constant on each connected set of axes.
The formula for the jumps is $\Delta\chi_i=4J_i/\pi$ up to orientation,
by [Lucietti and Tomlinson (11)–(14)](https://arxiv.org/abs/2008.12761).
For a comparison solution with a conical defect this follows directly
by integrating on a large sphere from one infinite rod to the other.
No integration through the defect is required. For $u$ we can use the
twist differences themselves without assuming any formula relating
them to an asymptotic expansion.

Use the CHT family with $(\mu,\nu,\lambda,\varkappa)=(a,b,t_0,L)$.
Here $t_0$ is a parameter, $L>0$ the length scale, and $\lambda,\nu$
in that paper differ from the usual balanced parameters. The balanced
locus $t_0=2a/(1+a^2)$ gives precisely the backgrounds, with balanced
parameters $(a+b,ab)$ and squared scale $2L^2$ in the convention of
[Rings](../TimelikeTubes/Rings.md), by CHT App. B.1. All parameters
are interior in (3.5) there. These comparisons are only needed to
first order on the open base and in limiting expansions on its
boundary. Use the exact vacuum solution on that open set.

Two maps have nonsingular differential at every such background.

* The map to the two finite lengths and $J_\psi,J_\phi$. Indeed the
  three endpoints are $(-q L^2,q L^2,L^2)$ up to translation,
  $q=(a-b)/(1-ab)$. The lengths determine $L,q$ smoothly. With $L$
  fixed, take the log derivatives of $q,J_\psi^2,J_\phi^2$ in
  $a,b,t_0$ using CHT (4.3) **before** imposing balance. The resulting
  determinant at balance has no zero.
* The map to the cone coefficient $\kappa_E$, surface gravity $\kappa$,
  and angular velocities $\Omega_\psi,\Omega_\phi$ in CHT (3.6)–(3.7).
  Indeed $\kappa_E=1$ on the balanced locus and there
  $$
   \partial_{t_0}\kappa_E^2=
      -\frac{2(a+b)(1+a^2)^2(1-ab)}{a(1-a^2)^2(1-b^2)} .
  $$
  On that locus use
  $$
    L^2\Omega_\psi^2=\frac{(1-a)(1-b)}{4(1+a)(1+b)},\quad
    \frac{\Omega_\phi^2}{\Omega_\psi^2}
       =\frac{b(1+a^2)^2}{a(a+b)^2},\quad
    \frac{\kappa^2}{\Omega_\psi^2}
       =\frac{(1-a^2)(a-b)^2(1-ab)^2}{4a^2(a+b)^2(1-b^2)}.
  $$
  The last two log derivatives in $(a,b)$ give a nonsingular two by two
  matrix. The first quantity recovers the scale using $\Omega_\psi$.

Here and below the dimensions of squares cause no loss since both
momenta, both velocities, the cone coefficient and $\kappa$ are nonzero.
For a reproducible polynomial certificate for these determinant tests,
[check.py](check.py) gives the input functions, differentiation and
factor tests over the rationals. For every nonconstant factor other
than $a-b$ up to sign in the numerators and denominators, of bidegree
$(n,m)$, it forms
$$
      (1+A_0)^n(1+B_0)^m P(A_0/(1+A_0), B_0/(1+B_0)).
$$
The nonzero coefficients have a single sign. The factors of total degree
above two give 6 and 42 terms for the first determinant and 10 for the
second. Thus the certificate works everywhere in $0<b<a<1$.

Choose a parameter tangent in CHT matching the first set of four
variations for $u$. Subtract its variation. In taking this difference
identify the base rectangles by regular coordinates keeping the rods
fixed, and use physical asymptotically Euclidean coordinates at infinity,
so a scale change contributes no change to the leading flat metric.
For example the change keeping $X,v$ fixed from
[Spaces](../RingPerturbations/Spaces.md) has a constant scale at
infinity. A dilation on the end, cut off smoothly toward the interior,
corrects it. Keep the orbit fields with their original normalizations.
We use a dot from here on for this **difference**. Choose the additive
constants so $\dot Z$ vanishes at all three corners and $\dot\chi$
vanishes on all axes.

## 2. Differentiating at fixed Weyl coordinates

In the interior define a base vector $B$ by
$$
       B(R)=\dot R,\qquad B(Z)=\dot Z .
$$
For scalars the variation at fixed Weyl coordinates is
$\delta=\dot{\phantom{p}}-B$, and for tensors subtract $\mathcal L_B$.
Then $\delta R=\delta Z=0$, so the base variation at fixed $(R,Z)$ is
conformal by the conjugacy equation. The norm estimates below refer to
the background.

Here are details justifying the limiting calculations, including the
corner values used in §1.

1. Use normal distances $s_i$ up to smooth positive factors at the
   rods, i.e. square roots of the corresponding boundary functions.
   The orbit scalar entries and base coefficients have the smooth
   reflection parities on doubling a normal coordinate. In particular
   a collapsing axial row has a factor $s_i^2$, and the off-diagonal
   entry for two collapsing axes has both factors. At the horizon use
   the smooth polar disc, so the adapted time row has the square
   factor when written with the generator. One may use the generator
   of each comparison metric for these expansions. Its change does
   not affect $f$ or the determinant. The determinant gives $R$ equal
   to the product of the available $s_i$ times a positive smooth even
   function. These statements for $u$ follow to first order from the
   invariant regular tensor Taylor expansions and the fixed polar
   condition. For CHT they follow from (3.1)–(3.7) in square-root
   coordinates, with the local angular normalization on the finite
   axis. In particular the apparent $H(y,x)$ denominator of the
   angular entries cancels **before** taking variations, as verified
   by exact five-variable polynomial division in
   [cancellation.py](cancellation.py). The remaining $H(x,y)$ is
   positive by App. A. The determinant also follows from (2.14),
   (2.19). The null row on the horizon vanishes there by its rod
   direction. The mixed row factors extend to the corners by
   divisibility in the two independent squared variables. The
   leading normal equalities after constant rescaling at a cone or
   using the adapted surface gravity at a horizon are precisely the
   normalizations in (3.6)–(3.7). Thus one has local smooth expansions
   also at adjacent rods, without asserting global regularity of the
   comparisons on the finite rod.
2. The twist one-forms have smooth even scalar primitives in these
   variables. This follows by using regular rotation planes, and at the
   horizon the adapted polar formula with constant complex substitution
   in the Hodge star. The forms are horizontal and invariant, so a
   normal differential has an odd coefficient. The same argument
   uses a locally rescaled angular variable at a cone. Equivalently
   in the interior one has
   $d\chi=\pm(\det f) f *_{b_0} dA/R$.
   The pullback along each axis vanishes by the collapsing factor in
   the twist definition. Thus the primitives extend to the corners
   with compatible constants. Likewise $dZ$ and its variation extend
   by the expression in §1.
3. At a single rod $\dot R=O(s_i)$, and $dZ$ is nonzero tangentially.
   Hence $B$ is smooth, with normal component $O(s_i)$ odd and
   tangential component even. At a corner rescale the two normals
   so the background base metric there is Euclidean. In these coordinates
   $R=c s_1 s_2+O(|s|^4)$ and
   $Z=Z_j\pm c(s_1^2-s_2^2)/2+O(|s|^4)$ for $c>0$. The expansions
   follow by conjugacy and parity. We have
   $\dot R=O(s_1s_2)$ and $\dot Z=O(|s|^2)$, the latter by matching.
   Cramer's rule gives $B^i=O(s_i)$, $\partial B=O(1)$. Indeed
   the denominator is comparable to $|s|^2$, and the numerator
   for $B^i$ has a factor $s_i$ times a smooth function vanishing to
   order two. At either a single or a double rod this proves that
   $\delta f$ retains the bounds by the vanishing factors of its
   entries. For $\delta\chi$ one gains $O(s_i^2)$ at each collapsing
   axial rod and the product $O(s_1^2s_2^2)$ at a double axis. For
   the uncorrected difference use the matched constants and evenness.
   For $B(\chi)$ use the same estimates after subtracting the
   background constant and the bounds on $B^i$.
4. At infinity take physical radius $\rho$, inclination $\vartheta$,
   $s=\sin\vartheta$, $c=\cos\vartheta$. Then
   $R=\rho^2sc(1+O(\rho^{-2}))$,
   $Z=\pm\rho^2(c^2-s^2)/2+o(\rho^2)$, with differentiated
   bounds from conjugacy. Also $\dot R=O(\rho sc)$ and
   $|d\dot Z|=O(1)$, thus $\dot Z=O(\rho)$ by radial integration.
   These estimates and their derivatives on scaled annuli follow
   from the relative $O(\rho^{-1})$ metric variation and axial
   factors in regular polar charts. Inverting gives $|B|=O(1)$,
   $B^\vartheta=O(sc/\rho)$ and $|\nabla B|=O(\rho^{-1})$.
   The extra angular factor follows also from the $R$ equation
   near either pole. Thus the variation of $f$ is relatively
   $O(\rho^{-1})$ uniformly. For instance in the frame of angular
   fields divided by their flat lengths the estimate follows directly
   from the bounded metric variation and the bound for $\nabla B$.
   For the raw twist variation the star formula gives
   $|d\dot\chi|\le C\rho sc$, since the two fields together cost
   $O(\rho^2sc)$, their first derivatives are bounded, and the
   metric and differentiated metric changes cost a relative
   $O(\rho^{-1})$ in the scaled estimates. Integrating in angle
   from the nearer pole gives $\dot\chi=O(\rho^2 s^2 c^2)$.
   The correction $B(\chi)$ obeys the same bound. Indeed the
   background satisfies $A=O(\rho^{-4})$ with scaled derivatives
   from its end expansion. Thus $|d\chi|=O(sc/\rho)$ by the
   shift formula, with the radial component gaining another $sc$
   by parity and the constant axis values.

## 3. The Jacobi equation and the remaining gauge

Use the positive determinant-one matrix
$$
 \Phi=\begin{pmatrix}1&-\chi^t\\0&1\end{pmatrix}^{\!t}
       \begin{pmatrix}(\det f)^{-1}&0\\0&f\end{pmatrix}
       \begin{pmatrix}1&-\chi^t\\0&1\end{pmatrix}.
$$
The bottom-right identity in the triangular matrix is two-dimensional.
By (47) of Hollands and Yazadjiev the matrix is harmonic from flat
three-space in cylindrical coordinates $(R,Z)$ with the angular
variable suppressed, away from $R=0$. Use the target metric
$\operatorname{tr}(\Phi^{-1}d\Phi)^2$, meaning the trace of the
square. The reduction only uses the differential vacuum identities,
so $\delta\Phi$ solves the Jacobi equation at fixed $R,Z$. More
explicitly, differentiate
$\partial_j(R\Phi^{-1}\partial_j\Phi)=0$ in these coordinates,
$j=R,Z$, with zero variation of $R$. The equation holds to first
order since the base metric remains conformal to first order and
the reduced equations follow from vacuum to first order. One may
equivalently make the reduction over the dual numbers on interior
coordinate neighborhoods.

The squared norm
$$
  n=\operatorname{tr}((f^{-1}\delta f)^2)
        +(\operatorname{tr}(f^{-1}\delta f))^2
        +\frac{2(\delta\chi)^t f^{-1}\delta\chi}{\det f}
$$
is subharmonic there. The formula follows by a constant congruence
translating the background $\chi$ to zero at the evaluation point.
For subharmonicity, the Laplacian of half the squared norm of a
Jacobi field $J$ is $|\nabla J|^2$ minus the sum of target sectional
curvature numerators on $(J,d\Phi(e_i))$. These numerators are
nonpositive on the positive symmetric determinant-one matrices,
as can also be seen at the identity from
$R(U,V)W=-[[U,V],W]/4$ on symmetric traceless matrices
(the metric connection on symmetric matrices adds
$-(U\Phi^{-1}V+V\Phi^{-1}U)/2$ to ordinary differentiation).
This is a linearized harmonic-map argument and needs no second
variation of the spacetime.

By §2 the function $n$ is locally bounded up to the entire axis,
including the horizon interval. Indeed at an axial collapse the inverse
has a factor $s_i^{-2}$ in the collapsing direction and the reciprocal
determinant has the product of the inverse squared axial radii. The
squared twist gains suffice even at the double axis. At infinity
$n=O(\rho^{-2})$, since $\det f$ is comparable to $\rho^4 s^2 c^2$
and $\|f^{-1}\|\le C/(\rho^2s^2c^2)$. On a ball of radius $L_0$
in the auxiliary three-space use the subharmonic function
$n+\epsilon\log(R/L_0)$. Apply the maximum principle after excising
a sufficiently thin cylinder, then let $\epsilon$ go to zero, then
$L_0$ to infinity. This gives $n=0$.

Thus $\delta f=\delta\chi=0$. Equation (52) there, or the shift formula,
gives $d(\delta A)=0$. It follows that $\delta A=0$ using the end
along any fixed interior angle. The determinant now gives
$\delta\Lambda=0$. The conformal factor of the base is determined
up to a multiplicative constant by the vacuum base equation. For
clarity, in that equation the right side for the base Ricci tensor is
$$
  \nabla^2\log R+\tfrac14\operatorname{tr}
       (\Lambda^{-1}d\Lambda\,\Lambda^{-1}d\Lambda).
$$
The trace-free part of its variation for
$\delta b_0=2w b_0$ gives
$dw\otimes d\log R+d\log R\otimes dw-
\langle dw,d\log R\rangle b_0=0$, so $dw=0$. The end bounds give $w=0$.
This proves equality of the two variations up to the base Lie derivative.

On the **open** finite axis and horizon rods $B$ is a regular
reparametrization tangent to the boundary. It changes neither the
cone coefficient nor the normalized generator direction or surface
gravity. The smooth fixed-disc condition on $u$ gives zero variations
of both angular velocities and surface gravity. In fact the same
generator vanishes at the bifurcation surface, its linear action on
the normal plane is fixed, and the smooth invariant normal metric
has a single scale factor there. Likewise smoothness at the finite
axis gives zero cone variation. So the comparison tangent has zero
variation of the second set of four data. By §1 it is zero. In the
interior $u=\mathcal L_B g$.

Finally $B$ lifts across each single rod as a smooth vector in the
regular charts. At corners it and its first derivative are bounded
in such charts by §2, including the terms $B^i/s_i$ in polar frames.
It suffices that it is locally $H^1$, which follows by integration
by parts off the codimension-four corner with these bounds. The same
holds in the substituted polar disc. Let $\eta$ be a radial cutoff
equal to one through radius $M$ and zero beyond $2M$, with
$|d\eta|\le C/M$ on the end. Testing $Du=0$ against $\eta B^\flat$
in the positive pairing gives
$$
  \int \eta\,\omega^2|u|_m^2\,d\mu_g
       \le C \|u\|_{0,M<\rho<2M}
          \left(\int_{M<\rho<2M}\omega^2 M^{-2}|B^\flat|_m^2\,d\mu_g\right)^{1/2}.
$$
The second factor is bounded since the spatial dimension is four and
$B=O(1)$. The first tends to zero. This proves the claim without
assuming that the gauge potential lies in the global order-zero space.
