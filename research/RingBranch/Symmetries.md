# Ruling out every additional infinitesimal isometry

In fact the full global Killing algebra on the exterior, without a
commutation requirement, has dimension two on the punctured small
branch.

## 1. The background

First consider fields commuting with $T$ on a balanced doubly spinning
ring. They preserve $X_0=g(T,T)$ and $Y_0=|dX_0|_g^2$.
Use $(x,y),\lambda,\nu,H,G$ of
[Rings §1](../TimelikeTubes/Rings.md), with scale set to one. Then
$$
   X_0=-H(y,x)/H(x,y),\quad
   Y_0=\frac{(x-y)^2(1-\nu)^2}{H(x,y)}
        (G(x) X_{0,x}^2-G(y) X_{0,y}^2).
$$
Write $c=\nu^2+6\nu+1$ and $e=(1-\nu)^2(1+\nu)$.
The Jacobian in these variables at $(1,-1)$ is
$$
  \frac{128\lambda^3(\nu+1)(\lambda-\nu-1)^2
            ((\lambda c)^2-e^2)}{(\lambda+\nu+1)^{12}} .
$$
If $\lambda=e/c$, its rational evaluation at $(1,0)$ is
$$
 \frac{(\nu-1)^7 c^4
 (89\nu^7+767\nu^6+1749\nu^5+1091\nu^4+331\nu^3+61\nu^2+7\nu+1)}
       {32(\nu+1)^9(3\nu+1)^6}.
$$
These identities are checked in [check.py](check.py). The second
evaluation is only a test of a rational identity, with no assertion
of a physical point there. In either case the two differentials are
independent on a dense open subset of the principal base. The field
has zero base component there and thus throughout the principal
region. The mixed Killing equations imply base independence of the
orbit components. The remaining equations on one orbit are the flat
Killing equations for a constant nondegenerate metric. The lifted
field is affine. Periodicity and commutation with $T$ kill all three
linear columns. Thus the commuting algebra consists precisely of the
three constant orbit fields.

For any global Killing field $Y$, $\operatorname{ad}_T$ is nilpotent
on the entire algebra, by the jet limit of
[Continuation §3](../StationaryLimit/Continuation.md#3-extracting-a-commuting-field).
On an end slice $Y=O(\rho)$ and $\nabla Y=O(1)$. Indeed along each
radial ray in parallel frames the system is first differentiation of
$Y$ by $\nabla Y$ and differentiation of $\nabla Y$ by $O(\rho^{-4})Y$.
The frames and their inverses are bounded by the integrable Cartesian
connection coefficients. Starting at large $R$, integrating the first
equation bounds $|Y|/\rho$ by initial bounds plus a constant times
$\sup|\nabla Y|$ up to the radius in question. The second equation
then costs $O(R^{-2})$ times the same supremum and allows absorption.
All initial bounds are uniform on the sphere at $R$. In particular
$[T,Y]$ is bounded there and along the end since $\nabla T=O(\rho^{-3})$.
A last nonzero iterated bracket of positive order would be a commuting
field bounded at infinity. No nonzero rotation combination is bounded
there, so this would give $[T,W]=c_0 T$ for a Killing field $W$ and
$c_0\ne0$. But $W X_0=-2c_0 X_0$ while the left side tends to zero by
the linear growth bound. This is impossible. Hence all background
Killing fields commute with $T$.

## 2. No symmetry lost by taking a derivative of the family

Work on the fixed open exterior with its original stationary
coordinates. On each compact subset the branch metric $g_\epsilon$
is differentiable in sufficiently high order with derivative $u_*$
at zero, by [Branch](Branch.md). In particular the parameter change
has zero derivative. The fields $T,V$ are fixed. Consider all global
Killing fields for these metrics, determined by a single value and
first derivative at a fixed interior point $p$.

For precision, identify the jet spaces $T_pD\oplus\mathfrak{so}(T_pD,g_\epsilon)$
smoothly with a fixed finite dimensional vector space, for instance
by using the covariant two-form for the derivative. Initial data
of global Killing fields are exactly those fixed by Killing transport
around **all** piecewise smooth based loops. This follows from the
Killing connection and path independence, see
[Continuation §2](../StationaryLimit/Continuation.md#2-removing-the-exceptional-set-without-a-monodromy-assumption).
At zero finitely many loops already have the same joint fixed space
$P$, by finite dimensionality. Their combined differences from the
identity have a strictly positive lower norm bound on $P^\perp$ for
any auxiliary Euclidean norm. These finitely many matrices vary by
$O(|\epsilon|)$ by ordinary differential equation dependence. Thus
each unit jet of a global Killing field for $g_\epsilon$ has distance
$O(|\epsilon|)$ to $P$.

If there were additional fields at nonzero $\epsilon_n\to0$, choose
unit jets $b_n$ orthogonal to the two jets of $T,V$ there. Write
$b_n=p_n+\epsilon_n c_n$ with $p_n\in P$ their orthogonal projections.
Pass to a subsequence with $p_n\to p_0$, $c_n\to c_0$. Then $p_0$
is a unit background jet perpendicular to the two limiting jets.
Let $Y_n$ be the corresponding actual fields, $Z_n$ the background
fields of jets $p_n$, and $Z_0=\lim Z_n$. On each chart,
$$
                     (Y_n-Z_n)/\epsilon_n\longrightarrow Y_1
$$
in at least $C^1$. Indeed transport along a fixed path to the chart
and a smooth family of local paths to its points. For the $p_n$
part use the difference quotient of the transport matrix and for the
$c_n$ part use continuity. The chart limits coincide on overlaps
because the quotients do, so $Y_1$ is a global field. Taking the
difference of the Killing equations gives
$$
               \mathcal L_{Y_1}g_0=-\mathcal L_{Z_0}u_* .
$$
The differentiated Killing identity makes $Y_1$ smooth as well.
By §1 the angular part of $Z_0$ is independent of $V$, so the right
side is a nonzero real combination of the two fundamental phase
directions. This contradicts the non-gauge assertion in
[Solutions §3](../RingPerturbations/Solutions.md#3-a-gauge-vector-cannot-account-for-the-mode).
That assertion allows even nonstationary changes of coordinates.

Thus for all sufficiently small nonzero amplitudes the only Killing
fields are in the span of $T,V$. Both are complete. With $h=p/q_0$
in lowest terms, the primitive axial field is
$p\partial_\phi+q_0\partial_\psi$, with period $2\pi$. No combination
with nonzero time coefficient has a closed orbit in the exterior.
In particular the identity component of the isometry group is
$\mathbb R\times U(1)$.
