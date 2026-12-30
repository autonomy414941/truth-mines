# Propagation and the spread in the null directions

Write
$$
   N=\{(x,p)\in C:q_x(p,p)=0\},\qquad
   M(H)=\max_N H .
$$
Thus a whole segment from zero to each nonzero member of $N_x$
is in $N_x$. All of $C_x$ is its convex hull. Use the same
analyticity hypotheses as in [Contact](Contact.md) and continue
to suppose there is a nonanalytic point.

In this file $H$ can be **any** smooth even positive function off zero
homogeneous of degree one, extended continuously by zero. In particular
its restriction to the null directions can vary rapidly with angle.
A maximum of $H$ on $N$ need not be a maximum on $C$.

## 1. A support estimate in a spacetime frame

Write $E(p)=|p(e_0)|$ on the null cone for the energy in a smooth
stationary future timelike unit field $e_0$. For the calculations
in each local orthonormal coframe orient the null covectors by taking
the representative $(r,r u)$, $r=E(p)>0$, $|u|=1$. This convention
just makes the **time component of the covector** positive. In
particular the sign is fixed on every nonzero null line. The
frame can be a full spacetime frame, even at the stationary limit
where the spatial block $q$ is degenerate. Any two representatives
in this frame satisfy
$$
             g^{-1}(p,z)=-E(p)E(z)|u_p-u_z|^2/2.                   \tag{1}
$$
Extend $H$ to a positive smooth degree-one function near these null
directions of the full spacetime bundle, agreeing on spatial covectors,
for example by projection near spatial directions and patching to an
auxiliary norm elsewhere. Only compact sets of unit directions over
the core are used. The extension is understood to be even.

At a nonzero point $(x,p)$ with $H(x,p)=M(H)=M$, extend
$p$ locally to a null field $p(y)$ in this frame with constant energy
and constant angular coordinates. It need not annihilate $T$ away
from $x$. For a real number $L$ consider the linear form
$$
       \ell_y(z)=d_p H(y,p(y))z+
                          L g_y^{-1}(p(y),z)/E(p).                \tag{2}
$$
At $(x,p)$ it equals $H$. To first order on **all** null covectors
the two functions agree there. Indeed by homogeneity the first term
is the linearization in the angular coordinates times energy,
and the second vanishes to second order by (1). In particular
$G\ell=GH$ at $(x,p)$ when restricted to spatial covectors. The
orbit used for this derivative exists even when the set of spatial
null covectors has a singularity.

There are constants $L_0>0$, $0<\eta<1$, $c>0$, $K<\infty$ depending
only on the smooth function and the background on compact sets, so
that for $L=L_0$, $\theta=|u_z-u_{p(y)}|$,
$$
 \begin{split}
       |\ell_y(z)|&\le K E(z),\\
       0<\ell_y(z)&\le H(y,z)-c E(z)\theta^2
                                       \qquad(\theta\le\eta) .     \tag{3}
 \end{split}
$$
Use Taylor's theorem on a compact set of angular coordinates,
then choose $L_0/2$ larger than the uniform quadratic remainder
bound. Decrease $\eta$ using the uniform positive lower bound for
$H/E$. All constants can be common to a smooth compact family of
tests with a uniform positive lower bound on unit directions.

Suppose $|\ell_x(z)|<M$ for all nonzero $z\in N_x$ with
$\theta\ge\eta$. Then this strict gap holds uniformly for those
directions over a sufficiently small base neighborhood, by compactness,
also including zero by continuity. Add to $\ell_y^2$ a sufficiently
small positive multiple of the squared Euclidean length of the projection
off $p(y)$ and restrict to spatial covectors. The resulting positive
quadratic form $h$ still satisfies $\sqrt h\le M$ on $N$ over
the neighborhood. In fact use (3) and the squared projection bound
$C E(z)^2\theta^2$ near the chosen line, and the strict gap elsewhere.
The form touches at $p$, with $Gh=2M GH$ there. Patch it by a
convex combination to a small global positive form below $M^2$
on $N$. Since $\sqrt h$ is convex on each fiber its maximum
over $C$ equals that over $N$. Now (1) of
[Propagation](Propagation.md) gives
$$
                             GH(x,p)=0 .                           \tag{4}
$$

In particular, (4) holds if $C_x$ has rank one, meaning its
linear span has dimension one. This conclusion at the point
requires no rank hypothesis at neighboring points.

## 2. Two consequences with no regularity of the fibers

If all the fibers have rank at most one, use (4) at every
maximizer for arbitrary $H$. The whole proof of (2) in
[Propagation](Propagation.md) applies to $M(H)$ and
$E_N(H)=\{H=M(H)\}\cap N$ with **no** interval restriction on
the pullbacks other than existence of the cutoff flow. Thus for
every real $t$,
$$
  M(H\circ\Phi_t)=M(H),\qquad
  E_N(H\circ\Phi_t)=\Phi_{-t}E_N(H).                               \tag{5}
$$
In fact $\Phi_t N=N$. To see this, for each endpoint $p\ne0$
of a radial segment take a sequence of $H$ concentrated near the
two unit directions at its base point, equal to energy there
and bounded above by energy on the null cone. Use smooth angular
and base bumps times a positive smooth extension of energy off
the cone, with a small positive floor in the bump factor. Every
limit of maximizers is then the chosen endpoint or its opposite,
since their energies are at least $E(p)$. Apply (5), compactness
and homogeneity, and reverse time. The cutoff may be taken identically
one near the base of all nonzero members of $N$ since they lie
over $\mathcal F$. Thus any nonzero point gives a full trapped
projected ray with the actual transported momentum bounded above.
The momentum need not be bounded away from zero at infinite time.

Here is a quantitative alternative **without** the rank assumption.
Suppose no full projected null ray at zero stationary energy lies
over $\mathcal F$. Then there is a single smooth positive $H$ as
above for which $GH\ne0$ on all the nonzero null directions over
$\mathcal F$. Indeed use the separation construction in
[Escape §1](../WavePackets/Escape.md) and take $H=r\exp b$ with
$r$ the auxiliary norm there. Its large angular variation is allowed.
If there are no such null directions, nonanalyticity is already
excluded by Contact. One can use any given compact testing set
containing $\mathcal F$ and nontrapping there instead.

At **each** maximizing point $(x,p)$, with our sign convention,
there must therefore be another $z\in N_x$ with
$$
     |u_p-u_z|\ge\eta,\qquad E(z)\ge M/K,\qquad
                          |\ell_x(z)|\ge M.                        \tag{6}
$$
Otherwise §1 proves (4). Since $E(p)\ge M/\sup(H/E)$ and
$M\ge \inf(H/E)\max_N E$, both momenta have a fixed positive
fraction of the largest energy in the profile, and (1) bounds
their absolute mutual pairing from below by a positive multiple
of $(\max_N E)^2$. In particular the projection point in (6)
is strictly in the ergoregion. A timelike $T$ has no null
annihilator and at a null $T$ there is only one such line.

## 3. Resolving the second line with control of angular variation

Assume $(x,p)$ is a maximizing point for $H$ and that for some
$L$ (possibly different from $L_0$), the form in (2) satisfies
$$
                |\ell_x(z)|<M
         \quad(0\ne z\in N_x,\ z\notin\mathbb R p).                \tag{7}
$$
If the fiber has rank two this is **automatic**. Indeed two
independent null covectors have nonzero mutual pairing by (1).
Their span contains only those two null lines by expanding the
quadratic form. Choose $L$ making $\ell_x$ zero on the other
line. The divided expression in (2) was chosen to work at any
scale.

Take the nontrivial case of at least two lines. Then $q p\ne0$.
Use centered local coordinates $(s,b)$ with $b\in\mathbb R^3$
and $\partial_s=q p$ at the center. The following condition
only concerns nearby comparable directions of $N$. Assume that on
some neighborhood of $(x,p)$
$$
   \sup\{ |u_z-u_p|:\ (y,z)\in N\ \text{in the neighborhood},
                   \ |s(y)|\le R,\ |b(y)|\le R^{3/2}\}
                          =o(\sqrt R)                              \tag{8}
$$
along a sequence $R\downarrow0$. Here take representatives of
the indicated sign and use the same smooth frame. Changing the
smooth frame adds at most a fixed factor on angles and an $O(R)$
error from the base. For example (8) follows from a bound
$C(|s|^\beta+|b|^\alpha)$ with $\beta>1/2,\ \alpha>1/3$. No
base differentiability of a line or continuity of its amplitude
is assumed. It suffices to check (8) near the endpoint in question.

Under (7) and (8), (4) holds. To prove this fix the positive
quadratic form $h_*=\ell_y^2+$ the squared projection off $p(y)$,
with any fixed positive coefficient for the projection. At $x$
we may need to decrease this coefficient for the other directions.
In fact (8) implies that $p$ is isolated in angle among comparable
members of $N_x$ in the chosen neighborhood. On the rest of the
compact fiber, away from the two endpoints, $|\ell_x|$ has a
strict gap below $M$ by (7) and homogeneity, taking both signs.
Decrease the coefficient so that the same is true for
$F_*=\sqrt{h_*}$. In the neighborhood of the endpoints on $N_x$
there is only the chosen line. Thus the only maximizing points
at the center are $\pm p$. On nearby null directions in the
shrinking boxes (8), Taylor's theorem gives
$$
           F_*(y,z)\le H(y,z)+O(|u_z-u_p|^2)\le M+o(R).
$$
Use compactness to retain the strict gap outside the two
neighborhoods over these boxes. At $(x,p)$ the $G$ derivatives
of $F_*$ and $H$ still agree.

Choose $\epsilon_R>0$ tending to zero slowly enough that
$\log(F_*/M)\le\epsilon_R R$ on nonzero $N$ in these boxes.
Maximize there the modified norm
$$
       F_R=F_*\exp\big(-2\epsilon_R(s^2/R+|b|^2/R^2)\big).
$$
Its value is $M$ at the center and strictly less on the boundary.
Its maximum over the box is attained at an interior nonzero
point $(y,z)$ of $N$ tending, up to sign, to $(x,p)$. Extend
$F_R^2$ to a global positive quadratic form by a convex combination
with a sufficiently small form on a boundary strip, keeping that
maximum. As before, the maximum over $C$ agrees, hence
$G\log F_R=0$ there by Propagation. At this maximizing point
$Gs=O(1)$ and $Gb=O(R+|u_z-u_p|)=o(\sqrt R)$ because $b$
annihilates the central velocity and the energies are bounded.
The cost in the derivative of the exponential factor in logarithms
is therefore $O(\epsilon_R)$, including the $b$ term with its
larger gradient. Passing to the limit gives (4).

As a result if all fibers have rank at most two and (8) holds
at the endpoints of every rank-two fiber, the entire conclusion
(5), including invariance of $N$, holds. In particular a nontrapping
core with failure of analyticity must give either a fiber of rank
at least three or failure of (8) at a rank-two fiber. For a
specific escape $H$ as in §2, this alternative holds at every
maximizer, with the comparable separated direction in (6).
A rank-two fiber at which a proposed line field merely has a
continuous modulus is not covered by the powers in (8).

## 4. The cost of hiding a null vector

The algebraic obstruction of a *nonextreme* null vector in the
convex hull is different from failing to have a smooth supporting
form above. To express a nonzero null vector with vectors on
**other** null lines takes at least three such lines by the
two-line calculation above. After normalizing by energy and
orienting the null vectors, write
$$
 (1,u)=\sum_i \sigma_i c_i(1,u_i),\qquad
           \sigma_i=\pm1,\quad c_i>0,\quad |u|=|u_i|=1 .
$$
If $S=\sum_i c_i$, then
$$
 S-1=2\sum_{\sigma_i=-1}c_i,\qquad
 \sum_i c_i|u_i-u|^2
   =2\sum_{\sigma_i=-1} c_i |u_i-u|^2\le 4(S-1).                   \tag{9}
$$
For the equality, the signed sum of the squared distances vanishes
by the time and space components. In particular some negative
sign is required and $S>1$ when all the lines differ from the
output. The upper bound in (9) is sharp. In a two-dimensional spatial plane take
$u=e_1$, use two positive directions making angles $\pm\theta$
with $u$ and the negative input $-u$, with coefficients
$1/(1+\cos\theta)$ on each of the two positives and
$(1-\cos\theta)/(1+\cos\theta)$ on the negative, $0<\theta<\pi$.
Then $d^2=2(1-\cos\theta)$, $S=(3-\cos\theta)/(1+\cos\theta)$.
Here $d$ is the smallest separation of an input direction
from $u$.

More precisely the **optimal** bound for fixed separation is
$$
                        S\ge (4+d^2)/(4-d^2).                     \tag{10}
$$
Indeed the positive contributions to the squared distance sum
are at least $d^2(S+1)/2$ and equal the negative contributions,
at most $4(S-1)/2$. This gives (10) and excludes $d=2$.
The example realizes (10). At $\theta=\pi/2$, it says
$(1,e_1)/3$ lies in the symmetric convex hull of the three
null vectors $(1,e_2),(1,-e_2),(1,-e_1)$. No such counting
argument by itself justifies propagation up to loss of extremality.
The smooth upper contact condition was essential in §§1–3.
