# Fredholm theory including the zero angular frequency

Fix $h>1$ rational, $k>0$ with $k,hk$ integral. Take $z$ near the
first crossing $z_k$ of [RingThreshold](../RingThreshold/README.md),
with $z<z_c$. Take $k$ sufficiently large as in that theorem.
In particular the span of $T,V$ contains a timelike direction everywhere
in the exterior. The estimates here are local in $z$ around this **fixed**
$z_k$. They need no lower bound for the ellipticity constant as $k$ grows.

Work on the real spaces of [Spaces](../RingPerturbations/Spaces.md)
with the following symmetries on *all* bundles, including gauge
covectors.
$$
   \mathcal L_T=\mathcal L_V=0,\qquad
   (\phi\mapsto\phi+2\pi/k)^*=1,\qquad I^*=1 ,
   \qquad I:(t,\phi,\psi)\mapsto(-t,-\phi,-\psi).
$$
On the polar disc $I$ reverses both the polar angle and the two
co-rotating angles. The reality condition after the complex substitution
is invariance by the antilinear involution in Spaces §1. The two
involutions commute. The real subspace, or its complexification when
taking Fourier transforms, is used throughout. All required projections
are bounded in each of the fixed Sobolev norms, by averaging over compact
actions or the two-element involutions, with the real projection used
on the underlying real vector space. The bundle identifications in
Spaces §2 respect these conditions. Write $H^j$ for the norms there
also at higher integer orders. Use the order-zero inner products to
identify dual densities and sections. In particular $E$ below denotes
the operator of the Einstein *pairing* to dual sections.

## 1. The positive gauge

We claim
$$
  \|b\|_1\le C\|\mathcal K b\|_0,\qquad
  D\mathcal K:H^{j+2}\longrightarrow H^j
            \ \text{is an isomorphism}\quad (j\ge0).              \tag{1}
$$
The high-character argument of [Gauge](../RingPerturbations/Gauge.md)
does not absorb the order-zero errors on the full space here.

First use the flat limiting model at infinity. Absorb the constant
spatial scale into Cartesian coordinates and set $s=\log\rho$. Use
Cartesian components for $b$ and $\rho u$. The limiting positive
norms are translation invariant in $s$, and the gauge operator on
these components is $\rho\mathcal K_{\rm flat}$. Fourier transforming
in $s$ gives a uniform first-order lower bound in these symmetries.
In detail, the full symbol is injective on the unit sphere at every
point of the cylinder. Freezing on charts of the compact $S^3$ gives
$$
   \|\nabla_{S^3} f\|+|\tau|\|f\|
        \le C(\|\mathcal K(\tau)f\|+\|f\|)
$$
in order-zero norms at the frequency $\tau$, using Plancherel in
the chart with $\tau$ held fixed. The last term is absorbed for
large $|\tau|$. On a bounded interval failure would give a sequence
of unit order-zero norm, with bounded first norm and image tending
to zero. Rellich compactness gives a nonzero kernel at a limit
frequency, so $\rho^{i\tau} f$ is a stationary flat Killing covector
on the punctured flat space times time. Such a field is affine by
the differentiated Killing equation, hence constant by boundedness
(the angular field is smooth by ellipticity). A constant spatial
covector invariant by $V$ is zero since both rotation weights are
nonzero. A constant multiple of $dt$ is excluded by $I$. This
proves the estimate on the entire limiting cylinder and, by
perturbation, on the far end for supported fields.

The local estimate on the remaining compact charts, including the
complex disc, is as in Gauge §1. Cutting between the estimates gives
(1)'s first estimate up to an extra local order-zero norm on a compact
set. The kernel is zero. Indeed an $H^1$ Killing covector is smooth
and has $|b|+\rho|\nabla b|=o(1)$ by interior estimates on the
uniform end charts and the summable squared norms. In Cartesian frames
along radial lines $\nabla^2 b=\mathrm{Rm}*b$ for the differentiated
Killing equation, $\Gamma=O(\rho^{-3})$ and
$\mathrm{Rm}=O(\rho^{-4})$. For $M_R=\sup_{\rho\ge R}(|b|+\rho|\nabla b|)$
integration from infinity first gives $|\nabla b|\le C\rho^{-3}M_R$,
then $|b|\le C\rho^{-2}M_R$. This forces $M_R=0$ for large $R$,
hence $b=0$ by Killing transport. Rellich compactness removes the
compact error by contradiction. Lax–Milgram for the positive square
and ordinary elliptic regularity, with equivariant tests as in Gauge,
give the second assertion of (1). These last arguments give the same
isomorphism on the complete flat model cylinder.

## 2. Control of the stationary equation on the complete end model

On the complete limiting cylinder
$$
                   \|u\|_1\le C(\|Eu\|_{-1}+\|Du\|_0).             \tag{2}
$$
Here $E$ comes from the unweighted flat spacetime Einstein integral
per unit time, with the cylindrical dual convention. To see this,
the norm of $\rho u$ in cylindrical $H^1$ is equivalent to the
homogeneous spatial $\dot H^1(\mathbb R^4)$ norm of the physical
Cartesian components of $u$. The upper bound uses Hardy's inequality
$\|u/\rho\|_{L^2(dx)}\le\|\partial u\|_{L^2(dx)}$, and the lower
bound follows by differentiating the scaled components. The completed
spaces agree since smooth compactly supported functions may be cut
off near the omitted origin at arbitrarily small cost in this norm.

In the spatial Fourier transform, project $u$ orthogonally with a flat
positive metric onto the symbol range of $\mathcal K_{\rm flat}$.
Write $u=\mathcal K_{\rm flat}b+w$ correspondingly. For every nonzero
spatial frequency this range equals the kernel of the flat Einstein
symbol, by (8) in Gauge. On its complement one has a uniform lower
bound on the unit frequency sphere. Thus
$$
  \|w\|_{\dot H^1}\le C\|E u\|_{-1},\qquad
  \|\partial^2 b\|_{L^2(dx)}\le C\|u\|_{\dot H^1}.
$$
All projections and the symbol inverse on its range are equivariant,
so the dual norm on the given symmetries suffices. To justify $b$,
use smooth radial frequency truncations away from zero and infinity
first. Its Cartesian component averages on each sphere vanish, by the
same argument excluding constant covectors in §1. Poincaré on
the sphere and Hardy applied to $\partial b$ therefore give
$$
  \|b/\rho^2\|_{L^2(dx)}
    \le C\|\partial b/\rho\|_{L^2(dx)}
    \le C\|\partial^2 b\|_{L^2(dx)}.
$$
These estimates also hold on differences of truncations and control
the complete cylindrical $H^2$ norm of $b$. Thus the splitting is
valid in the stated spaces. By (1) on the model,
$\|b\|_2\le C(\|Du\|_0+\|Dw\|_0)$ and $\|Dw\|_0\le C\|w\|_1$,
which proves (2). This argument is needed at the particular weights
$\omega^2,\omega^4$ of Spaces, where constant gauge covectors would
otherwise cause a zero frequency problem.

## 3. The Fredholm operator

The coefficients converge at infinity with bounded scaled derivatives
of every order to the model coefficients. Thus (2) holds also for
fields supported far out by a small-operator-norm perturbation,
using extended cutoffs for the tests. On the remaining compact charts
the joint estimate for $(E,D,\mathcal L_V)$ follows from the timelike
span and the disc estimate in Gauge §3. Combining these estimates
by cutoffs gives
$$
           \|u\|_1\le C(\|Eu\|_{-1}+\|Du\|_0+\|\chi u\|_0)
$$
for a compact cutoff $\chi$ which may include the polar center.
Commutators of $E$ with cutoffs have order one and map local $L^2$
to $H^{-1}$. The reflected disc tests can be localized with invariant
cutoffs. By (1), testing the Hermitian form (4) of Spaces on
$\mathcal K (D\mathcal K)^{-1}Du$ gives exactly estimate (7) of Gauge,
including here the zero character. Consequently
$$
           \|u\|_1\le C(\|B_z u\|_1+\|\chi u\|_0).                 \tag{3}
$$
The last operator is compact. This implies finite kernel and closed
range by the subsequence criterion, and self-adjointness gives index
zero. Equivalently the density operator $L_z$ of the same form is
Fredholm from $H^1$ to $H^{-1}$, with kernel solving $Eu=Du=0$.

For any integer $j\ge2$ it is Fredholm of index zero also from $H^j$
to $H^{j-2}$, with the same kernel and solvability conditions given by
pairing with this kernel. In fact if $L_z u=F$ weakly, $F\in H^{j-2}$,
testing on $\mathcal K b$ gives
$$
             (D\mathcal K)^*Du=\mathcal K^*F
$$
in distributions, using the positive order-zero pairings. Thus
$Du\in H^{j-1}$ by elliptic regularity starting with $Du\in L^2$,
since the right side is in $H^{j-3}$. We get $Eu=F-\mathcal K Du\in
H^{j-2}$. The joint elliptic estimates then give $u\in H^j$. For
example undo the order-zero density factors and reflected test on
the disc to obtain the ordinary complex equation before composing
the joint system with adjoints, as in
[Solutions §1](../RingPerturbations/Solutions.md). All projections
are bounded and equivariant, so the equations hold against full
local tests for these operators. Uniform boxes on the end give the
global regularity by summation. In particular kernel elements are
smooth and obey $\partial^i u=O(\rho^{-1-i})$ by embedding on those
boxes. The linear analytic conclusion at the disc is that of Solutions §1.
