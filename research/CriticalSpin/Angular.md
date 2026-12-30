# Lowest angular energy near the degeneracy

Use $U,Z,W,V,\eta,d_0,b_0$ of [Cut](Cut.md) for the
geometry. Write $m,n$ for the frequencies of $\mathcal L_W$,
$\mathcal L_Z$ divided by $i$ and put
$$
     v=|n|,\quad P=-mn>0,\quad
     \rho=e^{-s},\quad x=e^{s/2},\quad y=\rho v,\quad
     \chi=e^s m,\qquad A_0=(2\sqrt2-1)d_0 .
$$
We need the following estimate only for $P$ in a fixed compact
subinterval of $(0,\infty)$, so $|m|=O(1/v)$ as $v\to\infty$.
Use $\mathcal Q,\mathcal C,R$ of [One-sided, Forms](../OneSided/Forms.md)
computed at the torus average. They act on the angular two-tensor
bundle. The averaged metric is allowed to fail the vacuum equations
and has the same jets.

**Claim.** For any $\epsilon>0$ and $3/2\le\sigma\le\Sigma<\infty$,
on a character as above with $v,s$ sufficiently large, there is
a constant $c_\epsilon>0$ (also allowed to depend on $\Sigma$ and
the data) such that
$$
 \begin{split}
 \langle(\sigma\mathcal Q-\mathcal C)B,B\rangle_M
 \ge{}& c_\epsilon\rho\|\nabla B\|_M^2\\
 &+\big((2-\sigma-\epsilon)\chi^2+2(\sigma-1)P x^2\\
 &\hspace{13mm} -\sigma(A_0+\epsilon)v+
                  (1+\sigma)(b_0-\epsilon)\rho v^2\big)\|B\|_M^2. \tag{8}
 \end{split}
$$
All $M$ pairings are on one fixed cut with its limiting volume
and metric and real parts understood. The letter $B$ from here on
denotes a test tensor. No trace constraint on it is necessary.

## 1. The first-order terms at zero

Let $\mathcal Q_*=\mathcal A_*+\mathcal L_Z^2$ be the time-independent
part of the limiting angular operator, with the singular time
derivative omitted. From [Intrinsic jets, (6)](../IntrinsicJets/Indicial.md)
the differential terms in $\mathcal A_*$ are
$$
          -D^i(U D_i)+2\mathcal A_{Z^\flat-dU}.
$$
Here $D$ is the cut connection and the first-order operator is
$$
    (\mathcal A_Y B)_{ij}
           =Y_{(i}D^k B_{j)k}-Y^k D_{(i}B_{j)k}.
$$
Use $(J\cdot B)_{ij}=J_{(i}{}^k B_{j)k}$ for a two-form $J$.
The remaining terms are bounded endomorphisms. In a fixed compact
subinterval of the principal orbits, near $t_0$, let $\zeta$ be
dual to $W$ with $\zeta(Z)=0$, zero radial component. Then
$$
          D_{E_A}B=i(n\eta_A+m\zeta_A)B-dE_A^\flat\cdot B,
$$
by the Killing property and the Lie derivative. In the Dirichlet
form of the second-order term this gives angular scalar part
$U n^2|\eta|^2$ up to $O(1)$ because $|mn|$ is bounded.
The cross term is the Hermitian endomorphism
$2 i n U\sum\eta^A dE_A^\flat\cdot$ up to bounded terms.
The angular symbol of $2\mathcal A_{Z^\flat-dU}$ adds
$2 i n((Z^\flat-dU)\wedge\eta)\cdot$ up to bounded terms.
Consequently in a parallel orthonormal frame in the $t$ direction
the form of $\mathcal Q_*$ on fields supported there is
$$
 \int_M U|D_t B|^2+v^2 V(t)|B|^2
              +\langle 2 i n\,\Omega(t)\cdot B,B\rangle
       + O\left(\int_M |B|^2+|B||D_t B|\right).                   \tag{9}
$$
The notation means that all three leading terms are integrated.
The parallel frame can be chosen along the perpendicular section
and translated by the group, so components have just the assigned
torus character. The exact scalar $-n^2$ from $\mathcal L_Z^2$
has already been included.

On a three-dimensional Euclidean space $i\Omega$ on one slot
has eigenvalues $0,\pm|\Omega|$. On the symmetric square the
**sum** of the two slot actions equals $2i\Omega\cdot$. Its
extreme eigenvalues are $\pm 2|\Omega|$, both attained by
trace-free complex tensors, the squares of the corresponding
complex null eigenvectors. By [Cut (7)](Cut.md) this gives the
lower shift $-2\sqrt2\, d_0 v$ at $t_0$.

For every small $\epsilon'>0$ the first two terms of (9)
together are bounded below by $(d_0-\epsilon')v\|B\|_M^2$
on a sufficiently small interval about $t_0$. Indeed use
$$
       V(t)=\left(d_0^2/U(t_0)+O(|t-t_0|)\right)(t-t_0)^2
$$
and compare the density with its value at the center. For
constant $U_0=U(t_0)$ and density, expand the nonnegative square
of $\sqrt{U_0}\partial_t+(v d_0/\sqrt{U_0})(t-t_0)$, using
compact support. A sufficiently small fixed fraction of the
radial derivative can also be reserved with an arbitrarily small
increase in $\epsilon'$. This pays for the radial first-order
error up to a bounded term and will allow for cross terms
below. The resulting coefficient of $v$ in the lower bound for
(9) can thus be taken arbitrarily close to $-A_0$.

## 2. First correction and the commutator

For precision the integrated angular expression in (8) is
$$
 \begin{split}
   &\big((2-\sigma)\chi^2+2(\sigma-1)P x^2\big)\|B\|_M^2
                   +\sigma\langle\mathcal Q_* B,B\rangle_M\\
   &\quad+\rho\int_M
      \big((1+\sigma) q_1-\mathcal L_{z_1}a_*\big)(\nabla B,\nabla B)
                  +\mathrm{Err},                                \tag{10}\\
 |\mathrm{Err}|&\le C\left(\rho^2\|\nabla B\|_M^2+
         \rho(1+|\chi|)\|B\|_M\|\nabla B\|_M+
                       \rho(1+\chi^2)\|B\|_M^2\right).
 \end{split}
$$
Here $a_*,z_1$ denote the normalized metric and shift coefficients
of [Critical, Forms](../Critical/Forms.md). To check (10), use
$\mathcal C=\mathcal A'+[Y,\mathcal A]+Y'Y+Y Y'$
with prime here in $s$. The terms involving $i\chi$ are those
in the derivation of [One-sided (4)](../OneSided/Forms.md),
retaining the two displayed scalar terms and using the same
errors for the coefficient $d^{-1}-1=O(\rho)$. In the remaining
terms the order-zero family in $\rho$ is exactly
$\sigma\mathcal Q_*$, since $\mathcal L_Z$ commutes with the
angular operator of the mean. At order one the derivative of a
factor $\rho$ supplies a minus sign, so
$\sigma\mathcal Q-\partial_s\mathcal Q$ gives principal correction
$(1+\sigma)q_1$. The angular commutator contributes
$-\mathcal L_{z_1}a_*$ at this order. All terms of order one
in $\rho$ of differential order at most one are included in
$\mathrm{Err}$. The commutator has differential order at most two
because both leading symbols are scalar. The order-two remainder
is in the stated bound after integration by parts. These estimates
are uniform on a compact $\sigma$ interval and do not differentiate
$\sigma$.

At the critical orbit $\mathcal L_{z_1}a_*(\eta,\eta)=0$.
The flow of $z_1$ preserves $Z,W$ by jet invariance, so the
pullback of $q_*$ evaluated on $\eta$ has a local minimum zero
there. Differentiation proves the assertion.
Consequently on the small principal interval the leading purely
angular scalar contribution of the correction in (10) is bounded
below by
$$
                 (1+\sigma)(b_0-\epsilon')\rho v^2 |B|^2
$$
up to a loss $C\rho(1+v)|B|^2$, by the same decomposition of
$D_{E_A}$ as in (9). The other terms cost at most
$C\rho(|D_t B|^2+(1+v)|B||D_t B|)$. Use the reserved
derivative with small $\rho$ and Young's inequality, losing at
most $C_{\epsilon'}\rho^2(1+v^2)|B|^2$ in addition. In
$\mathrm{Err}$, absorb the products with $\chi$ by a small
multiple of $\chi^2\|B\|_M^2$ and
$C_{\epsilon'}\rho^2(\|\nabla B\|_M^2+\|B\|_M^2)$.
The other terms are absorbed with a small further loss in the
coefficients of $v$ and $\rho v^2$, still retaining a positive
multiple of $\rho\|\nabla B\|_M^2$. Indeed on this interval the
angular derivatives are bounded by $C(1+v)|B|$. This proves
(8) for support near the orbit, choosing all intermediate
tolerances small enough before taking $s,v$ large.

Away from a smaller interval, $q_*$ is strictly positive on the
annihilator of $W$. Add a sufficiently large multiple of $W^2$
to make it uniformly positive there. The added quadratic cost
in the gradient is bounded by $C(1+m^2)\|B\|_M^2$, since $D_W$
differs from $\mathcal L_W$ by a bounded endomorphism. Thus
$\mathcal Q_*$ controls a positive multiple of $\|\nabla B\|_M^2$
up to a bounded term by its principal form, also at the axes.
This suffices for (8) with room to spare, as
$v\|B\|_M\le C(\|\nabla B\|_M+\|B\|_M)$. Combine the two
regions by a fixed invariant partition with sum of squares one.
The product rule for (10) in its displayed first-derivative forms
loses just bounded squared norms, since the terms with a single
cutoff derivative sum to zero and derivatives of the partition
along the torus vanish. This establishes (8).

## 3. Value of the limiting coefficient

For $v\to\infty$ and $P$ bounded away from zero and infinity,
take $s$ such that $y>0$ is fixed. The lowest Rayleigh
quotient of $\mathcal Q$ divided by $v$ tends to
$$
                      -A_0+b_0 y+2P/y                            \tag{11}
$$
in the sense that its difference from this possibly varying
number tends to zero. The lower bound follows by the proof of
(8) with $\mathcal Q$ alone, omitting $-\mathcal C$ and using
$\sigma=1$. This retains $-\chi^2-2\chi n$ and $q_1$ in place
of the corresponding scalar and first-order-in-$\rho$ expressions
in (10). Here $\chi$ stays bounded. For the upper bound take a
cutoff supported in the principal interval, one near $t_0$, times
$$
             \exp[-v d_0(t-t_0)^2/(2U(t_0))]
$$
times a lowest eigenvector of the shift in (9) parallel along
$t$ and translated with the character. The principal stabilizer
is trivial. This defines a smooth tensor, also trace free if
desired. Rescaling by $\sqrt v$ gives the scalar coefficient $d_0$
by the square calculation, and the correction $b_0 y$ by concentration.
Every omitted term divided by $v$ tends to zero by the same
bounds and the Gaussian moments. The scalar $-2\chi n/v$
equals $2P/y$. Thus both the oscillator and the tensor shift
are necessary for this limiting variational test.

In particular (11) is strictly positive at all $y>0$ with a
uniform margin for $P$ separated above
$$
                           P_*=\frac{A_0^2}{8 b_0}.
$$
Below $P_*$ a negative test exists near the minimum. This last
observation concerns the angular operator. It does not produce
a spacetime solution or a failure of smooth rigidity.
