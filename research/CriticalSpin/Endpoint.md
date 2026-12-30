# Two oscillators and the endpoint

We now allow the arithmetic products $P=-mn$ to reach $P_*$
or even approach it from slightly **below**. Assume
$$
 \liminf_{\substack{|m|\to0\\mn<0}}
    \sqrt v\, (P-P_*) > -\frac{y_*}{2}d_s,
       \qquad y_*=\frac{A_0}{2b_0},\qquad d_s=\sqrt{A_0/2}.         \tag{20}
$$
The constants $A_0,b_0$ and $v=|n|$ are as in [Angular](Angular.md).
It is convenient to reserve $t$ for the arclength on the section,
$s$ for the cylindrical variable and $\tau$ for displacement
from the critical radius. Fix $0<\gamma<y_*d_s/2$ such that
$$
                      P\ge P_*-\gamma/\sqrt v                     \tag{21}
$$
for all adverse characters with $v$ large, on the bounded range
of $P$ requiring analysis. Thus use (13) in [Rates](Rates.md)
with $P_0=P_*/2$, increase $v_0$ as needed, and impose (21)
there. Outside (13) all the previous arguments are unchanged.

## 1. Refinement of the angular estimate

On every compact positive interval of $y=\rho v$, the bottom of
$\mathcal Q$ on the character is
$$
   v f_P(y)+O(1),\qquad f_P(y)=-A_0+b_0 y+2P/y .                   \tag{22}
$$
The $O(1)$ in the lower bound may be enlarged to retain
$J_0\rho^2\|\nabla B\|_M^2$ in the form for any fixed $J_0$.
All bounds are uniform on (13) in this range of $y$.
We give the accuracy argument because an unspecified $o(v)$
could swamp the new positive term of order $\sqrt v$.

Use the normalized angular Gaussian of [Angular §3](Angular.md),
with the unitary change from $H(t)\,dt$ to $dt$ in the parallel
frame near $t_0$. Thus the test includes $H^{-1/2}$ before
this change of density. Write it as $\psi$, using the sign of
$n$ for the choice of lowest eigenvector. It satisfies
$$
    \|(\mathcal Q-v f_P(y))\psi\|_M\le C\sqrt v,\qquad
    |\langle(\mathcal Q-v f_P(y))\psi,\psi\rangle_M|\le C.          \tag{23}
$$
Here is the expansion justifying both estimates. With
$r=\sqrt v(t-t_0)$ the leading operator divided by $v$ is
$$
     -U(t_0)\partial_r^2 + d_0^2 r^2/U(t_0)
        + 2 i\operatorname{sgn}(n)\,\Omega(t_0)\cdot
                         + b_0 y+2P/y .                           \tag{24}
$$
Use (9)–(10) of Angular for $\mathcal Q$ alone. All terms of
size $\sqrt v$ before division are odd under $r\mapsto-r$.
Specifically the $tt$ derivatives give $r\partial_r^2$ and
$\partial_r$, the real angular potential $v^2 V$ gives $r^3$,
the tensor shift and the order-$\rho$ angular potential give
$r$, and mixed $\rho n D_t$ or first-order radial terms give
$\partial_r$. Scalar conjugation by the square root of the
density only changes first and zeroth order terms. For this
list one can directly expand the order-two operator in the
invariant frame of Angular. In its time-independent principal
part at zero the $t$-angular mixed terms vanish because
$\gamma=dt^2+G$ and $Z$ is angular. $\chi$ is bounded, $m=O(1/v)$,
and the product of $i\chi$ with the exact $\mathcal L_Z=i n$
gives the constant $2P/y$ after division. All deviations carrying
another $\rho$, a bounded angular connection in an order-$\rho$
correction, or $m$ times $n$ are at most order one on the
Gaussian. Taylor remainders are bounded in $L^2$ by Gaussian
moments (in particular $v^2|t-t_0|^4$ costs order one).
Cutoff derivatives at fixed distance from zero give exponential
errors. This proves (23) by parity and the ground state identity
for (24).

On the orthogonal complement of $\psi$, the lower bound is
$(f_P(y)+c)v$ for some fixed $c>0$ at large $v$. Here are
compactness details. If it fails at gaps tending to zero, pass
to a sequence of normalized fields with quotient divided by
$v$ at most $f_P(y)+o(1)$, parameters converging, and fixed
sign of $n$. Localize by the invariant partition of Angular §2.
Away from the orbit the form bounds a positive multiple of
$v^2$ times the localized mass up to bounded lower terms.
Near the orbit it bounds
$$
   c'\int_M \left(|D_t B|^2+v^2(t-t_0)^2|B|^2\right)
                                   -C v\|B\|_M^2 ,
$$
using (9), (10) and (5) of Cut. Thus all but $O(1/v)$ of
the mass stays in the near piece and its rescaling in $r$,
unitarily normalized, is bounded in $H^1$ with bounded second
spatial moment. Compactness on bounded intervals and the tail
bound give a strong $L^2$ limit of norm one. The coefficients
of (24) are the limits on compact intervals. The lower form
limit is at least the form of (24) on this limit field.
For example use a partition at $|r|\sim R$ with derivatives
$O(1/R)$, take the weak lower bound on the inner part, and
bound the discarded part from below by minus a constant
times its mass after division by $v$ using the last estimate.
The additional localization cost is $O(1/R^2)$. Send $R$
to infinity. The ground eigenspace of (24) is simple by
factorization of the scalar oscillator and the simple lowest
shift on the symmetric square. The limit would have to be
in this space but is orthogonal to it by the $L^2$ convergence
of the rescaled $\psi$. This contradiction proves the gap.

Splitting $B$ into $\psi$ and its orthogonal complement and
absorbing the $O(\sqrt v)$ off-diagonal term in (23) by the
gap loses only $O(1)$ in the lower bound. This proves (22).
Finally $\mathcal Q$ is bounded below by
$c\|\nabla B\|_M^2-C(1+v^2)\|B\|_M^2$ in form notation, by
$\mathcal A$ and $Y=i n+O(1)+O(\rho)\nabla$ on this character.
Combine a fraction $J_0\rho^2/c$ of that estimate with the
one just proved, at bounded additional cost.

## 2. The second oscillator

Set $s_j=\log(v/y_*)$ and $\tau=s-s_j$. Then
$$
         f_P(y)=A_0(\cosh\tau-1)+2(P-P_*) e^\tau/y_* .             \tag{25}
$$
Choose a small fixed $h>0$. On $|\tau|\le h$ (21) yields
$$
       v f_P(y)\ge d_s^2 v\tau^2-2\gamma e^h\sqrt v/y_* .
$$
We take $h$ so small that $2\gamma e^h/y_*<d_s$, and may further
decrease $h$ throughout. Let $l$ be a weight slope satisfying,
for $\epsilon_0>0$ small enough,
$$
                    l^2\le \epsilon_0 \sqrt v\quad
                                      (|\tau|\le h/2).            \tag{26}
$$
For tensors $B$ supported there the real part of the conjugated
operator $\mathcal P_\Phi=e^\Phi\mathcal P e^{-\Phi}$ gives
$$
 \begin{split}
 \operatorname{Re}\langle\mathcal P_\Phi B,B\rangle
   &=\|RB\|^2+\langle(\mathcal Q-l^2)B,B\rangle\\
   &\ge c_0\big(\|RB\|^2+\sqrt v\|B\|^2\big)
                          +\|\rho\nabla B\|^2                     \tag{27}
 \end{split}
$$
for some $c_0>0$ and large $v$. Indeed
$$
         \|RB\|^2+d_s^2 v\|\tau B\|^2\ge d_s\sqrt v\,\|B\|^2
$$
by expanding the square with $R+d_s\sqrt v\,\tau$. The angular
part of $R$ is skew and commutes with the scalar $\tau$.
Reserve a sufficiently small fraction of this estimate's
left side for $\|RB\|^2$ and use (22), (26). This proves (27).

For comparison the coefficient in this localized test can be
attained in the limit. When $\sqrt v(P-P_*)\to-\gamma'$,
use the same $\psi$ times the radial Gaussian
$\exp(-d_s\sqrt v\,\tau^2/2)$ with a fixed cutoff near zero and
phase $e^{-i n s}$, and use the **unweighted** form. The angular
test $\psi$ above does not depend on $s$. On it $Y-i n$ is
bounded in norm in this region, since $|\chi|=O(1)$ and
$\rho\|\nabla\psi\|_M=O(1)$. The error in the radial square
per unit mass is $O(v^{1/4}+1)$ by Cauchy–Schwarz. In the
potential, (23), (25) and the Gaussian moments give total
Rayleigh quotient divided by $\sqrt v$ tending to
$d_s-2\gamma'/y_*$. This tests the two-oscillator mechanism
only. No failure of rigidity is inferred at a nonpositive
limit.
