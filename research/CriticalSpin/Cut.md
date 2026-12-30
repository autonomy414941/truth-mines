# A unique critical orbit and its rotation rate

## 1. The two by two matrix equation

Work under (1) of [One-sided critical rotation](../OneSided/README.md)
with equality somewhere and a dense stationary projection. Write
$$
     U=\Gamma/c,\quad Z=K/c,\quad W=S/c .
$$
Here $U$ is a function on the section. Use these section fields in
the two-torus, which they generate jointly. They are independent
in the Lie algebra by equality. On the compact connected orientable
section an effective such torus has trivial principal isotropy,
since an element fixing the principal orbits fixes a dense set.
There is no fixed point since a faithful linearized action on
a three-dimensional tangent space has rank at most one. There
are no exceptional two-dimensional orbits. Indeed at such an
orbit the stabilizer acts trivially along the orbit, and it must
preserve the orientation of the normal line, hence acts trivially
on the tangent space. At one-dimensional orbits the slice
representation is faithful and the stabilizer acts by rotations
of the normal two-plane by the same orientation argument. Thus
the quotient is a compact interval with these endpoints, or
a circle in case all orbits are principal. We exclude the circle
below. Also $W$ never vanishes, since its flow is dense.

On principal orbits take arclength $t$ on a perpendicular section
and local torus coordinates in the constant basis $Z,W$. Write
$$
        \gamma=dt^2+G_{AB}(t)\,d\theta^A d\theta^B,\qquad
        H=\sqrt{\det G},\qquad L=\tfrac12 G^{-1}G' ,
$$
with prime for $d/dt$. These angular coordinates are local if
needed. All matrix entries are well defined on the quotient.
Use a coordinate $z$ with $dz=Hdt$ and dots for its derivatives.
Put
$$
                 Q=U H^2,\qquad B=U G,\qquad w=B_{22}.
$$
We will use
$$
 \boxed{\quad \ddot Q=-2,\quad \dddot U=0,\quad \dddot B=0,
       \quad U\ddot B-\dot U\dot B+\ddot U B
                                  =\begin{pmatrix}0&0\\0&1\end{pmatrix}. \quad}  \tag{1}
$$
The polynomial reduction of the vacuum equations is closely
related to [Kunduri–Lucietti, §5.3 and (138)–(141)](https://arxiv.org/abs/0806.2051).
Here we check the matrix version and its constants directly.

In the cut equations of [Degenerate collar](../DegenerateCollar/Preparation.md),
the horizon form is $(Z^\flat-dU)/U$. Substituting and using
that $Z$ is Killing gives
$$
    \operatorname{Ric}_\gamma=\frac{\operatorname{Hess}U}{U}
                  +\frac{Z^\flat\otimes Z^\flat-dU\otimes dU}{2U^2},
       \qquad \Delta U=|Z|^2/U-2 .                               \tag{2}
$$
The standard formulas for this metric have the torus Ricci block
with first index raised equal to $-L'-(\operatorname{tr}L)L$,
and $\operatorname{Ric}_{tt}=-(\operatorname{tr}L)'-\operatorname{tr}(L^2)$.
Indeed the nonzero connection blocks are
$\Gamma^t_{AB}=-G'_{AB}/2$ and $\Gamma^A_{tB}=L^A{}_B$ and
their symmetric copies. With $M=QG^{-1}\dot G=2UH L$ the
torus and scalar equations yield
$$
       \dot M=-Z Z^t G/U,\qquad
       (H^2\dot U)^{\displaystyle\cdot}= |Z|^2/U-2,               \tag{3}
$$
using $Z=(1,0)^t$ in matrix expressions. Since
$\operatorname{tr}M=U(H^2)^{\displaystyle\cdot}$, addition
gives $\ddot Q=-2$. This is impossible on a circle by lifting
to its real cover where $z$ increases by a fixed positive amount
each turn and $Q$ is periodic.

For the remaining matrix identities, the $tt$ equation written
using $\operatorname{tr}(L^2)=(\operatorname{tr}L)^2-2\det L$
is
$$
 -\tfrac12 (H^2)^{\displaystyle\cdot\cdot}
        +\tfrac12 H^2\det(G^{-1}\dot G)
     = (H^2\ddot U+\tfrac12(H^2)^{\displaystyle\cdot}\dot U)/U
                                      -H^2\dot U^2/(2U^2).
$$
Combining with the trace of (3) gives
$$
   \det(G^{-1}\dot G)+|Z|^2/(UQ)=2\ddot U/U-(\dot U/U)^2.
$$
Multiply the first equation of (3) by $G$ and use the two by
two characteristic polynomial for $G^{-1}\dot G$. Since
$G Z Z^t G=|Z|^2 G-H^2\operatorname{diag}(0,1)$, one gets
$$
     \ddot G+\frac{\dot U}{U}\dot G+
                  \left(\frac{2\ddot U}{U}-\frac{\dot U^2}{U^2}\right)G
                         =\frac{\operatorname{diag}(0,1)}{U^2}.
$$
This is the last equation of (1).

By (3) we have
$$
     B_{11}=U|Z|^2=U Q\ddot U+U\dot Q\dot U-Q\dot U^2+2U^2 .
$$
Substitute in the $11$ entry of the last equation of (1).
With $\ddot Q=-2$, the left hand side equals
$$
                 \frac{U^3}{Q^2}
                   \left(\frac{Q^3\dddot U}{U}\right)^{\displaystyle\cdot}.
$$
At either endpoint $H$ vanishes linearly in radial distance
with nonzero leading coefficient by the circle slice and regularity
of the metric. A smooth invariant scalar is smooth in squared
distance by rotational invariance, and $z$ differs from its endpoint
value by squared distance times a smooth nonvanishing function of
squared distance. These assertions follow also by using a normal
geodesic and smooth even functions there. Hence $U$ is smooth in
$z$ up to the endpoints. The constant $Q^3\dddot U/U$ vanishes,
so $\dddot U=0$. Differentiate the matrix equation in (1) to
conclude $\dddot B=0$.

## 2. The critical polynomial

Let $\eta$ be the angular covector satisfying
$\eta(Z)=1,\ \eta(W)=0$, with zero radial component. It is unique
on the principal part. Define
$$
        V(t)=U|\eta|_\gamma^2-1,\qquad
        N(z)=Q V=U w-Q .                                           \tag{4}
$$
Here $|\eta|^2=G_{22}/H^2$. No equality in the critical
condition is possible at an endpoint because $Z$ and $W$ are
then collinear and $W\ne0$. On the principal part
$q_*=U\gamma^{-1}-Z\otimes Z$, so the vanishing directions on
$\operatorname{Ann}(S)$ are just the multiples of $\eta$ at the
zeros of $V$. By hypothesis $N\ge0$, and $N$ is a polynomial of
degree at most four, strictly positive at the endpoints since
$U,w>0$ there.

There is precisely one root in the interval, and it is double.
Indeed any violation given that there is a root would require
$N=A(z^2-r_0^2)^2$ with $A>0$, after translation to the midpoint.
This includes one fourth-order root by taking $r_0=0$.
Write $U=a z^2+b z+c_0$ and $w=d z^2+e z+f_0$ in this coordinate.
Then $ad=A$. The $22$ entry in (1) gives
$2(af_0+c_0d)-be=1$. Comparing the quadratic coefficients in
$N$ therefore gives
$$
           3(af_0+c_0d)=-2 A r_0^2 .
$$
If $a,d>0$ this is impossible by positivity at the midpoint.
If both are negative, positivity at $\pm r_0$ gives
$c_0>-a r_0^2,\ f_0>-d r_0^2$, hence
$af_0+c_0d<-2A r_0^2$, again impossible. This proves the
claim, including the asserted nondegeneracy.

Denote the unique critical orbit by $t=t_0$. Define
$$
              d_0^2=U(t_0)V''(t_0)/2=\ddot N(z_0)/2>0,\qquad
              b_0=q_1(\eta,\eta)|_{t_0}>0 .                       \tag{5}
$$
The second equality in the first definition uses $dz=Hdt$.
The second sign is the first-correction hypothesis. Neither
definition depends on the chosen orientation of the section.

## 3. A rotation in the tensor operator

Let $D$ be the metric connection of the cut. Form the two-form
$$
 \Omega=U\sum_A \eta^A dE_A^\flat+(Z^\flat-dU)\wedge\eta ,
       \qquad (E_1,E_2)=(Z,W),\quad \eta^A=G^{AB}\eta_B             \tag{6}
$$
on the principal part. Only the $E_A^\flat$ are differentiated
in the sum. We claim, in ordinary two-form norm, that
$$
                        |\Omega(t_0)|^2=2 d_0^2.                  \tag{7}
$$

Put $h=|\eta|^2$ and $e_\eta=\eta^\sharp/\sqrt h$.
Write $a=\langle L e_\eta,e_\eta\rangle$ and
$\operatorname{var}=|Le_\eta|^2-a^2$. Differentiation gives
$h'=-2ha$ and
$$
    h''+(\log(UH))' h'=1/U^2+4h|L e_\eta|^2 .
$$
Indeed use $L'+(\log(UH))' L=-Z Z^t G/(2U^2)$ from (3) and
$(G^{-1})'=-2 L G^{-1}$. Together with (2) this implies
$$
  (\log(Uh))''+(\log(UH))'(\log(Uh))'
     = |Z|^2/U^2-2/U+1/(U^2h)+4\operatorname{var}.
$$
At the zero $Uh=1$ we have $(Uh)'=0$ and $2a=U'/U$.
Hence $U V''=|Z|^2/U-1+4U\operatorname{var}$ there.
On the other hand the radial-angular part of (6) is $dt$ wedged
with $2U(L\eta^\sharp)^\flat-U'\eta$, of squared norm
$4U\operatorname{var}$ at this orbit. Its angular-angular part
has squared norm $|Z|^2 h-1$. This proves (7).
