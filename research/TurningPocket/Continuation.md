# An elliptic continuation with a large oscillatory term

Here are the estimates needed in [Modes](Modes.md) for (6) of [Region](Region.md). All constants for the coefficients are on a fixed analytic collar. We use analyticity to solve an elliptic Cauchy problem over a short interval. A growth estimate treating $m^2|s-h|$ as a potential of either sign would cost $\exp(C m d^{3/2})$ across a distance comparable to $d$. By (8) this would be much too large.

## 1. Data at the turn

The solution $v$ on the left interval with boundary values $0,1$ has all fixed derivatives bounded by powers of $m$ and its Cauchy data at $h$ have Fourier $L^2$ bounds with a **fixed** angular exponential weight, also polynomial in $m$. To see this, translate the three coefficients in (6) by $z\mapsto z+\zeta$ with $\zeta$ small complex. Their real parts stay uniformly positive and the factor $h-s$ is unchanged. On the periodic cylinder with zero data at both ends, the negative operator is coercive on $H^1_0$ by Poincaré in the short direction. Subtract an affine interpolation of the boundary values. Its $H^1$ norm and the resulting source in $H^{-1}$ cost a polynomial in $m$, since $1/d$ is bounded by a power of $m$. The complex solution is holomorphic in $\zeta$ with this bound by inversion of bounded operators from $H^1_0$ to $H^{-1}$. Here the zero subscript imposes vanishing only at the two boundary circles.

For real $\zeta$ the solution is the translation of $v$. Thus each Fourier coefficient at integer $n$ is multiplied by $e^{in\zeta}$ also for complex $\zeta$, by the identity theorem. Taking two opposite imaginary translations gives an $H^1$ bound with factor $e^{r_0 |n|}$ for some fixed $r_0>0$. On a slightly smaller strip the equation now bounds $v_{ss}$ in the corresponding $L^2$ norm by a polynomial in $m$. Indeed the two angular derivatives are paid by the loss of strip, and multiplication by analytic coefficients or their inverses after dividing by $A_1$ is bounded there. The elementary trace estimate on an interval of length comparable with $d$ costs at most $C(1+d^{-1/2})$ times the $H^1$ norm. This proves the claim at $h$. Repeating with fixed orders on successively smaller strips and using one-dimensional Sobolev inequalities gives the derivative estimates everywhere on the left.

## 2. A narrowing strip on the right

Write $t=s-h$ only in this section. After division, (6) reads
$$
 v_{tt}=-m^2 t q(t,z)v-a(t,z)v_{zz}+b(t,z)v_t+c(t,z)v_z,
                         \qquad q,a>0 ,                           \tag{10}
$$
where $q=C/A_1$, $a=A_2/A_1$, and the coefficients are uniformly real analytic. We need a time $T_0\le C_0 d$ for a fixed $C_0$. Extend the data by Galerkin approximation in $z$ with orthogonal projection onto $|n|\le N$. Use these projections on the data and the **whole** right hand side of (10). Write
$$
     P=|D_z|,\quad R(t)=(1+K C_0)d-Kt,\quad
     W=e^{R(t)P},\quad U=Wv,\quad V=Wv_t,\quad Z=\partial_z U .
$$
Here $P$ is the Fourier multiplier $|n|$, and $K$ is fixed large. Hence $R\ge d$ and is less than half the available analytic strip for large $j$. Use the energy
$$
 \mathcal E=\|V\|_2^2+\|Z\|_2^2+
        m^2(t+\delta)\langle q U,U\rangle,\qquad \delta=m^{-2/3}.
$$
All norms in this argument are on the circle, using real parts of complex inner products.

We give details of the uniform differentiated estimate. For any coefficient $f$ in (10), the matrix of $WfW^{-1}$ in angular frequencies has entries $e^{R(|n|-|k|)} f_{n-k}$. Its entries are bounded by $C e^{-c|n-k|}$, and replacing it by $f$ leaves an error of norm $O(R)$ on $L^2$, by $|e^x-1|\le|x| e^{|x|}$. Multiplication in either form satisfies
$$
 |\langle V,W f W^{-1}\partial_z Z\rangle|
   \le C\big(\|P^{1/2}V\|^2+\|P^{1/2}Z\|^2+\|V\|^2+\|Z\|^2\big).
$$
For example use $|k|\le C(\sqrt{|n|}\sqrt{|k|}+|n-k|)$ and convolution by an exponentially decreasing sequence. Also
$$
 \operatorname{Re}\langle q U, P U\rangle
             \ge c_2\|P^{1/2}U\|^2-C\|U\|^2.
$$
This follows by moving $P^{1/2}$ through $q$ once, using the bounded commutator from $|\sqrt{|n|}-\sqrt{|k|}|\le\sqrt{|n-k|}$. All constants here are independent of $K$ once $R$ stays within the fixed half-strip.

In differentiating, $U'=V-KP U$, $Z'=\partial_z V-KPZ$. The derivative of $\|Z\|^2$ paired against $\partial_z V$ obeys the same half-derivative bound as above. The derivative of $\|V\|^2$ includes $-2K\|P^{1/2} V\|^2$ and the right hand side of (10) acted on by $W$. The projection can be omitted inside that pairing. The two order $m^2 t$ terms cancel except for $-2m^2t\langle V,(WqW^{-1}-q)U\rangle$. The remaining cross term from the potential part of the energy has coefficient $2m^2\delta$. Thus the two terms together cost at most
$$
          C m\big(R\sqrt t+\delta/\sqrt{t+\delta}\big)\mathcal E .
$$
The derivative of the coefficient in the potential part costs $C(1+1/(t+\delta))\mathcal E$ and the strip derivative there gives the preceding half-derivative lower bound with negative multiplier. The $b,c$ terms have bounded coefficients after conjugation. Choosing $K$ large absorbs the half-derivative terms. We obtain
$$
 \mathcal E'\le C_K\left(1+\frac{1}{t+\delta}
               +m d\sqrt t + \frac{m\delta}{\sqrt{t+\delta}}\right)
                                      \mathcal E .                \tag{11}
$$
The integral of the coefficient is $O(1+\log m+m d^{5/2}+m^{1/3}\sqrt d)$. In (7) of Modes the last two nonlogarithmic costs are $O(M d+M^{1/3})$. The initial energy is polynomial in $m$ by §1.

For each fixed index the Galerkin bounds retain at least the weight $e^{dP}$. They give convergence along a subsequence on every smaller strip for $v,v_t$, uniformly in $t$ with all fixed angular derivatives, by the exponential tails and equicontinuity of each Fourier coefficient from (10). The projected equations pass to the limit since the coefficients and the limit have absolutely convergent Fourier series with all fixed derivatives. The solution is real, takes the initial values from §1 and is smooth up to both ends. Repeatedly differentiating (10) bounds each fixed derivative by
$$
                        m^{C_l} \exp(C(M d+M^{1/3}))
$$
using the energy estimate and paying powers of $1/d$ for angular derivatives. The left and right solutions have matching jets by (6). This gives the continuation asserted in Modes. No lower bound at an oscillatory zero is needed.
