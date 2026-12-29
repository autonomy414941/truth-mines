# Deriving the five-component oscillator

Use the operators and norms of [Concentration](Concentration.md) near $o$, with $z=z_c-d^2 t$ and $t$ bounded. Dilation to $Y=y/d$ is unitary for the flat base measure by the factor $d$. Absorb the constant volume of the angle torus into the choice of normalization. The operators $D_{Y_j}$ below are $-i\partial_{Y_j}$.

## 1. Reduction to the kernel of the frozen matrix

On dilated test functions the local operator has expansion
$$
             L=B_0+d L_1+d^2 L_2(t)+O(d^3).                        \tag{8a}
$$
Here $L_1$ is linear in $Y,D_Y$, $L_2$ has degree at most two counting both, and both are formally Hermitian. This is just the Taylor formula for the matrix differential expression, since $\epsilon D_y=dD_Y$ and $\epsilon=d^2$. The remainder is in $L^2$ on each fixed compactly supported smooth test and also on each fixed Schwartz test cut off to the original rectangle. Indeed Taylor remainders are bounded there by $C d^3$ times a fixed polynomial in $|Y|$ applied to derivatives through order two. Derivatives on the cutoff at distance $\gtrsim1/d$ have arbitrarily rapid decay in this calculation. Constants are uniform for bounded $t$.

In this section let $P_0=\Pi$ and $G_0$ be the inverse of $B_0$ on the orthogonal complement, extended by zero on its kernel. The operator on kernel-valued tests will be
$$
      M_t=P_0\big[L_2(t)-L_1G_0 L_1\big]P_0.                       \tag{9a}
$$
For a kernel-valued test $f$ it suffices to find $w=f+d w_1+O(d^2)$ with
$$
                     B_0 w_1+L_1 f=0.                            \tag{10}
$$
This construction for every $f$ implies $P_0L_1P_0=0$ and $(1-P_0)w_1=-G_0L_1 f$. It follows from (8a) that the $d^2$ coefficient in the quadratic pairing of $w$ with $Lw$ is exactly $(f,M_t f)$. In particular an arbitrary kernel part of $w_1$ does not affect this coefficient. All constructions use Schwartz functions or compactly supported smooth functions, allowing the indicated integrations by parts.

## 2. Constructing a test without a gauge contribution to the coefficient

Use $g_z$ in physical components near $o$. For $y,\eta,z$ near $(0,0,z_c)$ put $\xi=\zeta+\eta_i dy^i$. Choose a smooth orthonormal frame of a three-dimensional spacelike space perpendicular to $\xi^\sharp$ and a second null vector transverse to it. Such a space exists also for non-null nearby $\xi$, since the two-plane still has Lorentzian signature. Choose the frame invariant along the orbits, with the values in [Orbit §2](Orbit.md) at the center. Denote the resulting isometric injection of complex symmetric trace-free three by three matrices into spacetime covariant tensors by $T(y,\eta,z)$. In particular
$$
          \operatorname{tr}_g T=0,\qquad (T a)(\xi^\sharp,\cdot)=0
$$
as identities on matrices $a$. Put $K_1 b=i\xi\odot b$ and let $D_1$ be its adjoint in the positive structures of [Spaces](../RingPerturbations/Spaces.md). There is a smooth linear choice $C(y,\eta,z)$ such that
$$
                           D_1(T+K_1 C)=0 ,
$$
since $D_1K_1$ is positive invertible. At the center
$$
               R_0=T_0+K_{1,0} C_0
$$
identifies the five components with $\operatorname{ran} P_0$ by the null kernel calculation in [Sign](../RingPerturbations/Sign.md). The letter $R_0$ here denotes a linear map, not a norm or an oscillator frequency.

For a screen test $a(Y)$ put $f=R_0a$. Make the following test on the scaled rectangle, with the orbit exponential understood:
$$
 \begin{aligned}
    H&= T_0 a +d\sum_i \left(T_{y_i,0}Y_i a+T_{\eta_i,0}D_{Y_i}a\right),\\
    J&= C_0 a +d\sum_i \left(C_{y_i,0}Y_i a+C_{\eta_i,0}D_{Y_i}a\right),\\
    w&= H+\epsilon\mathcal K_z J .
 \end{aligned}                                                     \tag{11}
$$
The full differential operator $\mathcal K_z$ in the last line acts on the character and on the dilated coefficients. Use compact cutoffs as in §1. Then $w=f+d w_1+O(d^2)$ and
$$
     \operatorname{tr}_{g_z}H=O(d^2),\qquad
     \epsilon\nabla^a H_{ab}=O(d^2),\qquad
                    \epsilon D_z w=O(d^2).                        \tag{12}
$$
These follow by expanding the corresponding identities of principal symbols through first order. In detail, multiplication by a coefficient has first terms at $0$ and $d Y_i\partial_{y_i}$ of that coefficient. Each scaled base derivative is $dD_{Y_i}$ up to the factor $i$, while each scaled orbit derivative acts by $i\zeta$. Differentiating a frame, commuting a scaled derivative past a coefficient, or including any connection term costs $d^2$. At order $d$ the usual product rule for symbol differentials therefore gives exactly the derivatives of the three vanishing identities. The error bounds hold also under a fixed number of scaled derivatives, by the same Taylor estimates. This argument requires the trace and divergence conditions on $H$ only. The gauge term was added to impose the positive adjoint equation on $w$.

Here is a direct check of (10). Up to algebraic curvature terms, the linearized Einstein expression is obtained by covariantizing its constant coefficient principal differential expression. This follows by varying the connection and commuting two covariant derivatives, producing only curvature times the field. In addition to the rough wave on $H$, every second-order term has a trace or a divergence with at most one further derivative, or two derivatives on the trace. Thus after scaling by $\epsilon^2$ these terms are $O(d^2)$ by (12). The rough wave itself is $O(d^2)$ since the zeroth-order phase potential is $p_0=O(d^2(1+|Y|^2))$ on the dilated tests, the mixed base-orbit inverse vanishes and two scaled base derivatives cost $d^2$. The $J$ part is exact gauge for $E$. The scaled positive gauge term on $w$ is $O(d^2)$ by the last identity of (12). This proves $Lw=O(d^2)$, hence (10).

## 3. Computing the coefficient

In the form, the positive gauge contribution after scaling is $O(d^4)$ by (12). The Einstein pairing depends only on $H$ by covariance. To compute it, integrate derivatives by parts as in (8) of [Gauge](../RingPerturbations/Gauge.md). In addition to the term $\nabla H:\nabla\overline H$ contracted on the derivative index as well, the derivative terms are products of two factors, each a divergence or a gradient of the trace. For instance the last terms in the polarized formula of (8) pair a gradient of the trace with a divergence. Commuting derivatives again costs only algebraic curvature terms. Thus all terms except the first cost $O(d^4)$ in the scaled pairing. This last estimate is stronger than the operator bound used for (10).

Let $\mu_*>0$ denote the stationary density at $o$ in the chosen base coordinates, including any constant angular factor. The contraction with two base derivatives contributes at order $d^2$ precisely $\mu_*\int|\partial_Y a|^2$. The two angular phase factors give $p_0$ and hence at that order
$$
            \mu_*\int (d_1^2Y_1^2+d_2^2Y_2^2+D t)|a|^2.
$$
In both computations the terms of $H$ of order $d$ do not enter this coefficient. For the orbit derivatives acting on a tensor with the exponential factored out one has $\epsilon\nabla_A=i\zeta_A+\epsilon\nabla_A^{\rm inv}$, where the latter connection acts on invariant components. The cross term at order $d^2$ is exactly
$$
                  \mu_*\int \langle a,-2i\mathcal R a\rangle .
$$
Indeed the contraction of the phase with the orbit inverse produces $N$ from Orbit. At the center the invariant connection along $N$ is skew for the metric pairing by orbit invariance, and projecting it against the screen gives (3) of Orbit on both tensor indices. This also checks the sign with the convention of conjugating the first test. There is no mixed base-orbit derivative. Changes in the density give only higher terms, as there are no terms of lower order in the retained integrand.

By polarization we have proved the **congruence**
$$
 R_0^* M_t R_0 =
 \mu_*\left(-\Delta_Y + d_1^2Y_1^2+d_2^2Y_2^2 +D t-2i\mathcal R\right)
                          =:\mu_*\mathcal H_t .                    \tag{13}
$$
An arbitrary positive adjoint gauge need not make $R_0$ unitary. The congruence is enough for zeros and kernel dimension. In particular there is no freedom to replace the screen representation by a collection of scalar amplitudes with the same symbol but without the connection term.
