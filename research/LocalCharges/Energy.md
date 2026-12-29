# A positive constraint estimate with a compact remainder

Use (1)–(9) of the [statement](README.md) and [coordinate construction](Gauge.md). Constants can depend on $c$ in (1). In this section the changed metric is $g'=g_0+h=\Psi^*g$. Use the decompositions
$$
          T=Nn'+W=N_0 n+W_0,\qquad Y=a n+Z,
$$
with $n'$ and $n$ the future unit normals for the two metrics. $W,W_0,Z$ are spatial, and $(a,Z)$ use only the reference. Put
$$
         \gamma=\gamma_0+q,\qquad k=\tfrac12\mathcal L_{n'}g'|_{\rm slice}
               =-\frac{1}{2N}\mathcal L_W\gamma,\qquad p=k-k_0 .
$$
Here $N,W,\gamma$ are algebraic in $g'$. We have $L^2$ differences $O(L)$ and $H^1$ differences $O(E)$ for these variables, uniform differences $O(\eta)$, and $\|p\|_2\le C E$. We use $D$ for the reference spatial connection and $\operatorname{tr}_0$ for spatial trace with $\gamma_0$.

All errors denoted by $\mathcal R$ below have absolute value bounded by
$$
               C L E +\eta(E^2+J).                              \tag{10}
$$
The coefficient $\eta=o(1)$ can change by a fixed factor. In particular a product with one undifferentiated difference and one first derivative in an integral costs $O(LE)$. A product of two first derivatives with one extra undifferentiated difference costs $O(\eta E^2)$. We do not bound $p$ in supremum norm.

## 1. Trace and divergence

Write the constraints with our sign convention as
$$
 H=R(\gamma)+\kappa^2-|k|^2,\qquad
 C_i=2\nabla_\gamma^j(k_{ij}-\kappa\gamma_{ij}),
 \qquad (H,C_i)=2\big(B'(n',n'),B'(n',\partial_i)\big),
$$
where $B'=\operatorname{Ein}(g')$ and $\kappa=\operatorname{tr}_\gamma k$. The reference is vacuum and here maximal. Hence
$$
    \|\operatorname{tr}_0 p\|_2+\|\operatorname{div}_0 q\|_2
                         \le C(L+\eta E),\qquad
    \|D\operatorname{tr}_0 q\|_2^2\le C L E+\eta(E^2+J).          \tag{11}
$$
The first bound follows from (9) and changing the trace metric, with cost $O(|q|\,|k_0|+|q|\,|p|)$. For the second put $u=\operatorname{tr}_0 q$ and integrate $uH$ in reference volume. The leading variation of scalar curvature is $D^iD^j q_{ij}-\Delta_0 u$ plus a zeroth-order term. The integral gives $\|D u\|_2^2-\int D^i u D^j q_{ij}$. The divergence term is bounded by the first estimate times $C E$. The remaining second derivative errors have a coefficient $O(q)$ before multiplication by $u$, and after one integration by parts they cost (10). The change of the extrinsic terms is bounded by $C(|q|+|p|+|p|^2)$, also sufficient after multiplication by $u$. Finally $|\int uH|\le C\eta J$. This proves (11).

## 2. Second-order constraint pairing

For a fixed smooth pair $(b,V)$ of a scalar and a spatial field define
$$
       I(b,V)=\int_D (bH+V^i C_i)\,d\mu_\gamma .
$$
View this as a functional of independent variables $(\gamma,k)$. Use $I_1(b,V)$ for its first variation at the reference in $(q,p)$. The zeroth term is zero. Then
$$
 \begin{split}
 I(b,V)-I_1(b,V)
  ={}& Q(b,V)+\mathcal R,\\
 Q(b,V)={}&\int_D\left[-b\left(|p|^2+\tfrac14|D q|^2\right)
                         -(D_V q):p\right]d\mu_0 .              \tag{12}
 \end{split}
$$
Contractions in $Q$ use the reference spatial metric.

For clarity the derivative terms of the integrated scalar-curvature quadratic part before (11) are
$$
      b\left[-\tfrac14 |D q|^2+\tfrac12|\operatorname{div}_0 q|^2
        -\tfrac12(\operatorname{div}_0 q)\cdot D u+\tfrac14 |D u|^2\right].
$$
Indeed integrate the derivative of the density once by parts, obtaining the negative Einstein tensor paired with the metric variation and terms with derivatives of $b$. In half the second variation the derivative of the Einstein tensor contributes $-\tfrac12 b q^{ij}$ times
$$
 \tfrac12\big(D_iD^l q_{lj}+D_jD^l q_{li}-\Delta_0 q_{ij}-D_iD_j u
                       -(\gamma_0)_{ij}(D^lD^m q_{lm}-\Delta_0u)\big)
$$
up to lower order. Another integration by parts gives the displayed expression. Derivatives of $b$ and changes of the background connection here are lower order. The extrinsic quadratic part at leading order is $b((\operatorname{tr}_0p)^2-|p|^2)$. In the momentum term integrate by parts exactly to get
$$
        -\int_D(\mathcal L_V\gamma):(k-\kappa\gamma)\,d\mu_\gamma
$$
with the contraction taken in $\gamma$. Its only leading quadratic contribution is $-(D_Vq):(p-\operatorname{tr}_0 p\,\gamma_0)$. All omitted trace or divergence terms obey (10) by (11), including $(D_V u)\operatorname{tr}_0p$ by the first bound there and $\|Du\|_2\le C E$. After one integration by parts the integrands depend smoothly on $\gamma$ and at most quadratically on $D\gamma,k$. Thus cubic and higher errors obey (10). This proves (12).

**Killing identity.** $I_1(a,Z)=0$ exactly. This is the Killing initial data identity. For example differentiate the constraints, integrate by parts with compactly supported data and use
$$
   \mathcal L_Z\gamma_0+2a k_0=0,\qquad
   \mathcal L_Z k_0+D^2 a-a(\operatorname{Ric}(\gamma_0)
                  +\kappa_0 k_0-2k_0\gamma_0^{-1}k_0)=0 .
$$
These are the metric and extrinsic curvature evolution equations along a Killing field, with $k$ positive for expansion. More explicitly, in the integrated momentum expression the coefficient of $p$ together with that from $bH$ is the negative trace reversal of $\mathcal L_Z\gamma_0+2a k_0$. After setting this to zero, the coefficient of $q$ is the trace reversal of the second displayed left side plus terms proportional to the reference constraints, as follows also from the formal adjoint of the ADM constraint operator. See [Hollands–Wald, §2.4, (68)–(77)](https://arxiv.org/abs/1201.0463) with overall constraint sign reversed. At constraint zero the density choice is immaterial. Changing from the independent second fundamental form to its densitized trace reversal is algebraically invertible and preserves vanishing of the first variation.

## 3. Smooth multiples of the stationary field

We claim
$$
                         Q(\alpha N_0,\alpha W_0)=\mathcal R.     \tag{13}
$$
The first variation of the constraint pairing need not vanish here. Instead compare second-order remainders.

Consider the functional $\mathcal A(g')=\int_D\alpha R(g')\,dV_{g'}$ per unit stationary time. For the compact stationary difference its Taylor remainder after the linear term is $\mathcal R$. To verify this, the difference $\mathcal A'(g')h-\mathcal A'(g_0)h$ is $\mathcal R$ by the first variation formula. The two Einstein tensors cost at most $C\eta J$ since the reference is vacuum. The other terms are the metric Hessian and Laplacian of $\alpha$ contracted with $h$ and density factors. Their difference costs $O(LE)$ since the connection uses one derivative. No temporal boundary terms remain, by stationarity. Half this difference of derivatives agrees with the second-order remainder up to $O(\eta E^2)$, since after a divergence is removed the scalar curvature density has at most two first derivative factors with smooth algebraic coefficients. Boundary terms are constant along the segment of metrics by compact support of $h$.

By the scalar-curvature decomposition, the same functional up to boundary and lower terms is
$$
         \int_D \alpha N\big(R(\gamma)+|k|^2-\kappa^2\big)
                                          \,d\mu_\gamma.          \tag{14}
$$
In detail, the normal Raychaudhuri equation is
$$
 \operatorname{Ric}(g')(n',n')=-n'\kappa-|k|^2+\Delta_\gamma N/N .
$$
Use $H=R(g')+2\operatorname{Ric}(g')(n',n')$ and integrate $n'\kappa$ by parts with $\operatorname{div}_{g'} n'=\kappa$. Terms with derivatives of $\alpha$ have at most one first derivative factor, so their second-order remainders are $O(LE)$. Expression (14) is also $I(\alpha N,\alpha W)$ up to such terms. Indeed integrate the momentum term as in §2 and use $\mathcal L_W\gamma=-2Nk$. Only the derivative hitting $\alpha$ remains.

Replacing $(N,W)$ there by $(N_0,W_0)$ changes the value by at most $C\eta J$ by the **actual** constraints. It does not change the first variation at the reference since both constraints vanish there. Finally the linear variation with the spacetime variable $h$ in place of the independent $(q,p)$ differs from $I_1$ by $O(LE)$. The spatial metric change is linear and $p-k'(g_0)h=O(|h|^2+|h||D h|)$, with the coefficient of its integral smooth after integration by parts. Thus the remainder in (12) with the fixed pair $(\alpha N_0,\alpha W_0)$ is $\mathcal R$, proving (13). This step uses stationarity of the **changed** metric.

## 4. Positivity and recovery of lapse and shift

Write $b=a+\alpha N_0$ and $V=Z+\alpha W_0$. They obey $b-|V|_{\gamma_0}\ge c_0>0$ on $\overline D$. The inequality
$$
             |(D_V q):p|\le |V|(|p|^2+|D q|^2/4)
$$
and (12)–(13) give
$$
       c_0\int_D (|p|^2+|Dq|^2/4)d\mu_0 + I(a,Z)
                            \le C L E+\eta(E^2+J) .
$$
By definition of the constraints,
$$
  I(a,Z)=\int_D 2B'(n',a n'+Z)\,d\mu_\gamma
         \ \ge\ cJ-D_c-\eta J.                                 \tag{15}
$$
Here change variables by $\Psi$ to use (1). The changed normal, coefficients, density and first derivative of the map differ uniformly from their reference values by $o(1)$. Stationarity permits evaluation on the displaced time slice and no derivative of $B$ is needed. In particular (15) uses $Y$ itself, with no extra $\alpha T$ in the matter term.

We also have
$$
         \|D(N-N_0)\|_2^2\ \le C L E+\eta(E^2+J).                \tag{16}
$$
Use the normal Raychaudhuri equation again, in the form
$$
      \Delta_\gamma N=N(|k|^2+\operatorname{Ric}(g')(n',n'))
                                     -W^i\partial_i\kappa
$$
by stationarity. Subtract the reference equation in divergence density and test by $N-N_0$. The change in the principal coefficients acting on $D N_0$ costs $O(LE)$. The difference of the extrinsic squares times densities costs (10) as in §1. The Ricci integral costs $O(\eta J)$ by trace reversal. Integrate the last term by parts. Terms differentiating the test function are bounded by $C E\|\kappa\|_2$, and terms differentiating shift or density are bounded by $C(L+\eta E)\|\kappa\|_2$ separating the smooth reference from the change. Use (9) and uniform ellipticity to get (16).

The formula for $k$ bounds
$$
 \|\mathcal L_{W-W_0}\gamma_0\|_2
       \le C(\|p\|_2+\|D q\|_2+L+\eta E)
$$
by expanding the Lie derivative. Korn's inequality controls the shift. The full metric is algebraic in these variables, and the difference from the full gauge costs $O(L)$ in $H^1$ by (8). Combining all bounds and absorbing small terms, with fixed $c>0$, gives
$$
                 E^2+J\le C(D_c+L E).                           \tag{17}
$$
No Sobolev embedding constant depending on the changed metric entered. The only derivative norms on the right are those of the difference after the full change of coordinates.
