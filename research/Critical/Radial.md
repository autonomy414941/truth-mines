# Integrating once before the angular estimate

Consider either a comparison of two metrics as in the second assertion of the [theorem](README.md), or the comparison of $g$ with its pullback by a fixed time of the $S$ flow. Both are vacuum, invariant under $T$ and agree to infinite order at zero. Write subscripts $0$ for the second metric and $*$ at zero. Evaluate everything at $u=0$. All fixed derivatives of the coefficient fields are bounded. Their $u$ derivatives and their $\mathcal L_S$ derivatives are flat. Work with $r>0$, writing
$$
 b=\gamma-\gamma_0,\qquad w=h-h_0,\qquad f=F-F_0,
 \qquad E=r\partial_r,\quad s=-\log(r/\Gamma),\quad D=\partial_s=-E .
$$
Use $\nabla^r$ for the fixed $\gamma_*$ connection at constant $r$, and $\nabla$ for it at constant $s$. Thus $\nabla^r_i=\nabla_i-(\partial_i\log\Gamma)E$. Use $\partial$ in angular estimates below for $\nabla^r$. Divergences with metric subscript use that metric at constant $r$. Set $H=e^s\mathcal L_S/c$. Constants can depend on the two fixed metrics. A star on an operator denotes freezing at the horizon.

## 1. Contributions of the time derivatives

Use the scaled variables of [Conic, Radial §1](../Conic/Radial.md#1-scaled-equations)
$$
 A=\tfrac12 E\gamma,\quad \theta=\operatorname{tr}_\gamma A,\quad
 p=(1+E)h-2 A(h^\sharp,\cdot),\quad J=(2+E)F-h^\sharp\cdot(1+E)h .
$$
For the $u$ derivatives set $B_t=\partial_u\gamma/(2r)$, $L_t=\partial_u\partial_r\gamma/2$. These are flat. Relative to the displayed time-independent formulas there, the contributions to the Ricci tensor are
$$
\begin{aligned}
 R_{rr}^{t}=R_{ra}^{t}&=0,\\
 R_{ru}^{t}&=-\operatorname{tr}L_t+\operatorname{tr}(A B_t)
            =-r^{-1}\partial_u\theta-\operatorname{tr}(A B_t),\\
 R_{ab}^{t}&=\big[-2 L_t-\theta B_t-(\operatorname{tr} B_t)A+
                                      2(A B_t+B_t A)\big]_{ab}.
\end{aligned} \tag{1}
$$
Products contract with $\gamma^{-1}$. In particular $2R_{ru}^{t}$ is added to the right of the formula for $2R_{ru}$ before setting this equal to zero. To see (1), the change in the Christoffel symbols with both lower slots angular is $-r B_{t,ab}$ in the upper $r$ slot. With slots $u,a$ it is $r B_{t,a}{}^i$ in angular slots and $-r^2 B_{t,ai}h^i$ in the upper $r$ slot. Symbols with a lower $r$ have no extra terms. In the curvature contraction the symbols with lower $u,u$ would multiply $\Gamma^u_{ra}$ or $\Gamma^u_{rr}$ and drop out. Differentiating $\Gamma^u_{ab}=-A_{ab}/r$ and the new radial symbol gives $-2L_t$. The two trace products and the four cross products with $A$ give the remaining terms of $R_{ab}^{t}$. In $R_{ru}$ the time derivative of the connection trace contributes $-\partial_u(\theta/r)$, and the product with the angular radial symbol contributes $-\operatorname{tr}(A B_t)$.

## 2. Norms and radial bounds

The weights used below have $l=\Phi'(s)\ge l_{\min}\to\infty$, $|l^{(j)}|\le C l$ through order three, and are eventually of bounded slope for each fixed parameter. For flat fields use the norm
$$
     \|v\|=\|e^{\Phi-s/2}v\|_{L^2(ds\,d\mu_*,\, r<R_0)} .
$$
Here $R_0$ is a fixed small positive number, $d\mu_*$ the volume of $\gamma_*$ and the bundle norm fixed by $\gamma_*$. We use an outer boundary at **constant $r$** for the elliptic estimate. All operator estimates in this file hold up to this boundary. No prescribed boundary values are required. In particular
$$
        \|l y\|\le C\|(E+C_0)y\| \tag{2}
$$
for flat $y$ and a bounded matrix $C_0$. Indeed the operator on the weighted unknown is $-\partial_s+l-1/2+C_0$. Pair with $l$ times that unknown. The lower endpoint of each $s$ interval contributes a nonnegative boundary term. The derivative of $l$ gives an error bounded by $C\int l$ times the squared weighted field. This also proves (2) after multiplying $y$ by fixed powers of $r$ or $l$, adjusting the bounded matrix.

Write $I=E^{-1}$ for the integral from zero with measure $dr/r$ at fixed angle, and $v=Ib$. Set
$$
 N=\|r E b\|+\|r\partial b\|+\|r H b\|+\|r l b\|,\qquad
 M_2=\|r\partial^2 v\|.
$$
In particular $\|r l^2 v\|+\|r l\partial v\|\le C N$ by (2). We write $O_j(b)$ for bounded coefficient combinations of $b$ and derivatives through order $j$ by $E,\partial$. Coefficients used below have bounded fixed derivatives, including through $r=0$. A useful rule in (2) is that a source $C_1\partial^i b$ with $C_1=O(r)$, $0\le i\le2$, contributes at most $C(N+M_2)$ to **the norm of $y$**, without a derivative of $b$ of order two on the right. Subtract $C_1\partial^i v$ from $y$, use $[E,\partial]=0$ and apply (2) to the remainder. The same rule holds with an extra multiplicative $r$ on both sides of a transport equation with bounded coefficients.

Denote differences by $\delta$ and put
$$
    t=\delta\theta,\qquad \chi=\operatorname{tr}_\gamma b,
    \qquad P=\delta p+\operatorname{div}_\gamma b .
$$
We claim
$$
\begin{aligned}
 &\|t\|+\|\partial t\|+\|H t\|\le C N,\\
 &\sum_{j=0}^2\|\partial^j\chi\|+\|P\|+\|\partial P\|
       +\|r w\|+\|r Ew\|+\|r\partial w\|
       +\|r f\|+\|r E f\|\le C(N+M_2).
\end{aligned} \tag{3}
$$
The following details track the second derivatives.

* As in [Conic, Radial §2](../Conic/Radial.md#2-transport-estimates), $(E-1)t=M(E b)+r^2 O_0(b)$ with $M=O(r)$, by $R_{rr}=0$. Thus $g_t=t-Mb$ satisfies $(E-1)g_t=r O_0(b)$. Apply (2) through one angular derivative. For $H$ use $H=r^{-1}\Gamma\mathcal L_S/c$ and $[E,H]=-H$. The coefficients in $M/r$ and on the right after factoring out $r$ have flat $\mathcal L_S$ derivative, since all evolved coefficients have this property, also after division of a vanishing invariant jet by $r$. Thus the coefficient derivatives by $H$ are bounded and the first line follows. Through two angular derivatives the rule above gives $\|\partial^2 g_t\|\le C(N+M_2)$.
* The equations for the other two corrections are
$$
\begin{aligned}
 E\chi &= 2t+r O_0(b),\\
 (E+\theta)P&=2d_x t-tp_0+\theta\operatorname{div}_\gamma b
  +[E,\operatorname{div}_\gamma]b
  -(\operatorname{div}_\gamma-\operatorname{div}_{\gamma_0})E\gamma_0 .
\end{aligned}
$$
Here $d_x$ is the angular differential at fixed $r$. The last three terms consist of $r$ times derivatives of $b$ of angular orders zero and one. Insert $t=Mb+g_t$ and apply the rule through two derivatives of $\chi$ and one of $P$, respectively. Commutators with $\theta$ use only the zeroth bound on $P$.
* Write $h^\sharp=\gamma^{-1}h$. The identity
$$
 (1+E)w=P-\operatorname{div}_\gamma b+(E b)(h^\sharp,\cdot)
                      +(E\gamma_0)(\delta h^\sharp,\cdot)
$$
has $\delta h^\sharp=O_0(w,b)$. Subtract $b(h^\sharp,\cdot)$ from $w$ before estimating it. The new equation has just $P$, terms with $b,\partial b$, and bounded zeroth order terms in $w$. Estimate with factor $r$ through one angular derivative, using the rule. Restore $Ew$ by the identity itself.
* In the difference of the $ru$ equations,
$$
 (1+E+\theta)\delta J=-t J_0-\operatorname{div}_\gamma((1+E)w)
 -(\operatorname{div}_\gamma-\operatorname{div}_{\gamma_0})((1+E)h_0)
 -2\delta R_{ru}^t .
$$
Estimate $\delta J+\operatorname{div}_\gamma w$ first. The commutator left by this replacement contains only $w,\partial w$. By (1), the last difference costs a bounded multiple of $|Ht|+r(|H b|+|Eb|+|b|)$, using flatness of $B_{t,0}$ and $A=O(r)$. Thus $\|r\delta J\|\le C(N+M_2)$. The defining identity for $J$ now gives the last two bounds of (3), first solving for $f$ by (2).

## 3. Closing the angular derivative count

Write $Q=|h|^2-F$ in the original $r$ coordinates. The angular equation has the form
$$
 \gamma^{ij}\partial_i\partial_j b=
      -Q E^2 b+2 h^\sharp\cdot\partial E b
      +2r^{-1}\mathcal L_S E b + C_1(b)+\mathcal E_1 . \tag{4}
$$
$C_1$ is a first-order operator in $E,\partial$ with smooth bounded coefficients and $\|\mathcal E_1\|\le C(N+M_2)$. In fact (8)–(10) of [Conic, Radial §3](../Conic/Radial.md#3-principal-derivatives-and-the-exact-limiting-first-order-terms) are unchanged for the time-independent terms, with $z$ there replaced by $f$ here. They are algebraic in the coefficients and their spatial derivatives. Every discarded term in (7) there is now bounded by (3). For the additional part, $-2\delta L_t=r^{-1}\mathcal L_S E b$ by stationarity. The rest of (1) in the angular slots is bounded in norm by $C N$, using $A,\theta=O(r)$ and flatness of $B_{t,0}$. This proves (4). The bounded first order and zeroth order terms left explicitly in $C_1$ are exactly twice the corresponding frozen ones of the operator $P_E^*$ in [that same calculation](../Conic/Radial.md).

Apply $I$ to (4). On the left we get
$$
        \gamma^{ij}\partial_i\partial_j v
                   - I((E\gamma^{ij})\partial_i\partial_j v).
$$
In each of the first three terms on the right, write the last $E$ as an outer derivative and integrate by parts. The endpoint terms are bounded by $C N$ after multiplication by $r$. The integral terms have the same bound by (2), since $E(r^{-1})=-r^{-1}$. This includes the $r^{-1}\mathcal L_S$ term with the full Lie derivative. The term $I C_1(b)$ also has this bound. Since $\|r I y\|\le C l_{\min}^{-1}\|r y\|$, we obtain
$$
       \|r\gamma^{ij}\partial_i\partial_j v\|
             \le C N+C l_{\min}^{-1} M_2 . \tag{5}
$$
At fixed $r$ apply the ordinary elliptic $H^2$ estimate on the compact cut to $e^{\Phi-s/2}v$. The scalar principal coefficient $\gamma^{-1}$ is uniformly positive with bounded derivatives. One and two angular derivatives of the weight at fixed $r$ cost $C l$ and $C l^2$ times the weight, respectively. Undoing it and integrating with $dr/r$ gives
$$
 M_2\le C\big(\|r\gamma^{ij}\partial_i\partial_j v\|
            +\|r l\partial v\|+\|r l^2 v\|\big).
$$
Together with (5), this proves $M_2\le C N$ for large rate floor. In particular (3) now involves only first derivatives of the metric difference. Estimating $\partial^2 b$ directly by ellipticity of the **full** stationary symbol would be unjustified here.

## 4. Symmetric form

Normalize (4) by moving all terms to the left with the sign of $-Q E^2$ and multiplying by $\Gamma/(cd)$ with $d$ of the theorem. Put $y=e^{-s/2} b$ and use $D,\nabla$. The frozen time-independent part after the half-density change is
$$
  -(D+Z)^2+Z^2+\mathcal A_*,\qquad
  Z=\mathcal L_K/c,\qquad
  \mathcal A_*=2\mathcal H/c+1/4 ,
$$
where $\mathcal H$ is [Indicial (6)](../IntrinsicJets/Indicial.md#2-a-single-operator-for-all-orders). This is the conjugation identity in [Conic, Radial §4](../Conic/Radial.md#4-applying-the-weighted-estimate). The time term becomes $-d^{-1}(2 H D+H)$ since $E$ becomes $-D-1/2$. Use
$$
\begin{aligned}
 V&=\nabla_{z-z_*}+\tfrac12\operatorname{div}_*(z-z_*),\\
 Y&= Z+V+\tfrac12(d^{-1}H+H d^{-1}),\quad
 \mathcal A=\mathcal A_*+\nabla^*(a-a_*)\nabla,\\
 R&=D+Y,\qquad \mathcal Q=\mathcal A+Y^2,\qquad
             \mathcal P=-R^2+\mathcal Q .
\end{aligned}
$$
The adjoint in the divergence form uses the fixed cut norm and measure. $Y$ is skew and $\mathcal A$ symmetric on the cut. The symbol of the spatial part follows either by the change $\partial_i=\nabla_i-(\partial_i\log\Gamma)E$ or by inversion of the normalized metric. In particular division by $d$ normalizes the $D^2$ coefficient to $-1$. Replacing the changed principal terms by these symmetric versions costs $O(\rho)$ times first derivatives, $H$ included, and the field. For the singular term use $D(d^{-1})=O(\rho)$, $[D,H]=H$ and flatness of $H(d^{-1})$ and its derivatives. Consequently
$$
  \|e^\Phi\mathcal P y\|_{L^2}
    \le C\|e^\Phi \rho (|D y|+|\nabla y|+|H y|+l |y|)\|_{L^2}. \tag{6}
$$
All norms are still restricted to $r<R_0$. For the $S$-invariant comparison $H$ can be omitted, since all the coefficients and fields are then invariant and $H$ annihilates them. The small factor multiplying **all** first derivatives on the right will be used in both estimates.
