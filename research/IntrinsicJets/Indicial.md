# The operator on each transverse coefficient

These are the identities of [Zhou v2, (2.9)–(2.12)](https://arxiv.org/abs/2611.11495v2) with $P_j$ and $\mathcal H$ here equal to half his $P_n$ and operator $\mathcal A$ respectively, and with his $X=K$, scalar $A=-c$. We verify the calculation explicitly to distinguish its sign-independent content and to fix conventions for the Ricci-flat application.

Use [the affine gauge](Cut.md), and
$$
 g=2\,du\,dr+r^2 F\,du^2+2r h_a\,du\,dx^a+\gamma_{ab}\,dx^a dx^b .
$$
All three coefficient fields are independent of $u$ to infinite order at zero. In this calculation we work just with Taylor coefficients. Use $\operatorname{Ric}(g)=0$. The proof also allows $\operatorname{Ric}(g)=\Lambda g$ for constant $\Lambda$ under the same intrinsic hypotheses stated below. The exterior application uses $\Lambda=0$.

At order zero the horizon one-form is $h$, the metric is $\gamma$, and we use the identities
$$
 K^\flat=d\Gamma+\Gamma h,\qquad K\Gamma=0,\qquad
 \mathcal L_K\gamma=0,\qquad
 \Gamma F-|K|^2/\Gamma=-c,\qquad \Gamma>0. \tag{1}
$$
In particular $K$ preserves $h$ and $F$. We need only that $c$ be constant in this argument. Write $D$ for the section connection, $\Delta=D^aD_a$, and use normalized symmetrization. For a two-form $J$ put
$$
 (J\cdot b)_{ab}=J_{(a}{}^d b_{b)d}.
$$
Thus $\mathcal L_K b=D_K b+dK^\flat\cdot b$ on symmetric two-tensors.

## 1. The homogeneous equation

Fix an integer $j\ge1$. Consider differences at order $r^j$ for two solutions with the same lower coefficients. One can equally take the derivative of a family with common lower coefficients. Use $b,w,z$ for the differences in $\gamma,h,F$ respectively, using coefficients of powers and no factorials. The two first traces at $j=1$ must agree, as holds for data related by the intrinsic rotation after [fixing the cut](Cut.md). At $j\ge2$ trace agreement will follow from the equation.

Here are the required Gaussian null formulas, also given in [Katona–Lucietti, Appendix A (57)–(60)](https://arxiv.org/abs/2309.04238). In this display alone use the evolving section metric and one-form, and set
$$
 B=\tfrac12\gamma',\quad \theta=\operatorname{tr} B,\quad
 Q=|h|^2-F,\quad p_a=\tfrac12(r h_a)'-r B_{ad}h^d,\quad
 E_{ab}=D_{(a}h_{b)} .
$$
Primes are $r$ derivatives, with index raising performed where indicated. Up to terms flat at $r=0$,
$$
\begin{aligned}
 R_{rr} &= -\theta'-|B|^2,\\
 R_{ra} &= (\partial_r+\theta)p_a+D^d B_{ad}-D_a\theta,\\
 2R_{ru} &= (\partial_r+\theta)\big((r^2F)'-r h^a(r h_a)'\big)
                      +D^a((r h_a)'),\\
 R_{ab} &= \operatorname{Ric}^{\gamma}_{ab}
       +(\partial_r+\theta)(r E_{ab}-r^2 Q B_{ab})+rD_d(h^dB_{ab})\\
 &\hspace{12mm} -2p_a p_b-2r(D_d h_{(a})B_{b)}{}^d+2r^2 Q B_{ad}B_b{}^d .
\end{aligned} \tag{2}
$$
Here $R$ on the left denotes the spacetime Ricci tensor. Discarding $u$ derivatives is valid to every order by smooth flatness. In particular the formulas require no Killing assumption off the horizon. For a check, in section normal coordinates $\Gamma^u_{ab}=-B_{ab}$, $\Gamma^r_{ra}=p_a$, $\Gamma^r_{ab}=r E_{ab}-r^2 Q B_{ab}$ and $\Gamma^d_{ab}={}^{\gamma}\Gamma^d_{ab}+r h^d B_{ab}$. The product terms using $\Gamma^u_{ua}=-(r h_a)'/2$, $\Gamma^d_{ra}=B_a{}^d$ and $\Gamma^d_{ua}=r(D_{[a}h_{b]}+h_b(r h_a)'/2)\gamma^{bd}$ give the last line.

Return to horizon values in the remaining formulas. In the first equation of (2) the difference of the coefficients of order $j-2$ for $j\ge2$ is $-j(j-1)\operatorname{tr} b/2$. Thus $b$ is trace free for every $j$ under consideration. At order $j-1$ in the second equation and order $j$ in the third one obtains
$$
 (j+1)w_a=j b_{ad}h^d-D^d b_{ad},\qquad
                 z\ \text{determined by } b,w . \tag{3}
$$
Indeed the order-$j$ difference of $p$ is $((j+1)w-j b(h^\sharp,\cdot))/2$. Also the coefficient of $z$ in the third equation is $(j+1)(j+2)$, with no derivatives of $z$ on the section and all other differences expressible using $b,w$. This triangular determination suffices.

Use the normalization
$$
 (\Delta_L b)_{ab}=-\tfrac12\Delta b_{ab}
             +\operatorname{Ric}^\gamma_{(a}{}^d b_{b)d}
             -R^\gamma_{a d b e} b^{de}.
$$
The curvature convention gives the usual linearized section Ricci tensor $\Delta_L b+D_{(a}(\operatorname{div}b)_{b)}$ for trace-free $b$, with $(\operatorname{div}b)_a=D^d b_{ad}$. Define for any one-form $Y$
$$
 (\mathcal A_Y b)_{ab}
       =Y_{(a}D^d b_{b)d}-Y^d D_{(a} b_{b)d}. \tag{4}
$$
The angular equation at order $j$ is then $P_j b=0$ where
$$
\boxed{
 P_j b=(\Delta_L-\Lambda)b
   +(j+\tfrac12)D_{h^\sharp}b
   +\mathcal A_h b+j\,dh\cdot b
   +\tfrac j2\big(\operatorname{div}h-(j+1)Q\big)b .} \tag{5}
$$
For detail, the differentiated $rE$ term contributes
$$
 (j+1)\big(D_{(a}w_{b)}-h^d D_{(a}b_{b)d}+\tfrac12 D_{h^\sharp} b_{ab}\big).
$$
Substitution from (3) cancels the symmetrized derivative of $\operatorname{div}b$. The derivative of $b(h^\sharp,\cdot)$ leaves the second term of (4) and $j(D_{(a}h^d)b_{b)d}$. Together with $-2r(D_dh_{(a})B_{b)}{}^d$ this gives the $j\,dh$ term. The $p$ difference gives the first term of (4) via $-2p_a p_b$. The divergence of $r h^d B_{ab}$ supplies $j/2$ of the drift coefficient as well as the divergence multiplier. The derivative of $-r^2 Q B$ gives the $Q$ term. All differences of $\theta$ through order $j-1$ vanish. The terms carrying two factors of $B$ and two powers of $r$ have identical order-$j$ coefficients. This also shows directly why no coefficient beyond $j$ enters. For $j=1$, (5) agrees with the trace-free form of [Li–Lucietti, (22)](https://arxiv.org/abs/1509.03469) using $F=|h|^2/2-\operatorname{div}h/2+\Lambda$.

## 2. A single operator for all orders

Put
$$
 p=d\log\Gamma,\qquad Y=\Gamma h=K^\flat-d\Gamma,\qquad C=\Gamma^j b
$$
(where $p$ now denotes a section one-form independent of $r$). Define
$$
\begin{aligned}
 (\mathcal H C)_{ab}={}&-\tfrac12 D^d(\Gamma D_d C_{ab})\\
 &+\Gamma\big(\operatorname{Ric}^\gamma_{(a}{}^d C_{b)d}
             -R^\gamma_{a d b e} C^{de}-\Lambda C_{ab}\big)
     +(\mathcal A_Y C)_{ab}-\tfrac12(dY\cdot C)_{ab}.
\end{aligned} \tag{6}
$$
It has no $j$ dependence. The conjugation identity is
$$
 \boxed{\Gamma^{j+1}P_j(\Gamma^{-j}C)
       =\mathcal H C-\tfrac c2 j(j+1) C+(j+\tfrac12)\mathcal L_K C .} \tag{7}
$$

To verify this use
$$
 \operatorname{div}h=-\Delta\log\Gamma,\qquad
 \langle h,p\rangle=-|p|^2,\qquad Q=|p|^2+c/\Gamma .
$$
The divergence identity follows by writing $h=K^\flat/\Gamma-p$. In the Laplacian the conjugation replaces $\Delta$ by
$\Delta-2jD_{p^\sharp}+j^2|p|^2-j\operatorname{div}p$.
Together with the drift this gives the divergence-form second derivative in (6), $(j+1/2)D_K$ and the scalar correction
$$
 \tfrac j2\Gamma\big(\operatorname{div}p+(j+1)|p|^2\big).
$$
The scalar term of (5) thus leaves just $-cj(j+1)/2$. Conjugating (4) gives $\mathcal A_Y+j\Gamma(p\wedge h)\cdot$. Adding $j\Gamma dh\cdot$ leaves $\mathcal A_Y+j\,dY\cdot$. Since $dY=dK^\flat$, the derivative $D_K$ then becomes the Lie derivative with the residual $-dY\cdot/2$ in (6).

## 3. The skew part forces invariance

The operator $\mathcal H$ preserves trace-free symmetric tensors. The trace of (4) is zero by symmetry of $b$, and the two section curvature terms cancel in the trace. On the closed section $\mathcal H$ is formally self-adjoint for the ordinary Riemannian $L^2$ inner product. Indeed the divergence term and the algebraic curvature terms are symmetric. For (4), integrating its two terms by parts and interchanging the paired tensors gives
$$
                 \mathcal A_Y^*=\mathcal A_Y-dY\cdot .
$$
In detail, for a symmetric test $U^{ab}$ the coefficient of $C_{bd}$ in the pairing after integration is
$-D^d(U^{ab}Y_a)+D_a(U^{ab}Y^d)$, symmetrized in $b,d$. Its terms differentiating $Y$ give $-(dY\cdot U)^{bd}$. The action $dY\cdot$ is skew since $dY$ is a two-form. This proves the sign and factor in (6).

All data defining $\mathcal H$ are preserved by the flow of $K$. Hence $\mathcal H$ commutes with $\mathcal L_K$, which is skew-adjoint on smooth tensors by isometry and compactness. Pair (7) with $\mathcal L_K C$. The $\mathcal H$ term vanishes by the two adjoint relations and commutation, as does the scalar term. In fact
$$
 \|\Gamma^{j+1}P_j b\|_2^2
 =\|(\mathcal H-\tfrac c2 j(j+1))C\|_2^2
                  +(j+\tfrac12)^2\|\mathcal L_K C\|_2^2. \tag{8}
$$
Consequently every homogeneous difference in §1 satisfies
$$
 \mathcal L_K C=0,\qquad \mathcal H C=\tfrac c2 j(j+1)C.
$$
The same invariance holds for $b$ because $\Gamma$ is invariant. The relations (2)–(3) then give it for $w,z$.

There is no assertion of a uniform inverse on the complement of all such eigenspaces as $j$ varies. Even at fixed $j$, the norm estimate for the Lie derivative alone is not a bound for a general angular derivative. The compactness and commutation here are properties **on the section**.
