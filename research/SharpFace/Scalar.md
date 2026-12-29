# Real scalar correction and a stationary tensor

Take the real parts of the first complex mode at each index,
$$
       g_1=\sum_j \chi_j a_{j,0}\cos\psi_j,\qquad
       \psi_j=m_j\theta+k_j x .
$$
Write $Q(g_1)=\langle dg_1,dg_1\rangle_g$. The notation $Q$ here is separate from the scalar coefficient in (5). We use [Liao–Lü–Zhang–Zheng, Lemma 3.4 and (4.20)–(4.23)](https://arxiv.org/abs/2610.25327) with the opposite sign of the wave operator.

## 1. Removing division by the real wave

On $I_j$, write $a=a_{j,0}$, $\psi=\psi_j$, $\ell=a'/a$, $\mu=k_j^2/r^2-m_j^2$. In particular $\mu\asymp m_j^2 w_j>0$. For $g_0=a\cos\psi$ the identity
$$
   (1-\ell^2/\mu)\cos\psi\ g_0/a+\mu^{-1}Q(g_0)/a^2=1              \tag{10}
$$
holds since $dr$ and $d\psi$ are orthogonal. Put
$$
 D=(1-\ell^2/\mu)\cos\psi\ g_1/a+\mu^{-1}Q(g_1)/a^2,\qquad
              R=P g_1/a .
$$
By [Modes (7)](Modes.md), $D-1$ and $R$ are bounded with every fixed number of derivatives by $e^{-c H_j+C_l L_j}$, since each term contains the weak mode or a derivative of it. Thus $D\ge1/2$ at large indices. Set
$$
 \alpha=-\frac{R(1-\ell^2/\mu)\cos\psi}{D},
 \qquad \eta=-\frac{R}{2\mu a D},\qquad \phi=\eta g_1 .
$$
These quantities extend by zero outside the $I_j$, since $P g_1=0$ on neighborhoods of their edges. They satisfy
$$
                   P g_1+\alpha g_1+2\eta Q(g_1)=0 .
$$
The corrected pair is
$$
 \begin{aligned}
       u&=e^\phi g_1,\\
       V&=\alpha-2\langle dg_1,d\eta\rangle_g-P\phi-Q(\phi).
 \end{aligned}                                                   \tag{11}
$$
The product rule gives $Pu+Vu=0$ including at zeros of $g_1$. No division by a cosine occurs. All the coefficients $\alpha,\eta,\phi,V$ obey the same fixed-order bounds as $R$, with changed constants. In particular they extend smoothly, flat on the negative side. The angular derivative bounds of all orders are proved separately in [Regularity](Regularity.md).

## 2. Comparison with the solution

On all $I_j$,
$$
                  |u|+m_j^{-1}|\partial_\theta u|\ge c\,e^{-2L_j}
$$
by the dominant cosine and its derivative, (7), and (11). Thus for every fixed $N,l$ we have, even pointwise,
$$
          |\partial^l V|\le C_{l,N}(|u|+|\partial_\theta u|)^N .
$$
Here $\partial^l$ denotes any coordinate derivative of that order. In particular $u$ is nonzero arbitrarily close on the positive side. For $s\in I_j$, the norm $W(s)$ of [the statement](README.md) is at least $e^{-3L_j}$ by integrating over
$$
                s_j-4w_j/5<s'<s_j-7w_j/10 .
$$
Indeed on this interval $u=g_1$, the $j$th amplitude exceeds $e^{-2L_j}$, the neighbor is negligible, and $\log(1/w_j)=o(L_j)$. Thus $|\partial^l V|\le C_{l,N} W(s)^N$ there. Elsewhere $V$ and all derivatives vanish. Monotonicity of $W$ gives the norm bound on the whole interval $(0,s)$. The same bound holds with $V$ replaced by $Pu$.

## 3. A transverse trace-free perturbation

Put $\omega=dt+2d\theta$, $\nu=dy$ and
$$
            h=u(\omega\otimes\nu+\nu\otimes\omega) .
$$
The one-forms are parallel, unit spacelike and orthogonal. Their dual vectors $T,\partial_y$ kill $u$. Hence $\operatorname{tr}_g h=\operatorname{div}_g h=0$, $h(\partial_s,\cdot)=0$ and $\mathcal L_T h=0$. On a flat metric the linearized Ricci formula reduces to $-\tfrac12\Box_g h$, which is $V h/2$. In an inertial frame,
$$
           (D R)_{g}[h]_{B\, T\, B\,\partial_y}=-\tfrac12 B^2 u
$$
up to the curvature convention. This is nonzero somewhere on every central slice $s=s_j$ by the uncorrected pure cosine there. Thus the example cannot be explained by an infinitesimal coordinate change.

For clarity, the metric $g+h$ is smooth Lorentzian after shrinking. Its **full** Ricci tensor has the ordinary quadratic error in addition to the linearized value above. The bound on that value does not cancel the quadratic term. None of these metrics is offered as a solution of the vacuum equations except the original flat $g$.
