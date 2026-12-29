# A fixed Gaussian wave and transport system

Use a stationary Gaussian slab $g=dr^2+h_r$ as in [Weight](Weight.md). The metric in this file is the reference. We describe both exact linearization and the treatment of smooth errors in the comparison argument. Local coordinate frames on the face are permitted throughout. For Fourier transformation on a translation-invariant face use its global parallel coordinate frame there, including the normal.

## 1. Linearization

Let $b$ be a stationary symmetric tensor in Gaussian gauge $b_{r\mu}=0$, flat at the face. Put $g_\epsilon=g+\epsilon b$. This family remains in the same Gaussian gauge. Identify the tangent bundle with its value at zero by parallel transport along $n=\partial_r$. In a local frame at the face with first member $n$, let $F_A=M_A{}^i\partial_i$ be the transported frame for $g_\epsilon$, and put
$$
 \nabla_{F_A} F_B=G_{AB}{}^C F_C,\qquad \mathcal R=F^*\mathrm{Rm}(g_\epsilon).
$$
Here $\mathcal R$ has four covariant slots on the fixed initial bundle. The fiber metric is fixed in $\epsilon$ since $b|_0=0$. Dots denote derivatives at $\epsilon=0$. Set
$$
  W=\dot{\mathcal R},\quad Q=(\dot M,\dot G,D\dot M,D\dot G),\qquad
                J=D\operatorname{Ric}_g[b].
$$
In $J$ the symbol $D\operatorname{Ric}$ denotes the Fréchet derivative. Elsewhere $D$ denotes coordinate derivatives. All arrays are flat by the transverse ODE and finite differentiation.

We use the following system, where $O$ denotes linear combinations with smooth bounded coefficients of the reference, including its fixed finite derivatives:
$$
 \begin{aligned}
 b &=O(Q),\\
 \partial_r Q&=O(W,DW,Q),\\
 \Box_g W&=O(W,DW,Q,J,DJ,D^2J).
 \end{aligned} \tag{1}
$$
In the last equation the wave operator acts on scalar components. For the first equation differentiate the frame Gram matrix. For the second, with $F_0=n$, use
$$
 [n,F_A]=-G_{A0}{}^C F_C,\qquad
 \partial_r G_{AB}{}^C=(R(n,F_A)F_B)^C-G_{A0}{}^E G_{EB}{}^C.
$$
The first controls $\partial_r M$. Differentiate both in the variation and once in coordinates. For the last equation use the identity on every metric
$$
   \nabla^\alpha\nabla_\alpha \mathrm{Rm}
      =\mathrm{Rm}*\mathrm{Rm}+\nabla^2\operatorname{Ric}
                          \ \text{with fixed contractions and permutations}.
$$
Indeed apply a divergence to differential Bianchi, commute to put the inner divergences next to the curvature, and apply contracted Bianchi. In the moving frame the component wave correction involves $M,G$ and their first derivatives, acting on the curvature and its first derivatives. The coefficient variation of the scalar wave involves the same frame variables and acts on the fixed reference curvature with at most two derivatives. For a vacuum reference, the variation of $\nabla^2\operatorname{Ric}$ contains only terms through two derivatives of $J$. This proves (1). For a non-vacuum reference, include additional terms bounded by
$$
  C\sum_{a\le2}|D^a\operatorname{Ric}(g)|\sum_{j\le2}|D^j b|
   +C|Q| .
$$
This follows by computing the two covariant derivatives of Ricci in coordinate slots before pulling back. The coordinate connection and its first derivatives vary by combinations through order two of $b$.

The equations before taking bounds are natural under constant linear changes of tangential coordinates and of the initial frame. In particular, for a homogeneous reference they give an ODE system at a Fourier covector. A constant linear basis change can be used **separately at each covector**. The frame indices, coordinate indices and derivative indices all have to be transformed. If the transformed metric and its inverse are uniformly bounded together with their derivatives through the orders used, the transformed system has uniformly bounded coefficients. This follows directly from the formulas above and the parallel ODE on a fixed interval. There is no differentiation in the Fourier label.

## 2. Extending a commuting germ along the whole cylinder

Assume (1) of [Weight](Weight.md) and vacuum. Let $Z$ be a field commuting with $T$ on a one-sided stationary neighborhood $r<0$ of the entire face and Killing there. Use $b=\mathcal L_Zg$ and extend by
$$
    \partial_r Z^r=0,\qquad \partial_r Z^a=-h^{ab}\partial_b Z^r .
$$
These are exactly the Gaussian gauge conditions. Integrate from an interior slice of the known side. This gives a smooth stationary extension and $b$ is flat. Naturality gives $J=\mathcal L_Z\operatorname{Ric}=0$. The same proof works starting with a smooth stationary formal Killing field along the whole face, by matching its transverse ODE jets.

Apply (4) and (6) of Weight to the arrays in (1), using a fixed radial cutoff equal to one on $0<r\le r_1$ and zero near $R$. All radial cutoff errors have weighted norm at most $C r_1^{-\tau}$. Fixed angular partitions cost bounded first-order terms in the wave equation. After squaring and summing on the compact section we have, writing the same letters for cut-off arrays,
$$
 \tau\|Q\|_\tau^2+\tau\|DW\|_\tau^2+\tau^3\|W\|_\tau^2
       \le C\big(\|Q\|_\tau^2+\|DW\|_\tau^2+\|W\|_\tau^2+r_1^{-2\tau}\big).
$$
Increasing $\tau$ and taking a limit forces $Q,W$, hence $b$, to vanish on $0<r<r_1$. This proves extension and its uniqueness follows from Killing transport. There is no assumption that $Z$ is tangent to the face. Compactness is used for the whole spatial face. The singular estimate does not localize in general to a single contact point.

## 3. Comparing two metrics

For a vacuum reference and another stationary vacuum metric in the same coordinates with the same metric and first normal derivative at the face, the difference $b$ is flat. This follows by iterating the angular equations
$$
 \operatorname{Ric}(g)_{ab}
   =\operatorname{Ric}(h)_{ab}-\partial_r K_{ab}
          -(\operatorname{tr}_h K)K_{ab}+2K_{ac}h^{cd}K_{db},
                 \qquad K=h'/2 .
$$
They solve for the second normal derivative with no division by a tangential coefficient. Moreover $J$ is quadratic in the sense of [Products](Products.md), by Taylor expansion of Ricci. With (1) of Weight the same estimate as in §2 has the added term $C\sum_{j\le2}\|D^j J\|_\tau^2$ on the right. By (1) of Products it is $O(\tau^{-N})\|b\|_\tau^2$ for every $N$. Use the first line of (1) and the radial cutoff error for the tail to absorb this term and obtain equality. In [Boost](Boost.md) the Fourier argument costs more derivatives of $J$, still finite in number.
