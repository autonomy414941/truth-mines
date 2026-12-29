# Summing the resonant contributions

We prove the transfer theorem in [the statement](README.md). We use the pair system (4) of [Construction](Construction.md) and projections (1)–(3) of [Propagation](Propagation.md). A label is mixed if both its entries are positive. All limits below are for fixed labels.

## 1. Separation before the turning points

Fix a small $r_0>0$ so $p_\alpha>0$ on $[-l,r_0]$ for all $\alpha\le\nu$. For any ordered decomposition $\alpha=\sum\beta_i$ put
$$
 D=\theta_\alpha-\sum\theta_{\beta_i}.
$$
Then $D\ge0$ on this interval. For $\rho<0$ the rates, after multiplication by $\mu$, are Euclidean norms of $(A,\sqrt{v_*-v}\,m)$, giving the triangle inequality for the derivative. For $\rho>0$ they are future timelike lengths in a Lorentz plane and the inequality reverses. Integrating from zero gives the claim on both sides. Unless all labels are proportional there is a positive constant with $D\ge c\rho^2$. In fact for a pair $\alpha=\beta+\gamma$, write
$$
 \Delta=m_\beta a_\gamma-m_\gamma a_\beta,\qquad
 d_{\beta\gamma}=\frac{\dot v_*}{4\mu_*^2}
                \frac{\Delta^2}{a_\beta a_\gamma a_\alpha}.
$$
Taylor expansion of the rates gives $D=d_{\beta\gamma}\rho^2+O(\rho^3)$. For longer decompositions group first any nonproportional pair. The linear map taking the two basic labels to $(m,a)$ is invertible. All strictly separated decompositions thus have the stated bound by compactness.

## 2. Bounds on a neighborhood of zero

On this interval set
$$
 Y_\alpha=\lambda^{-(|\alpha|-1)/2}e^{-\lambda\theta_\alpha} X_\alpha .
$$
The degree-$b$ source in the normalized equation has the form
$$
 \lambda^{(3-b)/2} e^{-\lambda D}
       (F_b+O(\lambda^{-1}))(Y_{\beta_1},\ldots,Y_{\beta_b}) . \tag{1}
$$
The pure labels are bounded by [Propagation §4](Propagation.md), and the nonbasic pure labels are $O(\lambda^{-1/2})$. We claim for every mixed label that
$$
 |Y_\alpha|\le C E_\alpha,\qquad
 \operatorname{dist}\big(Y_\alpha,\{(H,q_\alpha H):H\text{ transverse trace free}\}\big)
       \le C\lambda^{-1/2} E_\alpha,\qquad
 E_\alpha=e^{-c_\alpha\lambda(\min(\rho,0))^2}, \tag{2}
$$
where $c_\alpha>0$ may decrease with degree.

Induct on degree. Initial normalized mixed data are $O(\lambda^{-1/2}e^{-c\lambda l^2})$ by the strict phase separation of the basic inputs. Every nonproportional term in (1) is bounded by $C\sqrt\lambda e^{-c\lambda\rho^2}$. In a proportional decomposition of a mixed label all children are mixed. Use (2) for them. Degree at least three then costs at most $C E_\alpha$. The quadratic term costs at most $C\sqrt\lambda E_\alpha$, but its projection onto the growing subspace costs only $C E_\alpha$. Indeed the leading two transverse waves in the same direction obey (6) of Propagation, so only the errors in (2) and the lower-order coefficient can contribute after projection.

In (3) of Propagation the growing source therefore has integral up to $\rho$ at most $C E_\alpha(\rho)$, reducing $c_\alpha$ to absorb the Gaussian tail. The stable source convolved with $C e^{-c\lambda(\rho-r)}$ is bounded by $C\lambda^{-1/2} E_\alpha(\rho)$, since $E_\alpha$ is nondecreasing. Bounded couplings between the two components preserve the first bound of (2) by Gronwall's inequality, applied on each interval ending at $\rho$ with this common right bound. Substitution gives the same stable estimate, so $Y_\alpha=(H,q_\alpha H)+O(\lambda^{-1/2}E_\alpha)$ with $\Pi H=H$.

Finally the scalar constraint in (2) of Construction, normalized as for $Y_\alpha$ and divided by $\lambda^2$, gives
$$
 p_\alpha\operatorname{tr}H_\perp=O(\lambda^{-1/2}E_\alpha).
$$
Indeed the linear principal symbol is $p_\alpha\operatorname{tr}H-H(k_\alpha^\sharp,k_\alpha^\sharp)$, the lower linear errors are $O(\lambda^{-1}E_\alpha)$, and each product of $b\ge2$ lower terms gains $\lambda^{-(b-1)/2}e^{-\lambda D}$. Since $p_\alpha$ stays positive, the second estimate of (2) follows. The trace-free projection is on the three-dimensional orthogonal complement in the tangential Lorentz space.

## 3. The mixed Ricci component

Freeze the metric at zero and put $N=\mu_* e_2\cdot(dx,dy)$. The covectors $L,N$ of the statement satisfy $L^2=L\cdot N=0$, $N^2=1$. Then $k_\alpha=m_\alpha L+a_\alpha N$. Take two transverse trace-free tangential tensors $H,J$ at labels $\beta,\gamma$. Extend by zero on the normal slot. The derivative covectors of the frozen plane waves are
$$
 P=a_\beta d\rho+\mathrm i k_\beta,\qquad
 Q=a_\gamma d\rho+\mathrm i k_\gamma .
$$
They satisfy $P^2=Q^2=P\cdot Q=0$. We compute one component of the mixed Ricci derivative $\mathcal B$ on these tensors.

Write $W=L^\sharp$ in the frozen metric. This constant field is Killing also for the sum of the two plane-wave perturbations, since $P(W)=Q(W)=0$. The Killing identity
$$
 \operatorname{Ric}(W,W)=\tfrac14 (dW^\flat)_{ab}(dW^\flat)^{ab}
                    -\tfrac12\Box(g(W,W))
$$
holds for the perturbed metric. The mixed coefficient of the first term is $-H(W,Q)J(W,P)$, with covectors in slots raised by the background. This follows by contracting $P\wedge H(W,\cdot)$ and $Q\wedge J(W,\cdot)$. For the second term, inverse variation of the wave operator gives
$\tfrac12 H(Q,Q)J(W,W)+\tfrac12 J(P,P)H(W,W)$,
since the first variations of the contracted Christoffel symbol vanish by transversality and trace freeness. Now $Q$ in a slot of $H$ may be replaced by $-\mathrm i\Delta L/a_\beta$ and $P$ in $J$ by $\mathrm i\Delta L/a_\gamma$. Thus
$$
 c_\alpha(\mathcal B)=-\tfrac12\Delta^2 c_\beta(H)c_\gamma(J),\qquad
 \alpha=\beta+\gamma . \tag{3}
$$
This identity holds for arbitrary physical input polarizations. It includes the sign coming from tangential Fourier differentiation. Projection $\Pi$ at the output leaves this component unchanged since $L\cdot k_\alpha=0$.

## 4. The shrinking interaction interval

For each fixed $z\in\mathbb R$ use $\rho=z/\sqrt\lambda$. The pairs $Y_\alpha$ converge locally uniformly in $z$ to $(H_\alpha(z),a_\alpha H_\alpha(z))$ with transverse trace-free first component at zero. At the two basic labels these are the transported input tensors $H_i^*$. At higher pure labels they are zero.

To see convergence for mixed labels induct on degree. By (2) the stable parts tend to zero. In the growing equation the normalized homogeneous transport on a bounded $z$ interval tends to the identity, and the bounded linear terms have vanishing integral there. On the entire interval from $-l$ up to fixed $z/\sqrt\lambda$, the projected terms bounded by $C E_\alpha$ have integral tending to zero. The only other terms are the nonproportional quadratic products. After the change of variables their integrands are bounded by $C e^{-c z^2}$. The projection and transport coefficients tend to their frozen values at zero for bounded integration variables. Dominated convergence, or first removing uniformly small Gaussian tails, gives the claimed limit of the full growing component. By (2) it is physical.

More explicitly let $b_\alpha(z)=c_\alpha(H_\alpha(z))$. At a mixed node,
$$
 b_\alpha(z)=-
 \sum_{\beta+\gamma=\alpha,\ \Delta\ne0}
   \frac{\Delta^2}{4a_\alpha}
   \int_{-\infty}^{z}
    e^{-d_{\beta\gamma}w^2} b_\beta(w)b_\gamma(w)\,dw . \tag{4}
$$
The pairs are ordered. The factor $1/(2a_\alpha)$ in addition to (3) is exactly projection (2) of Propagation applied to a source in the second component. This is a convergent integral for every $z$, including $+\infty$. The full tensor limits also have limits there by the same Gaussian domination.

For $\alpha=(i,j)$ mixed, (4) gives
$$
 b_\alpha(z)=(-1)^{i+j-1}
   c_1(H_1^*)^i c_2(H_2^*)^j\, B_\alpha(z),
 \qquad B_\alpha(z)>0\quad(-\infty<z\le+\infty).
$$
Induction gives a common sign for every nonzero contribution after removing the same product of incident components. At least one independent split contributes at every mixed node. Use the basic pair at $(1,1)$ and otherwise remove one basic label leaving a mixed label. Thus no cancellation of this component is possible within the coefficient being calculated.

## 5. Beyond the saddle, including turning points of proper sublabels

We now use the target assumptions. On $[0,R]$ choose a weight rate $b^\circ_\alpha$, linear in the label, with
$$
 b^\circ_\nu=q_\nu,\qquad
 b^\circ_\alpha-\sqrt{(p_\alpha)_+}\ge c\rho
       \quad\text{for all proper sublabels}. \tag{5}
$$
Under (3) of the statement take $b^\circ_\alpha=A_\alpha q_\nu/A_\nu$. The strict ratio comparison gives (5) by subtracting squares near zero and by continuity away from zero. Under (4) take
$$
 b^\circ_\alpha=
  \frac{A_\alpha A_\nu-(v-v_*)m_\alpha m_\nu}
       {\mu\sqrt{A_\nu^2-(v-v_*)m_\nu^2}} .
$$
It is strictly positive on the interval and
$$
 (b^\circ_\alpha)^2-p_\alpha=
 \frac{(v-v_*)(A_\alpha m_\nu-A_\nu m_\alpha)^2}
 {\mu^2(A_\nu^2-(v-v_*)m_\nu^2)} .
$$
No proper sublabel is proportional to $\nu$ by coprimality. This proves (5).

Replace $\theta_\alpha$ in the normalized pairs by $\int_0^\rho b^\circ_\alpha$ and denote the resulting pairs by $\widetilde Y_\alpha$. For the target this is unchanged. All exponential factors in products now cancel exactly. The homogeneous normalized evolution of every proper sublabel from $r$ to $\rho$ for $0\le r\le\rho\le R$ satisfies
$$
 \|\mathcal U_\alpha(\rho,r)\|\le C e^{-c\lambda(\rho^2-r^2)} . \tag{6}
$$
Near zero use bounded evolution after subtracting $q_\alpha$ by Propagation §1 and then subtract the additional rate in (5). Away from zero, $M_\alpha-b^\circ_\alpha I$ has uniformly strictly negative spectral real parts by (5), even at a turning point. Use the smooth Lyapunov norm of Propagation §1 on the whole remaining interval, and combine the bounds. This proves (6) with fixed constants for the finite set of labels.

The bounds at zero and induction in (1), now with zero exponent in the source, give
$$
 |\widetilde Y_\alpha(\rho)|\le C e^{-c_\alpha\lambda\rho^2}
 \quad\text{for each proper sublabel}.
$$
Indeed a source of size $C\sqrt\lambda e^{-c'\lambda r^2}$ integrates against (6) to at most $C\sqrt\lambda\,\rho\, e^{-\min(c,c')\lambda\rho^2}$, allowing a smaller positive exponent. The target's normalized homogeneous evolution is bounded. Its source after $z/\sqrt\lambda$ for positive $z$ therefore costs at most $C\int_z^\infty e^{-c w^2}dw$ in the value at $R$.

For fixed positive $z$ take the limit in propagation from $z/\sqrt\lambda$ to $R$. The target pair at the starting point has the limit of §4, and the homogeneous part converges to growing transport from zero by Propagation §1. Let $z\to+\infty$. The source tail tends to zero and the limiting datum has nonzero component (4). Invertibility of the transport gives (6) of the statement. In the normalized equation for $\ddot h_\nu(R)/\lambda^2$ all products of proper sublabels are exponentially small, so the limit is $q_\nu(R)^2 H$ by (1) of Propagation. The terms in the curvature formula with a single differentiated target cost at most order $1/\lambda$ after the same second-derivative normalization, and products of proper labels again vanish. This proves the curvature conclusion.
