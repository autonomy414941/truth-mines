# One-sided extension of a whole Killing algebra

The result below adapts [Ionescu–Klainerman, §2, especially Theorem 2.4](https://arxiv.org/abs/1501.01587). We give the details for a regular stationary limit. This allows a finite algebra stable under the bracket with the stationary field. Individual elements need not commute with that field. The proof works with any number of spacelike dimensions and uses no duality specific to four dimensions.

Let $T$ be a smooth nonvanishing Killing field on a smooth Lorentzian Ricci-flat manifold. Write $X=g(T,T)$ and fix $p$ with $X(p)=0$ and $|dX|_g^2(p)>0$. On a sufficiently small box at $p$, **every Killing field on the open half $X>0$ extends through $p$**, after shrinking. No a priori bound on its derivatives at the interface is required. The extension is unique as a germ along that half. This conclusion is directional.

## 1. The scalar estimate

Set $f=-X$. We will localize into $f\ge0$ from data zero on $f<0$. Since $Tf=0$ and $\nabla_T T=\nabla f/2$, one has
$$
 \nabla^2 f(T,T)=-|df|_g^2/2<0
$$
at $p$. Center a smooth coordinate chart $x$ there. Use
$$
 \phi=-f+\tfrac12 K f^2-\epsilon |x|^2
$$
for small fixed $\epsilon>0$ and large $K>0$. Denote $V=\nabla\phi$, $H=\nabla^2\phi$, $a=g(V,V)$. In a sufficiently small box there are constants $m,M,c>0$ such that
$$
 H(W,W)+m g(W,W)+M g(T,W)^2\ge c|W|^2,\qquad
 H(V,V)-m a\ge c. \tag{1}
$$
All norms without a metric subscript are positive coordinate norms. For the first inequality at $p$, set $K=0$ initially. We have $H(T,T)>0$ for $\epsilon$ sufficiently small. On $T^\perp$ the metric is positive semidefinite with radical $\mathbb R T$, so adding a large $m g$ works there, by completing the square in the $T$ direction. A large $M$ takes care of a complement. Increasing $K$ now adds $K df\otimes df$ at $p$ and leaves $V(p)$ unchanged. Since $df(V)\ne0$ there, the second inequality follows. Use continuity.

With volume density of $g$, write $\|u\|_\tau=\|e^{\tau\phi}u\|_{L^2}$. For smooth functions supported compactly in the box and large $\tau$,
$$
 \tau^3\|u\|_\tau^2+\tau\|\partial u\|_\tau^2
 \le C\left(\|\Box_g u\|_\tau^2+\tau\|Tu\|_\tau^2\right). \tag{2}
$$
In fact, set $w=e^{\tau\phi}u$. The conjugated operator is $S+A$ where
$$
 S=\Box_g+\tau^2 a,\qquad A=-2\tau V-\tau\Box_g\phi.
$$
The first is formally symmetric and the second skew. Integration by parts gives
$$
 2\langle Sw,Aw\rangle
 =4\tau\int H(\nabla w,\nabla w)+4\tau^3\int H(V,V)w^2
 -\tau\int (\Box_g^2\phi)w^2 .
$$
Subtract $4\tau m\langle Sw,w\rangle$ from this cross term, losing at most $\tfrac12\|Sw\|^2+C\tau^2\|w\|^2$ in the lower bound for the squared norm of $S+A$ applied to $w$. The modified cross term has exactly the two quadratic forms in (1) apart from the $M$ term and the displayed zeroth order error. Thus a term $4\tau M\|Tw\|^2$ on the right suffices. Since $T\phi(p)=0$, the contribution $8\tau^3 M\int |T\phi|^2w^2$ is absorbed after shrinking. Replacing $\partial w$ by $e^{\tau\phi}\partial u$ uses the already controlled $\tau^3\|w\|^2$. This proves (2).

For any smooth $L$ transverse to the interface, $L\phi$ is bounded away from zero after shrinking. Integration of $L(e^{2\tau\phi}u^2)$ including the bounded divergence of $L$ gives
$$
 \tau^2\|u\|_\tau^2\le C\|Lu\|_\tau^2. \tag{3}
$$
In (3) take a box where $L\phi$ has fixed sign.

It follows that if smooth finite arrays $W,Q$ vanish on $f<0$ and satisfy
$$
 |\Box_g W|+|LQ|\le C(|W|+|\partial W|+|Q|),\qquad
 |TW|\le C(|W|+|Q|),
 \tag{4}
$$
then both vanish near $p$. The operators here act on scalar entries. Apply (2) to a cutoff of $W$ and (3) to the same cutoff of $Q$, sum, and absorb the terms with no derivatives of the cutoff. Choose the cutoff one near $p$ and zero near the walls of the box. On the support of its derivatives where $f\ge0$, $\phi$ is bounded above by a strictly negative constant since $Kf<1$ in the box. Hence the remaining right side is exponentially small in $\tau$ compared to the weight in a smaller neighborhood of $p$. Let $\tau$ tend to infinity.

## 2. Geodesic extension

Choose Gaussian normal coordinates $(\rho,y)$ from the timelike interface, with $\rho>0$ on $X>0$ and with $T=\partial_{y^0}$ there and throughout the box. These coordinates exist because the flow preserves the interface and its oriented unit normal. Write $L=\partial_\rho$, $g=d\rho^2+h_{ab}dy^a dy^b$. The metric $h$ on the slices is Lorentzian.

On the connected positive half the vector space of all Killing fields is finite dimensional by Killing transport, and closed under $\operatorname{ad}_T$. Choose a basis $Z_i$. Extend across zero by imposing $\pi_i(L,\cdot)=0$ for $\pi_i=\mathcal L_{Z_i}g$. In components this reads
$$
 \partial_\rho Z_i^\rho=0,\qquad
 \partial_\rho Z_i^a=-h^{ab}\partial_b Z_i^\rho .
$$
Integrate from a fixed positive slice. These smooth extensions agree with the originals by the equations on the positive side. The constant relations $[T,Z_i]=\sum_j b_{ij}Z_j$ persist by the same equations, since all coefficients are independent of $y^0$. Hence $\partial_{y^0}\pi_i=\sum_j b_{ij}\pi_j$ in coordinates.

## 3. Curvature and frame equations

For one extended $Z_i$ form $g_s=g+s\pi_i$ on a smaller box, for $s$ small. It remains in exactly the same Gaussian gauge. In particular $L$ remains a geodesic unit field and $g_s(L,\cdot)=d\rho$. We have $\operatorname{Ric}(g_s)=O(s^2)$ smoothly with all fixed finite derivatives. This follows by differentiating naturality under the local flow of $Z_i$ at zero. The family need not be vacuum for nonzero $s$.

Choose a $T$-invariant orthonormal frame on the initial positive slice with one member $L$ and extend it by parallel transport along $L$ for $g_s$. The initial frame is fixed since $\pi_i=0$ there. Write $e_A$ for the frame, $\Gamma_{AB}^C$ for the coefficients of $\nabla_{e_A}e_B$, and $R$ for all frame components of curvature, suppressing the $s$ dependence. Use the convention $R(U,V)=[\nabla_U,\nabla_V]-\nabla_{[U,V]}$. Since $[L,e_A]=-\Gamma_{AL}^D e_D$, we have
$$
 \partial_\rho e_A^\alpha=-\Gamma_{AL}^D e_D^\alpha,\qquad
 \partial_\rho\Gamma_{AB}^C=(R(L,e_A)e_B)^C-\Gamma_{AL}^D\Gamma_{DB}^C .
$$
Here $L$ in a frame index denotes the fixed radial member. Denote $s$ derivatives at zero by dots. Put $W_i=\dot R$ and collect $\dot e$, $\dot\Gamma$ and their first coordinate derivatives into $Q_i$. Differentiating the two displayed equations and commuting coordinate derivatives gives the transport inequality in (4).

For clarity, the rough tensor wave equation for the curvature is a sum of contractions of two curvatures plus terms linear in second covariant derivatives of Ricci. This follows by applying $\nabla^a$ to the differential Bianchi identity $\nabla_a R_{bcde}+\nabla_b R_{cade}+\nabla_c R_{abde}=0$, commuting derivatives and using contracted Bianchi. The Ricci terms have vanishing first variation here. In a frame, applying the rough wave operator to the components adds to their scalar wave operators terms containing connection times first derivatives of curvature, and first derivatives of connection or squares of connection times curvature. The scalar wave operator itself has coefficients determined by the frame and its first derivatives, for instance by writing it as the signed sum of $e_Ae_A-\nabla_{e_A}e_A$ on scalars. Thus differentiating at zero gives the wave inequality in (4). All coefficients multiplying variations are smooth and bounded on a smaller box.

The construction of $W_i$ is linear at first variation in $\pi_i$ with invariant background coefficients and invariant initial frame. Differentiation by $\partial_{y^0}$ commutes with the linearized frame transport and its zero initial variations. Therefore $TW_i=\sum_j b_{ij}W_j$ in these components. Use (4) for the combined arrays. They vanish on the entire positive half since $\pi_i$ vanishes there. It follows that $\dot e=0$ near $p$. Differentiation of $g_s(e_A,e_B)=\eta_{AB}$ gives $\pi_i=0$ there. This proves existence, and uniqueness follows by transport of the Killing jet.
