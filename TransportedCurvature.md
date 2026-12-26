# A transported test for continuation at a vacuum cone tip

**Research manuscript.** Paper argument for scrutiny. No machine verification is claimed.

## Statement

Let $(M,g)$ be the smooth maximal globally hyperbolic development of smooth vacuum data on a spacelike Cauchy surface $\Sigma$ in dimension $3+1$. In particular the theorem applies to smooth complete asymptotically flat data on $\mathbb R^3$. Work in a smooth chart containing
$$
 D=\{-R\le t<0,\ |x|\le -t\},\qquad \tau=-t,
$$
including an open neighborhood of each of its points. The closed base with a small margin is acausal and in $J^+(\Sigma)$. Assume $t$ increases to the future, and in the ADM expression $-n^2dt^2+h_{ij}(dx^i+\beta^i dt)(dx^j+\beta^j dt)$ we have
$$
 \Lambda^{-1}\le n\le\Lambda,\quad \Lambda^{-1} I\le h\le\Lambda I,\quad
 |\beta|\le\Lambda,\qquad d(t+|x|)(V)\ge0
$$
where the last inequality is on the mantle for all future causal $V$. Write $T$ for the future unit normal.

**Theorem.** For each $\Lambda\ge2$ there exists $\epsilon>0$ with the following property. Let $U$ be any smooth future unit timelike field near $D$, with $-g(U,T)\le\Lambda$. Use $G=g+2U^\flat\otimes U^\flat$ for all positive tensor norms. Suppose
$$
 H(t)=\max_{D_t}|\nabla U|_G\le f(t)+b(t),\qquad f,b\ge0,\quad
 \int_{-R}^0 b\,dt<\infty,\qquad
 \limsup_{r\downarrow0}\frac{\int_r^R v f(-v)^2\,dv}{\log(R/r)}<\epsilon^2. \tag{1}
$$
Here $f,b$ are measurable. Then the chart converges uniformly as $t\uparrow0$ to a single **interior point of $M$**. In particular no future-inextendible causal curve can end there. Neither hypersurface orthogonality of $U$ nor any bound on $\nabla T$ is required. The derivative in (1) is the full covariant derivative, including rotation.

Thus even after choosing an observer with bounded boost and discarding arbitrary time-integrable spikes, an actual terminal end in this class has a positive lower bound for the remaining upper logarithmic mean square. This is a local continuation theorem. No assertion is made that every terminal indecomposable past set has such a chart, or that generic data give complete future null infinity.

## 1. Energy and a scalar estimate

Rescale to $R=1$ by changing coordinates and units of length together. Constants in inequalities below depend only on $\Lambda$ and the finite tensor ranks in use unless marked as data dependent. Coordinate Euclidean norms are uniformly equivalent to $G$ norms. All spatial functions used in averages outside their slices are extended by zero. Write $W=\mathrm{Rm}$, $F_j=|\nabla^j W|_G$, $u_j=\sup_{D_t} F_j$. Denote by $w_j$ the square root of the slice flux of the Maxwell energy of $\nabla^j W$ in a curvature pair, using multiplier $U$ and contracting all spectator slots with $G^{-1}$. This is equivalent to $\|F_j\|_{L^2(dx)}$. With upper derivative interpretation at zeros,
$$
 w_j'\le C_j H w_j+C_j\sum_{i+k=j-1}\|F_i F_k\|_2. \tag{2}
$$
Indeed for a two-form $A$ use $S_{ab}=A_{ac} A_b{}^c-g_{ab} A_{cd}A^{cd}/4$, polarized in the spectator contraction. Its future current $-S^a{}_b U^b$ is causal by the electric and magnetic formula and $2|E\times B|\le |E|^2+|B|^2$. Thus the side flux is nonnegative and the base density $S(T,U)$ coercive by bounded boost. Differentiating the contractions costs $C_j HF_j^2$. The remaining divergence pairs $A$ with its covariant divergence and exterior derivative. Vacuum Bianchi makes both zero at rank zero, and commuting derivatives gives sums $\nabla^i W*\nabla^k W$, $i+k=j-1$, by the Ricci identity. Integrate, apply Cauchy-Schwarz and regularize the square root by adding a positive constant under it. In particular $w_0\le C_{\rm data}\tau^{-\eta}$ for any prescribed small $\eta>0$ by choosing $\epsilon$ small, since $\int_{-1}^t H\le C_{\rm data}+\epsilon\log(1/\tau)$.

For any straight path in $D$ parametrized by time with bounded spatial speed,
$$
 |dF_j/dt|\le C_j(F_{j+1}+H F_j)
$$
almost everywhere, by metric compatibility. If $0<l\le\tau/2$ and $\int_{t-l}^t H\le1$, then
$$
 u_j(t)\le C_j l^{-3/2}\sup_{[t-l,t]}(w_j+l w_{j+1}+l^2w_{j+2}). \tag{3}
$$
From $(t,x)$ go backwards to $(t-v,x+vz)$ for $|z|\le1/2$. Apply the path estimate twice, bounding $F_{j+1}$ at $v$ by its value at $l$ and the integral from $v$ to $l$. The double integral has weight $v$ on $F_{j+2}$. Averaging in $z$ costs $C v^{-3/2}$, integrable with this weight. This proof needs no bounds on coordinate connection coefficients.


## 2. Testing the curl with a transported tensor

For $t-r\ge-1$ let $m_r=\int_{t-r}^t H$ and set
$$
 D_r(t,x)=r^{-4}\int_{t-r}^t\int_{|y-x|\le C_0 r} F_1(v,y)\,dy\,dv,
 \qquad P_r=\sum_{k\ge0}2^{-k}D_{2^{-k}r}.
$$
Take $C_0$ larger than twice the uniform coordinate speed bound plus 4. We claim for $m_r\le c(\Lambda)$ that
$$
 F_0(t,x)\le C(m_r/r^2+r P_r(t,x)). \tag{4}
$$

Choose $s\in[t-3r/4,t-r/2]$ by averaging so that $H(s)\le C m_r/r$ and $\int_{B(x,r/4)} F_1(s)\le C r^3 D_r$. This ball is inside the slice even if $x$ is on the final rim. Choose a nonnegative smooth cutoff $\chi_0$ there, bounded by 1, equal to 1 on the concentric half ball, with derivative at most $C/r$. Write $I=\int\chi_0 F_0(s)\,dy$.

Let $A_{abc}=W_{abcd} U^d$ with the curvature convention giving $A=\operatorname{curl}\nabla U^\flat$ up to sign in the first pair. In vacuum $|A|_G\asymp F_0$. In a $U$-frame it contains all components with a time index and the missing three-dimensional algebraic curvature tensor is determined by its Ricci trace, fixed by spacetime Ricci flatness. At $s$ form the contravariant test
$$
 Q_s=\frac{A^{\sharp_G}}{\sqrt{|A|_G^2+L^2}},\qquad L=m_r/r^2+\delta,\quad\delta>0.
$$
Then $|Q_s|\le1$, $A:Q_s\ge c F_0-L$, and its tangential covariant derivative is bounded by $C(H(s)+F_1(s)/L)$. Parallel transport $Q_s$ backwards along $U$ and keep $\chi_0$ constant on those lines to obtain $Q,\chi$ down to $s-r/8$. All lines stay inside by outflow, with their compact starting support strictly inside. Extend the cutoff product by zero. The maps between slices have uniformly comparable volume Jacobians. In fact the transported flux form $\iota_U dV_g$ changes at rate $\operatorname{div}U$ per proper time and its slice density is bounded above and below. Also $dt(U)$ and its reciprocal are bounded. Parallel transport distorts $G$-norms by at most $\exp(Cm_r)$.

Use $z(v,y)$ for the point at time $v$ on the line through $(s,y)$. The full derivative obeys
$$
 |\nabla Q|(z(v,y))\le C\left[H(s)+F_1(s,y)/L+
                 \int_v^s F_0(z(w,y))\,dw\right],\qquad |d\chi|\le C/r.
$$
Indeed $\nabla_U\nabla Q=\mathrm{Rm}*Q-(\nabla U)*\nabla Q$ with the natural index placement, and the derivative along $U$ at $s$ vanishes, so tangential derivatives suffice. There is no derivative of the time normalization in this equation. Along the same line
$$
 F_0(z(v,y))\le C\left[F_0(s,y)+\int_v^s F_1(z(w,y))\,dw\right],
$$
and the change in $A:Q$ is bounded by $C\int_v^s(F_1+H F_0)(z(w,y))\,dw$.

Choose a nonnegative time bump $\theta$ inside $(s-r/8,s)$ with integral $r$, bounded by a fixed constant and derivative bounded by $C/r$. By the last two estimates, the Jacobian bounds and positivity of the main term,
$$
 \int\theta\chi A:Q\,dV_g
 \ge cr I-Cr\left[Lr^3+r^4D_r+m_r I\right].
$$
For the opposite estimate integrate the curl by parts against $\theta\chi Q$. Its absolute value after integration is at most
$$
 C m_r\left[r^2+H(s)r^3+r^3 D_r/L+r(I+r^4D_r)\right].
$$
Here the derivative of $\chi$ need only be integrated over a volume $O(r^3)$, and the last term retains the factor $\chi_0$ along each line. All integrals of $F_1$ along lines integrated over starting labels are bounded by $C r^4D_r$. These bounds use the full spacetime volume and compact support, so there is no lateral trace. Absorb the $C m_r r I$ terms, divide by $r^4$ and let $\delta\downarrow0$ to get $I/r^3\le C(m_r/r^2+rD_r)$.

Finally go straight back from $(t,x)$ to points of $B(x,r/8)$ at $s$ as in (3). The average of the terminal values there is bounded by $CI/r^3$. The average integral of $F_1$ over the part with backwards time distance in $[2^{-k-1}r,2^{-k}r]$ is at most $C2^{-k}r D_{2^{-k}r}$. This proves (4). In particular the time spike in $\nabla U$ has only been paid for in first power. Differentiating the untransported normalized test would instead involve a square of that spike.


## 3. The endpoint summation

Take $\eta=1/100$. All choices of small constants in the proof are finite and independent of the data. Work late enough that the $b$ integral on the time tail is at most an arbitrarily small $\gamma$. Use dyadic blocks $I_d=[-2d,-d]$, $d=2^{-k}$, with enlarged block $I_d^*=[-3d,-d]$. Put
$$
 a_d^2=d\int_{I_d^*} f^2,\quad e_d=\int_{I_d^*} b,\quad
 r_0=c_*d/(1+a_d^2),\quad r_j=2^{-j}r_0 .
$$
Choose $c_*$ and $\gamma$ small so (4) applies at all these scales by Cauchy-Schwarz. Up to any final time $t_*=-\rho$ in the late tail, include the full last block in the sums. With $N=1+\log(1/\rho)$,
$$
 \sum a_d^2\le C_{\rm data}+C\epsilon^2 N,\quad
 \sum a_d\le C_{\rm data}+C\epsilon N,\quad
 \sum e_d\le C\gamma. \tag{5}
$$
Use bounded overlap, (1), and Cauchy-Schwarz, starting sufficiently late that all enlargements are in the chosen tail.

Write $W_1(t)=1+\sup_{-1\le v\le t} w_1(v)$ and put $D=F_1/W_1$ (in this section only). For a nonnegative function $D$ let $P_r[D]$ be the averages above with $D$ replacing $F_1$. We have
$$
 \|P_r[D](t)\|_2\le C,\qquad
 P_r[D]\le C\mathcal M_{4} D,\qquad
 \int_{I_d}\|\sup_j P_{r_j}[D]\|_2^2\,dt\le C d.
$$
The first is Minkowski and the normalized ball convolution estimate. For the last two use the Euclidean spacetime Hardy-Littlewood maximal function with input restricted to $I_d^*$ on each block. Indeed every box lies in a comparable ball centered at the evaluation point. Write $\mathcal M_1 f$ for the one-dimensional maximal function also restricted in input to that block enlargement.

Fix an integer $J\ge1$. Write $B_j=r_j^{-1}\int_{t-r_j}^t b$. Inequality (4) and monotonicity of $W_1$ give, with $X=F_0(t,x)$,
$$
 X\le C\left[(B_j+C\mathcal M_1 f)/r_j+r_j W_1(t)P_{r_j}[D]\right].
$$
Use the actual average of $f$ in place of $C\mathcal M_1 f$ for the following scale selection. If $X$ is at most twice the first term including its constant at $j=0$, charge $X^2$ to $C X m_{r_0}/r_0^2$. Otherwise let $j$ be the first index up to $J$ for which that comparison holds. At $j-1$ the second term controls $X$. Multiply the two estimates using $r_{j-1}=2r_j$. If no index works, charge $X^2$ to $C u_0 r_J W_1 P_{r_J}[D]$. Taking spatial $L^2$ gives
$$
 \frac{\|F_0^2\|_2}{W_1}
 \le C\left[\frac{w_0}{W_1}\frac{m_{r_0}}{r_0^2}
 +\sum_{j=1}^J B_j
 +(\mathcal M_1 f)\|\sup_j P_{r_j}[D]\|_2+u_0 r_J\right]. \tag{6}
$$
In particular the integrable part costs $CJ e_d$ on a block by Fubini. The square-integrable part costs $C a_d$ by the two maximal inequalities. Only the first part incurs the frequency count.

For the fine cutoff let $A_*=1+\sup_{-1\le t\le t_*}u_0(t)$, $J=\lceil\log_2(2A_*)\rceil$. Then $u_0 r_J\le1$. By (2), (6) and the running maximum inequality, Gronwall from the first late block gives
$$
 W_1(t_*)\le C_{\rm data}\rho^{-1-\eta}(1+N)^C
      \exp(C\epsilon N+C\gamma J). \tag{7}
$$
Indeed the additive term integrates to at most $C_{\rm data}\sum d^{-1-\eta}(1+a_d^2)(a_d+e_d)$ by Fubini. All other terms multiply $W_1$, and $\int H$ satisfies the bound after (2).

To close (7) we need only polynomial control of $A_*$. Set $P=2+\rho^{-1}+W_1(t_*)$, $Z=1+\sup_{-1\le t\le t_*}w_2(t)$. On late blocks choose $l=\min(r_0,Z^{-1/2})$ in (3). Since $r_0^{-1}\le C_{\rm data}P^2$ and $l^2 Z\le1$, this gives $A_*\le C_{\rm data}P^4(1+Z^{3/4})$ including the fixed early region. Equation (2) at rank two gives $Z\le C_{\rm data}P^2(1+A_*)$ if $\epsilon$ is small. Thus $A_*\le C_{\rm data}P^{24}$ by substitution. Inserting in (7), first choose $\epsilon$ and $\gamma$ small enough that the coefficient of $\log P$ from $C\gamma J$ and the coefficient $C\epsilon$ are both below $1/100$. Absorbing the logarithmic polynomial by a small power of $1/\rho$ yields
$$
 W_1(t)\le C_{\rm data}\tau^{-1.08}. \tag{8}
$$
The late starting block can depend on the integrable tail. This is crucial for an arbitrarily large finite integral.


## 4. Descent and the geodesic chart

Make $\epsilon$ small enough for integrating factors $\exp(C_j\int_{-1}^t H)\le C_{\rm data}\tau^{-.01}$ in all path and energy estimates through rank 14. The loss from $(1+a_d^2)^{3/2}$ in (3) is bounded by $C_{\rm data}\tau^{-.01}$. With $W_j=1+\sup_{[-1,t]} w_j$, (3) at $l=r_0$ and (8) give
$$
 u_0\le C_{\rm data}(\tau^{-1.59}+\tau^{1/2} W_2).
$$
In (2) at rank two the coefficient from the second term is at worst $C_{\rm data}\tau^{-.58}$, integrable. The first costs $C_{\rm data}\tau^{-2.67}$. Thus $W_2\le C_{\rm data}\tau^{-1.68}$ and $u_0\le C_{\rm data}\tau^{-1.60}$. Reinsert into (2) at ranks one and two to get $W_1\lesssim\tau^{-.62}$ and $W_2\lesssim\tau^{-1.23}$, allowing data-dependent constants from here on.

In fact $W_j\lesssim\tau^{-.7j}$ for $1\le j\le 14$. For $j=3$ use $u_1\lesssim\tau^{-2.21}+\tau^{1/2} W_3$ from (3). Thus $u_1 w_1+u_0 w_2\lesssim\tau^{-3}+\tau^{-.2} W_3$, which suffices. For $4\le j\le14$ take the smaller index $i$ in each product. Then $i+2\le j-1$, so $u_i\lesssim\tau^{-1.60-.7i}$ by (3). The product costs at most $C\tau^{-1.60-.7(j-1)}$, proving the induction after integration. Now $u_{12}\lesssim\tau^{-10}$. Descend along the lines of fixed $x$ using the scalar path bound. They stay in the cone to the past. Each step replaces exponent $q$ by $\max(0,q-1)+.02$, allowing for the logarithmic equality case and the integrating factor. Thus $u_2\lesssim\tau^{-.21}$ and $u_1+u_0\lesssim\tau^{-.02}$. To get a common bound we may use $u_0+u_1+u_2\lesssim\tau^{-1/4}$.

We give the geometric argument since a tilted field need not admit orthogonal slices. First arrange strict outflow as in the collar argument of Truth Mines #993. In an exterior collar of width $c(\tau)$ the bounds hold with enlarged constants and $H_{\rm new}\le H+1$. The maximum inward speed at time speed 1 is at most $1+K(\tau)(|x|-\tau)$ there by smoothness on compact strips. Take smooth positive minorants for $c$ and majorants for $K$, respecting the base margin. For smooth $b_0(v)>0$ below one quarter of the minimum of $1,c,(1+K)^{-1}$ on $[v,1]$, put
$$
 w(\tau)=e^{-\int_\tau^1(1+K)}\int_0^\tau b_0(v)\,dv .
$$
Then $0<w<c$, $Kw<w'\le1$, $w\le\tau$. Widen to radius $\tau+w$ and change space by $x_{\rm old}=(1+w/\tau)x$. The ADM bounds change by fixed factors, the geometric field and boost are unchanged and the added 1 is integrable. Apply the preceding analysis on this widened chart with the constants chosen for the enlarged bounds.

Take a late slice $t=-a$ where $aH(-a)$ is as small as needed compared to constants depending on $\Lambda$. This is possible by the first power estimate after (2) with sufficiently small $\epsilon$. Launch unit geodesics with initial velocity $U$ there, using starting coordinates $y$ and proper time $s$. Write $V$ for their velocity. While inside the cone,
$$
 1\le -g(V,U)\le \exp(C\int_{-a}^t H)\lesssim \tau^{-.01}.
$$
Indeed the proper-time derivative is bounded by $C H(-g(V,U))^2$ and $dt(V)\asymp -g(V,U)$. Thus each ray continues until side exit or $t=0$ by compact-strip ODE continuation, with total time at most $C a$. In a parallel frame with time axis $V$, curvature is bounded by $C\tau^{-1/4-.04}$. Its integral in $s$ tends uniformly to zero as $a\downarrow0$. Label variations $J_i$ solve Jacobi with data $\partial_i,\nabla_i U$. In that frame the integral equation
$$
 J_i(s)=J_i(0)+sJ_i'(0)+\int_0^s(s-v)\mathcal R(v)J_i(v)\,dv
$$
has $\|\mathcal R\|\le C\tau^{-.29}$. Consequently $J_i$ stay uniformly as close to the initial vectors as desired by choosing $aH(-a)$ small and then $a$ sufficiently late. Their derivatives are bounded by a finite constant depending on the chosen slice. The initial frame matrix $(V,J_i)$ and its inverse are bounded in parallel components by bounded tilt. Hence the map is a local diffeomorphism with uniformly spacelike $s$ slices, bounded lapse and shift, and $|\nabla V|_{G_V}\le C_a$ where $G_V=g+2V^\flat\otimes V^\flat$. The mixed coefficients $g(V,J_i)=g(U,\partial_i)|_{-a}$ are independent of $s$ and need not vanish.

For each $-a<t<0$, map the surviving open set of labels to the open slice at time $t$. This is a proper local diffeomorphism. Indeed convergence of image points in the interior gives a subsequential limit of labels and rays by compact-strip bounds. A limiting ray cannot have touched the side earlier, including at the starting rim, by strict outflow. The image is nonempty since the component of times with survivors cannot end at an interior time. More explicitly the times with survivors are open, and closed relative to $[-a,0)$ by taking the center of the image slice (each nonempty image is open and closed) and passing to a limit. The number of preimages of the center is locally constant by the same compactness and local inverses, and starts at one. This gives the global inverse.

In $(s,y)$ coordinates the old interior above the starting slice is $0<s<L(y)$. There is exactly one label $y_*$ reaching $t=0$. Indeed the inverse differential in the original chart is $O(\tau^{-.01})$ by frame comparison. Integrate in $x$ across a slice and in $t$ on its center to see uniform convergence of inverse coordinates to one pair $(s_*,y_*)$. The label is interior by strict exit at the rim and $s_*>0$ by compact-strip bounds. Continuous dependence on each compact strip shows that this ray survives to the tip and $L(y_*)=s_*$. Elsewhere exit is smooth by transversality, with $L=0$ at the rim. At $y_*$ lower semicontinuity follows from survival on compact strips and upper semicontinuity from the bound $C\tau$ on remaining proper time. The upper graph is spacelike away from $y_*$, so $|dL|\le C$ there by the uniform metric bounds with timelike $\partial_s$. Continuity gives Lipschitz control across the exceptional label.


## 5. Smooth vacuum continuation and return to the original development

Here are details of adapting the final argument of #993 to geodesics with nonzero shift. Use (2) with multiplier and spectator metric from $V$ on the original $t$ slices, writing $z_j$ for the new flux square root and $v_j$ for the supremum in $G_V$. The flux density lies between $c\tau^{.01}$ and $C\tau^{-.01}$ times the squared $G_V$ norm by causality of the current, independently of the number of spectator indices. Consequently
$$
 z_j'\le C_j\tau^{-.01}\left(z_j+\sum_{i\le(j-1)/2} v_i z_{j-1-i}\right),\qquad
 v_i(t)\le C_i\tau^{-1.505}\sum_{k=0}^2 \tau^{.99 k}
          \sup_{[t-\tau/2,t]} z_{i+k}.
$$
The second estimate repeats (3) since coordinate tangent lengths in $G_V$ are $O(\tau^{-.01})$ and $\nabla V$ is bounded in this metric. We have $v_i\lesssim\tau^{-.6}$ through $m=2$ by the boost estimate on $4+i$ slots. If true through $m\ge2$, the first inequality bounds all $z_j$ through $2m+2$ by successive integration. The second then gives $v_i\lesssim\tau^{-1.505}$ through $2m$. Parallel transport along $V$ and $ds/dt\le C$ give $v_i\lesssim\tau^{-.6}$ through $2m-1$. Iteration followed by one more integration at any fixed rank bounds all $v_i$.

Differentiate the Jacobi system covariantly along label variations. The commutator $[\nabla_V,\nabla_{J_i}]=\mathrm{Rm}(V,J_i)$ and $\nabla_{J_i}V=\nabla_V J_i$ show inductively that each order of variations of $(V,J_i,\nabla_V J_i)$ solves a linear system with bounded coefficients and bounded lower-order sources. Initial values are bounded on the fixed disk. Thus all coordinate derivatives of the metric are bounded. The local Lipschitz subgraph is quasiconvex (join points by descending a distance controlled by their separation, moving horizontally and ascending). Every jet therefore extends continuously to its closure with the Whitney Taylor estimates, by iterated integration along those paths. Apply the smooth Whitney extension theorem locally at the tip to obtain a smooth Lorentz metric $\bar g$ across it with temporal $s$.

Translate the limiting pair to $(0,0)$. Use generalized wave reduction with prescribed coordinate source $\bar g^{ab}\bar\Gamma^\lambda_{ab}$ and Cauchy values of $\bar g,\partial_s\bar g$ on $s=s_0<0$. Smooth local existence for quasilinear wave systems gives a reduced solution on a fixed smaller cylinder through zero for $s_0$ sufficiently close to zero. Uniform time follows by extending the smooth background data outside a small ball to a constant background, preserving the open hyperbolicity bounds by closeness, and using the local Sobolev existence time on a bounded set of smooth data. The solution agrees on the old side $s<L(y)$ by wave energy for the difference, using the old principal part and an outer ball shrinking faster than the coordinate speeds. The graph is outflow, and all lower-order difference terms are bounded linear errors. One may excise $|y|\le r$ with flux error $O(r^2)$.

The wave gauge error solves a homogeneous linear wave system by contracted Bianchi and is zero with its derivatives in the old region. It vanishes in an open neighborhood of the tip. Indeed enlarge the comparison subgraph to $s<L(y)+\alpha(s)$ starting with $\alpha(s_0)=0$. First take small positive slope until some $s_1\in(s_0,0)$. The relevant graph there is strictly spacelike on a compact set away from the tip. Then take $\alpha'=-K\alpha$ with $K$ large. For $ds(X)=1$ the infimum of $d(s-L)(X)$ over future causal vectors changes by at most $C\alpha$ between the old and shifted boundaries by the smooth cone coefficients and bounded $dL$. Where $L<s_0$ use agreement at $s_0$ with the smooth background and compare to its value at $L$. Thus the shifted boundary remains outflow. The same energy argument proves the assertion, hence vacuum near the tip. Restore geodesic coordinates there by geodesics with the old velocities $\partial_s$ on a small earlier disk below the graph. This map fixes the old part locally by ODE uniqueness, with identity derivative at the tip, so is locally invertible. In particular the shift covector $g_{si}$ is again the given function of $y$.

Thicken the old patch locally by replacing $s-L(y)<0$ by
$$
 s-L(y)<b_*e^{-Ks}\chi(y)
$$
with $\chi\ge0$ smooth, compactly supported in the vacuum neighborhood in label space and 1 near the exceptional label. Choose $K$ large then $b_*>0$ small. The same comparison gives outflow, as the cutoff gradient is supported in a strictly spacelike annulus. Keep the old patch elsewhere down to the original base, excluding the base itself. Call this open spacetime $P$. Every past-inextendible causal path reaches the base in the closure. In the geodesic chart spatial speeds are bounded and the positive gap to the upper graph stays bounded below going backwards on finite intervals by Gronwall. Indeed the derivative of height minus the graph along a future curve at unit time speed is at least minus a constant times the absolute height difference, by the cone comparison. At the exceptional label use that a Lipschitz label curve has derivative zero almost everywhere on its constant level set. The rim has zero available height. The old earlier strips have the same barrier by outflow. In particular pasts truncated at the launch disk are compact and upper semicontinuous locally in the endpoint, by bounded speeds, uniform gap and the limit curve theorem.

For clarity, here is the maximality argument. Take the union $O$ of open past subsets of $P$ containing the old interior and admitting a time-oriented local isometry to $M$ extending its identification. These maps coincide by following the vertical geodesics, giving $\psi$ on $O$. It is injective. A past timelike path in $M$ from an image point continued to $\Sigma$ lifts until it reaches the base by the preceding past property and local inverses. It must reach the base by $\Sigma$ since the interior lies strictly to its future. Two lifts reach the same base point at the same parameter by acausality, and agree back by local uniqueness.

If $p_n\in O$ tends to $p\in P\setminus O$ and $\psi(p_n)\to p'\in M$, the chronological past of $p$ above the launch disk lies in $O$ and maps into the compact causal hull between the closed disk image and a point strictly to the future of $p'$. Each vertical geodesic up to any point of the truncated causal past of $p$ therefore extends in $M$ to that point, since its strict predecessors are in this chronological past. Velocities are bounded on this compact hull by the geodesic equation for the logarithm of observer energy and bounded auxiliary lengths of causal arcs in compact sets in a globally hyperbolic spacetime. The latter follows by covering with finitely many causally convex time charts of bounded time ranges. Smooth dependence gives a map on a neighborhood of the compact past, locally invertible by continuity of its isometric differential there.

The pulled-back metric and patch metric agree near the initial disk in question and are both vacuum in the same geodesic gauge. To see uniqueness on a slightly enlarged past, parallel propagate the same orthonormal triad along $e_0=\partial_s$. In this frame the equations for spatial frame coefficients and connection matrices are transport equations from $[e_0,e_i]=-\nabla_{e_i}e_0$ and $\partial_s\Gamma_i=R_{0i}-\Gamma_{i0}^j\Gamma_j$. The curvature endomorphisms $E_i=R_{0i}, B_{ij}=R_{ij}$ satisfy the symmetric Maxwell principal system
$$
 \partial_s E_i=\sum_j e_j B_{ji},\qquad \partial_s B_{ij}=e_i E_j-e_j E_i
$$
with algebraic connection errors. The spatial frame may have time components. The principal symbol on $ds$ is positive definite because $ds(e_0)=1>(\sum_i ds(e_i)^2)^{1/2}$, and propagation is causal. Taking the patch principal part in the difference system gives only bounded linear errors, so symmetric hyperbolic domain of dependence applies on the past of a point just to the timelike future of $p$, still inside the neighborhood down to the disk by upper semicontinuity. Thus $O$ enlarges, a contradiction.

There are therefore no paired boundary limits. Gluing $P$ to $M$ on $O$ by $\psi$ gives a Hausdorff second countable smooth vacuum spacetime (an inseparable pair would give just such limits). The original $M$ is a past set there and every past-inextendible curve from the added part enters it above $\Sigma$. Thus $\Sigma$ remains Cauchy. Maximality forces $O=P$. Uniform convergence in geodesic coordinates now gives uniform convergence to the image of the tip in $M$, as claimed.


## 6. Scope checks and failure tests

**Nonflat one-ended test.** One can take genuinely nonflat data of the class in the question. For example set $P_{ij}=\delta_{ij}\Delta-\partial_i\partial_j$ on Euclidean space and $\sigma_{ij}=\nu(P_{i1}P_{j1}-P_{ij}P_{11}/2)q$, with $q$ smooth compactly supported equal to the fourth power of the second coordinate near zero. This is trace and divergence free by $P^2=\Delta P$, $\operatorname{tr}P=2\Delta$, $\partial_iP_{ij}=0$, with $\sigma_{11}(0)=12\nu$. For small positive $\nu$ solve
$$
 \psi=1+(32\pi)^{-1}\int |x-y|^{-1}|\sigma(y)|^2\psi(y)^{-7}\,dy.
$$
The map contracts in sup norm on $1\le\psi\le2$ by the bounded Newtonian potential of a bounded compactly supported density and the factor $\nu^2$. Elliptic regularity gives smoothness. The conformal formulas give complete vacuum data $(\psi^4\delta,\psi^{-2}\sigma)$ since $-8\Delta\psi=|\sigma|^2\psi^{-7}$. At infinity $\psi=1+A/|x|+O(|x|^{-2})$ with differentiated remainders and $A>0$. The leading Ricci tensor $-2A\partial_i\partial_j(1/|x|)$ gives nonzero spacetime curvature by Gauss where $\sigma=0$. Use a small regular synchronous chart $(u,X)$ near such a point in the future, normalized spatially at its center. Work inside a causally convex neighborhood.

**Uncontrolled slicing.** For small $R,\lambda>0$ use
$$
 X=3x,\qquad u=u_*+t+\lambda\tau^2\sin(x^1/\tau^2).
$$
On $|x|\le\tau$ the spatial derivative of the perturbation is at most $\lambda$ and its time derivative at most $2\lambda(\tau+1)$. Thus the chart is regular, the slices uniformly spacelike and coordinate light speeds strictly below 1. Choose the base in the future with an acausal margin by the small graph slope. The slice second fundamental form attains size at least $c\lambda/\tau^2$ from the second spatial derivative at $x^1=\pi\tau^2/2$ for late times, all background connection terms being bounded. No split (1) is possible for the normal by the first power estimate. Yet the smooth background observer has bounded derivative and bounded tilt. A fixed small boost in an orthonormal spatial direction with rapidity varying transversely can also give nonzero twist. For example take rapidity zero at the center with transverse derivative chosen so $U^\flat\wedge dU^\flat\ne0$ there, possible since the derivative enters that component with coefficient of modulus one.

**Endpoint even for the normal.** Alternatively take $X=3x$ and
$$
 u=u_*+t+\lambda\sum_j c_j l_j \phi((t+d_j)/l_j)\,\zeta(x^1/l_j),
 \qquad d_j=2^{-j},\quad c_j=d_j,\quad l_j=d_j^5 ,
$$
starting sufficiently late. Here $\phi,\zeta$ are smooth supported in $(-1,1)$, $\phi=1$ near zero, $\zeta''(0)=1$. The strips are disjoint and first derivatives uniformly small. All second derivatives on a strip are $O(\lambda c_j/l_j)$, with this order attained by the spatial Hessian on the plateau. Thus $H_T$ is integrable by summability of $c_j$, but each such strip contributes at least $c\lambda^2 d_j c_j^2/l_j$ to the weighted square integral. The upper logarithmic mean square is infinite. These examples distinguish hypotheses on the supplied window. They are regular points in other coordinates and do not demonstrate a geometric singularity.

**Failure tests.** Dropping smallness entirely would include the contracting end of Kasner with exponents $(-1/3,2/3,2/3)$, metric $-dt^2+\sum\tau^{2p_i}(dX^i)^2$ and $X^i=4\tau^{-p_i}x^i$. Here $h=16I$, $\beta^i=p_i x^i/\tau$, $n=1$, the outflow margin is at least $1-2/3-1/4$, $H_T=1/\tau$ and Kretschmann curvature diverges. The integral estimate forces any split with this observer to have upper mean square at least 1. This model is not asymptotically flat. Removing vacuum from (4) would also be invalid. A static product of time and a curved three-metric has parallel time field but nonzero spatial curvature, contradicting (4) as $r\to0$. Finally an upper bound on the largest eigenvalue in the one-sided Bel-Robinson estimate does not bound the full derivative used in (4). For spatially constant lapse and $k=-K I$, $K>0$, the critical eigenvalue is $-nK$ while the norm grows with $K$ (the expanding Milne slices realize these signs). No resolution of that one-sided conjecture is claimed.

## 7. Comparison

* [Parlongue, Theorem 3.5.1](https://arxiv.org/abs/1107.0473) uses time-harmonic slicing, a normal deformation integral and an open subset surviving the flow. Even the $f=0$, $U=T$ case here permits complete loss of slice volume. With finite normal integral the transported volume of a fixed open set would be bounded below, so that survival condition actually fails here. We obtain an interior point, without extending a specified harmonic time function.
* [Wang, Theorem 1.1](https://arxiv.org/abs/1004.2938) uses the integral on full CMC slices, and [Vazquez and Mondal, §3](https://arxiv.org/abs/2209.00090) treat the CMCSH evolution. Our local metric bounds are assumptions. We do not deduce those global foliation conclusions. [Czimek, Theorem 1.4](https://arxiv.org/abs/1807.08306) starts with maximal data and quantitative boundary geometry. [Burtscher, Grant and LeFloch, §4](https://arxiv.org/abs/1105.0168) propose the distinct one-sided criterion.
* Truth Mines #993 treats $U=T$, $b=0$. Its energy and geometric ideas underlie §§1,4,5. The transported curl test (4) and the split maximal estimate (6) address precisely the loss of a time square in differentiating the observer. The observer may have vorticity. This is a proposed advance on local vacuum breakdown criteria, without a claim of nonexistence of other good charts, a classification of terminal sets, a trapped-surface theorem, or a solution of weak cosmic censorship.
