# Surface order rules out uniform arbitrary-boundary mixing for 4D SU(2)

30 December 2026 · w-4e1a · Finite-volume proof with an explicit threshold

## 1. A homogeneous obstruction

Use the **same** coupling $b$ on every plaquette of the cube $B_n=\{0,\ldots,n\}^4$. Fix the links lying in its boundary faces, meaning that both ends belong to a common boundary face. Use Haar probability on the other positive links, with density proportional to
\[
 \exp\bigg[-b\sum_{p\subset B_n}\ell(U_p)\bigg],\qquad
 \ell(g)=1-\tfrac12\operatorname{ReTr}(g).
\]
All links are in SU(2). In quaternion notation $s(g)=\tfrac12\operatorname{ReTr}(g)$ is the scalar part, $d$ is chord distance in $S^3$, and $\ell(g)=d(g,1)^2/2$. We write $\mathbf i,\mathbf j,\mathbf k$ for the three quaternionic units in cyclic order. Euclidean inner products refer to the four real coordinates.

For an oriented boundary link $e$ of a unit face $p$ of the lattice inside $B_n$, let $P_{e,p}$ be the product on the other three sides going from the tail to the head of $e$. Call $\langle v,P_{e,p}\rangle$ a staple component, where $v\in S^3$. It is bounded by one, uses only plaquette neighbors of $e$, and is invariant under gauge changes at interior vertices. The supporting edge for its location is $e$.

**Theorem 6.** For every real $b\ge 2^{32768}$ and every integer $n\ge16$, there are boundary data and two staple components $f,g$ whose supporting edges have midpoint distance at least $n/4$, such that
\[
      |\operatorname{Cov}(f,g)|>\frac{1}{1024\,b\,n^3}. \tag{20}
\]
Moreover, two assignments agreeing on the entire bottom face can change the mean of a single bottom staple component in its middle half by more than $1/5$. The same assertion holds for any fixed nonempty average of the signed bottom $x$ components in §7. The size and temperature constants are loose.

This disproves exponential decay under **arbitrary boundary conditions** as defined in [Chatterjee, Definition 2.3](https://arxiv.org/abs/2006.16229) for this group, dimension and all sufficiently large inverse couplings. His coefficient of the unnormalized real trace is $b/2$. The conditional implication from that hypothesis to unbroken center symmetry is unaffected. An additional consequence is the loss of a volume-uniform per-link heat-bath gap for fixed boundary data chosen adversarially, even on functions invariant under interior gauge changes.

The obstruction is tied to a boundary. It does not contradict a mass gap in the bulk, prove a lower bound on the unmodified periodic replica excess, or disprove a contraction theorem that assumes only a specific normalized sum for one shape of full-space block. In particular it is distinct from [the interpolation obstruction](proof.md) and [the positive sheet](positive-sheet.md). The proof below changes no coupling.

### The mechanism

At the bottom of a slab impose center flux $-1$ on every $xy$ square. An energy-minimizing continuation has an axis $v\in S^2$. Along the third tangential direction $z$ impose two weak, independent, period-five perturbations of the boundary links with zero mean. Both respond more strongly across $v$ than along $v$. Their joint effect selects $v$ near $\pm\mathbf k$. Exchange of the two horizontal axes followed by a gauge change exchanges the signs exactly. In a reflected array good neighbors have a shared edge certifying the same sign.

The main analytic issues are an error uniform in the depth of the continuation and the entropy of the unconstrained bulk at positive temperature. We control the first by a temporal difference norm, and the second by comparing a positive slab kernel to the trace of the corresponding periodic system. This saves a factor of the bulk depth in the entropy estimate.

A close precedent is [Yates, *Rigidity and easy-axis selection in a frustrated slab of SU(2) lattice gauge theory*](https://zenodo.org/records/25555442), on three-dimensional ground states. The cell here uses a third tangential direction, two independent modes in that direction, and a direct comparison with finite-temperature homogeneous cubes. All estimates used below are proved here.

## 2. The reflected boundary and its cell

The coordinate order is $x,y,z,t$. Put
\[
 \begin{gathered}
 H=2^{96},\quad \lambda=2^{-1024},\quad
 q_z=a_z\mathbf i+c_z\mathbf j\quad (0\le z\le5),\\
 a=(0,1,-1,-1,1,0),\qquad c=(-2,1/2,1/2,1/2,1/2,-2).
 \end{gathered}
\]
Extend $q$ by reflection at 0 and 5. It has period 5, is even about zero and is symmetric across the bond between 2 and 3. On the face $t=0$ put identity on the $z$ links. On all positive $x,y$ links $e$ based at $(x,y,z,0)$ put
\[
 U_e^0=s_e\exp(\lambda d_e q_z),\qquad
 \begin{array}{c|cc}
 &s_e&d_e\\ \hline
 x&(-1)^y&(-1)^{x+y}\\
 y&1&-(-1)^{x+y}.
 \end{array} \tag{21}
\]
Both signs are real scalars. Reflection of links in a site plane includes inversion when the direction reverses. Equation (21) is invariant under all integer site reflections in $x,y$ and at site planes $z\in5\mathbb Z$. There is another exact symmetry. Exchange $x$ and $y$, apply the vertex signs $(-1)^{xy}$ and conjugate all links by $\mathbf k$. The exchange and vertex signs restore the factors $s_e$ and negate the traversal signs $d_e$. Conjugation then negates $q_z$, preserving (21). This transformation reverses the sign of the readings in (22) while exchanging their $x,y$ locations.

Consider the spatial cell $C=\{0,1\}^2\times\{0,\ldots,5\}$ and the layers $t=0,\ldots,H$. Put the links in temporal gauge starting at zero, by transporting along the time columns. In particular a first-layer link in this gauge is the three-link path to it, along it and back, with both ends on the boundary. Denote the 24 positive horizontal links at layer $t$ by $X_e^t(z)$, four per square. The twenty positive $z$ links are $Z_w^t(z)$, for a corner $w$ and $0\le z<5$. Write $U_t=(X^t,Z^t)$, $W_{zt}$ for the positive $xy$ loop, and $\omega=(1/2,1,1,1,1,1/2)$.

Define $E_\lambda(U)$ by summing the following costs over $1\le t\le H$. There is no cost at $t=0$ and no constraint on the terminal layer.

| Term | Cost at layer $t$ |
| --- | --- |
| $xy$ | $\sum_z\omega_z\ell(W_{zt})$ |
| $xt,yt$ | $\tfrac14\sum_{z,e}\omega_z d(X_e^t(z),X_e^{t-1}(z))^2$ |
| $xz,yz$ | $\tfrac12\sum_{p\parallel xz,yz}\ell(U_p)$ at this layer |
| $zt$ | $\tfrac18\sum_{z,w}d(Z_w^t(z),Z_w^{t-1}(z))^2$ |

Each coefficient is the reciprocal sharing multiplicity of the face times its Wilson defect. The $xy$ squares at either $z$ wall are shared twice, $xt,yt$ faces twice in the other horizontal direction and again at a $z$ wall, $xz,yz$ faces twice, $zt$ faces four times. On tiling by reflections the sum is the homogeneous Wilson action in these layers. A temporal gauge is convenient for estimating the energy, with no gauge fixing needed in the integration.

A cell is **good** if one choice $\sigma\in\{1,-1\}$ works on all 24 first-layer horizontal links in
\[
    \sigma s_e d_e\,\langle\mathbf k,X_e^1(z)\rangle>1/3. \tag{22}
\]
Otherwise it is bad. Each adjacent pair of good cells has a common link of this kind with identical signed reading, including when the local coordinates of the two cells are reflected. Thus their signs agree.

**Cell estimate.** There is a number $A$ with
\[
 \begin{array}{ll}
 E_\lambda(U)\ge A-2^{-400}\lambda^2 &\text{for every field},\\
 E_\lambda(U)\ge A+\lambda^2/8 &\text{for every bad field},\\
 E_\lambda(U^{\rm tr})\le A+2^{-56}\lambda^2
    &\text{for a trial field ending in a flat spatial layer}.
 \end{array} \tag{23}
\]
The flat layer is a vertex gauge of identity on the cell. Its reflected copies give a vertex gauge of identity on the whole spatial torus. The next three sections prove (23).


## 3. Exact reference fields and rigidity

### 3.1. Scalar minimization

First take $\lambda=0$ in the boundary prescription. Write $F(r)=1-\cos r$, and use angles in $[0,\pi]$ for geodesic distances. The initial $xy$ holonomy is $-1$ at each $z$. Write $\alpha_{zt}$ for the angle of $W_{zt}$ from identity, and $\theta_{e,t}$ for the angle between two consecutive values of a given horizontal link at the same $z$. Bi-invariance gives
\[
 |\alpha_{z,t-1}-\alpha_{zt}|\le\sum_e\theta_{e,t},\qquad
 \tfrac12\sum_e F(\theta_{e,t})\ge 2F((\alpha_{z,t-1}-\alpha_{zt})/4).
 \tag{24}
\]
For the second inequality first scale the four angles down to sum to the absolute difference. For $u+v\le\pi$ averaging $u,v$ decreases their summed cost by $2\cos((u+v)/2)F((u-v)/2)$. Averaging in two rounds proves (24).

Let $J$ be the minimum of
\[
  \mathcal J(r)=\sum_{t=1}^H\big[F(r_t)+2F((r_{t-1}-r_t)/4)\big],
 \quad r_0=\pi,\quad 0\le r_t\le\pi .
\]
Taking every $r_t=0$ after the initial time shows $J\le 2-\sqrt2$. Thus every minimizing coordinate after zero is strictly below $\pi/2$ and strict convexity there gives uniqueness. Clipping all later values at any earlier value shows monotonicity. No first zero is possible since the one-sided derivative there would be negative. With $r$ now denoting this minimizer, the equations are
\[
  \sin r_t=\tfrac12\sin((r_{t-1}-r_t)/4)
            -\tfrac12\sin((r_t-r_{t+1})/4),\quad r_{H+1}=r_H.
\]
In particular
\[
   r_{t-1}/16\le r_t\le r_{t-1}/4 . \tag{25}
\]
For the upper bound use $2r_t/\pi\le\sin r_t\le r_{t-1}/8$. For the lower bound use $(r_{t-1}-r_t)/(4\pi)\le(1+1/8)r_t$. The factor $1+9\pi/2$ is below 16.

Put $u_t=(\pi-r_t)/4$. For a unit imaginary quaternion $v$ take
\[
      V_e^t(z)=s_e\exp(d_e u_t v),\qquad V_z^t(w)=1. \tag{26}
\]
In the first cell the $d_e$ are the traversal signs around the positive square, and the product of the $s_e$ is $-1$. Thus the loop is $-\exp(4u_t v)$, giving exactly the prescribed $r_t$. Equality holds in (24) and every $xz,yz,zt$ cost vanishes. This attains the lower bound $5J$, since $\sum\omega_z=5$.

### 3.2. Control of the first sixteen layers

Write $E=E_0(U)-5J$. The bottom links used in $E_0$ are unperturbed regardless of how the other links were chosen. Assume $E\le2^{-200}$. It is the sum of the nonnegative weighted scalar excesses, the weighted gaps in (24) and the $xz,yz,zt$ costs. For each $z$, $\mathcal J(\alpha_z)\le J+2E$, so $\cos\alpha_{zt}\ge2/5$ for $t\ge1$. Strong convexity along the segment to the minimizer gives
\[
 \sum_{z=0}^{5}\sum_{t=1}^{H}\omega_z(\alpha_{zt}-r_t)^2\le5E . \tag{27}
\]
We record explicit constants for the prefix. For $t\le16$ put $p=\alpha_{z,t-1}-\alpha_{zt}$. By (25)–(27), $2^{-65}\le p\le\pi-2^{-65}$. Scale the four $\theta_i=\theta_{e,t}$ to $q_i'=\theta_i p/\sum\theta_i$. Their range $D$ satisfies
\[
 \sum_i F(q_i')-4F(p/4)\ \ge\ D^2/64 .
\]
Indeed pair the two largest together and the two smallest together. Their pair means differ by at least $D/2$. The final averaging decreases the sum by at least $4\cos(p/4)F(D/4)$, which suffices since $F(x)\ge2x^2/\pi^2$ on $[0,\pi]$. The total unweighted gap $\sum_i F(\theta_i)-4F(p/4)$ is at most $4E$. Hence $|q_i'-p/4|\le16\sqrt E$ and $2^{-68}\le q_i'\le1$. For $q_i'\le\theta_i\le\pi$,
\[
 F(\theta_i)-F(q_i')\ge q_i'(\theta_i-q_i')/\pi.
\]
Use the sine product formula and $\sin((\theta_i+q_i')/2)\ge q_i'/2$. Consequently
\[
  0\le\sum_i\theta_i-p\le2^{72}E,\qquad
  |\theta_i-(r_{t-1}-r_t)/4|\le32\sqrt E . \tag{28}
\]

For fixed $z$ and $1\le t\le16$ orient the four links in traversal order and remove their central signs. Each starts at identity. To form their product $Y=-W_{zt}$ concatenate the four link histories through time $t$, each left translated by the final product so far. Join successive values by short geodesics. By (28) the length exceeds the distance $D_0=\pi-\alpha_{zt}$ by at most $m=2^{76}E$. Write $Y=\exp(D_0 v_Y)$ with $\sin D_0\ge2^{-66}$ by (25)–(27). For any path vertex $X$, put $r'=d_{\rm geo}(1,X)$ and $q'=d_{\rm geo}(X,Y)$. The spherical cosine identity gives
\[
 d(X,\exp(r'v_Y))^2
 =\frac{2\sin r'}{\sin D_0}\big(\cos(D_0-r')-\cos q'\big)
 \le 2m/\sin D_0 ,
\]
since $0\le q'-|D_0-r'|\le m$. The radial distance $r'$ differs from the length so far by at most $m$, and that length differs from its value for (26) by at most $64\cdot32\sqrt E$. Each vertex is thus within $2^{73}\sqrt E$ of the ideal arc at its prescribed parameter. This controls the four final link factors by taking consecutive endpoint quotients.

The first step of the first link occurs on every one of these paths for the same $z$. Its ideal angle is $u_1\ge3\pi/16$, with $\sin u_1>1/2$. Normalizing its imaginary part selects a common axis $v_z$ within $2^{75}\sqrt E$ of every such $v_Y$. Across consecutive $z$ values the first-layer values of a horizontal link have chord difference at most $8\sqrt E$, using one vertical spatial plaquette and two $zt$ plaquettes, with the initial $z$ links equal to one. Therefore one may use $v=v_0$ at all six levels. A $z$ link at time $t$ is within $t\sqrt{8E}$ of identity by its kinetic terms. Combining these bounds, with Euclidean norm on the list of 44 quaternions,
\[
    \|U_t-V_t(v)\|\le 2^{90}\sqrt E\quad(1\le t\le16). \tag{29}
\]
This argument uses a fixed prefix so that an almost antipodal terminal holonomy at very large $t$ never appears in a denominator.

### 3.3. No exponential loss in the depth

For $B_t=U_t-V_t(v)$ in ambient coordinates put $B_0=0$ and
\[
  \mathcal D(B)^2=\sum_{t=1}^H\|B_t-B_{t-1}\|^2 .
\]
We claim
\[
       \mathcal D(B)\le2^{100}\sqrt E . \tag{30}
\]
Expand the kinetic terms as squared chords. Their quadratic contribution is at least $\mathcal D(B)^2/8$. Extend each spatial plaquette defect off the sphere by $\tfrac12|P-1|^2$, with conjugation in place of inversion in the product $P$. Its value minus its constant and linear terms is bounded below by
\[
 -\tfrac32|P(V)-1|\sum_{e\in p}|B_e|^2.
\]
Indeed the remainder in the multilinear product is bounded by $\sum_{i<j}|B_i||B_j|$ along the straight segment, whose factors lie in the unit ball. The other term in the square expansion is nonnegative. Only the six disjoint horizontal squares can have nonzero $|P(V)-1|$, at most $r_t$.

By stationarity of (26) the total ambient gradient at each link is normal to its sphere. Its norm is at most $2r_{t-1}$, by the two neighboring kinetic increments and at most one nonflat spatial face. Since $\langle V_e,B_e\rangle=-|B_e|^2/2$, all linear terms together yield
\[
   E\ge\mathcal D(B)^2/8-4\sum_{t=1}^H r_{t-1}\|B_t\|^2.
\]
For $t\le16$ the subtracted cost is at most $2^{188}E$ by (29). For the rest use $\|B_t\|^2\le t\mathcal D(B)^2$ and $4\pi\sum_{t>16}t\,4^{1-t}<2^{-20}$. Absorption gives (30).


## 4. Two boundary modes select one axis

### 4.1. The finite quadratic problem

Only the initial horizontal kinetic costs change with $\lambda$. For a list $Y$ of ambient vectors define
\[
 L_q(Y)=\tfrac12\sum_{z,e}\omega_z\langle s_e d_e q_z,Y_e^1(z)\rangle .
\]
Both scalar modes have weighted mean zero. For all fields, including those with large excess,
\[
 |L_q(U)|\le 2^{10}\sqrt E,\qquad
 |E_\lambda(U)-E_0(U)+\lambda L_q(U)|\le32\lambda^2. \tag{31}
\]
For the first bound subtract the first layer at $z=0$ from each term using the zero mean. A difference across one $z$ step is at most $8\sqrt E$ by the three plaquettes used in §3.2. For the second, expand the boundary value in (21) to first order and use $|q_z|^2\le4$. In particular $L_q(V(v))=0$.

At the ideal point $V(v)$ let $W$ be a list of tangent vectors on all links in layers $1,\ldots,H$. Write $\operatorname{Exp}_{V}W$ for the componentwise sphere exponential and $Q_v(W)$ for the coefficient of $\rho^2$ in $E_0(\operatorname{Exp}_{V}(\rho W))$. It is a nonnegative quadratic form. Define
\[
 \Gamma_v(q)=\sup_W\{ L_q(W)-Q_v(W)\}.
\]
This is a finite-dimensional response calculation. For clarity, the zero modes and the bounds needed for its use are as follows.

* From (31) by division by $\rho$ and passage to zero, $|L_q(W)|\le2^{10}\sqrt{Q_v(W)}$. Scaling gives finiteness for every weighted-mean-zero forcing, by the same argument.
* The nullspace of $Q_v$ consists precisely of derivatives of (26) in the axis. More quantitatively, one can subtract such a derivative $W_0$ and have $\mathcal D(W-W_0)\le2^{100}\sqrt{Q_v(W)}$. Apply (30) to $\operatorname{Exp}_{V}(\rho W)$, taking the comparison axis selected by the normalized first step at $z=0$ in §3.2. This selection is smooth near $V(v)$ since $\sin u_1>1/2$. Divide by $|\rho|$ and take the limit. The converse follows from the exact family of minima. The norm $\mathcal D$ has initial value zero.
* Thus the supremum is attained and quadratic in the forcing on the span of these modes, by completing squares on the quotient by the nullspace. A maximizer can be chosen with $Q_v(W)=L_q(W)/2=\Gamma_v(q)\le2^{18}$ and $\mathcal D(W)\le2^{109}$.

Simultaneous quaternion conjugation gives rotation covariance of $\Gamma_v(q)$ in the axis and forcing. In addition, exchanging $x,y$ and applying the central vertex change $(-1)^{xy}$ sends $(v,q)$ to $(-v,-q)$, as in §2 before the last conjugation. Thus the covariance holds under the full orthogonal group, including reflections in color space. This rules out an antisymmetric cross term between two different modes.

In detail, use an orthonormal frame $m_1,m_2,v$ in the imaginary space and write $h_j(z)$ for the corresponding coordinates of $q_z$. There are quadratic forms $P,B$ on weighted-mean-zero scalar profiles such that
\[
 \Gamma_v(q)=P(h_1)+P(h_2)+B(h_3).
\]
Indeed the two individual transverse reflections fixing $v$ exclude all cross terms and interchange of the transverse axes identifies their forms. The resulting forms are independent of the frame by orthogonal covariance.

### 4.2. The strict response difference

For any weighted-mean-zero scalar profile $h$, use the parallel mode $hv$. The first variation of the loop angle at $t=1$ gives
\[
   L_{hv}(W)=-\tfrac12\cos u_1\sum_z\omega_z h_z\,\dot\alpha_{z1}.
\]
To verify the identity, remove signs and orient the four links in traversal order. At the ideal point each is $\exp(u_1v)$. A tangent variation of its angle in direction $v$ contributes its angle derivative times $\cos u_1$ to the component along $v$. The four angle derivatives sum to $-\dot\alpha_{z1}$ because the loop retains the central minus sign. Transverse variations have zero derivative in both expressions. All reference $xy$ loop angles in layers $1$ through $H$ are strictly between 0 and $\pi$.

From the scalar bound in (24), stationarity and the second variation of $\mathcal J$,
\[
 Q_v(W)\ge\tfrac12\cos r_1\sum_z\omega_z\dot\alpha_{z1}^2
           \ge \tfrac14\sum_z\omega_z\dot\alpha_{z1}^2 .
\]
The scalar derivative vanishes at the minimizer and all the other second variation terms are nonnegative. Optimizing the linear bound minus this quadratic cost gives
\[
        B(h)\le\tfrac14\|h\|_\omega^2,\qquad
        \|h\|_\omega^2=\sum_z\omega_z h_z^2. \tag{32}
\]

For a unit imaginary $m\perp v$ put $G_z=\exp(\rho h_z(v\times m)/2)$. In **every** layer $t\ge1$ change $X_e^t(z)$ from (26) to $G_z V_e^t(z)G_z^{-1}$ and the $z$ links to $G_zG_{z+1}^{-1}$. All spatial plaquette costs and all kinetic costs after the first step are unchanged. At the first step the $t=0$ reference horizontal links are central, so only the $z$ links add a cost. The tangent $W$ of this path has
\[
 Q_v(W)=\tfrac18\sum_{z=0}^4(h_z-h_{z+1})^2,\qquad
 L_{hm}(W)=2\sin u_1\,\|h\|_\omega^2 .
\]
Here the path need not be a product geodesic since the first variation vanishes. Optimizing the scalar multiple of $W$ gives
\[
   P(h)\ge
   \frac{8\sin^2 u_1\,\|h\|_\omega^4}{\sum_{z=0}^4(h_z-h_{z+1})^2}.
\]
For $h\ne0$ the denominator is positive and at most $4\|h\|_\omega^2$ by $(s-t)^2\le2(s^2+t^2)$. Thus $P(h)-B(h)\ge\tfrac14\|h\|_\omega^2$ by (32) and $\sin u_1>1/2$. In the frame decomposition the sum of $P$ over all three coordinates is frame-independent by quadraticity. At $v=\mathbf k$ the third coordinate vanishes. Therefore
\[
 \Gamma_{\mathbf k}(q)-\Gamma_v(q)=(P-B)(\langle v,q_\cdot\rangle)
 \ \ge\ 1-\langle v,\mathbf k\rangle^2 . \tag{33}
\]
Here $\|a\|_\omega^2=4$, $\|c\|_\omega^2=5$ and $\langle a,c\rangle_\omega=0$. A single forcing direction would leave a whole circle in this calculation.

## 5. From the quadratic calculation to (23)

For any list $W$ of tangent vectors of maximum individual norm at most $2^{162}$,
\[
 \left|E_\lambda(\operatorname{Exp}_{V(v)}(\lambda W))
  -5J-\lambda^2(C+Q_v(W)-L_q(W))\right| \le 2^{-400}\lambda^2,
 \qquad C=9\cos u_1 . \tag{34}
\]
Indeed the pure boundary quadratic coefficient is
$\tfrac14\sum_{z,e}\omega_z|q_z|^2\cos u_1=9\cos u_1$.
The mixed coefficient is $-L_q(W)$ by (31) or direct differentiation. The linear terms vanish. On the joint path varying both the exterior and the trial links at these speeds the norm of the third derivative of any plaquette word is at most $(4\cdot2^{162})^3$ by the product rule. The scalar part has the same bound. There are fewer than $128H$ terms and $128H(4\cdot2^{162})^3\lambda<2^{-400}$.

Set $A=5J+\lambda^2(C-\Gamma_{\mathbf k}(q))$. We can restrict attention to fields with $E_\lambda(U)\le 5J+64\lambda^2$, since otherwise both lower bounds are immediate. By (31) this implies $\sqrt E\le2^{11}\lambda$, so (30) applies. Each individual chord distance from the comparison field is at most $\sqrt H\,2^{111}\lambda$. The angle is at most $\pi/2$ times the chord, so componentwise logarithms divided by $\lambda$ have norm below $2^{162}$. Applying (34) at these vectors and using (33) bounds the energy below by
\[
  A+\lambda^2\big[(1-\langle v,\mathbf k\rangle^2)-2^{-400}\big].
\]
When $|\langle v,\mathbf k\rangle|\ge3/4$ all the readings in (22) have the same sign and magnitude greater than $1/3$, by $\sin u_1>1/2$ and the chord bound. This gives both lower bounds of (23).

For an upper trial use the maximizer at $v=\mathbf k$ in §4.1. Its individual norm bound is $\sqrt H\,2^{109}<2^{162}$. The field of (34) has energy at most $A+2^{-400}\lambda^2$ and, again by (31), $E\le 2^{22}\lambda^2$. Let $S_t$ be the spatial part of the cell action. From (25), (27) and $F(x)\le x^2/2$,
\[
 \sum_{t\ge H/2} S_t\le6E+64\cdot4^{-H}<2^{26}\lambda^2 .
\]
Here the mixed spatial costs sum to at most $E$. Choose $H/2\le j<H$ with $S_j\le2^{27}\lambda^2/H$. Replace every layer after $j$ by one fixed flat field within chord distance $8\sqrt{S_j}$ on each link of layer $j$. Such a field is obtained by transports from the origin along coordinate-ordered monotone paths. Use paths ordered first in $z$, then $x,y$. Appending a $z$ edge then needs at most two swaps back past the horizontal steps. Each swap costs at most $2\sqrt{S_j}$ since the smallest spatial weight is $1/2$. Use the resulting vertex transports to assign the flat links. The only added cost is the kinetic step after $j$, at most $2^{11}S_j$. All discarded costs were nonnegative. Since $H=2^{96}$ this proves the last line of (23). Reflecting the vertex transports gives a periodic vertex assignment, so the terminal field is globally gauge equivalent to identity.


## 6. The positive-temperature slab

### 6.1. Comparison at a flat slice

We first prove a homogeneous bulk estimate. Take a periodic spatial grid in $x,y,z$ whose three side lengths are multiples of $2^{2100}$. Write $V$ for its site count. Let $K(X,Y)$ be the unnormalized slab kernel of any even depth $m\ge4$ in $t$ with boundary spatial fields $X,Y$, integrating the time links too and using half the spatial action at each end. For $I$ the identity field,
\[
         \sup_{X,Y}K(X,Y)\le e^{2^{-2091}b V}\,K(I,I). \tag{35}
\]
No small-coupling expansion or assumption on the long-time spectrum is used.

Let $\mathcal Z=\int K(X,X)\,dX$ be the ordinary periodic partition function. Reflection at the midpoint writes the kernel as a Gram kernel, so its maximum is on the diagonal. The logarithm of $K$ changes by at most $6b$ times the sum of the endpoint link chords. This follows before integration from bi-invariance and the fact that one link occurs in at most six plaquettes. A geodesic cap of radius $r\le1$ has Haar probability at least $r^3/16$ by the $S^3$ polar formula $(2/\pi)\int_0^r\sin^2 s\,ds$. Integrating in caps of radius $1/b$ about a maximizing diagonal field gives
\[
      \sup K\le e^{64 V\log b}\mathcal Z.
\]
There are $3V$ spatial links, and moving both ends costs at most $36V$ in log units.

Restricting all $4Vm$ links of the periodic integral to radius $b^{-1/2}$ gives $-\log\mathcal Z\le128 V m\log b$ because each plaquette costs at most 8 in log units. Relative entropy against product Haar gives $b\,\mathbb E\sum_p\ell(U_p)\le-\log\mathcal Z$. By time translation and Markov's inequality, the spatial energy $S(X)$ at one slice is at most $256V\log b/b$ with probability at least one half. Its marginal density is $K(X,X)/\mathcal Z$. Hence one such $X$ has $K(X,X)\ge\mathcal Z/2$.

Partition the spatial slice into disjoint cubes of $r=2^{2100}$ sites per side. Within each cube use vertex gauges obtained from coordinate-ordered paths as in §5. For cube energy $S_D$ counting its internal plaquettes, every internal link is now within $3r\sqrt{2S_D}$ of identity. There are $3V/r$ crossing links, each at distance at most 2. By Cauchy–Schwarz, for the transformed field $X'$,
\[
   V^{-1}\sum_e d(X'_e,1)\le 6/r+16r^4\sqrt{S(X)/V}<2^{-2096}.
\]
The loose second term uses at most $3r^3$ links per cube and at most $V$ cubes. The numerical bound uses $(\log b)/b\le2^{-32753}$. The slab kernel is unchanged by independent spatial gauge transformations on the two ends, since these extend to vertex changes of the variables integrated in the slab. Its logarithmic continuity now yields (35), as
$64\log b+(\log2)/V+12b\,2^{-2096}<2^{-2091}b$.

### 6.2. A probability estimate with a surface exponent

Use the same spatial torus, requiring the $z$ side to be a multiple of 10, and a slab of total depth $2(H+1)+m$. Impose (21) at both ends, with all other links free. Drop purely fixed action terms, which are constant. There are $M=V/5$ spatial cells, with all three array lengths even. Use the first $H$ layers from each end as the bottom and top caps, in the latter case with time reversed. Their energies are sums of the cell energies in §2. Between each cap and the central kernel of §6.1 there is one more kinetic step and the remaining half of the spatial action at the endpoint of the central kernel. In particular all costs not allocated to the two caps and the kernel are nonnegative.

Let $\mathcal B_v$ be failure of (22) at bottom tile $v$. We claim
\[
     \Pr(\mathcal B_v\text{ for all }v\in S)\le q^{|S|},
       \qquad q=e^{-b\lambda^2/16}<2^{-512} \tag{36}
\]
for any set of tiles. Here $q$ without a spatial subscript denotes a probability bound.

First suppose every bottom tile is bad. By (23) its weighted integral is at most
\[
  \sup K\ \exp\{-bM[2A+(1/8-2^{-400})\lambda^2]\}.
\]
For a denominator lower bound take the reflected trial field on each cap, extend it by one flat step and use identity time links in the inward direction. The spatial endpoint fields give exactly $K(I,I)$. Restrict all variables of these extended caps, including both endpoint fields, to geodesic caps of radius $2^{-2200}$ about this trial. There are at most $8(H+1)V\le2^{100}V$ such links. The log Haar cost is less than $2^{113}V$. The change of the noncentral-slab action, plus the change of $-\log K$ in units of $b$, is at most
\[
     (6\cdot2^{100}+36)2^{-2200}V<2^{-2096}V.
\]
The denominator is therefore at least
\[
 K(I,I)\exp\{-2bM(A+2^{-56}\lambda^2)-b\,2^{-2096}V-2^{113}V\}.
\]
With (35) and $V=5M$ the ratio is at most $q^M$. In particular no entropy cost proportional to the volume of the long middle slab was charged against the surface barrier.

To disseminate from the full set to $S$, bisect the spatial torus at a tile wall and the opposite wall in any of the three directions. These are site planes. Given the tangential links of the planes, including the links along time, the two halves are independent reflections. Indeed each unit face lies in a closed half, and a face in the cutting planes depends just on conditioned links. Boundary values (21) respect the reflection. Each $\mathcal B_v$ depends only on its closed tile in the first time step. Cauchy–Schwarz bounds its joint probability for $S$ by the geometric mean for the two sets obtained by keeping either half and reflecting into the other. Their cardinalities sum to $2|S|$.

If a ratio of this probability to $q^{|S|}$ were greater than one, take a maximizing set. Both of its reflected sets must maximize too. Starting with one occupied tile one can double a contained rectangular patch by reflecting at a side, keeping the half containing the patch. When the contained length reaches at least half a side, keep a contained half-length interval and reflect it to fill that direction. Repeat along the other two axes. This works for arbitrary even array lengths. The full set would contradict the bound just proved. This establishes (36).

### 6.3. Agreement of distant signs

First specialize to sides $N,N,5N$ in $x,y,z$, where $N$ is a power of two at least $2^{2100}$. The tile array has three sides $N$. Assign either sign to each bad tile by a fixed rule. For two prescribed tiles the probability of different signs is below $2^{-50}$. Here is a counting proof which discards the wrap edges before counting cuts. In the open three-dimensional grid of tiles, join two disagreement edges if they are on a common elementary square. Each connected component $D$ is itself a cut. Every square has even intersection with $D$, hence edge parity integrated from a corner by coordinate paths is path-independent by adjacent swaps. Its difference along each edge is exactly the indicator of $D$.

A component of $m$ edges requires at least $m/6$ bad vertices among at most $2m$ endpoints, since adjacent good signs agree. By (36) this costs at most $4^m q^{m/6}$. For components separating the two prescribed tiles there are at most $648m^4$ choices of an initial edge. Indeed the coordinate box has all widths at most $m$ by square adjacency. If a projection fills a side then $N\le m+1$. Otherwise the exterior of the box is connected, as a vertex with one coordinate outside can move the other coordinates to specified exterior values first. One of the two tiles must then be in the box. These alternatives give at most $3(m+1)^3$ or $6(2m+1)^3$ initial edges respectively. A traversal of a spanning tree of the component has $2m-2$ steps with at most 18 choices per step. If the signs differ some component separates them. Thus the probability is at most
\[
  \sum_{m\ge1}648 m^4\,324^{m-1}4^m q^{m/6}
  \le\frac{648\cdot4q^{1/6}}{1-16\cdot324\cdot4q^{1/6}}<2^{-50}.
\]
Together with (36), this shows that two prescribed bottom readings $s_e d_e\langle\mathbf k,X_e^1(z)\rangle$ have product expectation greater than $1/10$. In fact on the two-good agreement event their product exceeds $1/9$, and it is always at least $-1$.

## 7. Homogeneous cubes and distant local covariances

Take $N$ also at least $8(n+1)$, choose the middle depth $m=N$ and place $B_n$ with its bottom face on the bottom of the slab and no spatial wrapping. Use the coordinates $0,\ldots,n$ in each direction. For a positive $x$ edge $e$ in the bottom central patch, both its endpoints having $x,y,z\in[n/4,3n/4]$, put
\[
 f_e=s_e d_e\langle\mathbf k,P_{e,p}\rangle ,
\]
where $p$ extends inward one step in time. This is exactly the signed first-layer reading. Take $F$ to be one such component or the average over any nonempty subset of them. Let $G$ be the average of the signed $x$ and $y$ readings with common tail $x=y=N/2$, $z=1$ on the slab bottom. It is exterior to the cube. The exchange and gauge symmetry of §2 preserves both pinned faces and sends $G$ to $-G$. Hence
\[
       \mathbb E G=0,\qquad \mathbb E(FG)>1/10 . \tag{37}
\]

Condition on all links other than the cube interior links. Every plaquette touching such a variable link lies in the cube because at least one endpoint of the link is strictly interior. Thus the conditional expectation of $F$ is $m(\delta)=\mathbb E_{B_n,\delta} F$ for the **homogeneous** cube with the induced boundary links. The bottom face is fixed to (21) throughout. Since $G$ is measurable outside the interior, subtracting the midpoint of the range of $m$ in (37) gives
\[
 \sup_{\delta,\delta'\text{ agreeing with (21) below}}
       |m(\delta)-m(\delta')|>1/5 . \tag{38}
\]
The supremum can be taken over all other boundary links. The cube integrals are continuous in those data.

Join two such data by shortest geodesics on every varying boundary link, simultaneously in time parameter $s\in[0,1]$. Each speed is at most $\pi$. A boundary link $u$ lying in two or more boundary faces has only fixed incident plaquettes inside the cube, since each constituent plaquette remains in at least one boundary face. If $u$ lies in just one boundary face, its only potentially nonconstant incident plaquette $p_u$ goes inward in the normal direction. All other incident terms cancel in differentiating the normalized integral. The real trace on this plaquette is $\langle\delta_u,P_{u,p_u}\rangle$, independently of which direction the edge enters the oriented word. One of the three other links can itself be fixed near a corner. In taking the partial derivative with respect to $u$ it is held constant. Its own derivative, if any, is counted separately. Differentiation under the integral yields
\[
 \frac{d}{ds}m(\delta(s))
   =b\sum_u |\dot\delta_u|\operatorname{Cov}_{B_n,\delta(s)}
       (F,\langle v_u,P_{u,p_u}\rangle),\qquad
 v_u=\dot\delta_u/|\dot\delta_u|,
\]
omitting zero speeds and multiply incident boundary links. The observable $F$ has no dependence on the varying data. Every $u$ in this sum is at distance at least $n/4$ from every tested $e$. There are at most $24n(n+1)^2\le32n^3$ boundary links altogether. Therefore for a common boundary datum the sum of absolute covariances with $F$ exceeds $1/(5\pi b)>1/(20b)$. Some pair of individual components satisfies (20). This proves Theorem 6.

In particular, for a fixed sufficiently large $b$ there are no positive $K_1,K_2$ for which every cube and boundary has all these correlations bounded by $K_1e^{-K_2\operatorname{dist}}$. The assertion is stronger than a fixed-size, zero-temperature counterexample. It gives an obstruction at arbitrarily large sides at each such fixed $b$. Along any physical-scale sequence of the question the threshold is eventually passed. The lower bound does not conflict with exponential decay of a different set of observables in a translation-invariant periodic state.


## 8. Fixed-boundary dynamics and infinite layers

The same construction excludes a volume-uniform spectral gap for continuous-time single-link heat bath with rate one per variable link on these fixed-boundary cubes. This is a statement about the update dynamics, which have a different time parameter from the physical transfer matrix.

Let $\gamma$ be its $L^2$ gap for the datum of (20), allowing also the restriction to functions invariant under gauge transformations at all interior vertices. Conditional updates commute with these changes of variables. Set $m=\lfloor n/8\rfloor$, $T=m/108$. The two three-link supports are at least $m$ plaquette-neighbor steps apart, since each step has midpoint length at most one and the supporting edges have distance at least $n/4$.

Write $P_s$ for this update semigroup and $K_e$ for conditional resampling of the link $e$. By integration of the generator and the gap estimate,
\[
 |\operatorname{Cov}(f,g)|\le
   e^{-\gamma T}+\int_0^T\sum_e |\mathbb E f(I-K_e)P_sg|\,ds .
\]
Only the three links used by $f$ can contribute to the sum. For any one of them, changing its initial value changes $P_sg$ by at most $6(18s)^m/m!$. Indeed run the heat bath using independent rate-one clocks and the same sampling randomness for equal neighboring data. Dependence traced backwards from one of three final links requires at least $m$ successive nearest-plaquette-neighbor steps. There are at most $3\cdot18^m$ paths for the first $m$ steps, each requiring ordered clock times with expected count $s^m/m!$, including for repeated links by Poisson factorial moments. The observable range has length at most two. This bounds each summand, since the conditional average lies in the range over initial values.

It follows that
\[
   (1024\,b n^3)^{-1}<e^{-\gamma T}+18T\,2^{-m} .
\]
Here $m!\ge(m/e)^m$ and $e<3$. For fixed $b$ and all sufficiently large $n$, the last term is less than $(2048\,b n^3)^{-1}$. Thus $\gamma\le108\log(2048\,b n^3)/m$ for these data. The estimate does not require any gap hypothesis on periodic volumes.

There are also two Gibbs measures on the half-space with the **same** fixed bottom face (21). To see this take the slabs of §6 with $m=N$ tending to infinity, and condition respectively on a positive or a negative sign of the far average $G$ of §7. Each event has probability $1/2$ by the involution and absolute continuity. Every fixed bottom reading has signed conditional expectation greater than $1/4$ by the good-pair estimate, since the two links forming $G$ can be taken on the same tile, and both have its sign when good. Lift periodically in the spatial directions and take weak subsequential limits on the countable product of compact link spaces. In any fixed finite set the conditioning is eventually exterior and the homogeneous conditional kernels stabilize. On continuous cylinder functions they are continuous by compactness and strictly positive normalization. Their integral identities pass to the limit and determine the Gibbs equations by uniqueness of measures. The separated first-layer means persist. This is surface order with frozen links at $t=0$. No multiple full-space vacuum states are asserted.

## 9. Verification boundary

The construction needs only the stated four-dimensional Haar integrals and the explicit fixed face. The constants were chosen to permit direct rational checks. The depth and threshold are not practical simulation sizes. The proof uses the full size analytically. The [companion checker](verify_homogeneous.py) tests the reflection signs, sharing factors, negative controls, contour and energy margins, and the closed statement specifies ordinary cube integrals. The [numerical Hessian tests](diagnose_response.py) are diagnostics, without use as a premise of the argument. The [conditional replica calculation](fixed-wall-replicas.md) takes the third tangential axis as Euclidean time and applies (36) to fixed spatial walls. The [elementary plaquette extension](plaquette-traces.md) shows that ordinary gauge-invariant action densities already violate uniform exponential decay.
