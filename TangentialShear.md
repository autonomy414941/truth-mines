# A tangential vacuum system for optical shear and the full affine test

**Paper theorem.** In four-dimensional vacuum all components of curvature entering the optical evolution and the screen Codazzi equation on a null hypersurface can be written as tangential covariant derivatives of $\nabla T$ for a unit timelike observer $T$. We use both equations at once. In a transported parametrization they form an elliptic system in **three** variables for the shear, with a transported trace source. This removes an entire logarithmic factor from the large-curvature argument of OpticalShear.md. The improvement permits any fixed positive power decay of interior normal deformation in a first-derivative-only criterion.

## 1. Statement

Use a smooth complete initial surface diffeomorphic to $\mathbb R^3$ in its smooth vacuum maximal globally hyperbolic development. In Cartesian coordinates on its end suppose
$$
   g-I=O_8(|x|^{-\lambda}),\qquad
   k=O_7(|x|^{-1-\lambda}),\qquad \lambda>1/2 ,
$$
with one extra inverse power per indicated spatial derivative. Let $t\in[0,\infty)$ be a smooth Cauchy time beginning on that surface, with normal transport of the initial labels $x$. Use $\mathbf g=-n^2 dt^2+g$, $T=n^{-1}\partial_t$, $G=\mathbf g+2T^\flat\otimes T^\flat$, $F_j=|\nabla^j\mathbf{Rm}|_G$ with all spacetime slots. Assume only for $|x|\ge a(1+t)^\alpha$ that
$$
        b_0\le n\le b_0^{-1},\qquad |\nabla T|_G\le K/(1+t),
         \qquad a,b_0>0,\quad 0\le\alpha<1,\quad K<\infty .           \tag{1}
$$
Define $\mathcal A_s=\{s^{1-\sigma}\le|x|\le s^{1+\sigma}\}$ and $\mathcal D_s=\{s\le t\le s^{1+\sigma},\ x\in\mathcal A_s\}$.

**Theorem.** If future null infinity is incomplete in [Christodoulou's sense on A26](https://www.math.tecnico.ulisboa.pt/~jnatar/nonarxivpapers/Christodoulou.pdf), then for every $\sigma>0$, every $0<\beta<1$ and every integer $m\ge2$, for all sufficiently large $s$,
$$
 \sup_{\mathcal D_s} F_0>\exp(s^\beta),\qquad
 \|F_m(s)\|_{L^2(\mathcal A_s,g(s))}>\exp(s^\beta).                   \tag{2}
$$
Thus an upper bound by this amount on just one quantity on an unbounded sequence of scales suffices for completeness. The conclusion of the proof uses a single complete outgoing sheet from a large initial coordinate ball and larger initial coordinate balls. **All** their inward generators remain on the boundary through the crossings and through a further affine length tending to infinity uniformly, normalized by $T-N$ on the initial rim with $N$ the outward unit normal.

In particular if in addition the lapse is comparable to one everywhere and
$$
             \sup_{\Sigma_t}|\nabla T|_G\le C(1+t)^{-\epsilon}
             \quad\text{for some }\epsilon>0,                        \tag{3}
$$
then future null infinity is complete. Indeed OpticalShear.md §9, with $\delta\in(0,1)$ such that $1-\delta\le\epsilon$, proves the upper bound $C(1+s)^C\exp(C(1+s)^\delta)$ on the rank-two annular norm for $\sigma=1/4$. Its subdivision and energy argument uses only $0<\delta<1$. The restriction there to $\delta<1/2$ entered in choosing a strictly larger $\beta$ below $1/2$ at the end. Now choose $\delta<\beta<1$.

These are obstruction and sufficiency statements. Neither existence of a time satisfying (1) for generic data, nor an interior upper bound if only (1) holds, is asserted. Compare the finite-radius results for vertex cones in [Klainerman–Rodnianski, math/0603010](https://arxiv.org/abs/math/0603010) and the characteristic estimates under curvature flux bounds in [math/0309459](https://arxiv.org/abs/math/0309459). The large curvature in the argument here enters the optical bound logarithmically. No assertion of sharpness is intended.

## 2. Two identities using only derivatives on a null sheet

Use the convention
$$
 \mathbf R(X,Y,Z,V)=\mathbf g((\nabla_X\nabla_Y-\nabla_Y\nabla_X-
                                 \nabla_{[X,Y]})Z,V).
$$
Normalize a future generator $p$ by $\mathbf g(T,p)=-1$, write $p=T+\nu$, and choose an orthonormal frame $(e_0,e_1,e_2,e_3)=(T,E_1,E_2,\nu)$ with $E_1,E_2$ in the screen perpendicular to $T,\nu$. The index $3$ **in this section only** denotes $\nu$, not an affine null field. Write
$$
 B(X,Y)=\mathbf g(\nabla_X T,Y),\qquad
 F(X,Y,Z)=(\nabla_X B)(Y,Z)-(\nabla_Y B)(X,Z)=\mathbf R(X,Y,T,Z).
$$
For screen indices $A,B'$ the vacuum identities are
$$
 \begin{aligned}
  \mathbf R_{p A p B'} &= 2\,\operatorname{tf}_{AB'}
                          F_{p(A B')},\\
  \mathbf R_{12p1} &=-F_{p2\,3},\qquad \mathbf R_{12p2}=F_{p1\,3}.
 \end{aligned}                                                       \tag{4}
$$
Here the symmetrization in parentheses includes division by two. Indeed $\mathbf R_{3A3B'}-\mathbf R_{0A0B'}$ is a pure trace by the $AB'$ Ricci equations and two-dimensional curvature algebra. The two mixed terms are $\mathbf R_{3A0B'}$ and its transpose. Vanishing $\mathrm{Ric}_{pp}$ gives the trace-free formula. For the first Codazzi component use $\mathbf R_{12\,3\,1}=-\mathbf R_{02\,0\,3}$ and $\mathbf R_{12\,0\,1}=-\mathbf R_{32\,0\,3}$, respectively from vanishing $\mathrm{Ric}_{23}$ and $\mathrm{Ric}_{20}$. Interchange 1 and 2 for the other component. Thus the differentiating vectors in (4) are all tangent to the hypersurface.

Let $C_{AB'}=\mathbf g(\nabla_{E_A}p,E_{B'})$ be the symmetric null second form, $b=\operatorname{tr}C$ and
$$
 c=(u,v),\qquad C=\begin{pmatrix}b/2+u&v\\v&b/2-u\end{pmatrix}.
$$
Along the sheet let $|B|\le h$, $|C|\le B_*$ and assume the frame derivatives in unit tangential directions are bounded by $C_0 B_*$, with $h\le B_*$. Here one may use $p,E_1,E_2$ as unit directions up to a fixed factor. The generator has $\nabla_p p=B(p,p)p$ and $\nabla_{E_A}p$ has $p$ coefficient $B(E_A,p)$ by normalization. For the same reason the derivative of $p$ in every such direction is $O(B_*)$. The Riccati and Codazzi equations therefore give
$$
 \begin{aligned}
     p c &= \mathcal L_1(\mathbf R_{p A p B'})+O(B_*^2),\\
     E_1 C_{2j}-E_2 C_{1j}&=\mathbf R_{12 p j}+O(B_*^2),\qquad j=1,2,\\
     p b &=-|C|^2+B(p,p)b .
 \end{aligned}                                                       \tag{5}
$$
Here $\mathcal L_1$ selects the two trace-free components. To check the errors in the first line commute $\nabla_p$ through $\nabla_{E_A}$, project on $E_{B'}$ and use that $E_A(B(p,p))p$ has zero projection. For the second commute the two screen derivatives on $p$. The brackets are tangent and bounded by the frame bounds. The trace equation is exact, as also follows by affine rescaling of Raychaudhuri. By (4) each curvature term in (5) is a fixed linear combination of $p,E_A$ derivatives of components of $B$, plus $O(h B_*)$. There is no bound needed on any normal derivative of $B$.

## 3. Geometry and choice of scales

Assume one of the inequalities (2) fails for arbitrarily large $s$, fixing its parameters. Choose
$$
 \beta<\beta_1<1,\quad 0<\kappa<\min(1/2,1-\beta_1),\quad
 0<\theta<\min(1/80,\kappa/30),\quad
 M=\exp(s^{\beta_1}),\quad D=s^{4\theta},\quad B_*=s^{-\kappa}.
$$
Choose the end loss $\xi>0$ sufficiently small relative to all strict gaps. The notation $\Lambda$ in an **upper bound** below allows a different factor $C s^{C_*\xi}$ at each of finitely many steps, with $C_*$ independent of $\xi$. These factors never recur multiplying the fixed harmonic decay constant at each step of an iteration.

Use WaveZone.md §§2–4 and OpticalShear.md §§2–4 through (12), based on [Shen, arXiv:2405.00735v2, Theorem 3.3](https://arxiv.org/abs/2405.00735v2) with the input verification of IntegrableExterior.md §1.1. For the second alternative use also the propagation and interpolation estimates of WaveZone.md §§5–6 as in OpticalShear.md §3. We list precisely the resulting inputs and change in exponents.

* At $R=s^{1+2\xi}$ the inward generating sheet of the larger initial ball crosses the complete outgoing sheet in the sphere $S_R$ of OpticalShear.md §3. The incoming affine velocity $P$ used here is its $e_3$ at this cut. Normalization on the original rim differs by a factor uniformly bounded above and below. The forward segments before the crossing are already known to generate the dependence boundary.
* On boxes of uniform comparison of $G$ with Euclidean metric and sizes comparable to $\sqrt{s}$ about the crossings, $|B|\le h=(K+1)/s$ and $F_0\le M$. Indeed the energy propagation for the slice alternative costs only fixed powers of $s$ multiplying $1+\exp(s^\beta)$. Neither this nor the box placements used $\beta_1<1/2$. For a smooth ambient orthonormal frame starting with $T$ use the local bound (4) of OpticalShear.md. It now gives
$$
           |\nabla\text{frame}|_G\le C(s^{-1/2}+s^{-1}\log M)
                                    =o(B_*).                          \tag{6}
$$
The term with $\log M$ will only be used for coarse geometry and lower order errors.
* Parametrize the generators from the crossing by $p=\partial_\tau=P/a_1$, $a_1=-\mathbf g(T,P)$, with $\tau=0$ on $S_R$. Existence individually through $\tau=D$ follows from the box comparisons and the time-energy estimate. Use also $-8\le\tau\le0$ in the known exterior. The latter interval is available uniformly since the crossing times are at least $s$, $dt/d\tau=1/n$ and the velocities have bounded $G$ norm. In it $|C|\le\Lambda/s$ by the exterior coefficients, with $a_1^{\pm1}\le\Lambda$ throughout. At zero the two null normals have $G$ derivatives along the unit tangents of the sphere bounded by $\Lambda/s$ and their observer norms are bounded by $\Lambda$. The initial affine trace $a_1 b$ has oscillation at most $\Lambda s^{-1}r^{1/2}$ on disks of radius $r\le1$, by (6) of OpticalShear.md and angular Morrey.

Bootstrap immersion and $|C|\le B_*$ on $I=[-8,D']$, where $0\le D'\le D$. We include the past strip to keep the time interval of fixed minimum length. A variation $Y$ with the labels at fixed $\tau$ satisfies $\nabla_pY=\nabla_Yp$. For an initial unit variation
$$
        |Y|_G\le\Lambda,\qquad |\nabla_pY|_G\le\Lambda B_* .            \tag{7}
$$
The cut metrics on the labels remain uniformly comparable to the initial metric since their logarithmic derivative is bounded by $2 B_*$ and $D B_*=o(1)$. These assertions hold on the parametrized sheet regardless of intersections.

## 4. Coordinates and weak equations in three variables

Fix an initial center. All rays in a packet from a disk of sufficiently large **fixed** radius about it lie in a single box of (6) by (7), the initial comparisons and the length bound. In the ambient spatial frame write the components of $\nu=p-T$. Their derivatives on the sheet in directions $p,E_A$ are $O(B_*)$ by normalization and (6). The oscillation over the packet for the whole interval is at most $\Lambda D B_*=o(1)$ by (7). Thus one can use the same two projected ambient frame vectors, after an initial constant rotation, to form an orthonormal screen frame $E_1,E_2$ by Gram–Schmidt throughout. Its derivatives along $p,E_A$ are $O(B_*)$. Use this one frame for (5) for all scales and times at this center.

In the parameter domain of the sheet map $\mathcal F$ use the coframe dual to $p,E_1,E_2$,
$$
   \theta^0=-\mathbf g(T,d\mathcal F),\qquad
   \theta^A=\mathbf g(E_A,d\mathcal F).
$$
In particular $\theta^0(p)=1$, $\theta^A(p)=0$. All coframe exterior derivatives evaluated on the three fields are $O(B_*)$ by torsion freeness and the frame bounds. At $\tau=0$ the last two forms give exactly the initial angular metric as their sum of squares.

There are smooth coordinates $z=(z_1,z_2)$ centered at the initial label with a disk $|z|<2$ and uniform initial metric comparison in which at zero time $\theta^A=dz_A+O(\Lambda B_*)$ on label vectors. Indeed use the uniformly comparable initial charts described in OpticalShear.md §3. Take radial line primitives of the two initial forms on a label disk of fixed sufficiently large radius. Their differentials have the asserted errors by the homotopy formula and bounds on the exterior derivatives using (7). The initial two by two matrix and its inverse are uniformly bounded, so radial lifts from zero in the new coordinates give a smooth inverse branch over the claimed disk, staying inside the original chart. The branch argument is the same as in OpticalShear.md §5.1. Furthermore at zero time
$$
              \theta^0=d\tau+\sum_A q_A dz_A+O(\Lambda B_*),
              \qquad |q_A|\le\Lambda,
$$
for constants $q_A$. Indeed a variation at fixed zero time is perpendicular to the other initial null normal $e_4$. Thus its $\theta^0$ component is a linear combination of the other two components with coefficients $-\mathbf g(e_4,E_A)/\mathbf g(e_4,p)$. These have bounds $\Lambda$ and oscillation $\Lambda B_*$ on the fixed disk by the initial estimates, (6) and (7).

Keep $z$ constant on the rays. The coframe components in these coordinates change by at most $\Lambda D B_*$ by (7) and differentiation along $p$. Choose orientation for the positive parameter volume $J\,d\tau\,dz$ defined by the coframe. Consequently
$$
 \begin{aligned}
    p&=\partial_\tau,\qquad
    E_A=\partial_{z_A}-q_A\partial_\tau+O(\Lambda D B_*),\\
    J&=1+O(\Lambda D B_*),\qquad
    |\operatorname{div}_J p|+\sum_A|\operatorname{div}_J E_A|
                   \le C B_* .                                      \tag{8}
 \end{aligned}
$$
The divergences use this volume. For the last assertion differentiate the contractions of the coframe volume with the dual fields by exterior differentiation. This avoids any coordinate bound on individual derivatives of the matrix in (8).

Use the constant-coefficient operator
$$
       \mathcal D_z(u,v)=(\partial_{z_1}v-\partial_{z_2}u,\
                                -\partial_{z_1}u-\partial_{z_2}v).
$$
For any constants $\bar c,\bar b$ of size at most a fixed multiple of $B_*$, (5) implies equations
$$
 \begin{aligned}
   \partial_\tau c&=\sum_{\mu=0}^2\partial_\mu H^\mu+Q,\\
   \mathcal D_z c&=\sum_{\mu=0}^2\partial_\mu K^\mu+Q',
 \end{aligned}                                                       \tag{9}
$$
where index zero denotes $\tau$. There are **two** available bounds, with possibly different right sides. The first is
$$
 \begin{aligned}
   \sum_\mu (|H^\mu|+|K^\mu|)
      &\le\Lambda\big(h+D B_*|c-\bar c|+|b-\bar b|\big),\\
   |Q|+|Q'|&\le\Lambda B_*^2 .
 \end{aligned}                                                       \tag{10}
$$
In the second replace $h$ in (10) by zero and $B_*^2$ by $M+B_*^2$. Moreover for the first equation alone the $|b-\bar b|$ term is unnecessary.

Here is the calculation. Multiply each equation by $J$. An expression $J X f$, with $X$ one of $p,E_A$, is the coordinate divergence of $J X(f-f_0)$ minus $J(\operatorname{div}_J X)(f-f_0)$ for a constant $f_0$. For curvature use (4) with $f$ a component of $B$ and $f_0=0$, or use $|\mathbf R|_G\le M$ directly for the second choice. In the first equation separate the $\partial_\tau c$ term from the divergence with $X=p$, using (8) for the remainder, subtracting the constant $\bar c$ first. In the second equation put **all** terms involving $b-\bar b$ into the right side. For $c-\bar c$ the constant terms in (8) give $\mathcal D_z c$ plus a constant matrix times $\partial_\tau c$. Substitute the first equation for that last derivative, at cost at most $\Lambda$. The remaining coefficient errors have size $\Lambda D B_*$. Bounds (10) follow, without differentiating a coefficient error. This argument is valid up to both ends of the time interval.

## 5. Oscillation including time endpoints

For fixed center and coordinates as above, put
$$
  Q_r(t_0)=\{\,|z|<r,\ |\tau-t_0|<r,\ \tau\in I\,\},
                 \qquad 0<r\le1,\quad t_0\in I .
$$
For a field $f$ denote by $[f]_Q$ its root mean square deviation from its mean in ordinary parameter measure on $Q$. Let $E(r)$ be the supremum of $[c]_Q$ over the initial centers, time centers and radii $\le r$. Use $L(r)$ for the same quantity with $b$. Only the coordinates and frame chosen for that initial center are used, with **exactly the same choices** as the time or radius changes. One always has $E(r)+L(r)\le C B_*$.

First Raychaudhuri gives
$$
 L(r)\le \Lambda D B_* E(r)+\Lambda B_*^2 r+
        \min\{\Lambda/s,\ M^4 r^{1/2}\}.                             \tag{11}
$$
To verify this integrate $\partial_\tau(a_1 b)=-a_1 |C|^2$ from zero to $t_0$, dividing by the final $a_1$. The oscillation on $|z|<r$ of $a_1$ at each time is at most $\Lambda(1+D)/s$ by the initial derivative bound and transport, and also at most $\Lambda (1+D)(1+M)r$ by commuting $\nabla_p$ through $\nabla_Y$ on the parallel vector $P$, as in OpticalShear.md (12). The latter calculation uses $[p,Y]=0$, (7), the bound on $\nabla T$, and no derivative of $B$. The initial trace has the two bounds in §3. Hence errors from the initial term and variation of $a_1(\tau)/a_1(t_0)$ contribute at most the stated minimum, since $D^2 B_*^2\le1$ eventually. For the remaining product use $|C|^2=2|c|^2+b^2/2$. Cover the integration segment by time intervals from $Q_r$ with total lengths at most $C(D+1)$, allowing overlap, using truncated intervals inside $I$. The integral of the spatial root mean square oscillation of $|C|^2$ over these times is at most $C D B_*(E(r)+L(r))$. Indeed on each interval one can compare with the squared norms of the constant space-time means and use Cauchy–Schwarz in time. The same argument applies for a shorter last part using the full interval. The change of $b$ from $t_0$ through the whole cylinder costs $C B_*^2r$ by (5). Taking suprema and absorbing $\Lambda D B_* L(r)$ proves (11), increasing constants and the power of $M$ within the stated allowance.

Next there is a fixed small $\rho\in(0,1/8)$ for which
$$
 E(\rho r)\le\tfrac12 E(r)+
          C\Lambda B_*^2 r+\min\{\Lambda/s,\ M^6 r^{1/2}\}.           \tag{12}
$$
We give the boundary detail. On $Q_r(t_0)$ use $\bar c,\bar b$ equal to the means. To use the equations in a full Euclidean ball of radius $r/4$ centered at $(t_0,0)$, extend past an endpoint if needed. In inward time from the endpoint denote the field at depth $t$ by $f(t)$. At exterior distance $t>0$ take the extension
$$
                         -3 f(t)+4 f(2t).
$$
Use this for $c$. The extension is continuous, reproduces constants and has controlled $L^2$ deviations from each fixed constant, using only $Q_r(t_0)$ for the ball in question. For the first equation use the same extension for $H^0$ and $3f(t)-8f(2t)$ for the other right side terms. For the second equation use the original $-3,4$ for the spatial and undifferentiated terms and $3f(t)-2f(2t)$ for $K^0$. These choices are obtained by differentiating in the reflected time. Both fluxes which are differentiated normally are continuous across the end. This proves (9) weakly across it, without a surface delta or any trace bound on the right side. The rule works at either end. The integrals of squares of the extended terms in the ball are bounded by fixed multiples of their originals on $Q_r(t_0)$.

Now the stacked constant-coefficient operator $(\partial_\tau,\mathcal D_z)$ has adjoint product $-\Delta_{\tau,z}$. Apply its adjoint to (9). Cut the right side fields off to the ball **before** differentiating, using zero extension outside for this potential construction. Convolution with the three-dimensional Newton kernel gives a correction whose root mean square in that ball is bounded by
$$
 C\left(\sum_\mu [\,\|H^\mu\|_{2,\mathrm{av}}+
                             \|K^\mu\|_{2,\mathrm{av}}\,]
             +r(\|Q\|_{2,\mathrm{av}}+\|Q'\|_{2,\mathrm{av}})\right), \tag{13}
$$
with norms on the original cylinder. In fact second derivatives of the Newton potential have bounded $L^2$ multipliers by Plancherel, and for one derivative the kernel on distances at most $r$ has $L^1$ norm $O(r)$. The difference of the extended $c$ and the correction is harmonic in the ball. For its oscillation on $Q_{\rho r}$ use the interior gradient estimate with the constant $\bar c$ subtracted. For the correction itself the cost on the small cylinder is at most $C\rho^{-3/2}$ times (13). These estimates first give
$$
 E(\rho r)\le C_1\rho E(r)+C_2\rho^{-3/2}\Lambda
 \left(D B_* E(r)+L(r)+ rB_*^2+\min\{h,Mr\}\right).
$$
All shape and volume ratios are numerical and $C_1$ is independent of the end losses. Choose $\rho$ so $C_1\rho\le1/4$, use (11), and absorb the extra $\Lambda D B_*$ coefficient for large $s$. This proves (12). Decreasing $\rho$ initially so the small cylinder lies in the half ball gives the same argument. The last minimum can use the first bound for all large scales and the second for all small scales.

## 6. Low frequencies and the final pointwise estimate

An initial estimate $E(1)\le C B_*$ is not small enough by itself to improve the pointwise bootstrap. We supply the missing means by the first equation of (5). Fix a small radius $r_0=\rho^N$ with $N$ a positive integer independent of $s$. Average $c$ in the angular variables against a fixed nonnegative smooth bump of integral one supported in $|z|<r_0$, rescaled from a unit bump. At each time this average has size at most
$$
       \Lambda\big(s^{-1}+h(1+D/r_0)+D B_*^2\big).                  \tag{14}
$$
Indeed use the first equation of (9), choosing $\bar c=0$ and the first bound of (10) without the trace term. For its flux use the pointwise bound $\Lambda(h+D B_*^2)$ on the time component but only $\Lambda h$ on the spatial components. The latter follows directly from (8) since $p=\partial_\tau$ has no spatial part. Integrate from zero to the required time. The time flux contributes its endpoint values, the spatial flux costs one angular derivative of the bump and the undifferentiated terms cost $\Lambda D B_*^2$. The initial average is at most $\Lambda/s$. This proves (14) for either ordering of the times. It is $o(B_*)$ for each fixed $N$.

The ordinary cylinder mean at $r_0$ is thus at most $o(B_*)+C E(r_0)$ by averaging (14) in the time interval and comparing the two spatial weights. The constant here is independent of $N$. Sum (12) over $r=\rho^j$ starting at $j=N$. The sum of the final minima is at most
$$
               (\Lambda/s)(1+\log M)+C M^{-1}
$$
by splitting at a sufficiently large fixed multiple of $1+\log M$ and summing the geometric tail. The $rB_*^2$ sum costs at most $\Lambda B_*^2$. Both are $o(B_*)$ by the choice of $\kappa,\beta_1,\xi$. Hence
$$
   E(\rho^N)\le C 2^{-N}B_*+o(B_*),\qquad
   \sum_{j\ge N} E(\rho^j)\le C 2^{-N}B_*+o(B_*).
$$
The change of means for successive cylinders is bounded by $C_\rho E(\rho^j)$ by the volume ratios, including at the time endpoints. Letting the radius go to zero, (14) and smoothness imply $\sup|c|\le C_\rho 2^{-N} B_*+o(B_*)$. Choose $N$ large enough first. By (5), $\sup |b|\le\Lambda/s+C D B_*^2=o(B_*)$. Thus $|C|\le B_*/2$ uniformly for large $s$. All estimates are independent of $D'$.

The metric comparison under the bootstrap excludes first loss of immersion while that bound holds. Smooth ray dependence and compactness of the parameter sphere then prove immersion and the improved bound through all of $[-8,D]$.

## 7. Excluding cuts and concluding

We specify how this estimate enters the global step. For a possible meeting of generators, one within affine length $s^\theta$ of its crossing in the $P$ normalization, OpticalShear.md §6 and WaveZone.md §7.1 give an upper bound $s^{3\theta}$ on the other length and $\Lambda s^{2\theta}$ on the initial distance between the labels on $S_R$. This uses only the known exterior and (1). In particular both parameters $\tau$ are in $[0,D]$. The argument moves the competing segment to the past along the normal into the known side with the same optical endpoints for comparison. It does not assume the second segment is short a priori.

For the remaining small-separation argument use OpticalShear.md §7 with the ambient bound (6) in place of its $\eta$. To spell out the smallness needed, put $d_*$ equal to the initial label distance plus the absolute parameter difference. Interpolate the two parameter values linearly along a constant-speed shortest arc between their labels. A meeting would give a loop of $G$ length at most $\Lambda d_*$ in a single comparison box by (7). A unit initial covector pairing with the sum of the initial arc velocity and the parameter change times $p$ by at least $d_*/\Lambda$ exists by the initial angular comparison and null orthogonality. Extend it with constant components in the ambient frame. Its pairing with the loop velocity has changed by at most
$$
                   \Lambda (D+s^{2\theta})B_*d_*
$$
using (6), (7) and the initial second forms. Here the differentiations up the rays use $\nabla_pY=\nabla_Y p$ and $\nabla_p p=B(p,p)p$. This error is $o(d_*/\Lambda)$ after fixing $\xi$ sufficiently small. But Stokes on the coordinate cone over the loop bounds the integral of the covector by $\Lambda B_* d_*^2$, again too small since $d_*\le\Lambda s^{3\theta}$. This includes arbitrarily close distinct labels. A second parameter on one label is impossible by temporality.

The last-point argument of OpticalShear.md §8 therefore continues each generator on the actual dependence boundary. It uses compact causal shadows to exclude a sequence of arrivals from outside the local immersed branch and the local graph property of an achronal boundary. The crossing sheet is fixed as $s$ varies and the initial affine conversion factors are uniformly bounded in both directions. This proves the asserted completeness and by contraposition (2).

The argument leaves two distinct possible obstructions if one tries to deduce unconditional weak cosmic censorship. One must produce the exterior observer estimates (1), and, if using (2), exclude the indicated persistent high-frequency growth with no comparable control in the interior. In particular the conclusion concerns the original spheres and all their generators. Long geodesic existence by itself would not have supplied this conclusion.
