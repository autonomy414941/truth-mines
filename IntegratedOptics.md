# Controlling the null generator test through superexponential curvature growth

**Paper theorem for audit.** We give an affine completeness theorem for the four-dimensional vacuum problem which allows nondecaying interior deformation, and also a version with collapsing interior lapse. The main local issue is to control the integral of squared shear on **each** incoming generator without having small pointwise shear. The key estimate uses both expressions for the screen curl of the second form. One is given by the observer field, the other by the connection of the moving screen. Their gradient terms are perpendicular after taking symbols in the two spatial variables. This gives a time-averaged estimate at high angular frequency. We use it in Raychaudhuri before summing scales.

The proof continues the geometric results of WaveZone.md, OpticalShear.md and TangentialShear.md. The energy estimate for a collapsing lapse is given separately in LapseEnergy.md. None of the assertions here require a condition on the fate of a geodesic once it has left the boundary under study.

## 1. Statement

Let $\Sigma$ be a smooth complete Cauchy surface diffeomorphic to $\mathbb R^3$ in its smooth maximal globally hyperbolic vacuum development. Assume in Cartesian end coordinates
$$
     g-I=O_8(|x|^{-\lambda}),\qquad
     k=O_7(|x|^{-1-\lambda}),\qquad \lambda>1/2 ,
$$
with an extra inverse power per indicated spatial derivative. Use a smooth Cauchy time $0\le t<\infty$ beginning on $\Sigma$, with normal transport of its labels $x$, and write
$$
  \mathbf g=-n^2 dt^2+g,\quad T=n^{-1}\partial_t,\quad
  G=\mathbf g+2T^\flat\otimes T^\flat,\quad F_j=|\nabla^j\mathbf{Rm}|_G
$$
using spacetime covariant derivatives. On the exterior $|x|\ge a(1+t)^\alpha$ suppose
$$
      b_0\le n\le b_0^{-1},\qquad |\nabla T|_G\le K/(1+t),
      \qquad a,b_0>0,\quad 0\le\alpha<1,\quad K<\infty .              \tag{1}
$$
Set $\mathcal A_s=\{s^{1-\sigma}\le |x|\le s^{1+\sigma}\}$ and $\mathcal D_s=\{s\le t\le s^{1+\sigma},\ x\in\mathcal A_s\}$.

**Theorem.** If the development fails the complete future null infinity condition of [Christodoulou, A26](https://www.math.tecnico.ulisboa.pt/~jnatar/nonarxivpapers/Christodoulou.pdf), then for every $\sigma>0$ and every integer $m\ge2$, for all sufficiently large $s$,
$$
   \sup_{\mathcal D_s} F_0>\exp(s^{1.001}),\qquad
   \|F_m(s)\|_{L^2(\mathcal A_s,g(s))}>\exp(s^{1.001}).                \tag{2}
$$
In particular either of the following additional global hypotheses implies completeness.

1. $n\le C$ and $|\nabla T|_G\le C$.
2. $|\nabla(nT)|_G\le C$.

The first case need not have a positive lower lapse bound. In the second case even $|\nabla T|_G$ in the interior can grow. For these sufficiency statements use the rank-two energy estimate of LapseEnergy.md, which gives an upper bound $\exp(C(1+s))$ for the norm with $\sigma=1/4$. The optical theorem itself has no interior hypothesis. It suffices to bound one quantity on an unbounded sequence for a single choice of $\sigma,m$.

The method gives a fixed large initial ball with complete outward boundary and larger initial balls whose **every** initially unit-energy inward generator crosses it and continues to generate the dependence boundary for uniformly divergent further affine lengths. The normalization on each larger rim is $T-N$ with $N$ its outward unit normal. This is stronger than long existence of the transverse geodesics, for which (1) already suffices by WaveZone.md §3. We do not claim existence of the required time functions for generic data, or sharpness of the constants. The exponent larger than one matters because energy iteration with nondecaying deformation permits exponential growth with an arbitrarily large fixed rate.

## 2. Inputs and bootstrap

Assume failure of one bound of (2) along an unbounded sequence. Use the exterior construction and box estimates listed in TangentialShear.md §3, with the following powers instead:
$$
 \begin{gathered}
 R=s^{1+2\xi},\quad \theta=10^{-5},\quad D=s^{4\theta},\quad
 M=\exp(s^{1.002}),\\
 B_*=s^{0.01},\qquad h=(1+K)/s,\qquad r_0=s^{-0.15}.
 \end{gathered}                                                       \tag{3}
$$
All powers are fixed rational numbers. As there, $\Lambda$ in upper bounds denotes a factor $C s^{C_*\xi}$ which can change between estimates, with exponent coefficient independent of $\xi$. Choose $\xi>0$ sufficiently small relative to $\theta$ and all strict gaps, before fixing the exterior. Products of finitely many such losses, outside iterations, are harmless. In particular we may take the accumulated loss smaller than $s^\theta$ in the estimates below.

The large ball of initial area radius $R$ has inward affine normals generating the actual boundary through their crossings at a sphere $S_R$ on a fixed outgoing sheet. Use the affine velocity $P$ of the crossing construction, comparable in normalization on the initial rim to $T-N$ by uniform constants. Near each crossing the boxes of OpticalShear.md §3 of radius comparable to $\sqrt{s}$ in $(t,c_{\rm cross},y_{\rm out})$ have uniform $G$ comparison. The last three coordinates are fixed on $T$ lines. There
$$
    |B|_G\le h,\qquad B(X,Y)=\mathbf g(\nabla_X T,Y),\qquad F_0\le M.
$$
Indeed WaveZone.md §§2–4 and OpticalShear.md §3 use no small upper bound on curvature for placement. In the slice alternative WaveZone.md §§5–6 costs at most a fixed power of $s$ times $1+\exp(s^{1.001})$, absorbed by $M$. The external input is [Shen, arXiv:2405.00735v2, Theorem 3.3](https://arxiv.org/abs/2405.00735v2) with initial and domain checks in IntegrableExterior.md §1.1. The frame result OpticalShear.md (4) gives an orthonormal frame starting with $T$ on a smaller box with
$$
                 |\nabla\text{frame}|_G
               \le C(s^{-1/2}+s^{-1}\log M)\le s^{0.003}.            \tag{4}
$$
The right side is allowed to grow.

Use $p=\partial_\tau=P/a_1=T+\nu$, $a_1=-\mathbf g(T,P)$, $\tau=0$ at the crossing, $|\nu|_g=1$. Individual existence holds for $-D\le\tau\le D$ with $a_1^{\pm1}\le\Lambda$ as in WaveZone.md §3. The negative interval is entirely on the known side. On the parametrized sheet write $C$ for the second form of $p$ on the screen perpendicular to $T,\nu$, $b=\operatorname{tr}C$, and $c$ for its two trace-free components as in TangentialShear.md §2. In particular $|C|^2=2|c|^2+b^2/2$. On the negative interval $|C|\le\Lambda/s$. At the initial cut the two null normals and their derivatives in unit angular directions have bounds $\Lambda$ and $\Lambda/s$ respectively, and the oscillation of $a_1 b$ on initial disks of radius $r\le1$ is at most $\Lambda s^{-1}r^{1/2}$, as in that note's §3.

Bootstrap immersion on $I=[-D,D']$ with $0\le D'\le D$, and
$$
      |C|\le B_*,\qquad
      \sup_{\text{labels}}\int_I |C|^2\,d\tau\le s^{-0.08}.            \tag{5}
$$
It is enough to improve both estimates by a fixed factor independently of $D'$. Cauchy–Schwarz gives $\int_I |C|\,d\tau\le (2D)^{1/2}s^{-0.04}$. Hence the cut metrics in the initial labels differ relatively from their initial values by at most $C\sqrt D s^{-0.04}$. Commuting a label variation $Y$ with $p$, we have
$$
       \nabla_p Y=\nabla_Y p,\qquad
       |Y|_G\le\Lambda,\qquad |\nabla_p Y|_G\le\Lambda (|C|+h)        \tag{6}
$$
for initially unit variations. Indeed the screen projection of $\nabla_Y p$ is $C$ on the screen projection of $Y$, and the coefficient of $p$ is $B(Y,p)$. Apply Gronwall with the integral just obtained. Also
$$
   \partial_\tau b=-|C|^2+f b,\qquad f=B(p,\nu)=B(p,p),\qquad
   \sup |b|\le C s^{-0.08}.                                          \tag{7}
$$
Here the last estimate already follows from (5) and the initial bound.

## 3. Local frames on the sheet and angular rigidity

For each initial center use an angular packet of radius a sufficiently large fixed multiple of $r_0$ in the initial metric. By (6) and the initial comparisons it lies in one box of (4) for all of $I$. Choose an oriented orthonormal screen frame $E_1,E_2$ throughout the packet. The derivatives of the frame in $p,E_A$ directions can be taken bounded by $C B_*$. Indeed at the central label, in the spatial components of (4), transport an orthonormal basis perpendicular to the unit vector $\nu$ by parallel transport on the ordinary unit sphere as $\tau$ varies. Its component derivative is bounded by $C(s^{0.003}+h)$ since $\nabla_p p=f p$. At a fixed time the component change of $\nu$ across the packet is at most $\Lambda B_* r_0=o(1)$ by (6). Project the central basis onto the screens in those same components and orthonormalize. The derivatives in the label directions are at most $\Lambda B_*$. For the derivative along the actual $E_A$, the dependence of the central basis on $\tau$ can cost $\Lambda s^{0.003}$ since $|E_A\tau|\le\Lambda$ by (6) and the cut comparison. This is $o(B_*)$. The other derivatives use (4) and $\nabla_{E_A}p$ directly. We keep the same frame at each center throughout the argument at that center. No small rotation over the entire time interval is assumed.

Use the coframe $\theta^0,\theta^A$ of TangentialShear.md §4. In label coordinates $y=(y_1,y_2)$ fixed along the rays write
$$
 \theta^0=d\tau+h_i\,dy_i,\qquad
 \theta^A=\pi^A_i\,dy_i,\qquad J=\det\pi>0,\qquad
 \gamma=\pi^t\pi .
$$
Here $\gamma$ is the cut metric. Take $y$ centered at the packet center by integrating the two initial screen forms radially as in that section. On every centered disk of radius $r\le 2r_0$, $\pi(0)=I_2+O(\Lambda r B_*)$. The same construction on slightly larger disks will be understood. Superscript $t$ denotes transpose. The coordinates have uniform metric comparison. In particular
$$
 \begin{split}
 |\gamma-I_2|+|J-1|&\le C s^{-0.039},\\
 |h_i|&\le\Lambda,\qquad
     |h_i-q_i|\le\Lambda(r B_*+D h)\quad(|y|\le r),\\
 |\partial_\tau \pi|+|d_y\pi|&\le\Lambda B_*,\qquad
 |\operatorname{div}_J p|+\sum_A|\operatorname{div}_J E_A|\le C B_* .
 \end{split}                                                         \tag{8}
$$
The constants $q_i$ are the values of $h_i$ at $(0,0)$. The initial oscillation follows by taking the other null normal as in TangentialShear.md §4. Along a ray $\partial_\tau h_i=B(Y_i,p)-B(p,Y_i)$ with $Y_i=\partial_{y_i}\mathcal F$ for the sheet map $\mathcal F$. The last line is by the differentiated coframe and the volume contractions as there. Here $d_y\pi$ takes an exterior derivative of each row, **not** all first derivatives. Also $\partial_\tau J=bJ$ and
$$
   E_A=(\pi^{-1})^i_A(\partial_{y_i}-h_i\partial_\tau).
$$

For each time let $z_\tau(y)$ be the two radial line primitives of $\pi$ from the center. On $|y|\le r\le2r_0$,
$$
 |d_y z_\tau-\pi|\le\Lambda r B_*,
       \qquad |\partial_\tau z_\tau(y)|\le\Lambda B_*|y| .             \tag{9}
$$
These follow from the homotopy formula and (8). Both $d_y z_\tau$ and its inverse are uniformly bounded. In particular on a fixed smaller fraction of the packet it is a coordinate system with $|z_\tau(y)|\asymp |y|$. Indeed lift radial segments in the image about zero to get an inverse branch. By first exit a fixed smaller ball about zero in labels is in this branch. All constants are independent of time.

We record two consequences of [Friesecke–James–Müller, geometric rigidity, Theorem 3.1](https://doi.org/10.1002/cpa.10048). For a spatial disk let $[\,\cdot\,]_r$ denote root mean square deviation from its mean in $dy$ at fixed $\tau$. On that disk,
$$
 \inf_{O\in SO(2)}\|\pi-O\|_{2,\mathrm{av}}\le C s^{-0.039},
 \qquad [\pi]_{r/2}\le C[\gamma]_r+\Lambda r B_* .                    \tag{10}
$$
The first follows by applying the theorem on a ball to $z_\tau$ using (8), (9). For the second let $A$ be the positive square root of the average of $\gamma$ on the ball of radius $r$. Apply the theorem to $z_\tau(A^{-1}x)$ on the Euclidean ball of radius $3r/4$. It contains $A B_{r/2}$ and is contained in $A B_r$ for large $s$. The distance of its differential to $SO(2)$ is at most $C|\gamma-A^2|+\Lambda r B_*$ by polar decomposition, with all singular values uniformly controlled. Return to $y$ and restrict to the half ball. Only the disk version of geometric rigidity and its scale invariance are used.

## 4. Three-variable oscillation estimates with rotating frames

Use the cylinders $Q_r(\tau_0)=\{|y|<r,|\tau-\tau_0|<r,\tau\in I\}$ in these labels. For $0<r\le r_0$ let $E(r)$ be the supremum of the root mean square deviation of $c$ from its mean on all such cylinders of radii at most $r$, over all initial centers and all $\tau_0\in I$. Use $L(r)$ for the same quantity with $b$. Measure is $d\tau\,dy$. The trace-free components always use the packet frame from §3.

First
$$
 L(r)\le s^{-0.035} E(r)+ C B_*^2 r+
          \min\{s^{-0.998}, M^4 r^{1/2}\}.                            \tag{11}
$$
Use $\partial_\tau(a_1 b)=-a_1|C|^2$ as in TangentialShear.md (11). The variation bounds for $a_1$ on a disk are $\Lambda(1+D)h$ and $\Lambda(1+D)(1+M)r$, respectively, the latter by commuting $\nabla_p$ through $\nabla_Y$ on $P$ as in OpticalShear.md (12) and using (6). For a disk of radius $l\le r$, write $\bar C(\tau)$ for its spatial mean. The normalized $L^2(dy)$ norm of
$$
              \int_I \big|\,|C|^2-|\bar C|^2\,\big|\,d\tau
$$
is at most $C s^{-0.04}\sqrt{D}\,(E(r)+L(r))$. Indeed apply Cauchy–Schwarz in time on each label, using (5) and Jensen for $\bar C$, then integrate in labels. Cover $I$ by intervals of radius $l$ with bounded overlap and use the space-time means on the corresponding cylinders to bound the integrated spatial variance. This works also for partial intervals inside $I$. The weight variations in the affine equation multiply a time integral bounded by (5) or the small initial trace. The initial trace estimate in §2 and $|\partial_\tau b|\le C B_*^2$ to go from a time center to the whole cylinder complete the estimate, absorbing the small multiple of $L(r)$. In particular we did not multiply $E$ by $D B_*$.

For some sufficiently small fixed $\rho>0$ we have
$$
 E(\rho r)\le \rho^{3/4} E(r)+\Lambda r B_*^2+
                       \min\{s^{-0.996}, M^6 r^{1/2}\}.               \tag{12}
$$
Here the approximate coordinates for the constant-coefficient argument need a modification. We include the details.

On $Q_r(\tau_0)$ choose a single rotation $O$ by (10) at time $\tau_0$. By (8), $\pi$ has root mean square distance at most $C s^{-0.039}$ from $O$ throughout this cylinder, since $\Lambda r_0 B_*\ll s^{-0.039}$. Its fourth-power mean to the one-fourth power is within $C s^{-0.0195}$ of this rotation in the sense of the $L^4$ distance, by boundedness. Rotate the **label axes** by this constant $O$. The coefficient errors in replacing $Jp,J E_A$ by $\partial_\tau,\partial_{y_A}-q'_A\partial_\tau$ have normalized $L^4$ norm at most $s^{-0.018}$ including (8), for constants $|q'_A|\le\Lambda$. This estimate does not assert uniform closeness of the matrix to a rotation.

On $Q_{c_0 r}(\tau_0)$ for a sufficiently small fixed $c_0>0$,
$$
 \|c-\bar c\|_{4,\mathrm{av}}\le C E(r)+\Lambda r B_*^2,               \tag{13}
$$
where $\bar c$ is the mean on $Q_r$. To see this use the John–Nirenberg inequality on a rectangular box about the smaller cylinder, truncated at time endpoints and with comparable side lengths. Every subbox in its dyadic subdivision is contained in a cylinder centered in its own initial chart, of comparable volume and radius at most $r$ by the uniform label comparisons and small choice of $c_0$. Indeed both label charts compare the same initial metric, and both have fixed margins in units of $r_0$. The screen frame change between packets has derivatives at most $\Lambda B_*$ in the parameter directions by (6), (8) and the frame construction. Its change on the subbox therefore adds at most $\Lambda r B_*^2$ to the oscillation of the components. One can use label paths in the subbox, with a margin in the second chart by the same distance comparison. The ordinary mean deviation is bounded by the root mean square deviation, and the means of the full cylinder and the chosen box differ by at most $C E(r)$ by the volume ratio. This proves (13). Equivalently apply the dyadic John–Nirenberg inequality on a unit cube by affine rescaling of that box.

Now use the distributional system (9) of TangentialShear.md on the smaller cylinder. Its derivation there applies with the constant coefficients just chosen. For clarity, weight the first two equations of (5) there by $J$ and write
$$
    J X u=\partial_\mu(J X^\mu(u-u_0))
                      -J(\operatorname{div}_J X)(u-u_0)
$$
for $X=p,E_A$ and a constant $u_0$. Subtract the means of $c,b$ first. For the curvature terms use the two tangential identities in TangentialShear.md (4), or use $F_0\le M$ directly. Move the constant multiple of $\partial_\tau c$ in the spatial equation to the right by the first equation. The scalar and vector fields on the right of the resulting system have the following bounds in normalized $L^2$:
$$
 \begin{array}{ll}
 \text{under a divergence} &
     s^{-0.016}E(r)+\Lambda(L(r)+h+rB_*^2),\\
 \text{without a derivative} & \Lambda B_*^2 .
 \end{array}                                                         \tag{14}
$$
In the alternative bound remove $h$ and add $\Lambda M$ on the second line. The first coefficient follows by multiplying the fourth-power errors with (13) and Hölder. Terms involving $b$ use only bounded coefficients up to $\Lambda$. There are no derivatives of the coefficient errors to estimate.

The principal operator on $c$ is $(\partial_\tau,\mathcal D_y)$ with $\mathcal D_y(u,v)=(\partial_{y_1}v-\partial_{y_2}u,-\partial_{y_1}u-\partial_{y_2}v)$. Its adjoint product is $-\Delta_{\tau,y}$. Apply the reflection and Newton potential argument of TangentialShear.md §5. In particular, to reach a full ball at the ends, reflect the unknown using $-3,4$ at depths one and two times the distance. The time flux of the first equation is reflected with $-3,4$, that of the second with $3,-2$, so no delta appears. On the full ball the potential correction in normalized $L^2$ costs a constant times line one of (14) plus $r$ times line two. The harmonic remainder gives, for $\rho$ small enough, an oscillation bound
$$
 C_1\rho E(r)+C_\rho
 \left(s^{-0.016}E(r)+\Lambda(L(r)+rB_*^2+\min\{h,Mr\})\right).
$$
All constants outside $\Lambda$ in the harmonic estimate are numerical, including the fixed cylinder shrinkage. Choose $C_1\rho\le\rho^{3/4}/2$, then use (11) and take $s$ large. This proves (12) also on truncated time intervals.

Here are consequences to be used below. In the following mixed norm the bracket $[C]_r$ is spatial, including the trace.
$$
 \begin{aligned}
 &E(r)+L(r)\le C B_*(r/r_0)^{3/4}+s^{-0.99},\\
 &\|[C]_r\|_{L^2(I)}+\sup_I[b]_r\le s^{-0.23}
                                   &&(r\le s^{-1/2}),\\
 &\|[C]_r\|_{L^2(I)}+\sup_I[b]_r\le s^{-0.98}
                                   &&(r\le s^{-2}),\\
 &\sup |C|\le B_*/4,\qquad
   \sum_{k\ge0}\sup_I [b]_{2^{-k} l}\le M^{-1}
                                   &&(0<l\le M^{-40}).                \tag{15}
 \end{aligned}
$$
Indeed iterate (12) geometrically from $r_0$. The term $\Lambda r_0 B_*^2=o(B_*)$ has faster decay than the homogeneous recurrence when multiplied by $r/r_0$. Use monotonicity between scales. Time covering as above costs at most $C\sqrt D$ for the mixed norm. For the trace on a single time disk use (7) to add $C B_*^2r$. For the summable tail start again at $M^{-20}$ with the bound $C B_*$ and use $M^6 r^{1/2}$ in (12). At and below $M^{-40}$ the geometric sums are smaller than $M^{-1}$ also for the trace by (11). Finally sum the differences of space-time cylinder means for $c$ from $r_1=s^{-1/2}$ down to this tail as in TangentialShear.md §6. The oscillation cost is at most $C s^{-0.23}+C s^{-0.99}\log M$ if one uses the relaxed first bound. For the pointwise bootstrap **retain the sharper constant source $s^{-0.996}$ in (12)**. This gives instead
$$
                C s^{-0.23}+C s^{-0.996}\log M=o(B_*).
$$
The same sharp constant is valid for the scale-independent part of $L$ in (11). The starting cylinder mean is controlled in §5 below, completing the indicated pointwise assertion. No use of that improvement is made before §5.

## 5. A coarse angular average and a finer rotation estimate

Fix a smooth nonnegative bump of integral one supported in the unit label disk. Write $\chi_l(y)=l^{-2}\chi(y/l)$. For $r_1=s^{-1/2}$ we have
$$
    \sup_I\left|\int J\chi_{r_1}c\,dy\right|\le s^{-0.20},\qquad
    \sup_I\left|\int \chi_{r_1} b\,dy\right|\le s^{-0.14}.             \tag{16}
$$
To prove the first use the screen Riccati equation before discarding its lower terms. In the two trace-free components it has the form
$$
         \partial_\tau (J c)= J\big(\mathcal R+ f c+ S c\big)
$$
where $\mathcal R$ is the pair of tidal components in (4) of TangentialShear.md, and $S$ is a skew two by two matrix of norm $\le C B_*$. Indeed in a screen-parallel frame the second form satisfies $\partial_\tau C=\mathbf R_{p\,\cdot\,p\,\cdot}+f C-C^2$. The trace-free part of $C^2$ is $b$ times the trace-free part of $C$, canceled by $\partial_\tau J=bJ$. A rotating screen adds a skew action on the trace-free components.

By (4) there and (8) here, $J\mathcal R=\partial_\mu H^\mu+Q$ with $|H^\mu|\le\Lambda h$, $|Q|\le\Lambda B_*h$. Let $m=\int J\chi_{r_1} c$ and subtract $\int\chi_{r_1} H^0$ from $m$ in differentiating. The spatial divergences now cost at most $\Lambda h/r_1$. Use the mean of $S$ in measure $J\chi_{r_1}$, divided by the mass of this weight, to multiply the corrected mean. It is skew and costs nothing in the differential inequality for its norm. The remaining rotation error is at most $C B_*[c]_{r_1}+\Lambda B_* h$, by bounded weight ratios for the upper bound and $\int J\chi_{r_1}\asymp1$. This subtraction of a skew mean is important over a long interval. Integrating in either direction from zero, we obtain
$$
    \sup |m|\le\Lambda\big(s^{-1}+D h/r_1+D B_*h+
                                  \sqrt D B_* \|[c]_{r_1}\|_{L^2(I)}\big),
$$
which gives the first estimate using the second line of (15). The first estimate and (15) also bound the space-time mean of $c$ at $r_1$ by $o(B_*)$ as required there. Indeed compare the ordinary spatial mean to the weighted mean divided by its mass and average over the cylinder, using the space-time oscillation estimate at $r_1$ for the comparison.

Using the first estimate of (16) and (15) again,
$$
           \int_I \fint_{|y|<r_1} |c|^2\,dy\,d\tau
             \le C(D s^{-0.40}+s^{-0.46}).
$$
The trace squared in this same integral costs at most $C D s^{-0.16}$ by (7). Integrate (7) with the bump weight from zero. This proves the second estimate of (16), including the negative interval. The same bound with $s^{-0.14}$ relaxed to $s^{-0.13}$ holds for the mean against $\chi_l$ for every $s^{-1000}\le l\le s^{-1/2}$. In fact telescope on disks with ratio at most two using the uniform trace oscillation in (15) at cost $C(1+\log s)s^{-0.23}$.

For still smaller scales we shall need the following improvement of (10):
$$
                \sup_I[\pi]_r\le s^{-0.96},\qquad 0<r\le s^{-3}.       \tag{17}
$$
The metric obeys $\partial_\tau \gamma=2\pi^t C\pi$. For $r\le s^{-2}$, subtract the analogous product of the three spatial means when estimating the right side on the disk. The term with $C$ minus its mean costs $C\sqrt D s^{-0.98}$ after integration in time by (15) and boundedness of $\pi$. Each remaining error contains the mean of $C$ multiplying $[\pi]_r$, and the time integral of its absolute value is bounded by $C\sqrt D s^{-0.04}$ by (5) and Jensen. Consequently $P(r)=\sup_{\tau\in I}[\pi]_r$ obeys
$$
     P(r/2)\le \Lambda r B_* + C\sqrt D(s^{-0.98}+s^{-0.04}P(r))
$$
by the initial estimate on $\pi$ and (10). Iterate this fixed relation from a larger radius between $s^{-2}/2$ and $s^{-2}$ down to $r$. The initial remainder is at most a fixed constant times $(C\sqrt D s^{-0.04})^j$ after $j$ steps. For $r\le s^{-3}$ this proves (17).

Put $A_l(\tau)=\fint_{|y|<l}\pi(\tau,y)\,dy$. For $l\le s^{-3}$ these matrices have bounded norm and inverse by (10), and $|\partial_\tau A_l|\le\Lambda B_*$. For $l\le L\le s^{-3}$, $L/l\le C s^5$,
$$
 \begin{split}
 \|\pi-A_l\|_{2,\mathrm{av};L}
  +L^{-1}\|z_\tau(y)-A_l y\|_{2,\mathrm{av};L}
       +\|J-\det A_l\|_{2,\mathrm{av};L}\le s^{-0.95}.                \tag{18}
 \end{split}
$$
Here use the disk of radius $L$ and a uniform bound in time. For $\pi$ telescope (17), and for $J$ use the determinant. For $z_\tau$ first subtract its linear part $A_L y$. By (9), (17) and Poincaré the deviation of the remainder from its mean has normalized $L^2$ norm at most $C L s^{-0.96}$. To control that mean telescope the means of the same remainder on the disks $2^{-k} L$. At each step the bound is $C(1+k)2^{-k} L s^{-0.96}$ by the estimates for the differential with $A_L$ subtracted. The limiting value at the center is zero. Finally replace $A_L$ by $A_l$. This proves (18), with the slack absorbing the fixed logarithms.

## 6. Two representations of the spatial curl

The next cancellation is the principal reason an exponent larger than one is possible. Define the scalar connection one-form
$$
             \omega(X)=\mathbf g(\nabla_X E_1,E_2)
$$
on the parametrized null sheet, and let $\mathcal J$ be rotation by a right angle on pairs, $\mathcal J(a,b)=(-b,a)$. In the following formulas errors have size $O(B_*^2)$, $E$ applied to a scalar means $(E_1,E_2)$ applied to it, and $G_1=(B(E_1,\nu),B(E_2,\nu))$. Put $U_j=E_1 C_{2j}-E_2 C_{1j}$. Then
$$
 \begin{split}
 U&=\partial_\tau(\omega(E_1),\omega(E_2))-E(\omega(p))+O(B_*^2),\\
 U&=\mathcal J(\partial_\tau G_1-E f)+O(B_*^2).                       \tag{19}
 \end{split}
$$
The first identity follows by taking $d\omega(p,E_j)$, using $\mathbf R_{p j12}=\mathbf R_{12p j}$ and Codazzi. The bracket term and the products of frame derivatives are bounded by (8) and §3. The second is the Codazzi identity and the vacuum calculation of TangentialShear.md (4). In particular $|f|+|G_1|\le C h$ and $|\omega(p)|+|\omega(E_A)|\le C B_*$.

We state the weak consequence with explicit scales. For $0<l\le s^{-12}$ let $\psi$ be smooth of support in the unit disk with integral zero and $\|\psi\|_{C^{1,1/2}}\le1$, and put $\psi_l=l^{-2}\psi(y/l)$. Let $\mathcal B(l)$ be the supremum of $|\int b \psi_{l'}\,dy|$ over all initial centers, times, such tests and $0<l'\le l$. For a fixed time interval $I'\subset I$ and a smooth scalar $w$ on that interval suppose
$$
       |w|\le C B_*,\qquad \int_{I'}|w|\le s^{-0.035},
       \qquad |w'|\le C B_* /(l s^5).                               \tag{20}
$$
Constants in pointwise hypotheses here can be any fixed constants. For each component $c_i$ we have
$$
 \begin{aligned}
  \left|\int_{I'} w\int c_i\psi_l\,dy\,d\tau\right|
       &\le s^{-1.88}+s^{-0.03}\mathcal B(s^5 l),\\
  \left|\int_{I'} w\int f\psi_l\,dy\,d\tau\right|
       &\le s^{-1.88}.                                               \tag{21}
 \end{aligned}
$$
We prove this first for tests consisting of second derivatives of potentials and then reduce to those tests.

### 6.1. Testing (19)

In each test below write $A=A_l(\tau)$. Let $L=2^j l$ for $0\le j\le j_*$, with $j_*$ the largest integer for which $2^j\le s^4$. Consider a smooth potential $\phi=\phi(\tau,z)$ supported in $|z|\le C L$ with
$$
 \begin{aligned}
 \|\partial_z^a\phi\|_\infty&\le C 2^{-j}L^{-a}\quad(0\le a\le3),
      &[\partial_z^3\phi]_{C^{0,1/2}}&\le C2^{-j}L^{-7/2},\\
 \|\partial_\tau\partial_z\phi\|_\infty
                &\le\Lambda 2^{-j}B_* L^{-1}.
 \end{aligned}                                                       \tag{22}
$$
The Hölder seminorm is in $z$. Denote either $\nabla_z\phi$ or $\mathcal J\nabla_z\phi$ by $V$. Test (19) and its definition of $U$ against $w(\tau)V(\tau,z_\tau(y))$ using volume $J\,d\tau\,dy$ over $I'$. We restrict to the inverse patch from (9). The test is supported on $|y|\le C' L$ and vanishes well inside a fixed smaller packet, with no lateral term. Temporal boundary terms are retained.

Here are the integration details. For $X=E_i$ the leading part of $X V(\tau,z_\tau(y))$ is $\partial_{z_i}V$. Indeed the fixed-time spatial differential in (9) introduces an error $\Lambda 2^{-j} B_*/L$ in this derivative, since the coefficient error is $\Lambda L B_*$. The time component of $X$ costs the same by (8), (9), (22). Also $|p V|\le\Lambda 2^{-j} B_*/L$. Integration by parts with $J$ has divergence errors bounded by (8). If the field differentiated in (19) has norm $\le C B_*$, the cost of all these errors, the derivatives of $w$, the $O(B_*^2)$ terms and both endpoint terms together is at most
$$
   \Lambda 2^{-j} L
       \left(B_*^2\int_{I'}|w|+ B_*\int_{I'}|w'|
                                   + B_*\sup |w|\right).            \tag{23}
$$
This also bounds the entire contribution from $\partial_\tau$ derivatives on the right of (19), by integration by parts in $\tau$. The endpoint estimate uses $|E_i\tau|\le\Lambda$. Sum (23) over $j$. By $2^{-j} L=l$, (20), $l\le s^{-12}$, and $|I|\le 2D$, the cost is smaller than $s^{-4}$ for large $s$.

The leading angular derivatives in this computation act on $V$ as ordinary Euclidean derivatives in $z$. For $V=\mathcal J\nabla_z\phi$ the term with $\omega(p)$ in the first representation of (19) vanishes at this order. For $V=\nabla_z\phi$ the term with $f$ in the second representation vanishes. Thus, with
$$
  U=\mathcal D_E c+\tfrac12\mathcal J E b
$$
where $\mathcal D_E$ is $\mathcal D_y$ with $E_i$ in place of $\partial_{y_i}$, the remaining principal terms are the pairings of $c$ with $\mathcal D_z^* V$ and $b$ with $-\tfrac12\operatorname{div}_z(\mathcal J^t V)$. Their sum is bounded by (23) up to an absolute constant. Subtracting the two representations in (19) with $V=\mathcal J\nabla_z\phi$ also controls the pairing of $f$ with $\Delta_z\phi$ alone, to that error. Importantly the cancellation of the $\omega(p)$ term is done **in the moving coordinates** before approximating the coefficients of the remaining tests. We have no small oscillation bound for $\omega(p)$.

For any of the resulting second derivative tests $H(\tau,z)$ we may replace
$$
    \int u(\tau,y) H(\tau,z_\tau(y)) J\,dy
        \quad\text{by}\quad
    \int u(\tau,y) H(\tau,A y)\det A\,dy                              \tag{24}
$$
for $u=c_i,b,f$, at a total cost after time integration with $w$ and summation at most $s^{-1.90}$. To check this take the disk of radius $C' L$ containing both supports. The difference of the two weights in normalized $L^2$ is bounded by $C2^{-j}L^{-2}s^{-0.95}$ by (18), (22) and the derivative bound on $H$. The contribution of the spatial fluctuation of $u$ in that disk thus costs at most
$$
           C 2^{-j}s^{-0.95} B_*\sqrt{2D}\,s^{-0.98}
$$
by (15), or simply by $|f|\le C h$. For the spatial mean, the new weight has integral zero. The old weight also does if one replaces $J$ by $\det d_y z_\tau$ by change of variables. Their difference is at most $\Lambda L B_*$ by (9). Thus the mean contribution is at most $\Lambda 2^{-j} L B_*^2\int |w|$. This proves the stated error. Merely using an absolute estimate on $u$ for the first comparison would lose a required power.

After replacement, every trace test in (24) is a constant times $2^{-j}$ times an admissible mean-zero test at radius $C' L\le s^5 l$, by (22), compact support and bounded $A,A^{-1}$. Its pairing with $b$ after time integration is bounded by $C 2^{-j}s^{-0.035}\mathcal B(s^5 l)$. This works for time-dependent tests because $\mathcal B$ takes a supremum at each individual time.

### 6.2. Generating the desired angular tests

For each $\tau$ set
$$
    Q(z)=(\det A)^{-1}\psi_l(A^{-1}z).
$$
The potential $\Delta_z^{-1}Q$ supplies the required $f$ test. For $c_i$ one must account for the fact that $\mathcal D_z$ applied to a scalar times one coordinate vector is generally neither a gradient nor a rotated gradient. Use the Euclidean vector test
$$
   V=-\mathcal D_z\big(e_i\Delta_z^{-1}Q\big),\qquad
                       \mathcal D_z^*V=e_i Q .
$$
It is a sum $\nabla\phi_1+\mathcal J\nabla\phi_2$ with
$$
 \phi_1=-\operatorname{div}\mathcal D_z(e_i\Delta_z^{-2}Q),\qquad
 \phi_2=-\operatorname{div}\big(\mathcal J^t\mathcal D_z
                                  (e_i\Delta_z^{-2}Q)\big).
$$
Indeed $\nabla\operatorname{div}+\mathcal J\nabla\operatorname{div}\mathcal J^t=\Delta$ on plane vectors. Take the fundamental solution $(2\pi)^{-1}\log |z|$ for $\Delta$ and $(8\pi)^{-1}|z|^2\log |z|$ for $\Delta^2$. The Laplacian of the latter differs from the former by a constant, removed by mean zero.

All three scalar potentials decompose by a smooth dyadic partition into pieces satisfying (22), including the core piece at $j=0$. For detail, in units $l=1$ the kernels used on $Q$ are logarithms plus smooth degree-zero functions off the origin. On bounded sets the potentials have uniform $C^{3,1/2}$ bounds by the interior Schauder estimates for $\Delta$ and for $\Delta^2$ applied before its two differentiations (or twice for $\Delta$). The undifferentiated convolutions on fixed larger disks are bounded by local integrability. The bounds apply uniformly to the indicated class of tests. The derivative with respect to the entries of $A$ needs only one subsequent spatial derivative of these kernels, bounded by $C/|z|$, since the differentiated input is bounded with compact support. This gives the last estimate in (22) using $|\partial_\tau A|\le\Lambda B_*$. At large distances use the zero mean of the input, also after parameter differentiation, to subtract the kernel at the center. The spatial derivatives of order $a$ of the potentials are then bounded by $C_a |z|^{-1-a}$ away from the support, with the same bounds after parameter differentiation. Restoring scale $l$ adds no logarithmic constant by mean zero. Multiplication by the smooth cutoffs yields (22) with $L=2^j l$. In this decomposition cut the **scalar potentials after** taking the displayed second derivatives of the biharmonic potential.

The omitted pieces $j>j_*$ of the second derivative tests have total spatial $L^1$ norm at most $C s^{-4}$. In pairing them one may extend the measured components by zero outside the packet. This also justifies summing the flat identities for $Q$ on the entire plane after (24). For the retained pieces the errors (23), (24) are summable and the trace cost is at most $C s^{-0.035}\mathcal B(s^5 l)$. Since $Q(Ay)\det A=\psi_l(y)$, these facts prove (21).

## 7. The trace on each individual ray

We prove that $\mathcal B(s^{-999})\le s^{-1.8}$. Let $l\le s^{-12}$ and test (7) with $\psi_l$ from the previous section, integrating from zero to an arbitrary time, reversing orientation if necessary. The initial test costs at most $\Lambda s^{-1} l^{1/2}$ by the initial affine trace estimate and initial derivative of $a_1$.

In the quadratic products use the spatial means $m_u(\tau)=\fint_{|y|<l}u(\tau,y)\,dy$ for $u=c_i,b,f$. The products of two means vanish against the test. The products of two fluctuations cost at most $C s^{-1.96}$ after time integration by (15), using $\|[f]_l\|_{L^2(I)}\le C h\sqrt{2D}$ as well. For a linear term involving $\int b\psi_l$ the coefficient is a fixed multiple of $m_b$ or $m_f$, of $L^1(I)$ norm at most $C D(s^{-0.08}+h)$. For $\int f\psi_l$ the coefficient $m_b$ satisfies (20) by (7), so (21) applies.

For the remaining linear term in each $\int c_i\psi_l$, we justify replacing the coefficient $m_{c_i}$ by a smooth temporal average $w$ at length $\lambda=l s^5$. Use an even reflection at either time end, then an ordinary smooth compactly supported averaging kernel of this length. Its value and derivative have the first and last bounds of (20), and its integral obeys the middle one by (5) and Cauchy–Schwarz. Furthermore
$$
                 \|w-m_{c_i}\|_{L^2(I)}\le s^{-0.97}.                 \tag{25}
$$
To see this first enlarge the spatial disk in its mean from radius $l$ to $\lambda$ by successive doublings and possibly a shorter last ratio. The difference has $L^2(I)$ norm at most $C(1+\log s)s^{-0.98}$ by (15), since $\lambda\le s^{-7}$. The same estimate applies after temporal smoothing by Young's inequality with reflection. The mean on the enlarged disk changes by at most $C\sqrt D E(4\lambda)$ in $L^2(I)$ on smoothing. Indeed cover by intervals of length comparable to $\lambda$ and compare both means with the constant space-time mean on the cylinder of radius $4\lambda$ at each time center. The enlarged cylinders have bounded time overlap and the reflected portions have bounded multiplicity. This proves (25). The resulting error paired with the mean-zero spatial test of $c_i$ costs at most $C s^{-0.97}s^{-0.98}$ by (15). We can now use (21) for the smoothed coefficient.

Collecting terms and taking suprema through $l$ gives
$$
           \mathcal B(l)\le s^{-1.85}+s^{-0.025}\mathcal B(s^5 l)
                   \qquad(0<l\le s^{-12}).                           \tag{26}
$$
Constants have been absorbed using the strict exponent gaps. Apply (26) one hundred times starting at $s^{-999}$ and use $\sup|b|\le C s^{-0.08}$ for the final term. This proves the assertion. In particular no estimate over larger test radii was taken as small to start this iteration.

Starting with the bound on the $\chi_l$ average from (16) at $l=s^{-999}$, telescope down to the center on every time cut. Consecutive bump differences are constant multiples of the test family in (21). Down to the first radius at most $M^{-40}$ there are at most $C(1+\log M)$ steps. The remaining tail costs at most $C M^{-1}$ by (15). Hence
$$
         \sup |b|\le s^{-0.13}+C(1+\log M)s^{-1.8}+C M^{-1}
                        \le s^{-0.12}.
$$
Finally, integrating (7) on **one** label at a time gives
$$
          \int_I |C|^2\,d\tau
              \le 2\sup |b|+ C D h \sup |b|<\tfrac12 s^{-0.08}.
$$
This and §5 improve both estimates of (5). Metric comparison there excludes loss of immersion with those bounds, so continuity, compactness of the label sphere and smooth dependence of the already existing rays prove (5) up to $D'=D$.

## 8. An inverse projection argument for distinct generators

A small integral on each ray controls focal points but does not by itself preclude an earlier cut. We use both the full parameter interval, including the known past strip, and the projection onto spatial labels **along the timelike normal**.

Suppose some point reached within affine parameter $s^\theta$ from its crossing in the $P$ normalization admits a second generating label. The comparison of WaveZone.md §7.1 as restated in OpticalShear.md §6 uses only (1) and the known exterior. Both crossings have occurred, the other length is at most $s^{3\theta}$, and the initial label distance in $S_R$ is at most $\Lambda s^{2\theta}$. Both $\tau$ values therefore have absolute value at most $\Lambda s^{3\theta}$. A single box of §2 contains the whole packet of initial radius comparable to $D$ about the first label for $-D\le\tau\le D$, by the initial label comparison, (6) and the box margin. Here use the original uniform initial charts at $S_R$ on disks of radius comparable to $R$, not the small charts of §3. Packet displacements are at most $\Lambda D$.

Let $\Psi$ be the projection of the sheet map to the three spatial coordinates in the box. Its differential has norm and inverse norm at most $\Lambda$ in ordinary parameter coordinates. Indeed the full differential sends a pair $(a,Z)$ to $a p+Y_Z$. Its Lorentz square is $\gamma(Z,Z)$, bounded below by a constant times $|Z|^2$ by (5). The $G$ upper bound for $Y_Z$ is $\Lambda |Z|$, and $|p|_G=\sqrt2$, giving also the inverse bound for $a$. Every vector in the tangent space of the immersed sheet has nonnegative Lorentz square. Thus projecting it along $T$ to $T^\perp$ retains at least $1/\sqrt2$ of its $G$ norm. These spatial components are precisely the differential of the coordinate projection, since the box labels are constant on $T$ lines and the metric is block diagonal. The uniform box comparison gives the claim. No control of the accumulated rotation of an ambient frame along the generators is required.

Take a parameter ball of radius a small fixed multiple of $D$ centered at the first parameter point, inside this domain with a margin. Its image by $\Psi$ admits a single inverse branch on a Euclidean ball about the projected point of radius at least $D/\Lambda$, after adjusting the loss. To obtain it lift radial segments by the inverse differential using the norm bound and the margin. A smooth inverse follows by smooth dependence and the identity after projection. Any straight parameter path starting at the center whose projected path stays in that ball must agree with this inverse along its image, by uniqueness of lifts for a local diffeomorphism. The straight segment joining the two proposed parameters has length at most $\Lambda s^{3\theta}$, and the projection has length at most another such bound, which is $o(D/\Lambda)$ by the choice of $\xi$. Their endpoints cannot have the same projection unless their parameters agree. This excludes all distinct generating arrivals, including arbitrarily close pairs.

As in OpticalShear.md §8 the achronal dependence boundary is locally a graph and its points are reached by orthogonal null generators from the rim of the larger ball. Compact causal shadows and smooth geodesic dependence imply at any proposed last point in this range that no nearby boundary points can be reached from outside the local immersed branch. Otherwise one obtains a second limiting generating label, or the same parameter point contrary to local invertibility. The local graphs therefore agree and there is no such last point. The entire claimed length is on the boundary. Returning to the unit initial normalization and using $s^\theta\to\infty$ proves the theorem.

## 9. Scope and tests

* The hypotheses about $T$ in (1) are on the exterior only. The interior bound enters only one way of ensuring that (2) cannot hold. The result addresses the all-generator version of the external problem. See also [Shlapentokh-Rothman, Definition 1.2](https://doi.org/10.5802/crmeca.284) for a transverse test, [Klainerman–Rodnianski, math/0603010, Theorems 2.7–2.9](https://arxiv.org/abs/math/0603010) for vertex cones, and [Li–Zhu, arXiv:1406.0048](https://arxiv.org/abs/1406.0048) for characteristic extension. Applying a finite curvature flux radius theorem without control on its parameter does not give the present estimates.
* Dropping the time integral from the shear argument would lose the result. A bounded connection source at each angular scale permits accumulation of order $s^{-1}\log M$ in a pointwise estimate, which need not go to zero for (3). In contrast, (26) gives a cost smaller than $s^{-1.8}$ per scale for the trace. The two-dimensional rigidity estimate and the use of $d\omega$ in (19) are needed in that step.
* A family of inward normals of a round sphere in Minkowski space meets at its center even though every individual geodesic continues. The use in §8 of a uniformly invertible projection on a **larger** parameter ball would fail at the center because the angular differential degenerates. Local invertibility at a proposed meeting alone is not an injectivity assertion.
* Failure of (2) on a subsequence is sufficient, and (2) is necessary for incompleteness. No converse from large curvature to failure is proved. Nor does (1) follow merely from smoothness or from asymptotic flatness on the initial surface. The general residual-set statement of weak cosmic censorship remains open.
