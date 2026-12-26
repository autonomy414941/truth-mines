# A positive solid angle of strong null singularities on collapsing vacuum cones

**Paper proof.** The blueshift integral in the spherically symmetric scalar-field argument of [Christodoulou, A33–A34](https://www.math.tecnico.ulisboa.pt/~jnatar/nonarxivpapers/Christodoulou.pdf) motivates the question of what can be forced along a smooth past cone of a vacuum singularity. We prove a power-law lower bound along sequences on a set of positive initial area under a geometric compactness condition on spacelike fillings. The same set has Tipler-strong collapse and logarithmic divergence of a *signed* primitive curvature test. No assumption is made that any curvature component has one sign. No smallness or symmetry of the cone is required.

## 1. Geometric theorem

Use a smooth achronal incoming spherical null sheet $\mathcal N$ as in IncomingTrapping.md in a maximal globally hyperbolic four-dimensional vacuum development on $\mathbb R^3$ data. Its generator $L$ has expansion $-2$ and $Ls=1$. Take the full product $[0,\infty)\times S$ of logarithmic contraction times and initial labels, with a smooth embedded sheet on every compact subinterval. Write
$$
       q_s=e^{2s} h_s,\quad B_L=-I+D,\quad
       \alpha=\tfrac12\mathrm{tr}(D^2),\quad
       d\mu= \frac{dA_{q_s}}{|S|_{q_s}} .
$$
Here $h_s$ is the induced cut metric, $B_L$ the shape endomorphism and $D$ the trace-free part. The area probability $d\mu$ is independent of $s$ in the generator labels. The measure used below is this probability.

Assume one generator is future inextendible in the development. Equivalently for the argument we may assume the closed dependence domain of every cap used below is noncompact. The first hypothesis implies the second by the projection argument of IncomingTrapping.md §2 applied to each later cut. For a smooth terminal-past cone, noncompactness also follows when the later caps contain the traces of the same generating past on their respective slices.

For every $s$ let the cut bound a spacelike three-ball $B_s$ in some Cauchy surface. Denote its data, with $k=-\mathbf g(\nabla T,\cdot)$, by $g_s,k_s$ and the slice normal at the cut by $T_s$. Assume the following condition.

> After pullback by possibly different smooth markings of the closed ball at each time, the rescaled data $(e^{2s}g_s,e^s k_s)$ lie in a common compact set of smooth data with positive metric and strictly negative inward expansion on its boundary.

The fillings need not be parts of one foliation. The hypothesis is about bounded geometry at the vanishing scale of the area radius, including higher derivatives and noncollapse. It does not bound the physical curvature or compare the transported angular metric with a fixed metric for unbounded times.

On a generator use affine parameter $\lambda$, zero initially with initial tangent $L$. Write $l=\lambda_*-\lambda$ for remaining affine time to the end of the sheet along that label. Let $\mathcal R$ be its vacuum tidal matrix in a parallel screen, with Jacobi equation $J''+\mathcal R J=0$. Put
$$
  \mathcal P(\lambda)=\int_0^\lambda \mathcal R(v)\,dv,\qquad
  \mathcal I(\lambda)=\int_0^\lambda
        (\lambda_*-v)|\mathcal P(v)|^2\,dv .                     \tag{1}
$$
The Euclidean matrix norm is Hilbert–Schmidt. The same screen is transported throughout the inner integral. Define $E(s)=-\mathbf g(T_s,d\gamma/d\lambda)$ at the crossing of each cut.

**Theorem.** Under the stated compactness assumption there are constants $c,\delta>0$ controlled by the compact class with the following properties.

1. Every sufficiently long block has a uniform average shear cost. More precisely there are $0<a<b<1$ and $B<\infty$ such that
$$
        \int_\tau^{\tau+B}\int_S
               \mathbf1_{\{a\le\alpha(s,x)\le b\}}\,d\mu(x)\,ds
                                      \ge\delta B\qquad(\tau\ge0).  \tag{2}
$$
2. On a common set of labels of $\mu$-measure at least $c$, the affine endpoint is finite, the generator is future incomplete, $E(s)\to\infty$ and $\mathcal I(\lambda)\to\infty$. Along a sequence tending to the endpoint, possibly depending on the label, simultaneously
$$
     E(s)\ge (\lambda_*/l)^c,\qquad
     \mathcal I(\lambda)\ge c\log(\lambda_*/l).                   \tag{3}
$$
3. Each of these labels is Tipler strong. For each earlier point and each pair of transverse Jacobi fields vanishing there, the absolute area of their screen parallelogram goes to zero, with an upper bound $C(l/\lambda_*)^c$ along the same sequence, where $C$ can depend on the two fields and the earlier point. This concerns point-based Jacobi fields, not merely the initially nonzero area of two neighboring generators of $\mathcal N$.

The result gives a necessary mechanism for this class of terminal cones. It does not prove their instability to perturbations or imply that their initial footprints are visible from infinity. Neither a full-measure set nor a uniform power law on every final subinterval is asserted. Section 6 gives an alternative to the cap hypothesis for cones without trapped cuts.

## 2. Bounds in moving angular markings

On each cap in the rescaled units the metric on its boundary is $q_s$ up to marking. The physical unit normal pair becomes $(e^{-s}T_s,e^{-s}\nu_s)$. The vector $L$ is unchanged by constant rescaling of the metric since its normalized expansion as an endomorphism trace is unchanged. Thus on the cut
$$
       L=a_s e^{-s}(T_s-\nu_s),\qquad 0<c_0\le a_s\le C_0 .
                                                               \tag{4}
$$
Indeed $a_s$ is two divided by the negative of the entrance inward expansion in the rescaled cap. All intrinsic angular covariant derivatives of $D$ relative to $q_s$ are bounded uniformly. So are the one-form $\omega$ and scalar $z$ of IncomingTrapping.md §4, including all intrinsic angular derivatives. These are computed from the rescaled cap by the usual second forms and the normalization derivative. The conjugate null vector normalized against $L$ rescales by $e^{-2s}$, which is exactly the weight in $z$. The metrics $q_s$ admit a common injectivity radius lower bound and uniform small-ball area bounds. In particular $\alpha\le C_1$.

Here is how to compare these bounds over a block without imposing any compatibility of the cap markings. Reset the scale at the block entrance $\tau$, mark there and transport angular labels. The relative metric evolution is
$$
                           q'=2qD .                             \tag{5}
$$
It gives uniform comparison with the entrance metric on every fixed length block. In fixed coordinates on a finite entrance atlas there are uniform derivative bounds of any fixed order on that block. Indeed the derivative of the Levi-Civita connection under (5) is a contraction of $q^{\pm1}$ with $\nabla^q(qD)$, a bounded tensor. The connection difference from the initial one is thus bounded, giving first coordinate derivatives of $q,D$. Inductively differentiate the tensor formula for this connection derivative in the initial connection. Bounds on lower derivatives of the connection difference and on the intrinsic derivatives at each time give the next bound by integration. Covariant conversion then controls the next derivatives of $q,D$. All constants may depend on the fixed block length.

Consequently if on a sequence of blocks the integral $\int\!\int\alpha\,d\mu\,ds$ tends to zero on every fixed initial length, then in the transported entrance markings $\int\|D\|_{C^2}^2 ds\to0$ on every fixed initial length. One proof uses the uniform $C^3$ bounds just obtained. At each time $\|D\|_{C^2}\ge\eta>0$ implies an $L^2(d\mu)$ lower bound by compactness into $C^2$, uniform metric comparison and the initial area bounds. The times with that property have vanishing measure, and the remaining times contribute at most the block length times $\eta^2$.

## 3. The cap obstruction and a topological step

First we claim there exist a fixed $B$ and $\delta_1>0$ such that for every such cone and every $\tau$
$$
          \int_\tau^{\tau+B}\int_S\alpha\,d\mu\,ds
                              \ \ge\ \delta_1 B .                \tag{6}
$$
Otherwise take blocks of length $j$ with total integral at most $1/j$, using any starting times and cones. Reset logarithmic scale and mark the entrance as in §2. Pass to smoothly converging entrance caps by the common compactness. Section 2 gives vanishing of the shear norm on each fixed subinterval. By the transport equations (5) of IncomingTrapping.md, or their integral proof in §8 there, the normalized cut metric, one-form and conjugate half expansion tend on every fixed subinterval to
$$
 \begin{split}
 q(s)&=q(0),\\
 \omega(s)&=e^{2s}\omega(0),\\
 z(s)&=K+e^s(z(0)-K)+(e^{2s}-e^s)\mathrm{div}\,\omega(0)
                       +\tfrac13(e^{4s}-e^s)|\omega(0)|^2,
 \end{split}                                                    \tag{7}
$$
where $K$ is the entrance Gauss curvature of the limit. The limiting $\omega,z$ are bounded on the **entire** half-line by the intrinsic bounds in §2, independently of the length used to extract (7). Thus $\omega(0)=0$ and $z(0)=K$. The flat rigidity and closed-domain stability of IncomingTrapping.md §§6–7 contradict noncompactness of the original entrance domains. The latter is invariant under constant rescaling. This proves (6). Unlike the finite trapping test, this argument does not require that the cone have no trapped cuts.

Now at **every** time there is a zero of $D$ on $S^2$. Otherwise a positive eigenline is a continuous tangent line field. It would be orientable on the simply connected sphere, contradicting the hairy ball theorem. On a set of times of length at least $c_1 B$ in each block, $\max_S\alpha\ge\delta_1/2$ by (6) and the uniform upper bound. Choose a fixed intermediate value $v\in(0,\min(1/2,\delta_1/2))$. For each such time it is attained somewhere by connectedness. Uniform intrinsic gradient bounds and the uniform lower area bound on small balls make the measure of $\{v/2\le\alpha\le 3v/2\}$ bounded below at all those times. This proves (2).

The intermediate range matters. In a flat cylindrical caustic one principal direction may shrink and the other stay fixed. The normalized shear then has $\alpha=1$ despite zero curvature. Simply integrating nonzero shear without excluding such an endpoint would not justify the curvature and point-fan assertions.

## 4. From intermediate shear to blueshift and signed tidal growth

Fix one generator and a parallel orthonormal screen. Use the same notation for $D$ in this screen. Put
$$
 A(s)=\int_0^s\alpha(u)\,du,\quad
 M(s)=\int_0^s\mathbf1_{\{a\le\alpha(u)\le b\}}\,du,\qquad
 w(s)=e^{s+A(s)} .
$$
By nonaffine Raychaudhuri $\nabla_L L=-(1+\alpha)L$, so the affine tangent is $wL$ and $d\lambda=ds/w$. Thus
$$
 \frac{1}{(1+C_1)w(s)}\le l(s)=\int_s^\infty\frac{du}{w(u)}
           \le\frac1{w(s)},\qquad E(s)=a_s e^{A(s)} .            \tag{8}
$$
In particular $A(s)\ge a M(s)$ and the affine endpoint is finite.

The matrix optical equation in this frame, with $\mathcal R_L=w^{-2}\mathcal R$, gives
$$
        D'=(1-\alpha)D-\mathcal R_L .
$$
Indeed the full derivative of $-I+D$ equals $-(1+\alpha)(-I+D)-(-I+D)^2-\mathcal R_L$, and $D^2=\alpha I$ in two dimensions. Put $P_0=w^{-1}\mathcal P(\lambda(s))$. Then
$$
  P_0'=\mathcal R_L-(1+\alpha)P_0,\qquad
  Y'= (1-\alpha)D-(1+\alpha)P_0,\quad Y=D+P_0 .                  \tag{9}
$$
This cancels the tidal matrix **before** any absolute values. We claim
$$
       \int_0^s |P_0|^2\,du\ge c_2 M(s)-C_2 .                   \tag{10}
$$
Here is a bounded test proving the claim. Put $x=|Y|^2/2$, and choose a smooth nondecreasing bounded function $F$ with $F'=1$ on a neighborhood of $[a,b]$, $F'\ge0$ supported in a compact subinterval of $(0,1)$. On this support,
$$
 \left|x'-2x(1-x)\right|\le C |P_0|
$$
by (9), since $D$ and $Y$ there are bounded and $|\alpha-x|\le C|P_0|$. Young's inequality and the strictly positive minimum of $2x(1-x)$ on that support imply
$$
                 (F(x))'\ge c_3 F'(x)-C_3 |P_0|^2.
$$
When $\alpha\in[a,b]$, either $F'(x)=1$ or $|P_0|$ is bounded below by a fixed positive constant by the gap to the complement of the neighborhood. Increasing $C_3$ if needed gives $(F(x))'\ge c_4\mathbf1_{\{a\le\alpha\le b\}}-C_4|P_0|^2$. Integration proves (10). By (8)
$$
       \mathcal I(\lambda(s))=\int_0^s l(u)w(u)|P_0(u)|^2\,du
                                      \ge c_5 M(s)-C_5 .        \tag{11}
$$

For the area assertion on labels, (2) gives $\int_S M(jB)/(jB)\,d\mu\ge\delta$ for every positive integer $j$. By the reverse Fatou inequality for functions bounded by one, the upper limit of these fractions is at least $\delta/2$ on a set of measure at least $\delta/2$. Use on each of these labels a sequence with $M(jB)\ge (\delta/3)jB$. Since $\log(\lambda_*/l(s))\le(1+C_1)s+\log(1+C_1)$, (8) and (11) give (3) after discarding finitely many terms and decreasing $c$. Monotonicity of $A$ and $\mathcal I$ gives their full divergence, and (4) gives full divergence of $E$. A geodesic extending through the finite affine end would have bounded parallel curvature and hence finite (1). Therefore the rays on this set are incomplete. This also excludes interpreting the end as just a regular caustic on those labels.

## 5. Tidal integrals versus point-based Jacobi fans

We supply the quantitative step separately. Compare the strong curvature criteria of [Clarke–Królak, *J. Geom. Phys.* 2 (1985), 127–143](https://doi.org/10.1016/0393-0440(85)90012-9). The purpose here is to transfer the **lower rate** in (11) to a power law of actual area loss, using the signed matrix integral in (1). We make no priority claim for qualitative strong curvature tests along a single geodesic.

On a segment of a vacuum null geodesic of finite affine endpoint $\lambda_*$ let a point-based screen Jacobi matrix $J$ be nonsingular on $[u_0,\lambda_*)$ after its vertex. Put $S_0=J'J^{-1}$ using affine derivatives, and $\theta=\mathrm{tr}\,S_0$. The Wronskian is zero at the vertex, so $S_0$ is symmetric. In a parallel frame
$$
             S_0'=-\mathcal R-S_0^2,\qquad \theta'=-|S_0|^2.
$$
Write $n=2$ for the screen dimension. The same calculation works for timelike vacuum Jacobi fields in dimension $n=3$. Raychaudhuri implies $\theta\ge -n/l$ as the matrix stays nonsingular, and $\theta\le\theta(u_0)$. Let
$$
      V(t)=|\det J(t)|,\qquad H(t)=\log\frac{V(u_0)}{V(t)}
                                          =-\int_{u_0}^t \theta .
$$
Then
$$
      \int_{u_0}^t l |S_0|^2=-l(t)\theta(t)+l(u_0)\theta(u_0)+H(t)
                                       \le H(t)+C .
$$
The positive semidefinite matrix $U(t)=\int_{u_0}^t S_0^2$ satisfies
$$
     |U|\le\mathrm{tr}\,U=\theta(u_0)-\theta(t).
$$
Thus, denoting the negative part by $\theta_-$,
$$
     \int_{u_0}^t l |U|^2
         \le C+2n\int_{u_0}^t\theta_-
         \le C'+2n H(t).
$$
Here $l\theta_-^2\le n\theta_-$ and the integral of the positive part is bounded by initial expansion and interval length. Finally $\mathcal P=-S_0-U+\text{constant}$. Combining the bounds by the elementary squared triangle inequality gives
$$
     \mathcal I(t)\le C_J+(3+6n) H(t),\qquad
     V(t)\le C'_J\exp\{-\mathcal I(t)/(3+6n)\}.                \tag{12}
$$
The constants absorb the earlier finite segment. This estimate only needs nonsingularity after $u_0$, irrespective of previous zeros.

On the achronal rays under consideration the Jacobi matrix from any interior vertex with independent initial screen derivatives is nonsingular after the vertex, since an interior point conjugate to the vertex gives a timelike shortcut farther on the generator. Dependent initial derivatives give identically zero area. If the vertex is taken on an earlier smooth extension of the same geodesic, either the matrix stays singular as a family with dependent initial screen derivatives, or it is nonsingular on a tail. To see the latter, in a nonsingular point fan $F$ from an interior vertex write $J=F(A+B(t)C)$ on a tail, with constant $A,C$ and $B'=(F^tF)^{-1}>0$ symmetric, by reduction of order. The Wronskian gives $A^t C=C^t A$, and the stacked matrix $(A,C)$ has full column rank. A zero occurs precisely when, on $\mathrm{ran}\,C$, the symmetric map $C v\mapsto \mathrm{proj}_{\mathrm{ran}\,C} A v$ plus the compression of $B$ has kernel. Indeed $A(\ker C)=(\mathrm{ran}\,C)^\perp$ by the rank and symmetry. The eigenvalues of that sum are strictly increasing, so only finitely many zeros are possible on this tail. Thus (12) applies, also with an earlier vertex. This proves assertion 3 and finishes the theorem.

### 5.1. The reverse implication for finite signed cost

For completeness, finite (1) on a smooth vacuum causal geodesic of finite affine endpoint gives point fans of nonvanishing limiting volume at every sufficiently late vertex. The following proof uses only the symmetric trace-free Jacobi equation. On a short tail $[a_0,\lambda_*)$ use the norm $\|V\|^2=\int l|V|^2$. The bilinear primitive obeys
$$
 \left\|\int_{a_0}^{\,\cdot} U(v)V(v)\,dv\right\|
    \le 2^{-1/2}\int_{a_0}^{\lambda_*} l(v)|U(v)||V(v)|\,dv
    \le 2^{-1/2}\|U\|\,\|V\|.
$$
This is Minkowski's inequality with $\int_v^{\lambda_*}l=l(v)^2/2$. Since $\|\mathcal P\|$ is small on a sufficiently short tail, solve by contraction for a symmetric matrix
$$
                S_1=-\mathcal P-\int_{a_0}^{\,\cdot} S_1^2 .
$$
This is a smooth Riccati solution there. We keep the original primitive, so no size of $\mathcal P(a_0)$ is being assumed. Its trace term from $\mathcal P$ vanishes, and $\int|\mathrm{tr}\, S_1|=\int l|S_1|^2<\infty$. The solution $F'=S_1F$ with $F(a_0)=I$ has determinant tending to a finite positive number. Both $F$ and $F^{-1}$ have norm at most $\exp(C\sqrt{\log(l(a_0)/l)})$ by weighted Cauchy–Schwarz. In particular $(F^tF)^{-1}$ is integrable. For a vertex $a\ge a_0$ a point fan with identity derivative is
$$
             J_a(t)=F(t)\left(\int_a^t(F^tF)^{-1}(v)\,dv\right)F(a)^t .
$$
The integral tends to a positive definite finite matrix. Thus the limiting volume is positive. Together with (12) this gives the exact finite versus infinite test for an achronal null segment. With possible accumulating conjugate points the divergent side gives at least vanishing lower limit of volume, since infinitely many zeros already suffice. Finite volume loss as tested here makes no assertion of spacetime extendibility.

## 6. A version using only boundary geometry between selected caps

The trapping alternative itself can replace the uniform interior compactness at every cut in the following setting. Suppose no strict trapped cut occurs, the generator and sheet hypotheses hold, and the rescaled cuts $q_s$ have uniformly bounded geometry in smooth markings with bounded intrinsic derivatives of $D$ through order three. It suffices here that the metrics, after separate markings, belong to a compact smooth positive class. Suppose a set of starting times of positive upper density has rescaled caps in a common compact class as in §1. Use a measurable subset of such times for the density statement. These caps are the only interior hypothesis.

Apply IncomingTrapping.md Theorem 1 at those times, in their own markings. Over the resulting fixed length $B$ the metric transfer argument of §2 and spatial interpolation show that $\int\!\int\alpha\,d\mu\,ds$ is uniformly bounded below on each selected block. Indeed a sequence with integral tending to zero would give (1) of that paper and contradict both noncompactness and absence of strict cuts. Only angular estimates through order three on $D$ are used here. The topological argument of §3 gives the intermediate-shear integral lower bound on each selected block. Integrate it over the set of starting times in $[0,S]$. Each time in $[0,S+B]$ is counted for a subset of starting times of measure at most $B$. Taking a sequence realizing positive upper density therefore gives a positive upper average for the left integrand of (2). The reverse Fatou and Jacobi arguments give the same positive-measure conclusions for the affine test and the fans. For the observer blueshift, (8) applies with any cut observers satisfying (4), for example the normal pair obtained by balancing $e^s L$ with its conjugate. No claim of comparability with arbitrary highly boosted observers is intended.

The estimates are insensitive to constant changes of the affine scale and use full matrices before taking norms. Noncompact normalized fillings, boundary degeneration, and lack of a smooth achronal spherical sheet remain outside this theorem. In particular none of the results equate strong curvature along an incoming ray with failure of the completeness test at future null infinity.
