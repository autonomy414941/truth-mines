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
3. Each of these labels is Tipler strong. For each earlier point and each pair of Jacobi fields orthogonal to the generator and vanishing there, the absolute area of their screen parallelogram goes to zero, with an upper bound $C(l/\lambda_*)^c$ along the same sequence, where $C$ can depend on the two fields and the earlier point. This concerns point-based Jacobi fields, not merely the initially nonzero area of two neighboring generators of $\mathcal N$.

The result gives a necessary mechanism for this class of terminal cones. It does not prove their instability to perturbations or imply that their initial footprints are visible from infinity. Neither a full-measure set nor a uniform power law on every final subinterval is asserted. Section 6 proves a version with compact fillings just at a set of times of positive upper density. It also allows trapped cuts.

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
by (9), since $D$ is bounded by the bound on $\alpha$, $Y$ is bounded on this support, and $x-\alpha=\frac12\langle Y+D,P_0\rangle$. Young's inequality and the strictly positive minimum of $2x(1-x)$ on that support imply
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

On the achronal rays under consideration the Jacobi matrix from any interior vertex with independent initial screen derivatives is nonsingular after the vertex, since an interior point conjugate to the vertex gives a timelike shortcut farther on the generator. Dependent initial derivatives give identically zero area. If the vertex is taken on an earlier smooth extension of the same geodesic, either the matrix stays singular as a family with dependent initial screen derivatives, or it is nonsingular on a tail. To see the latter, in a nonsingular point fan $F$ from an interior vertex write $J=F(A+B(t)C)$ on a tail, with constant $A,C$ and $B'=(F^tF)^{-1}>0$ symmetric, by reduction of order. The Wronskian gives $A^t C=C^t A$, and $\ker A\cap\ker C=\{0\}$ by uniqueness for the Jacobi equation and independence of the vertex derivatives. A zero occurs precisely when, on $\mathrm{ran}\,C$, the symmetric map $C v\mapsto \mathrm{proj}_{\mathrm{ran}\,C} A v$ plus the compression of $B$ has kernel. Indeed $A(\ker C)=(\mathrm{ran}\,C)^\perp$ by the rank and symmetry. The eigenvalues of that sum are strictly increasing, so only finitely many zeros are possible on this tail. Thus (12) applies, also with an earlier vertex. For one common $c$, take the minimum of the area fraction $\delta/2$, the blueshift exponent obtained in §4, and the lower coefficient in the second bound of (3) obtained there divided by $3+6n=15$. This proves assertion 3 and finishes the theorem.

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

## 6. A version with intermittent spacelike fillings

Suppose the sheet and inextendibility hypotheses hold. Suppose a measurable set $\mathcal T$ of times of positive upper density has rescaled caps in a common compact class as in §1. These are the only interior bounds. No hypothesis is made on trapped cuts. The following two boundary bounds suffice.

* Uniformly in $s,x$ we have $\int_s^{s+1}\alpha(u,x)\,du\le H<\infty$.
* For some $r>2$ and every fixed $B<\infty$, assume
$$
 \sup_{\tau\in\mathcal T}\int_\tau^{\tau+B}
   \left(\sum_{j=0}^2\|(\nabla^{q_t})^j D(t)\|_{L^\infty(q_t)}\right)^r\,dt
            \le H_B<\infty .                                     \tag{13}
$$
For example a global intrinsic bound on $D$ of orders zero through two suffices for both conditions. The cuts between cap times are allowed to change their angular geometry over long intervals, including in arbitrary smooth markings.

Then conclusions 2 and 3 hold for observers satisfying (4), with constants now allowed to depend also on the displayed bounds and an upper density lower bound. Moreover there are times tending to infinity **in** $\mathcal T$ such that the power law for $E$ holds along a subsequence on each of the indicated labels, using the actual cap normals there. The observers off $\mathcal T$ can for instance be defined by balancing $e^s L$ with its conjugate.

### 6.1. Pairing separated caps

There exists $L_0<\infty$ such that for every fixed $B\ge L_0$ the following implication holds with some $\epsilon_B>0$. If $\tau,\sigma\in\mathcal T$ with $L_0\le\sigma-\tau\le B$, then
$$
              \int_\tau^\sigma\int_S\alpha\,d\mu\,dt\ge\epsilon_B .
                                                                    \tag{14}
$$
First, by the rigidity and one-sided stability of IncomingTrapping.md §§6–7 there is a uniform $\kappa>0$ such that at every selected cap
$$
        \|\omega\|_{C^0(q)}+\|z-K_q\|_{C^0}\ge\kappa .
$$
Otherwise compactness gives a smooth limiting cap satisfying both flat identities, forcing compact dependence domains on the converging sequence. The same strict separation holds on the closure of the set of these cap data.

For a fixed $B$, assume the integral in (14) tends to zero on a sequence, with gaps tending to $L\in[L_0,B]$. Reset time to zero at each entrance, using its marking and the normalized units. Pass to a smooth entrance cap limit. By (13) and the argument of §2, the metrics on $[0,B]$ are uniformly equivalent and bounded in $C^2$ and the marked $C^2$ norm of $D$ is bounded in $L^r$ in time. In detail the connection difference is bounded by the integral of the first intrinsic derivative. Its entrance covariant derivative is then bounded using the time integral of the second plus the product of the connection difference and the first. These estimates give the two metric derivatives by metric compatibility. On the intervals up to the second caps, $D$ tends to zero in $L^2_t C^1_x$. Use the interpolation estimate
$$
   \|D\|_{C^1}\le\eta\|D\|_{C^2}+C_\eta\|D\|_{L^2(d\mu)}
$$
in the fixed atlas, which follows by compactness, with uniform norm equivalence. Thus $q$ tends to its limiting entrance value in $C^1$ uniformly on these intervals. Also $\alpha$ tends to zero in $L^1_t C^1_x$. In the one-form equation the forcing tends to zero in $L^1_t C^0_x$, so $\omega$ tends to $e^{2t}\omega(0)$ in $C^0$ uniformly there.

In the scalar equation the curvature of $q$ and divergence of $\omega^\sharp$ converge uniformly in the dual of $C^1$ tests with a fixed smooth density. This follows by integrating one angular derivative by parts and using $C^1$ convergence of the metric. Multiplication by the scalar integrating factor is continuous in this calculation since $\int_0^t\alpha$ tends to zero in $C^1$. Thus at the second cap the limiting formula (7) still holds at time $L$ for $z$, in distributions. Its right side is smooth. It is bounded in absolute value by the common endpoint bound for $z$, by testing against nonnegative functions. Likewise $e^{2L}\omega(0)$ and its first covariant derivative in the limiting entrance metric have the common intrinsic endpoint bounds. For the derivative use the distributional limit of the covariant derivative and convergence of the connections. These final bounds are independent of $B$.

In particular $\|\omega(0)\|_{C^1(q(0))}\le C e^{-2L}$. In (7) the terms involving the divergence and square at time $L$ are both bounded by constants independent of $B$. It follows that $\|z(0)-K\|_{C^0}\le C' e^{-L}$. Taking $L_0$ large relative to the separation $\kappa$ gives a contradiction, proving (14).

### 6.2. Positive area and rates

Let $d>0$ be less than the upper density and take $B>L_0$ large with $L_0/B<d/4$. Along times $S_k\to\infty$ with $|\mathcal T\cap[0,S_k]|\ge d S_k$, split $[0,S_k]$ into intervals of length $B$ and one remainder. In each full interval remove the selected times within $L_0$ of the supremum of its selected times. Every retained time has a partner in that interval as in (14). The retained set has length at least $d S_k/2$ for large $k$.

On each block of length $B$ starting at a retained time, (14) and (13) force a positive measure of intermediate shear as in §3. Indeed the contribution of times with the sum in (13) above $R$ is at most $C R^{2-r}H_B$. Choose $R$ fixed so this is less than $\epsilon_B/2$. At the remaining times the integral lower bound and uniform upper bound give a positive length of times with $\max_S\alpha\ge\epsilon_B/(4B)$. There $|d\alpha|_{q_t}$ is bounded by $C R^2$ and the small-ball area bounds follow by metric comparison on the block. The zero of the trace-free form on each sphere then gives common $0<a<b<1$ and a positive lower bound on the integral in (2) on each such block.

Integrating over retained starts counts each time with multiplicity at most $B$ in Lebesgue length. Discarding the final $B$ units changes the intermediate-shear integral by at most $B$. For actual selected times, take $\tau_k\in\mathcal T\cap[0,S_k]$ within one unit of the supremum of this intersection. The retained intervals used above end at most $B+1$ beyond $\tau_k$, because they start no later than the supremum. Thus
$$
          \int_S M(\tau_k,x)\,d\mu(x)\ge c_6 S_k
$$
for all large $k$ with $c_6>0$. In particular $\tau_k\to\infty$. The reverse Fatou argument of §4 now applies at these times.

For clarity, under the first boundary bound one replaces the lower estimate for $l w$ in (8) by $e^{-1-H}$, by integrating over the next unit, and uses $A(s)\le H(s+1)$. Also in (9) write $Y'=2D-(1+\alpha)Y$. On the support of $F'$ the bound on $Y$ then gives
$$
     |x'-2x(1-x)|\le C\big(|P_0|+|P_0|^2\big)
$$
by $D=Y-P_0$. This is enough for exactly the same lower estimate for $(F(x))'$ by Young's inequality. When $\alpha\in[a,b]$, $D$ is itself bounded. The rest of §§4–5 applies unchanged. This proves the intermittent version.

These conditions do not establish the existence of a singular vacuum cone with precompact rescaled smooth fillings. In particular a scale symmetry of an exterior does not supply bounded-side fillings or their regularity. Compare [Shlapentokh-Rothman, arXiv:2204.09891, Theorems 1.1 and 1.3](https://arxiv.org/abs/2204.09891) for shear and singularity strength in a different class of twisted constructions. Neither a strong ray nor a positive solid angle of such rays by itself proves failure of the completeness test at future null infinity.
