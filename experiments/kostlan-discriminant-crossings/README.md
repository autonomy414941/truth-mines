# Real discriminant volume and optimal Gaussian homotopies for Kostlan systems

How often does continuation encounter a singular **real** projective zero? For a square system of independent degree-$p$ Kostlan equations in $\mathbb{RP}^n$, the expected number of such encounters on a full random projective line of systems is
\[
                         n\sqrt{2(p-1)p^{n-1}}.
\]
We compute the mixed-degree version, the exact leading upper-tail coefficient of the real distance-to-ill-posedness condition number, a sharp square-root comparison with the complex discriminant degree, and the minimum expected fold count among deterministic Gaussian row-space homotopies. These results concern all real branches of the zero set. Finding one approximate real root in polynomial time remains open in the low-degree square regime.

## Reusable core & next barrier

Mark both a real zero and an unoriented tangent line in its kernel. At a marked zero the Jacobian determinant factors into two maximal minors with the **same** rectangular Gaussian block. Integrating out that block gives an explicit norm on the velocities of the equations. Its Grassmann distance computes the best expected crossing count in the equal-degree row-mixing model. A crossing count weights every birth and death. To infer the cost or success probability of following a particular starting root one also needs information about which events belong to its branch.

## Model and statements

There are $n\ge1$ equations of degrees $p_i\ge1$ in $n+1$ real homogeneous coordinates. Assume some $p_i\ge2$. Write $D=\prod_i p_i$ and $M=\sum_i\binom{n+p_i}{n}$. Coefficient space has the direct-sum Bombieri–Weyl Euclidean norm. The basis in block $i$ is $\sqrt{\binom{p_i}{\alpha}}X^\alpha$. Independent standard Gaussian coordinates give the covariance $(x\cdot y)^{p_i}$ on the unit sphere. Both projective metrics, on root space and on coefficient space, are induced by their respective unit spheres. Write $|P^j|=\pi^{(j+1)/2}/\Gamma((j+1)/2)$ for its volume.

For each $i$ let $f_{ib}$ be independent Kostlan polynomials of degree $p_i$, independent across banks as well. Let $\gamma_i(t)$ be deterministic smooth curves on the corresponding unit coefficient spheres of the banks, on a compact interval, and put $F_i(t)=\sum_b\gamma_{ib}(t) f_{ib}$. Continuous piecewise smooth curves are allowed when each of finitely many pieces extends smoothly to its closed parameter interval. A fold is a zero where the time projection of the space-time zero set has a nondegenerate critical point. Its two new (or disappearing) local projective branches count as one event.

**Theorem 1 (fold intensity).** Write $s_i=\|\dot\gamma_i(t)\|$ and let $\ell$ be uniform on $S^{n-1}$. The expected number of folds on an interval is the integral of
\[
 R(s)=\frac{\sqrt2\,n\sqrt D}{\pi}\,
 \mathbb E_\ell
 \sqrt{\sum_i (p_i-1)\ell_i^2}\,
 \sqrt{\sum_i s_i^2\ell_i^2/p_i}.                                      \tag{1}
\]
Here and below the expectation is of the product. Births and deaths each have half this intensity. We count space-time points $(t,[x])$. Almost surely all singular real zeros on the curve are folds, occur at distinct times, and avoid the endpoints. For given oriented endpoints of each $\gamma_i$, of spherical distance $\theta_i$, the minimum expected count is $R(\theta)$. Indeed (1) is an unconditional norm, coordinatewise increasing on the nonnegative orthant. The triangle inequality for the integral and the length bound in each sphere give the lower bound. Simultaneous constant-speed shortest spherical arcs realize it (for banks of dimension at least two). If the endpoint of each row is specified up to sign, minimize its angle over the two representatives, replacing $\theta_i$ by $\min(\theta_i,\pi-\theta_i)$.

**Theorem 2 (real discriminant and condition tail).** Let $\Sigma$ be the cone of systems with a singular real projective zero, and $S=\mathbb P(\Sigma)$. Define
\[
 V=\pi R({\bf1}),\qquad \widetilde\kappa(F)=\|F\|/\operatorname{dist}(F,\Sigma).
\]
For fixed $n$ and degrees,
\[
 \frac{\mathcal H^{M-2}(S)}{|P^{M-2}|}=V,\qquad
 \lim_{u\to\infty}u\,\Pr\{\widetilde\kappa(F)>u\}
 =\frac{2\Gamma(M/2)}{\sqrt\pi\,\Gamma((M-1)/2)}\, V.                 \tag{2}
\]
The limit in (2) is at fixed dimension and degrees. Its positive coefficient implies that the positive moments of $\widetilde\kappa$ are finite exactly for orders below one. A full projective pencil has expected fold count $V$, and a quarter turn between independent systems has expected count $V/2$. For equal degrees $p$, $V=n\sqrt{2(p-1)p^{n-1}}$. In particular, for quadrics the expected count on a full pencil is $n2^{n/2}$ for an input of only $n\binom{n+2}{2}$ coefficients.

**Theorem 3 (optimal equal-degree row mixing).** Take $m\ge2n$ independent degree-$p$ polynomials as a *common* bank, $p\ge2$. At each time apply a deterministic orthonormal $n$-row frame to the bank. Changing the row basis preserves the zero set. Among paths of row spaces between two fixed $n$-planes in $\mathbb R^m$, the minimum expected fold count is
\[
              \frac{V}{\pi}\,\Phi(\theta),\qquad
 \Phi(z)=\mathbb E_{\ell\in S^{n-1}}\sqrt{\sum_j z_j^2\ell_j^2},       \tag{3}
\]
where $\theta$ lists the principal angles. In particular two orthogonal planes, giving independent endpoint systems, cost exactly $V/2$. Every minimizing path for these endpoints rotates all directions synchronously, up to a fixed orthogonal pairing of the two planes and monotone reparameterization. For quadrics this minimum is $n2^{n/2-1}$. Thus enumeration of all real fold events between independent endpoints in this model has expected output size superpolynomial in the number of input coefficients. The minimization already allows inhomogeneous schedules, extra Gaussian bank directions, and time-dependent orthogonal changes of equations.

## The marked incidence and its two determinants

On the projectivized unit tangent bundle use the round base and fiber volume, with horizontal differentiation by parallel translation. Locally choose unit representatives $x,v$, with $v\perp x$. Impose the $2n$ constraints
\[
           F_i(x)/\sqrt{p_i}=0,\qquad D_vF_i(x)/\sqrt{p_i}=0.
\]
The variables $(t,[x],[v])$ have dimension $2n$. Chart changes may reverse signs without affecting the zeros or the absolute Jacobian. In each row the coefficients of $x_0^{p_i}$ and $x_0^{p_i-1}x_1$ prescribe both evaluations freely at $(x,v)=(e_0,e_1)$. Rotation gives the assertion everywhere, and each bank has unit mixing vector. Parametric transversality therefore gives transverse zeros for almost every bank choice, with no zeros at a fixed endpoint (there the domain has dimension $2n-1$). Compactness makes the zero set finite. The Gaussian first-moment Kac–Rice formula applies in these local frames, since the joint value is nondegenerate at every point and paths are smooth. See Armentano–Azaïs–León, Theorem 2.2. [Kac–Rice formula](https://arxiv.org/abs/2304.07424)

Condition on these $2n$ values being zero. In the $n-1$ tangent directions perpendicular to $v$, write $B$ for the normalized gradient matrix. Let $a_i=\dot F_i(x)/\sqrt{p_i}$ and $h_i=\nabla^2_{vv} F_i(x)/\sqrt{p_i}$. The entries of $B$ are independent standard normals. The three objects $B,a,h$ are independent, and
\[
                    \operatorname{Var}a_i=s_i^2/p_i,\qquad
                    \operatorname{Var}h_i=2(p_i-1).
\]
Indeed $\gamma_i\cdot\dot\gamma_i=0$. The spherical Hessian is the ambient second derivative minus $p_iF_i(x)$, and after conditioning only the coefficient of $x_0^{p_i-2}x_1^2$ contributes. For $p_i=1$ this contribution is zero. The constraint density at zero is $\sqrt D/(2\pi)^n$.

Order the variable directions as transverse base, time, fiber, longitudinal base. The first $n$ rows of the Jacobian are $[B,a,0,0]$. In the bottom $n$ rows the last $n$ columns are $[B,h]$, because varying the kernel line differentiates $D_v$ in its argument and the longitudinal variation transports $v$ parallel to itself. The absolute determinant is
\[
                     |\det[B,a]\det[B,h]|.                              \tag{4}
\]
At a transverse zero $B$ has rank $n-1$. Write $\ell$ for a unit left normal. The full spatial differential has kernel precisely $v$, while $\ell\cdot a$ and $\ell\cdot h$ are nonzero. The implicit function theorem solves the space-time root equation in the transverse coordinates and time as functions of the longitudinal coordinate. Their first derivatives vanish there, and the time second derivative is $-(\ell\cdot h)/(\ell\cdot a)$. This proves the fold assertion, including at $n=1$. The symmetry $a\mapsto-a$ exchanges births and deaths and preserves (4).

Set $b=\det(B^\top B)$. The square of the norm of the cofactor normal is $b$. Its line is uniform and independent of $b$ by orthogonal invariance. Cauchy–Binet gives $\mathbb E b=n!$, since each of the $n$ squared maximal minors has expectation $(n-1)!$ by the determinant expansion. These conventions give $b=1$ for the empty block. Conditional on $B$, the expectation of (4) is $b$ times the product of the two conditional mean absolute normal projections. Their product is $2\sqrt2/\pi$ times the two square roots in (1). Finally
\[
        \frac{n!\,|P^n|\,|P^{n-1}|}{(2\pi)^n}=\frac n2
\]
by duplication. Multiplying by the density and integrating over the marked bundle proves (1).

## From a pencil to a tube

For independent Gaussian systems $F,G$, the systems $F\cos t+G\sin t$, $0\le t<\pi$, traverse one Haar projective line exactly once. Independent Gaussian vectors span a Haar plane and almost surely form a basis there. Each fold found by (4) is a transverse crossing of a local smooth branch of $S$. Indeed the same implicit elimination with one coefficient parameter transverse to $\ell$, followed by imposing zero derivative in the kernel direction (nonzero longitudinal second derivative), gives its local defining equation. Its normal covector on variations $H$ is proportional to $\sum_i\ell_i H_i(x)/\sqrt{p_i}$.

Almost surely two distinct marked points never count the same parameter of this pencil. The marks at a single root coincide by corank one. At distinct projective roots the two branch normals are linearly independent. In any row where one normal has nonzero weight, evaluations at distinct roots are independent on homogeneous polynomials of that positive degree (take powers of separating linear forms). Thus any simultaneous pair of folds lies on the transverse intersection of two local hypersurfaces. The pair incidence is second countable, so countably many such descriptions suffice. Evaluation $(F,G,t)\mapsto F\cos t+G\sin t$ is a submersion, and parametric transversality makes the one-dimensional path avoid all these codimension-two intersections almost surely. For general row paths the same argument applies, because evaluation of the coefficient banks at any fixed time is onto the full system space. Projective Crofton, normalized by the single intersection with a hyperplane, now gives the first assertion of (2). The marked coefficient incidence over $([x],[v])$ is a compact smooth projective bundle, since its $2n$ linear conditions have constant rank. Its dimension is $M-2$, and its image is exactly $S$. In particular $S$ is compact rectifiable, with zero ambient volume. It is semialgebraic by projection. The kinematic formula applies on the smooth strata of dimension $M-2$ by additivity of the local integral formula; the lower-dimensional strata have zero area and almost surely miss the line. [Projective kinematic formula, Theorem 6.3](https://link.springer.com/article/10.1007/s13163-018-0273-6)

For detail on the tube limit, lift $S$ to its antipodally symmetric link $L$ in the unit coefficient sphere. The truncated cone $K_R=\Sigma\cap\{\|z\|\le R\}$ is compact $(M-1)$-rectifiable in the strong sense of being covered by finitely many Lipschitz images of bounded sets, by coning charts of the lifted compact incidence. Translate the finitely many bounded chart domains to be mutually separated and restrict their maps to the preimages of $K_R$. Their union gives a single Lipschitz parametrization onto $K_R$. Its $(M-1)$-area is $R^{M-1}\mathcal H^{M-2}(L)/(M-1)$ by the area formula on the rectifiable link, with radial Jacobian $r^{M-2}$. The Euclidean compact rectifiable Minkowski-content theorem of Kneser gives tube volume $2\epsilon\mathcal H^{M-1}(K_R)+o(\epsilon)$. The part exterior to the radius-$R$ ball is $o(\epsilon)$ for fixed $R>0$, since it belongs to a shell of thickness $\epsilon$ with directions converging uniformly to the measure-zero link. Inside the ball projection onto a nearest ray of the cone uses radius at most $\|z\|$. Thus the same first-order formula holds for the volume within that ball at distance less than $\epsilon$ to the full cone. [Kneser’s theorem, stated as Theorem A in Cannarsa–Czarnecki (Federer 3.2.39)](https://cvgmt.sns.it/media/doc/paper/1037/art_minkowski_content_reachable.pdf)

Let $A(\epsilon)$ be the spherical area of unit directions at Euclidean distance less than $\epsilon$ to the cone. Subtract the preceding volume formulas for two fixed radii $a,b$ to obtain
\[
 \int_a^b r^{M-1} A(\epsilon/r)\,dr
 =2\epsilon\,\mathcal H^{M-2}(L)\int_a^b r^{M-2}\,dr+o(\epsilon).
\]
Monotonicity of $A$ on each of $[1-h,1]$ and $[1,1+h]$ (in the radial integral) squeezes $A(\epsilon)/\epsilon$ to $2\mathcal H^{M-2}(L)$ as $h\downarrow0$. Since $F/\|F\|$ is uniform, divide by the unit sphere area and put $\epsilon=1/u$. The link has twice the projective area, which gives (2). Its coefficient is strictly positive since at least one degree exceeds one. Integrating the probability tail proves the moment assertion. In the excluded all-linear case the marked count is zero and singularity requires rank loss for a rectangular $n$ by $n+1$ matrix.

One finite-radius check is available for a binary quadratic $Ax_0^2+\sqrt2 Bx_0x_1+Cx_1^2$. In orthonormal coordinates $z=(A+C)/\sqrt2$, $w=(A-C)/\sqrt2$, the singular cone is $z^2=w^2+B^2$. Its unit link consists of two latitude circles at polar angles $\pi/4$ and $3\pi/4$. On the unit sphere the height is uniform on $[-1,1]$. At cone-distance $\epsilon\le1/\sqrt2$ the positive-height band runs from $\cos(\pi/4+\arcsin\epsilon)$ to $\cos(\pi/4-\arcsin\epsilon)$. Counting both bands gives exactly $\Pr(\widetilde\kappa>u)=\sqrt2/u$ for $u\ge\sqrt2$. A generic projective line cuts the conic in either zero or two real points, so the probability of two folds on the full pencil is $1/\sqrt2$.

For one linear equation and one quadric in $\mathbb{RP}^2$, (1) gives a mixed-degree check. Put $\ell=(\cos\theta,\sin\theta)$. Integrating over a quadrant and substituting $x=\cos\theta$ yields
\[
 V=\frac{8}{\pi\sqrt2}\int_0^1\!\sqrt{1+x^2}\,dx
  =\frac4\pi\left(1+\frac{\log(1+\sqrt2)}{\sqrt2}\right).
\]

If only the quadric moves, its restriction to the fixed line is a binary Kostlan quadratic, so the full pencil must give $\sqrt2$. In (1) the common normal gives $\pi R(0,1)=4\mathbb E\ell_2^2/\sqrt2=\sqrt2$. Using independent normals in the two factors would instead give $16/(\pi^2\sqrt2)$.

## A sharp square-root law for the discriminant

**Theorem 4.** Let $\delta_{\mathbb C}$ be the algebraic degree of the complex discriminant hypersurface of square systems of the prescribed degrees. Then
\[
      \frac{2\sqrt2}{\pi}\sqrt{\delta_{\mathbb C}}\ \le\ V
                   \ \le\ \sqrt{2}\sqrt{\delta_{\mathbb C}}.             \tag{5}
\]
Both constants are best possible uniformly in dimension and degrees, even when every equation is nonlinear. For equal degrees $p\ge2$ the ratio is $\sqrt{2n/(n+1)}$.

To see this, set $a_i=p_i-1$, $b_i=1/p_i$, and
$q=\sum_{ij}a_i b_j(1+\mathbf1_{i=j})$. Lemma 3.2 of Cucker–Krick–Malajovich–Wschebor gives the degree as $D[n+(\sum_i a_i-1)\sum_i b_i]=Dq$, using $\sum_i a_i b_i=n-\sum_i b_i$. If $g$ is a standard real Gaussian vector in dimension $n$, radial independence and $\mathbb E\|g\|^2=n$ transform (1) to
\[
  V=\sqrt{2D}\,\mathbb E\sqrt{\Big(\sum_i a_i g_i^2\Big)
                                      \Big(\sum_j b_j g_j^2\Big)}.
\]
Cauchy–Schwarz bounds the expectation by $\sqrt{\sum_i a_i\sum_j b_j}\le\sqrt q$. For the other direction, put weights $w_{ij}=a_i b_j(1+\mathbf1_{i=j})/q$ on pairs. By concavity of the square root,
\[
  \frac{V}{\sqrt{2Dq}}\ \ge\
       \sum_{ij}w_{ij}\frac{\mathbb E|g_i g_j|}{\sqrt{1+\mathbf1_{i=j}}}
       \ \ge\ \frac{2}{\pi}.
\]
The diagonal summands before weighting equal $1/\sqrt2$, and off the diagonal they equal $2/\pi$. For the upper constant take equal fixed degrees and $n\to\infty$. For the lower constant take $n=2$ and degrees $(2,k)$ with $k\to\infty$. After normalization by $\sqrt q$ the integrand converges to $|g_1g_2|$ and is bounded by a constant times $\|g\|^2$. Thus its expectation tends to $2/\pi$. For every admissible finite list at least one $a_i b_i$ is positive, so both bounds are strict: the upper comparison discards $\sum_i a_i b_i$, and the lower comparison has a positive diagonal weight of value $1/\sqrt2>2/\pi$. Equation (5) compares normalized real hypersurface volume with complex algebraic degree. The square-root law for the expected number of roots of a single system is a different identity. [Complex discriminant degree, Lemma 3.2](https://arxiv.org/pdf/0909.4101)

## Grassmann optimization

Write $U(t)$ for the transpose of the frame, so $U^\top U=I$ and $\Pi=UU^\top$. A time-dependent orthogonal change of frame gives a horizontal lift $U^\top\dot U=0$ by solving a linear ODE with skew coefficient. At each time the common-bank coefficient map $f\mapsto U(t)^\top f$ is surjective since $U(t)^\top U(t)=I$. Thus the marked transversality and the exclusion of simultaneous folds apply to these paths too. At fixed time the bank projections onto the row space and its orthogonal complement are independent Kostlan fields. The conditional covariance of $a$ in this gauge is $\dot U^\top\dot U/p$, and its independence from $B,h$ survives. Applying (4) gives intensity $(V/\pi)\Phi(s(T))$, where $T=(I-\Pi)\dot U$ in any frame and $s$ lists singular values. The sphere average of Euclidean norms defines a symmetric gauge norm $\Phi$.

Neretin's triangle inequality for principal angles and symmetric gauge norms makes $\Phi(\theta)$ a distance. For neighboring frames, the sines of their principal angles are the singular values of $(I-\Pi(t))U(t+dt)$. Hence the infinitesimal metric is $\Phi(s(T))\,|dt|$, by first-order expansion. The triangle inequality and subdivision give the lower bound in (3). Principal vectors realize it by independent constant-speed rotations through angles $\theta_j$ in mutually orthogonal two-planes, keeping common vectors fixed. See Theorem A and Corollary 14. [Neretin, *On Jordan angles and triangle inequality in Grassmannian*](https://arxiv.org/abs/math/0005059)

For orthogonal endpoints there is also a direct rigidity argument. In the horizontal frame, the cost divided by $V/\pi$ is the sphere average of the lengths of $t\mapsto U(t)\ell$. Each of these unit paths joins orthogonal vectors and has length at least $\pi/2$. At equality continuity in $\ell$ gives equality for every $\ell$. Thus each image lies on the unique minimizing quarter-circle from $U(0)\ell$ to $U(1)\ell$ in its forward order. In particular $U(t)$ has no component outside the two endpoint spaces. Both $U(0)^\top U(t)$ and $U(1)^\top U(t)$ send each vector into its span and therefore are scalar (apply the map to basis vectors and their pairwise sums). Their scalars are nonnegative and have squares summing to one. Consequently
\[
                 U(t)=U(0)\cos\beta(t)+U(1)\sin\beta(t),
       \qquad 0\le\beta(t)\le\pi/2
\]
for a common nondecreasing $\beta$. Conversely every such path attains the minimum.

## Birth-rooted and time-rooted continuation

On the stationary projective pencil of period $\pi$, let $Z_\infty$ count the sheets over one time on components of the real root curve without folds. Each such component covers the time circle. All other components split at folds into regular arcs running forward from a birth to a death, with angular lengths $L>0$ measured on the lifted time line. Compactness, transversality and the implicit function theorem give a compact smooth one-manifold even at the folds. An arc may wind more than once.

Define the newborn-branch law by summing over the arcs born in a period and dividing the expected counting measure by the expected number of such arcs, $\pi R({\bf1})$. Count both branches of each birth. A time-rooted real zero has the law obtained by summing over all real zeros at a fixed time and dividing by the expected number $\sqrt D$ (the Kostlan–Shub–Smale square-root law). This sampling weights each system by its number of real roots. Integration in time and stationarity then give, with $R=R({\bf1})$,
\[
 \mathbb E_{\rm birth} L=\frac{\sqrt D-\mathbb E Z_\infty}{R},
 \qquad
 \Pr_{\rm root}\{\text{forward fold within }s\}
       =\frac{R}{\sqrt D}\mathbb E_{\rm birth}\min\{s,L\}
 \quad(s\ge0).
\]
Indeed an arc contributes $L$ to integrated sheet count and $\min\{s,L\}$ to integrated count within forward time $s$ of its death, counting all sheets at each time. Unfolded sheets contribute $\pi Z_\infty$ to the first integral. The initial slope of the second probability is exactly $R/\sqrt D$ by dominated convergence. In equal degree the mean newborn lifetime is at most $\pi/(n\sqrt{2(1-1/p)})$. Markov’s inequality bounds the probability that such a newborn branch lasts a quarter turn by $\sqrt{2}/(n\sqrt{1-1/p})$. This probability refers to a branch sampled at birth. [Square-root law and related root counts](https://arxiv.org/abs/math/9501224)

## Relation to prior work

Cucker, Krick, Malajovich and Wschebor identified $\widetilde\kappa$ with reciprocal relative distance to the real ill-posed set in Theorem 1.1 of Part II. Their Corollary 1.4 gives a nonasymptotic upper tail. Part III, Theorem 1.2, for $n\ge3$ and degrees at least two, bounds the tail in terms of the input dimension and the square root of the Bézout number. Equation (2) determines the leading coefficient for arbitrary fixed degrees and dimension. The Gaussian distribution here is isotropic for the direct-sum Euclidean norm used in the distance theorem. [Condition theorem, Part II](https://arxiv.org/abs/0909.4101) · [Probabilistic analysis, Part III](https://arxiv.org/abs/1007.1597)

Ancona studies asymptotic critical-point counts for a pencil of two sections of one real line bundle, including pencils on curves and in higher-dimensional varieties. On the projective line these correspond to the scalar pencil's ramification points. The marked-system calculation here treats systems in arbitrary dimension and allows independent row speeds. The metric ingredient of (3) is Neretin's Grassmann inequality cited above. [Ancona, *Expected number and distribution of critical points of real Lefschetz pencils*](https://www.numdam.org/item/AIF_2020__70_3_1085_0/)

Hauenstein, Hills, Sommese and Wampler give the equal-degree complex branch-count bound in Theorem 2 and examine real and complex pencils of quadrics numerically in §5.1. Their companion paper establishes generic complex ramification counts and simplicity under geometric hypotheses. For the Kostlan model, (1) gives the expected count on the real parameter line. For example, at six quadrics the generic complex count is 1,344 and the real expectation is 48. [Branch points of homotopies](https://www3.nd.edu/~jhauenst/preprints/hhswBranchPointsI.pdf) · [Ramification points of homotopies](https://doi.org/10.1515/advgeom-2025-0025)

For complex systems Lairez gives a deterministic polynomial-average-time solver. For real Kostlan systems Subag studies concentration of the root count or volume of a single system. [Lairez, 2017](https://arxiv.org/abs/1507.05485) · [Subag, *Concentration for the zero set of large random polynomial systems*](https://arxiv.org/abs/2303.11924)

Write $d$ for the number of homogeneous coordinates. Montanari and Subag's Theorem 2 treats $p_{\max}\le d^2$ with $\lfloor d-A\sqrt{d\log d}\rfloor$ equations. Their Theorem 3 gives a multiscale algorithm for $d-1$ equations of general degrees; its complexity estimate yields a polynomial bound in the high-degree regime of their Theorem 1. Their subsequent Lipschitz-hardness results study energy barriers for Lipschitz solvers. The present theorems concern Gaussian homotopies specified independently of their sampled banks, and a global real condition number. Neither formula imposes a complexity bound on an adaptive single-root algorithm. [*On Smale’s 17th problem over the reals*](https://arxiv.org/html/2405.01735v2) · [*Tight Lipschitz Hardness for Solving Random Polynomial Equations*](https://arxiv.org/abs/2611.28390)

## Reproduction

Run the two standard-library verifiers from this directory.

```sh
python3 -E -B -O verify.py
python3 -E -B -O independent.py
```

The checks include covariance conditioning, cofactor moments, projective volume factors, degree comparisons, motion of the row frame, and branch counts with winding. The proofs establish the geometric and probabilistic assertions in all dimensions. See the [audit record](audit.md) and the prior-art searches on [real condition numbers](prior-work.md), [homotopies](prior-homotopies.md), and [discriminant degrees](prior-square-root.md).
