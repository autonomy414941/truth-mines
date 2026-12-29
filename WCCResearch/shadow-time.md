# Lorentzian distance controlled by balls containing the initial causal shadow

**Paper proof for audit, 29 December 2026.** The bound concerns time separation in the **full** development. There is no restriction on where competing curves travel. Only the starting point is required to be in the asymptotically flat end. In particular there is no hypothesis on the late lapse, no maximality of the initial slice, and no assumption that the interior disperses or is shielded. A separate argument in [terminal-jang.md](terminal-jang.md) addresses interior starting points. These are necessary restrictions for the generic-data problem. They give no lower bound on the post-crossing affine lifetime of the incoming front.

## 1. The estimate

Let $(M,\mathbf g)$ be smooth, globally hyperbolic, four dimensional and vacuum. The proof also works under timelike convergence. Let $\Sigma$ be a smooth spacelike Cauchy hypersurface with one marked Euclidean end, and $T$ its future unit normal. Use $k(X,Y)=-\mathbf g(\nabla_X T,Y)$. In the marked end assume only
$$
        |g-e|\le B/r,\qquad |\partial g|+|k|\le B/r^2,\qquad r=|x|.
                                                                    \tag{1}
$$
Here $g$ is the induced metric and $e$ Euclidean. For simplicity use $\Sigma=\mathbb R^3$ as in the marked problem. Distances denoted by $d$ are ambient Lorentzian time separations, zero outside chronological order. For $y\in J^+(\Sigma)$ write $K_y=J^-(y)\cap\Sigma$. One can also use a terminal indecomposable past $Q$ with compact trace, with
$$
         K_Q=\overline{Q\cap\Sigma},\qquad d(x,Q)=\sup_{y\in Q}d(x,y).
$$
The same bounds apply since $K_y\subset K_Q$ for every $y\in Q$ above the slice, by push-up.

**Theorem 1.** There are $r_*,R_*,C$ depending only on (1) and where it starts such that the following holds. Let $R\ge R_*$, $c\in\mathbb R^3$ and $K_y\subset\overline B_R(c)$. For $x\in K_y$ with $r\ge r_*$,
$$
 d(x,y)^2\le R^2-|x-c|^2+C R\big(1+(1+\log R)\log(3R/r)\big)
                      \qquad (|c|\le 2R).                           \tag{2}
$$
There are two refinements.

* For $|c|\le(1-\delta)R$, $0<\delta\le1$, the error on the right can be replaced by $C_\delta R(1+\log(3R/r))$. The threshold for $R$ can depend on $\delta$.
* For $|c|>2R$ the bound is $(1+C/R)(R^2-|x-c|^2)$. Thus no compact region of the initial slice needs to be reached by these balls.

In the first regime, including $c=0$, the resulting bound on time separation is $R+O_\delta(\log R)$ even if $x$ stays in a fixed exterior annulus. On macroscopic annuli $r\ge aR$, $a>0$, the error in the **square** is $O_a(R\log R)$ without an eccentricity restriction and $O_{a,\delta}(R)$ under the first refinement. Near the outer edge there is a relative version vanishing on that edge, proved in §4.1 below. A uniform two-jet neighborhood of the initial data suffices for uniformity of the constants. In Euclidean Minkowski data $K_y$ is the ball centered at the spatial coordinate of $y$ of radius its time coordinate. For that ball the leading term is exact.

## 2. A test at a maximum on the initial slice

We use a spacelike graph in the five-dimensional product. The product converts length into null generation. Compare [Minguzzi, Ohanyan and Takahashi, Sections 3–4 and 8](https://arxiv.org/abs/2612.21104v2), who use this device for time separation near trapped patches and for Busemann comparisons. Here we test a graph over the initial data against the distance to an arbitrary fixed event, and solve the requisite inequality on the end.

Write
$$
 \nu=\sqrt{1+|Df|_g^2},\qquad
 P=g^{-1}-\frac{D^gf\otimes D^gf}{\nu^2},\qquad
 \mathcal J_k(f)=\operatorname{div}_g(D^gf/\nu)+P:k .
$$
$Df$ denotes the coordinate covector and $D^gf$ the gradient. The colon is tensor contraction. In particular $\nu\mathcal J_k(f)=P:(D_g^2 f+\nu k)$.

**Lemma 2.** If $f(x)+d(x,y)$ has a local maximum on the slice at $x$ with $d(x,y)>0$, and $f$ is smooth there, then
$$
                      \nu\mathcal J_k(f)(x)\le 3/d(x,y).             \tag{3}
$$
A smooth lower support for $f$ at the point can be used in place of $f$.

*Proof.* Let $\alpha$ be a unit-speed future maximizing segment from $x$ to $y$ of length $l>0$. The null lift $(\alpha(t),f(x)+t)$ in $(M\times\mathbb R,\mathbf g+dz^2)$ is achronal from the local graph $z=f$. Otherwise some nearby $(x',f(x'))$ reaches the lifted endpoint timelike. Its projection has Lorentzian length strictly greater than $|l+f(x)-f(x')|$, contradicting the maximum. Generation on every prefix follows by push-up. The graph has codimension two and is spacelike, so first variation gives orthogonality. The initial vector of the lift is
$$
                       \nu T-D^g f+\partial_z .
$$
For the normalization $L=T-D^gf/\nu+\partial_z/\nu$, the affine length is $\nu l$. The graph has induced metric $g+df\otimes df$ with inverse $P$. Its null second form for $L$ on the graph tangent vectors $X+df(X)\partial_z$ is $-k-D_g^2 f/\nu$. The derivative of the rescaling contributes nothing by orthogonality. Thus the expansion at the start is $-\mathcal J_k(f)$. Null convergence holds in the product by timelike convergence and continuity. The null Raychaudhuri inequality in screen dimension three forces initial expansion at least $-3/(\nu l)$ since a focal point strictly before the endpoint is impossible. This is (3). A lower support preserves the maximum. The distance itself need not be differentiable. $\square$

Consequently an upper bound $U>0$ with
$$
                      U\nu\mathcal J_k(-U)>3                       \tag{4}
$$
cannot be exceeded at a positive interior maximum of $d(\cdot,y)-U$. At such a maximum $d>U$, so the strict sign in (4) could even be weakened to equality. Where needed we use a smooth lower support for $-U$ in (4).

## 3. Exact cancellation and a radial correction

Put $X=x-c$ in the marked chart. For $a\ge1$ constant and a positive function $S$ define
$$
 U=\sqrt{S^2-a|X|^2},\qquad f=-U,\qquad W=aX-S\,DS,\qquad
 L=\sqrt{U^2+|W|_g^2},
$$
with $X$ in the formula for $W$ lowered by $e$. Use this where the radicand is positive. Then $Df=W/U$, $\nu=L/U$. With $(\Gamma W)_{ij}=\Gamma^p_{ij}W_p$, direct differentiation gives
$$
 \begin{split}
 U D_g^2f&=a e-DS\otimes DS-S\partial^2 S+Df\otimes Df-\Gamma W,\\
 U\nu\mathcal J_k(f)-3
    &=P:\left(ae-g-DS\otimes DS-S\partial^2 S-\Gamma W+Lk\right).
 \end{split}                                                        \tag{5}
$$
The second identity uses $P:(g+Df\otimes Df)=3$. It remains uniform even at very large boosts. Bounding the Hessian in the first line before taking the trace would lose this cancellation.

For $|c|>2R$ the entire ball has $r>R$. Take $a=1+C/R$, $S=\sqrt a\,R$ and $R$ large enough that $a\le2$. The three errors from $e-g,\Gamma W,Lk$ in the second line have size at most $C_B/R$ since $|W|+L\le C'R$ and $P$ is bounded. Also $P:e\ge1$ for large $R$, since $P:g=2+\nu^{-2}$. Choosing $C>C_B$ gives (4). On the edge $U=0$, but $d=0$ there as $I^-(y)$ is open and $K_y$ lies in the closed ball. Taking a positive maximum on the compact shadow proves the far-ball bound.

For the remaining cases use $a=1$. Fix a large $r_0$ in the end, depending only on (1), and put $r_1=2r_0$. We work on $r>r_0$. Let $0\le\delta\le1$ and suppose $|c|\le2R$ if $\delta=0$ or $|c|\le(1-\delta)R$ otherwise. Put $D=\max(r_1,\delta R/2)$. For $R$ large define
$$
 h(r)=
  \begin{cases}
    \tfrac12\log((r-r_0)/r_0), & r_0<r< r_1,\\
    \log(r/r_1)+\tfrac12\log_+^2(r/D), & r\ge r_1 ,
  \end{cases}
 \qquad S=R+A(1+h(3R)-h(r)).                                      \tag{6}
$$
Here $\log_+ t=\max(\log t,0)$. The coefficient $A$ will be fixed, independently of $R$. The profile is increasing and $C^1$. For $|X|\le R$ we have $r\le3R$, $S\ge R+A$, and $U$ tends to infinity at the inner sphere. It is this last fact that allows complete freedom in the spacetime interior.

## 4. Verification of the inequality

Constants denoted $C_B$ can change from line to line and use only (1). We increase $r_0$ first, then choose $A$ (possibly depending on $\delta$), and finally increase the lower bound for $R$. Write $n=Dr$ and $b=A h'(r)$. On the whole comparison region
$$
 W=X+S b n,\qquad |W|+L\le C S(1+b),\qquad
 \left|P:(e-g-\Gamma W+Lk)\right|
       \le C_B\left(r^{-1}+S(1+b)r^{-2}\right).                    \tag{7}
$$
Since $P$ is a positive form on covectors, $P[W,W]\le U^2$ and $|X|\le S$ imply
$$
                 P[n,n]\le C/b^2,\qquad 0<P\le g^{-1}.               \tag{8}
$$
Also $P:e\ge2-C_B/r$ and $P[n,n]\le1+C_B/r$. In (5) the desired positive term is $S A P:\partial^2 h$ and the remaining negative term is $-b^2P[n,n]$.

**Inner part.** For $r_0<r<r_1$, $b=A/(2(r-r_0))$. Thus
$$
  S A P:\partial^2 h
     =\frac{S b}{r}\left(P:e-P[n,n]-\frac{r}{r-r_0}P[n,n]\right)
     \ge \frac{S b}{r}.
$$
Indeed $b\ge A/(2r_0)$ and $r/(r-r_0)=2rb/A$, so (8) makes the subtracted terms as small as desired for $A/r_0$ sufficiently large. By increasing $r_0$ first to dominate the constants in (7), then $A/r_0$, the displayed lower bound dominates (7) strictly as well as $b^2P[n,n]\le C$. This estimate is uniform all the way to the pole.

**Logarithmic part.** For $r\ge r_1$ put $H=1+\log_+(r/D)$ and $m=0$ for $r<D$, $m=1$ for $r>D$. Then $b=AH/r$ and
$$
       r^2 P:\partial^2 h=H(P:e-2P[n,n])+m P[n,n].                  \tag{9}
$$
For $m=1$ this is at least $1-C_B H/r\ge 1/2$ by the two separate bounds on $P:e$ and $P[n,n]$, using $H/r\le 1/r_1$. This gain at large tangential boosts is the purpose of the squared logarithm. With only $\log r$ the Euclidean trace at a tangential boost would be $\nu^{-2}$.

For $m=0$ one has $\delta>0$, $H=1$ and $|X|\le(1-\delta/2)R$. In particular $U/S\ge c_\delta>0$. For $b$ larger than a fixed numerical $b_*$, (8) implies $P:e-2P[n,n]\ge1$. For $b\le b_*$, we have $\nu=L/U\le C/c_\delta$ and
$$
 P:e-2P[n,n]\ \ge\ \nu^{-2}-C_B/r .
$$
Here $r\ge A/b_*$, so the latter lower bound is strictly positive with a margin depending on $\delta$ once $A$ is sufficiently large.

For $m=1$ and for $m=0$ with $b>b_*$, (7) divided by $SA/r^2$ is bounded by
$$
                    C_B\left(4/A+H/r\right)
$$
since $r\le3R\le3S$. In the remaining case use $C_B(4+b_*)/A$ against the smaller positive margin. Finally $b^2P[n,n]$ divided by $SA/r^2$ is at most $C A H^2/S$, which tends to zero uniformly as $R\to\infty$. This proves (4).

At a join either a smooth extension of the branch of smaller radial second derivative supplies a lower support for $f$, or one can use the common first jet of $h$ and a radial quadratic with second derivative strictly smaller than the two one-sided derivatives. This last polynomial lies below $h$ locally, and $f$ is increasing in $h$. Use the strict margin for (4) and a sufficiently small decrease. This handles the case $D=r_1$ as well.

If the comparison failed, $d(\cdot,y)-U$ would attain a positive maximum on $K_y$ away from $r=r_0$. The maximizing point is in the open chronological past, hence interior to the ball and to the shadow relative to $\Sigma$. Lemma 2 contradicts (4). This proves even
$$
              d(x,y)\le\sqrt{S(r)^2-|x-c|^2}\qquad(r>r_0).           \tag{10}
$$
For $r\ge r_*=r_1$, the difference $h(3R)-h(r)$ is bounded by
$(1+\log(3R/r_1))\log(3R/r)$. For $\delta>0$ one can use $(1+\log(6/\delta))\log(3R/r)$. Since $S-R=o(R)$ uniformly there, (10) proves Theorem 1. In particular the square of the logarithm in the uniform estimate is a **difference of squares** in (6). Replacing it by $\log^2(3R/r)$ would not follow at fixed $r/R$.

### 4.1. Preserving the zero on the outer edge

For any fixed $\sigma\in(0,1)$ and $r\ge\sigma R$, the proof gives the stronger bound
$$
 d(x,y)^2\le (1+C_\sigma(1+\log R)/R)\,(R^2-|x-c|^2) .               \tag{12}
$$
The logarithm can be dropped for $|c|\le(1-\delta)R$, $\delta>0$ fixed, at cost of a $\delta$-dependent constant. Thus for balls satisfying this last restriction, and all $r\ge r_*$, one has
$$
 d(x,y)^2\le\left(1+\frac{C_\delta}{R}(1+\log(3R/r))\right)
                        (R^2-|x-c|^2).                              \tag{13}
$$
Indeed for $r<\delta R/2$ the uncorrected square on the right is at least $c_\delta R^2$, so (2) with its first refinement suffices. The case $|c|>2R$ of (12) has already been covered.

To prove (12) for $|c|\le2R$, choose a smooth nonincreasing cutoff $\chi$ equal to one through $1/2$ and zero from one on, with values in $[0,1]$. Write $E_R=1+\log R$ in the uniform case and $E_R=1$ under the $\delta$ restriction. In (5) use
$$
 a=1+D_* E_R/R,\qquad
 S=\sqrt a R + A\chi(r/(\sigma R))(1+h(3R)-h(r)).
$$
Use (6) for $h$. On the inner part where $\chi=1$ the previous proof applies directly, with the extra nonnegative term $(a-1)P:e$ in (5). Indeed $a\le2$ for large $R$ and $|aX|\le\sqrt 2 S$, so (7)–(8) still hold, and where $|X|\le(1-\delta/2)R$ the lower bound on $U/S$ still holds. Constants in choosing $r_0,A$ can be fixed for that whole range of $a$ in advance of choosing $D_*$. On $r\ge\sigma R/2$,
$$
 |DS|\le C E_R/R,\qquad |\partial^2 S|\le C E_R/R^2,\qquad
 S+|W|+L\le C R .
$$
The constants depend on $\sigma,A,B$ and, in the refined case, on $\delta$. They are independent of $D_*$ under $a\le2$. Thus every other term in (5) besides $(a-1)P:e$ costs at most $C E_R/R$. Choose $D_*$ larger. At a nonsmooth join of $h$ the same one-sided lower support argument works, since the coefficient of $h$ in $-S$ is nonnegative. At a point of the edge where $U=0$ the distance vanishes. The maximum comparison now proves the result because $\chi=0$ for $r\ge\sigma R$.

For example, in the normalization $T-N$ of an incoming generator from $x_0\in\partial B_R(c)$ that stays on the true dependence boundary, let its affine parameter to an event $y$ be $l$. The shadow at $y$ is contained in the closed ball. Move the foot from $x_0$ a small distance $s$ along the inward $g$-unit normal. Then
$$
                  d(x_s,y)^2\ \ge\ 2ls+o(s).
$$
One way to see this without assuming a regular cut at $y$ is to vary the given segment with endpoint fixed. Use a parallel variation field from the initial displacement multiplied by $1-t/l$ along the affinely parametrized null segment. Realize the variation with the prescribed starting curve by adjusting the second-order term. The derivative of the squared speed at zero displacement is the constant $-2/l$, so these curves are future timelike to first order and give the displayed bound. On the other hand $R^2-|x_s-c|^2=2R\lvert D r_c\rvert_g(x_0)s+O(s^2)$, where the norm denotes the metric norm of the differential of the radial function $r_c=|x-c|$. Thus (12) implies $l\le R+O_\sigma(\log R)$ for a macroscopic foot, and $R+O_{\sigma,\delta}(1)$ under the $\delta$ restriction. Direct null focusing gives a bound here too. The comparison above controls time separations throughout the shadow in addition to this boundary check.

## 5. A bound from the shape of the shadow alone

The following form needs neither spherical shadows nor a preferred center. Take a sequence of events or compact-trace terminal pasts $q_i$, positive scales $\lambda_i\to\infty$, and points $x_i\in K_{q_i}$ with $|x_i|\ge r_*$. Suppose
$$
       \lambda_i^{-1}K_{q_i}\longrightarrow K,\qquad
       \lambda_i^{-1}x_i\longrightarrow x\in K
$$
in Hausdorff and Euclidean distance respectively, with $K$ compact. The spacetime may vary with a common end bound. Then
$$
 \begin{split}
 \limsup_i\frac{d(x_i,q_i)^2}{\lambda_i^2}
    &\le \inf_{z\in\mathbb R^3}
       \left(\max_{w\in K}|w-z|^2-|x-z|^2\right)\\
    &=\max\left\{\sum_{j=1}^4 a_j |w_j-x|^2:
         w_j\in K,\ a_j\ge0,\ \sum a_j=1,\ \sum a_j w_j=x\right\}.
 \end{split}                                                       \tag{11}
$$
For any fixed $z$ use a ball with center $\lambda_i z$ and radius $\lambda_i(\max_K |w-z|+\epsilon)$, then let $\epsilon$ decrease. This proves the inequality, including for a singleton limit. To see the equality, consider the compact convex hull of the lifted set $(w,|w-x|^2)$ in $\mathbb R^4$. At base point $x$ the upper endpoint is the maximum of the indicated average over all representing probabilities. Every affine majorant bounds this height above. Conversely strictly separate a point vertically above that endpoint from the convex hull. Its separating covector has positive vertical component since the endpoint lies in the hull, so it gives an affine majorant below the chosen point. Taking the infimum over slopes gives the expression in the first line, by expanding the squares. The endpoint lies on a supporting hyperplane. Its representation uses at most four points by the affine-dimensional Carathéodory theorem in that face.

Thus at an extreme point of the convex hull the scaled elapsed proper time tends to zero. If $K$ is the full closed ball $\overline B_b(z)$, the bound is exactly $b^2-|x-z|^2$ by using a chord through $x$. For any limit contained in that ball the same quantity is an upper bound. In particular for $K\subset\overline B_b(bn)$, $|n|=1$, at $x=0$ one gets sublinear time, and at other points the upper bound is $2b\,n\cdot x-|x|^2$. A point remaining at a fixed marked exterior radius is allowed to have $x=0$ here. Unbounded time separation from such a point to one TIP with compact trace is impossible by (2) at a single finite radius.

## 6. Relevance and limitations

An event reached from the observed end is controlled by its actual initial causal shadow, even if travel from the initial surface is allowed to use a strongly curved core. If an alternative in a future-completeness argument produces a long timelike probe and a narrow family of possible initial shadows, (11) is a restriction on the pair. For the one-sided transfer in (10) it suffices to know inclusion of the shadow in the test ball. No assertion of equality of the shadow with a round ball is used.

The calculation does not say that an inward null segment survives, that its crossings are regular, or that it stays on a causal frontier for any prescribed extra length. It cannot by itself turn an upper bound on Lorentzian distance into the required affine lower bound. Time separation can even vanish on a complete null generator. The remaining geometric question includes how to exclude terminal alternatives that satisfy this distance bound.

[The algebra checks](check_shadow_time.py) include the exact contraction at large boosts, the radial and oblique correction signs, and the support formula for ball and polytope data. Their role is to test the formulas, not to verify the global comparison proof.
