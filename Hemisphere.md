# A hemisphere criterion for complete future null infinity with exhausting domains

**Paper theorem for audit.** The freedom to choose the initial domains in [Christodoulou A26](https://www.math.tecnico.ulisboa.pt/~jnatar/nonarxivpapers/Christodoulou.pdf) has an angular effect. Under one signed curvature hypothesis on existing free-fall prefixes, **a single open hemisphere** of infinite limiting duration suffices for the full A26 conclusion. There is no required lower growth rate near its equator. Conversely just such a hemisphere is necessary for the conclusion with domains exhausting the initial space, even allowing arbitrary shapes unrelated at different scales. The sufficient direction uses relatively compact smooth domains.

## 1. Test and theorem

Use the smooth four-dimensional vacuum hypotheses and notation of ObliqueExterior.md and ObliqueLimit.md. Thus the initial space is $\mathbb R^3$ with smooth complete data satisfying $g-I=O_8(|x|^{-\lambda})$, $k=O_7(|x|^{-1-\lambda})$, $\lambda>1/2$, in an initial Cartesian end. Fix the known complete outgoing boundary $C_0$ from a sufficiently large initial coordinate ball $B_0$ with a margin. In optical coordinates $u,v$, initially minus and plus the initial area radius, use $e_3=-2\nabla v$, $e_4=-2\Omega^2\nabla u$, $\mathbf g(e_3,e_4)=-2$, $T_o=e_4+e_3/4$. Mark the sections by $\Theta$, the angles transported along $e_3$.

Assume (1) of ObliqueLimit.md. For every fixed $D$ the signed electric tidal primitive on the unit geodesics starting at $q\in C_0$ with velocity $T_o$ is $O_D(v(q)^{-\beta})$, $\beta>1/2$, up to time $D$ on **existing** prefixes, for sufficiently late starts. Write $L(q)$ for their maximal lifetimes. The profile $D_*$ of DurationProfiles.md is equivalently
$$
   D_*(n)=\lim_{\delta\downarrow0}\ \inf
     \{L(q): v(q)>\delta^{-1},\ \operatorname{dist}(\Theta(q),n)<\delta\}.
                                                                    \tag{1}
$$
Indeed the sequential lower bound and recovery there give both inequalities. It has positive infimum.

For a proper smooth domain $B\supset\overline B_0$ say that the test of length $A>0$ holds if every generator of its future dependence boundary hits $C_0$ and runs **on the boundary** for at least affine length $A$ after that hit, using $T_\Sigma-N_{\partial B}$ initially. A sequence exhausts if every compact set is eventually inside all its domains.

**Theorem.** The following three statements are equivalent.

1. There is an $a\in S^2$ such that $D_*(n)=\infty$ for every $n\cdot a>0$.
2. There are nested smooth relatively compact domains exhausting the initial space, passing the test for lengths tending to infinity.
3. There are smooth proper domains exhausting the initial space, passing the test for lengths tending to infinity.

In particular 1 implies complete future null infinity in A26. No angular regularity of the finite values of $D_*$ beyond that in (1) is required. An equivalent version of 1 is that on compact angular subsets of some open hemisphere the observer durations tend uniformly to infinity. Yet another version under the same hypothesis is the following. On each compact subset of that hemisphere and for each fixed desired duration, all the observers there on arbitrarily late **single** sections $v=R$ exceed the desired duration. The sequence of sections can depend on the compact set and the duration. For this equivalence use recovery along every sufficiently large radius at an interior finite direction and take a small closed neighborhood of that direction.

More quantitatively, for any exhausting sequence passing lengths $A_j>0$ let $R_j$ be the minimum initial Euclidean radius of its rim, for all large $j$. Suppose a direction of such a minimizing point tends to $a$. Then
$$
                \limsup_j A_j
                    \le \inf_{n\cdot a>0}
                              \frac{D_*(n)}{2(n\cdot a)^2}.         \tag{2}
$$
This estimate is independent of the area, number of components, eccentricity and principal curvature bounds of the rims. It applies after passage to any subsequence with converging minimizing directions. We do not claim equality at finite values.

The original statement on A26 only asks for domains containing $B_0$. We make **no necessity claim** without exhaustion. For example attempts to illustrate the difference by translating large round balls can miss a short generator. In Minkowski space let the initial ball of radius $j$ have center $(c-j)a$, with $c$ larger than the reference radius $r_b$ and $j>c$. The inward normals meet at time $j$. On the far side the crossing $t=|x|-r_b$ is at $t=j-(c+r_b)/2$, leaving only $(c+r_b)/2$ until the meeting, uniformly in $j$. This example does not separate the two tests.

## 2. A support function steep on a closed hemisphere

We prove the elementary assertion needed at the equator. For every $M<\infty$ and hemisphere $n\cdot a\le0$ there exists a smooth $H>0$ on the entire sphere with
$$
       D^2H+H\sigma>0,\qquad
             |D\log H|\ge M\quad(n\cdot a\le0).                    \tag{3}
$$
Ordinary support functions linear in $n$ plus a constant need not have this property. Flattening the hemisphere by a projection valid only on its interior would also leave a gap.

Choose a unit vector $e$ perpendicular to $a$, and the orthogonal two-coordinate projection $\pi X=(X\cdot e,-X\cdot a)$. In this plane write $w(t)=(\sin t,\cos t)$ for $-\pi/2\le t\le\pi/2$, using $\pi$ in numerical expressions for the circle constant. Fix $k>M+1$, and let
$$
  Z(t)=e^{kt}\big(w(t)+k w'(t)\big),\qquad
                      f(x)=\max_t Z(t)\cdot x .
$$
The endpoint vectors are opposite multiples, so zero is in their segment and $f\ge0$. On $x=r w(s)$ with $r>0$, $f(x)=r e^{ks}$ and the unique maximizer is $s$. In fact $(Z(t)\cdot w(s))'=(1+k^2)e^{kt}\sin(s-t)$, which gives strict maximality also for an endpoint $s$. Thus $f$ is differentiable there with gradient $Z(s)$, and all neighboring gradients at differentiability points converge to this gradient by compactness and uniqueness. Where $n\cdot a\le0$ and $r=|\pi n|>0$ the restriction $f(\pi n)$ has
$$
       \frac{|D(f\circ\pi)(n)|^2}{f(\pi n)^2}
                       =\frac{1+k^2}{r^2}-1\ \ge k^2 .             \tag{4}
$$

Let $G$ be a standard planar Gaussian and $f_1(x)=\mathbb E f(x+G)$. Then $\nabla f_1$ never vanishes. Indeed $Z(t)\cdot(k,1)=(1+k^2)e^{kt}\cos t\ge0$. Thus the directional derivative of the Lipschitz function $f$ is nonnegative almost everywhere in this direction and is strictly positive on the interior of the upper half-plane. Convolution with a strictly positive Gaussian gives strict positivity at every point. In particular the gradient has a positive lower bound on each compact set, possibly depending on $k$.

For small $\varepsilon>0$ use the homogeneous convex function
$$
     \mathcal H_\varepsilon(X)
       =\mathbb E f(\pi X+\varepsilon |X|G)+\varepsilon^2|X|,
           \qquad H_\varepsilon=\mathcal H_\varepsilon|_{S^2}.
$$
For convexity observe that $(x,t)\mapsto\mathbb E f(x+tG)$ is jointly convex, even in $t$, and hence nondecreasing for $t\ge0$. The triangle inequality and convexity then apply to $t=\varepsilon|X|$. The convolution is smooth off $X=0$ since there its scale is positive. The Hessian of a degree-one convex function on tangent vectors at the sphere equals the spherical Hessian of its restriction plus the restriction times $\sigma$. The last summand thus gives the strict inequality and strict positivity required in (3).

To check the uniform gradient bound, consider any sequence $\varepsilon\downarrow0$, $n\cdot a\le0$. For $r/\varepsilon$ bounded use
$$
             H_\varepsilon(n)=\varepsilon f_1(\pi n/\varepsilon)
                                       +\varepsilon^2.
$$
The tangential projection of $\pi^*\nabla f_1(\pi n/\varepsilon)$ has norm bounded below since $r\to0$. Thus the logarithmic gradient tends to infinity in norm. For $r/\varepsilon\to\infty$ take a subsequence with the projected unit direction converging to $w(s)$. Homogeneity, Lipschitz continuity and uniqueness of the maximizer give
$$
        H_\varepsilon(n)/r\ \longrightarrow e^{ks},\qquad
           \nabla f_1(\pi n/\varepsilon)\ \longrightarrow Z(s).
$$
For the second limit use bounded convergence on the gradients of $f$ after scaling by $r/\varepsilon$, with the exceptional null sets discarded along the sequence. If $r\to0$ the tangent gradient stays bounded below. Otherwise (4) gives limiting logarithmic gradient norm at least $k$. These cases prove (3) for all sufficiently small $\varepsilon$.

Assume 1. For any fixed $A$ choose $M$ with $(1+M^2)\inf D_*/2>A$. The function (3) now gives
$$
               \min_n(1+|D\log H|^2)D_*(n)/2>A .
$$
Use the initial rims of ObliqueExterior.md (1) for this **fixed** $H$. ObliqueLimit.md (3) gives the length $A$ on all sufficiently large dilations. They contain an arbitrarily large initial ball. Apply this successively for $A=1,2,\ldots$, containing also the previous closure and the initial ball of the current integer radius. This proves 2. Clearly 2 implies 3.


## 3. Contact with an arbitrary initial complement

Suppose a sequence passes lengths $A_j>0$ and exhausts. Put $R=R_j\to\infty$ and choose a closest rim point $x_j=R a_j$, $a_j\to a$. Fix $n_0\cdot a>0$ and a small open spherical disk $U$ about $n_0$ with closure in this open hemisphere. We prove that the entire incoming boundary on the reference sheet over $U$ has a crossing graph satisfying ObliqueLimit.md (4), at least within a fixed band of radii $v\asymp R$. The constants may depend on $U$.

The initial shadow of $q\in C_0$ at $v=R/2$ is inside the initial domain. Indeed $v$ is monotone on the known side, the entire past down to $\Sigma$ lies there, and $w$ is asymptotic to initial coordinate radius. Thus these points are in the open future dependence region. On the other hand at $v=C R$ for any sufficiently large fixed $C$ and $\Theta\in\overline U$, the point is strictly timelike from $x_j$. To see this in the limiting flat scale, the point $(t,z)=(C/2,Cn/2)$ at $n\in\overline U$ has
$$
                      t^2-|z-a|^2=C n\cdot a-1>0
$$
with uniform margin. Use first the point $u=-\delta R$, $v=C R$, $\Theta=n$ at a sufficiently small fixed $\delta>0$, which still has this margin in the limit. The straight segment from the limiting initial point to that event is timelike and stays in $t-|z|\le-\delta$ by monotonicity. With a slightly enlarged compact region, scaled Cauchy stability as in ObliqueExterior.md §4 proves the timelike relation there for large $j$. The incoming generator at fixed $v,\Theta$ then reaches the claimed point, so push-up proves the assertion.

Consider any frontier point in $R/2\le v\le C R$ on $C_0$ in this disk. It is reached by an inward initial normal with initial foot $x$ satisfying
$$
                R\le |x|\le(1+o(1))v .
$$
Indeed frontier arrivals come from the closed complement by compact causal shadows, with foot on the rim by spacelike variation and first variation. The upper bound follows from $v$ monotonicity. The whole preceding normal lies in the known side. Assertion 3 of ObliqueExterior.md gives bounded energy, uniform transversality and, more precisely, the following **uniform** lower bound at these frontier points:
$$
           p(q,K)=-2\mathbf g(K,e_4)
                          \ \ge\ 2(\Theta\cdot a)^2-o(1).           \tag{5}
$$
Take any convergent subsequence of scaled initial feet $x/R\to X$, directions $\Theta\to n$, and parameters $v/(2R)\to t$. The single-ray calculation in ObliqueExterior.md gives $p\to |X|^2/(2t^2)$. Necessarily $2t\, n\cdot a\le1$. Otherwise the same timelike path from $x_j$ just constructed, now with $v/R\to2t$, makes a chronological arrival at a frontier point. Thus $|X|\ge1$ gives (5), and compactness proves uniformity.

Since each generator continues on the boundary for positive length past this crossing, it is regular and unique there. Here we use the focal-point theorem for null normals to a spacelike codimension-two surface, and the strict timelike shortcut at a corner of distinct normals. In detail a focal point strictly before a further boundary endpoint gives a timelike variation from the rim to that endpoint. Equal future tangent lines of two arrivals imply the same generator by uniqueness and the Cauchy property of the initial slice. The local smooth hypersurface of normals therefore coincides with the frontier in a neighborhood by the compact-slab argument in ObliqueExterior.md §4. This argument also works for noncompact rims since the initial shadow of a common slightly later point is compact.

At fixed $\Theta$ the increasing $v$ vector tangent to $C_0$ differs from $e_4$ by an angular vector of norm $O(R^{-\nu})$ by (5) of ObliqueExterior.md and angular metric comparison. Its pairing with $K$ is strictly negative with a uniform margin by (5) here. Thus it crosses the smooth frontier from the dependence side to the chronological future of the complement at every contact. This orientation follows since the same sign holds for future timelike vectors and $\mathbf g(K,\cdot)$ is a conormal. By the opposite endpoint signs there is exactly one contact. The implicit function theorem gives $v=G_R(\Theta)$ throughout the disk. The remaining derivatives at fixed $v$ pair with $K$ at cost at most $C_U R$ per unit angular vector, giving $|DG_R|\le C_U R$. Take a smaller geodesically convex disk if necessary. This proves the required graph comparison without assuming uniform regularity of the initial rims.

If $D_*(n_0)<\infty$, ObliqueLimit.md Theorem 2 gives points on this graph with $\Theta\to n_0$ at which
$$
            \big(2(n_0\cdot a)^2-o(1)\big)A_j
                                \le D_*(n_0)+\epsilon
$$
for arbitrary fixed $\epsilon>0$ and all large $j$. Indeed the indicated normal is achronal through any parameter less than $A_j$ in the initial normalization. Let $\epsilon$ decrease and vary $n_0$. This proves (2), including the case where the right side is infinite. For lengths tending to infinity compactness of the sphere of minimizing directions proves 1 from 3.

## 4. A finite obstruction and scope

Equivalently, the set of finite profile directions must fit in a closed hemisphere for the exhausting test. If it does not, the open sets $\{a:n\cdot a>0\}$ for finite directions $n$ cover the sphere of potential minimizing directions. A finite subcover $n_1,\ldots,n_m$ has $\min_a\max_i n_i\cdot a=\delta>0$. Formula (2) gives the uniform bound
$$
             \limsup_j A_j\le
                          \frac{\max_i D_*(n_i)}{2\delta^2}
$$
for every exhausting sequence, taking a subsequence realizing the upper limit before choosing a minimizing direction. In particular no nestedness or uniform asymptotic roundness is implicit in the necessity proof.

This criterion does not prove (1) of ObliqueLimit.md for residual data or show that the possible finite directions in a vacuum maximal development satisfy the hemisphere condition. No example with a nonconstant profile is assumed or constructed. The closed-hemisphere construction proves sufficiency even in the presence of the entire equator among the directions of finite profile.
