# Returning light from an observer arbitrarily close to a finite end

**Paper theorem for audit.** In the inextendibility alternative of ObserverExtension.md, late observers must receive their own light at arbitrarily short remaining times. For **every** sufficiently late proper emission time on each line in a residual set there is a null geodesic returning to that same line before the end. A different conclusion gives timelike geodesics between points of the line with initial velocities approaching its velocity, relative energies at arrival tending to infinity and durations asymptotic to the time on the line. Separation of the two paths holds even for homotopies through causal curves. These conditions use the causal structure in the actual spacetime. Neither simply connected initial topology nor an assumption of causal simplicity is substituted for a statement about the space of causal curves.

## 1. Results

Use the smooth four-dimensional globally hyperbolic vacuum spacetime $(M,\mathbf g)$, observer map $F$, proper time $h$, labels $q$, lifetime $L(q)$, missing graph $e(q)$ over $Q_f$, pullback $g$, unit observer $T$ and time $\tau=h+b(q)$ of ObserverExtension.md §1. In particular on existing prefixes up to the fixed height, $F$ is locally a diffeomorphism and
$$
       -T^\flat=d\tau,\quad G=g+2d\tau^2\asymp I,\quad
                          |\nabla T|_G\le C                         \tag{1}
$$
locally uniformly in the labels, all the way towards missing parameters. A causal homotopy here keeps endpoints fixed, with continuous dependence as paths, and every path future causal. One can allow constant portions. Timelike homotopies are a special case. For comparison with the global timelike one-connectedness hypothesis see [Sbierski, arXiv:1507.00601, Definition 2.13](https://arxiv.org/abs/1507.00601). The existence conclusions below will use no such global condition.

**Theorem.** Suppose $Q_f\ne\varnothing$ and $M$ admits no future extension with continuous metric in $W^{1,p}_{\rm loc}$ for some $1\le p<\infty$, as defined in ObserverExtension.md. Then on a residual set of $q\in Q_f$ the following hold, writing $\gamma=\gamma_q$ and $l=L(q)$.

1. For every $s$ sufficiently close to $l$ from below there exists $s<t_*(s)<l$ and a future null geodesic from $\gamma(s)$ to $\gamma(t_*(s))$ not causally homotopic to the observer segment. It has no conjugate point to its start strictly before arrival. For every $t_*(s)<t<l$ the future timelike paths from $\gamma(s)$ to $\gamma(t)$ have at least two classes even under causal homotopy.
2. For each such **fixed** $s$ there are $t_j\uparrow l$ and future unit timelike geodesic segments $\eta_j$ between $\gamma(s)$ and $\gamma(t_j)$, not causally homotopic to the observer segment, with durations $a_j$ satisfying
$$
 \begin{aligned}
   a_j/(t_j-s)&\to 1,\qquad
     -\mathbf g(\dot\gamma(s),\dot\eta_j(0))\to1,\\
   -\mathbf g(\dot\gamma(t_j),\dot\eta_j(a_j))&\longrightarrow\infty .
 \end{aligned}                                                       \tag{2}
$$
One may also take $s=s_j\uparrow l$ and $a_j\to0$ while retaining (2). Each $\eta_j$ maximizes length in its own causal homotopy class.
3. There are additionally returning null geodesics with emission and reception times both tending to $l$, which lift in the parameter space from the indicated emission parameters to other preimages of the reception events, with those entire lifts tending uniformly to $e(q)$. The relative boost of the two **observer** velocities at the two preimages tends to infinity. This assertion does not identify the Doppler factor of the returning light.

4. The map $t_*=f$ in part 1 can be chosen strictly increasing and locally bi-Lipschitz. For almost every sufficiently late $s_0$, set $s_{i+1}=f(s_i)$. Then $s_i\uparrow l$. For **any** choices of first returns as defined in §4 with future affine tangents $K_i$, put
$$
      B_i=\frac{-\mathbf g(K_{i,\rm rec},\dot\gamma(s_{i+1}))}
                      {-\mathbf g(K_{i,\rm em},\dot\gamma(s_i))}.
$$
They satisfy
$$
             \sum_{m=1}^{\infty}\frac{1}{B_0\cdots B_{m-1}}<\infty,
             \qquad B_0\cdots B_{m-1}\longrightarrow\infty.        \tag{4}
$$
Thus an ideal relay along this one observer, reemitting at each reception with the same energy in its rest frame, has unbounded cumulative blueshift. No growth lower bound per leg is asserted.

No return is asserted achronal between its endpoints in $M$. Those endpoints are timelike related. In particular these are not the incoming generators tested in A26. The existence of such an observer in every nonempty open label set is a necessary condition for the indicated inextendibility. Conversely, to get future metric extensions for each prescribed finite $p$, it suffices for example that on a nonmeagre subset of $Q_f$ there are emissions arbitrarily late with **no** light returning to the same worldline, or that arbitrarily late tails of the individual lines have all their pairs of endpoints timelike one-connected. Theorem 2 of ObserverExtension.md supplies (1) on a family given a bounded signed electric primitive on an open set of starts near a single incomplete timelike geodesic.

## 2. Comparing path spaces by a local diffeomorphism

Use a compact label neighborhood of a fixed end $e(q)$, strictly within the given rates and height ranges and with $h$ bounded away from zero. Work in the original parameter coordinates. Choose endpoints $a,b$ in the open side close enough to $e(q)$, with $0\le\tau(b)-\tau(a)$ sufficiently small. We use the set of all ambient future causal curves from $F(a)$ to $F(b)$ which lift to curves from $a$ to $b$ in this local domain. Only the indicated endpoints are used. For such a lift the parameter speed is bounded by $C\,d\tau$ in the sense of length measures by (1). Thus the lift has a fixed lower and lateral margin and never reaches the fixed height cutoff, by the small total $\tau$ increment. The same statements hold with slightly varying endpoints.

This set of paths is both open and closed in the compact-open topology on causal paths with those endpoints. More precisely these properties are relative to the spaces with continuously specified $a,b$, also when they vary within the above margins.

* A given compact lift has local inverse neighborhoods along it. Use finitely many successive subintervals lying in such neighborhoods with overlapping inverses at the joints. Sufficiently close paths have lifts by these same inverses, with the prescribed endpoints by local uniqueness. This proves openness.
* For closedness take a converging sequence with endpoints converging inside the ranges just specified. The lifted parameters stay in a compact subset of the **open** domain. Otherwise the fixed margins leave only a missing point as a possible exit, impossible by ObserverExtension.md §2 since ambient images stay in a compact set. On such a compact subset inverse derivatives are bounded and speed is bounded by a fixed multiple of the derivative of a smooth ambient Cauchy time. The latter is nonnegative, with primitives converging uniformly, hence the lifts are equicontinuous. A uniform limit along a subsequence gives the required lift and endpoints, with causality by local inversion.

These arguments are invariant by increasing reparametrization. In path compactness arguments below we can use a smooth Cauchy time normalized affinely on each path. Global hyperbolicity gives compact diamonds on compact endpoint ranges and bounds on coordinate speeds in this parametrization, hence subsequential compactness including varying endpoints. Every limit is causal or constant. The same openness argument works at a constant path. In particular, two paths with known lifts from the same $a$ ending at **different** preimages of the same event cannot be causally homotopic when the first fits the margins. A lift given its initial parameter is unique, by local invertibility.

## 3. Distinct timelike geodesics from the same event

Take a label with the conclusion (3) of ObserverExtension.md, a residual set. Thus there exist distinct pairs
$$
      x_j=(t_j,q),\quad y_j=(u_j,q_j),\qquad
      F(x_j)=F(y_j),\qquad x_j,y_j\to e(q),\qquad
      E_j=-\mathbf g(F_* T(x_j),F_* T(y_j))\to\infty ,
                                                                    \tag{3}
$$
where $t_j\uparrow l$. Fix any sufficiently late $s<l$. Use $a=(s,q)$ and either $b=x_j$ or $b=y_j$. Both fall under §2 for large $j$. There are timelike paths lifted from $a$ to $y_j$ of lengths tending to $l-s$. Indeed on a short fixed interval of $h$ beginning at $s$, interpolate the labels from $q$ to $q_j$ with derivative tending to zero, ending with constant label, and then follow that observer to $u_j$. The interpolation lies on a compact portion of the open domain by smooth dependence. Its length tends to the proper length on the original line. These paths are separated from the observer by §2.

Maximize length over the nonempty compact set of paths admitting the lift from $a$ to $y_j$, using upper semicontinuity of causal length. This maximum is realized by a timelike geodesic. Indeed any short piece within a convex normal neighborhood can be replaced by its local maximizing segment, remaining in the set for sufficiently short pieces by openness or directly using an inverse on that neighborhood. Thus the whole maximizer is locally geodesic, and the positive length forces timelike type. This argument also shows the maximizing property within its own causal homotopy class. Denote the unit speed maximizer by $\eta_j$ and its lifted unit tangent by $X$. Then
$$
     \operatorname{length}(\eta_j)=a_j\le\tau(y_j)-\tau(a)
                                                    \longrightarrow l-s .
$$
The lower bound above gives $a_j\to l-s$. In the lift $E=-g(T,X)\ge1$ obeys
$$
                    |d\log E/d\tau|\le C,\qquad
      \int_{\tau(a)}^{\tau(y_j)}(1-1/E)\,d\tau
                              =\tau(y_j)-\tau(a)-a_j\to0 .
$$
The derivative bound follows by (1) and the geodesic equation. The time intervals have lengths tending to a positive constant, so $\sup |E-1|\to0$. Hence the initial boost tends to one and at the end the tangent is within hyperbolic distance $o(1)$ of $F_*T(y_j)$. The triangle inequality on the future unit hyperboloid and (3) give the last conclusion in (2). A diagonal choice for successively later $s$ gives that variant too.


## 4. First return in the other set of paths

For late $s\le t<l$ distinguish the clopen set of paths from $\gamma(s)$ to $\gamma(t)$ lifting between their two **line** preimages $(s,q)$ and $(t,q)$. The time interval of this whole tail is small enough for §2. Call the complement the other set. It is open and closed also in the varying-endpoint sense of §2. We use two elementary facts.

1. A path in the other set stays in the other set when prefixed or suffixed by an observer segment within the tail. Indeed uniqueness of a lift forward on a prefix and backward on a suffix would force any full lift between line preimages to restrict to the required lift in the middle.
2. If a path in either clopen set is not a null geodesic up to reparametrization, with endpoints distinct, there is a timelike path in that same set. This also holds for a null geodesic containing a point conjugate to its initial point strictly before the end.

For the second fact one can subdivide within successive convex normal neighborhoods, using arbitrarily close piecewise geodesic approximation. Unless the path is a single unbroken null geodesic, a timelike leg can be obtained in this way, using a short chord across a corner or across a segment with timelike related ends. The timelike relation propagates through the finite chain by moving the intermediate nodes arbitrarily slightly into chronological pasts toward the starting end and into chronological futures toward the final end, beginning next to a timelike leg. This gives arbitrarily close piecewise timelike approximations with fixed endpoints. In the conjugate case use the usual local variation theorem for a null geodesic beyond a conjugate point, giving arbitrarily close timelike curves, or the negative null index variation followed by this push-up. Smoothing corners with a timelike margin is also allowed. The openness in §2 applies throughout. If a timelike path is obtained, it can be taken piecewise smooth and its endpoints can be varied a little in either time direction by short timelike replacements.

For each sufficiently late $s$ the other set is nonempty at some $t<l$ by §3. Define
$$
               f(s)=\inf\{t\ge s:\text{the other set is nonempty}\}.
$$
The infimum is attained by path compactness and closedness. At $t=s$ the only path is constant in a causal spacetime and has the required lift. Thus $s<f(s)<l$. At $f(s)$ a timelike path in the other set would persist at a slightly earlier reception, impossible. The second fact gives the null and conjugacy assertions of part 1 for every path in that set at first arrival. At any later reception the first fact with a timelike suffix and then the second give the assertion about timelike homotopies.

To see part 3, fix the second preimage $y_j$ of (3), and take the **latest** $s\le t_j$ admitting a lifted causal path from $(s,q)$ to $y_j$. We can restrict to $s$ after some fixed sufficiently late time by §3. Once again compactness and closedness give attainment, strict inequality follows from $y_j\ne x_j$, and the maximizing emission tends to $l$ since every fixed late $s$ works eventually by §3. Openness for these specified ends and the second fact imply a null geodesic without conjugacy strictly before arrival. The projected path lies in the other set by uniqueness of lifts. The entire lift converges uniformly to $e(q)$ by (1) and the vanishing difference of endpoint $\tau$ values. This proves part 3, with the distinction that first arrival in the other set and latest emission for a specified lift are two separate constructions.

## 5. Time shift and energy shift

By the first fact of §4, $f$ is nondecreasing. It is strictly increasing since prefixing a first return by a nontrivial timelike observer segment gives a path deformable to a timelike path in the other set, allowing reception to move strictly earlier. Lower semicontinuity follows from path compactness and closedness on compact endpoint ranges. For upper semicontinuity use a slightly later reception and the existence there of a timelike path in the other set, which persists at all nearby emissions.

Fix a first return from $s$ with affine tangent $K$. There is a smooth upper support $t=S(s')$ to $f$ at $s$ with
$$
              S'(s)=\frac{-\mathbf g(K_{\rm em},\dot\gamma(s))}
                               {-\mathbf g(K_{\rm rec},\dot\gamma(f(s)))} .
                                                                    \tag{5}
$$
For details, subdivide the null segment into short nonzero pieces in convex normal neighborhoods. Through each intermediate node put a short smooth future timelike curve with its own increasing parameter. At the two ends use $\gamma$ with its proper time. Given a new emission parameter, solve successively for a null leg from the preceding curve to the next. The world function in a normal neighborhood is smooth and its derivative at the later node along the timelike curve is nonzero at the given null displacement. Thus this procedure is smooth by the implicit function theorem, and gives broken future null paths in the same other set by openness and continuous variation of endpoints. Consequently the final parameter is an upper support. The two node derivatives of the world function for a leg are its affine endpoint covectors with opposite signs, times the same affine interval. The derivative of the new reception parameter with respect to the preceding emission parameter is the ratio of the two positive energies there. The intermediate energies cancel at contact since the original path was one geodesic. This proves (5).

On any compact time interval in the open tail the slopes at contact in (5) are bounded above and below by strictly positive constants. Indeed all the endpoints lie in compact portions of the line by continuity, and all null segments in a common compact diamond. The same logarithmic energy estimate in a smooth ambient temporal function used for compactness in ObserverExtension.md §2 works for null velocities normalized to unit energy at emission. The line velocities at both ends range over a compact set. Thus the ratios have the indicated bounds, say $0<c\le C$. This implies $f$ is locally bi-Lipschitz. For clarity, the upper right Dini derivative of $f$ is at most $C$ by the support. Also
$$
                 \liminf_{h\downarrow0}
                      \frac{f(s)-f(s-h)}h\ge c
$$
by the same support. Apply the elementary Dini inequality to $f(s)$ and to $f(-s)$ on the reflected interval, respectively. For a continuous function with upper right derivative at most $C$, subtract $(C+\epsilon)s$ and use that the resulting function cannot have a minimum before the right endpoint of any subinterval. This proves the required difference inequalities on each smaller compact interval.

At a differentiability point of $f$ every support gives the same derivative (5). Since all finite iterates are locally bi-Lipschitz, for almost every $s_0$ the formula holds at every $s_i=f^i(s_0)$. Continuity and $f(s)>s$ imply convergence to $l$. For any $a$ in the open tail the intervals $[f^m(a),f^{m+1}(a)]$ have disjoint interiors. Thus
$$
  \int_a^{f(a)}\sum_{m=1}^\infty (f^m)'(s)\,ds
      =\sum_{m=1}^\infty\big(f^{m+1}(a)-f^m(a)\big)
      =l-f(a).
$$
The derivatives are taken almost everywhere. A countable family of such intervals covers the tail, for example by taking $a$ rational in it. The chain rule and (5) give (4) for almost every start and simultaneously for all choices of first returns there. This proves part 4.

**Scope.** The time budget for a lift comes from fixing both of its parameter endpoints. It does not restrict an arbitrary ambient path without such a lift. In particular we have not bounded the ambient causal past of an incomplete endpoint by taking the image of a compact coordinate bottom, which can itself have missing points. The residual assertion concerns labels of this family in one spacetime. It is not an assertion about residual vacuum Cauchy data.
