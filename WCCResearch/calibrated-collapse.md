# Timelike collapse in a minimal terminal past and the rank of the terminal index form

**Research argument for audit, 29 December 2026.** Consider one minimal terminal indecomposable past $Q$ of finite height with compact trace in a smooth vacuum development as in [minimal-limits.md](minimal-limits.md). We use its remaining proper time $u$ and volume $V(s)$ as there. A ray calibrated by $u$ is future unit timelike, has lifetime $u(x)$ from its starting point $x$, and runs in $Q$ with $u$ decreasing at unit rate. The normal family from all points maximizing the height can be very small. The family treated here starts at **almost every interior point** of a spacelike cut and has no initial orthogonality requirement relative to the cut.

## 1. Result

Take the marked slice, or a smooth spacelike acausal hypersurface $S$ in its causal future. Work on a compact patch $D\subset S\cap Q$. Use $T$ for its future unit normal, $k(X,Y)=-\mathbf g(\nabla_XT,Y)$, $h=u|_S$, and write $\ell=h(x)>0$. At almost every $x$ there is a unique calibrating ray $\gamma_x$ with unit velocity
$$
             U=\nu T+D^S h,\qquad \nu=\sqrt{1+|D^S h|^2}.
$$
Use parallel orthonormal frames in $U^\perp$ along the ray. Put $\Pi X=X+\mathbf g(X,U)U$ for $X\in T_xS$. Define the symmetric initial shape $B_0$ by
$$
   \langle B_0\Pi X,\Pi Y\rangle=D_S^2h(X,Y)-\nu k(X,Y) .             \tag{1}
$$
The second derivative is the Alexandrov derivative. Let $A$ and $J$ solve $X''+\mathcal R X=0$, where $\mathcal R$ is the symmetric electric tidal matrix of this observer, with
$$
             A(0)=0,\quad A'(0)=I,\qquad J(0)=I,\quad J'(0)=B_0.
$$
The vacuum equation gives $\operatorname{tr}\mathcal R=0$. All these objects concern the actual metric up to the end of its timelike geodesic.

**Theorem 1.** At almost every foot both tensors are invertible throughout $0<t<\ell$,
$$
   C=\lim_{t\uparrow\ell}A(t)^{-1}J(t)\ \text{exists},\qquad C=C^t\ge0,
   \qquad
   A(t)^{-1}J(t)=C+\int_t^\ell (A^tA)^{-1}\,db.                    \tag{2}
$$
In the integral the point tensor is evaluated at $b$. The calibrated volume factor $j=\det J$ tends to zero. More precisely for $0<s<\min_D h$,
$$
 \int_D \nu\,\sup_{0<r\le s} j(\ell-r)\,d\mu_S
   \le \left(1-\frac{s}{\min_D h}\right)^{-3}\frac{4 V(s)}s
                   \ \longrightarrow\ 0.                        \tag{3}
$$
The right side tends to zero uniformly along the single sequence of companions in the minimal-limits theorem, on corresponding compact patches with a common positive lower bound on $h$. In particular the expansion of almost every such bundle eventually becomes strictly negative. The estimate does not require the Hessians of the companions to converge.

To state an endpoint alternative put
$$
      r=\ell-t,\qquad z=\log(\ell/r),\qquad Q_E(z)=r^2\mathcal R(t).
$$
Test the full $3$ by $3$ matrix on the logarithmic half-line. Say it has finite negative Sobolev norm on a tail if $Q_E=F'+G$ there for some $F,G\in L^2(dz)$, in distributions. Equivalently the integral pairing with smooth compactly supported matrix tests is bounded for the $H^1$ norm. This equivalence follows by extending the pairing from $(\varphi,\varphi')$ in $L^2\oplus L^2$ and using Riesz representation. Both
$$
       \int^{\ell}r|\mathcal R|\,dt<\infty,\qquad
       \int^{\ell} r^3|\mathcal R|^2\,dt<\infty
$$
are separately sufficient, the first by $H^1\hookrightarrow L^\infty$ on the line.

**Theorem 2.** At almost every foot, either this negative Sobolev norm is infinite on every tail, or there is an integer $k_0\in\{1,2,3\}$ with
$$
 \begin{aligned}
       &k_0=\dim\ker C,\qquad \det A(t)\longrightarrow a_*>0,\\
       &\log j(t)=-k_0 z+o(\sqrt z),\qquad
                           -r\operatorname{tr}(J'J^{-1})\longrightarrow k_0.       \tag{4}
 \end{aligned}
$$
In this formula $J'$ is the proper-time derivative. Each of the $k_0$ smallest singular values of $J$ has logarithm $-z+o(\sqrt z)$ and each of the others has logarithm $o(\sqrt z)$. For $k_0=3$ the ratio $j/r^3$ has a strictly positive finite limit. Under the stronger absolute integral $\int r|\mathcal R|<\infty$, $A$ converges to an invertible matrix $A_*$ and $J\to A_*C$ with exactly $k_0$ vanishing singular values, each comparable to $r$. The integer describes a geometric loss in the initial shape compared to the point index form. In particular a strictly positive gap $C>0$ on a set of positive measure forces infinite negative Sobolev norm almost everywhere on that set.

The examples below include a flat globally hyperbolic spacetime with a minimal finite-height past of compact trace and $k_0=2$, and an exact plane wave showing why smallness of all late translated profiles alone does not prove (4) from the Jacobi and collapse estimates. We do not establish a generic exclusion of minimal pasts.

## 2. The initial graph and the two Jacobi tensors

The [interior estimates](minimal-limits.md) give local semiconvexity and Lipschitz bounds. They also hold on a smooth spacelike cut by restriction in coordinates, using the local Lipschitz bound to control the additional second-order term. Differentiability fixes $U$ by the first variation against a short supporting time separation along any calibrated ray. We use points of twice differentiability and take the approximate derivative of the velocity field there. To recall why the gradient itself has the required derivative, add a local smooth quadratic to get a convex function in a chart. At an Alexandrov point, the remainder from its quadratic polynomial is $o(\rho^2)$ on a ball of radius $2\rho$. Trap each directional derivative in the smaller ball by difference quotients with step $\epsilon\rho$ on both sides. This gives gradient remainder bounded by $C\epsilon\rho+o(\rho)/\epsilon$ at differentiability points there. Let $\epsilon$ decrease after $\rho$. This argument gives a derivative relative to the differentiability set. The projection of the initial velocity derivative along $X$, paired with $\Pi Y$, is (1), since differentiating the normalization gives orthogonality to $U$, and the $T$ derivative contributes $-\nu k$. The transverse differential of the geodesic family is therefore $J(t)\Pi$. Parallel components of the variations along $U$ do not enter this formula.

Fix $0<b<\ell$. The segment to $\gamma_x(b)$ is maximizing beyond $b$. There is no conjugate point to $x$ and no competing maximizer to that event, by the index lemma and push-up past a corner. In particular the point tensor $A(b)$ is invertible. A smooth lower support for $h$ at $x$ is provided by the local branch of the distance to $\gamma_x(b)$ plus $\ell-b$. It suffices to use the smooth proper length of the timelike geodesics to that fixed event, obtained by the inverse function theorem. Its derivative gives the same $U$. Let $B_b$ denote the matrix from this support by (1). The second derivative comparison gives $B_0\ge B_b$. The normal variation of this family vanishes transversely at $b$ because the target is fixed, even though the arrival parameters vary. If $L$ is the Jacobi tensor with data $(I,0)$, then
$$
             B_b=-A(b)^{-1}L(b),\qquad J=L+A B_0,\qquad
                         A(b)^{-1}J(b)=B_0-B_b\ge0 .
$$
The Wronskians $A^t A'-(A')^t A=0$ and $A^t J'-(A')^t J=-I$ give
$$
                     (A^{-1}J)'=-(A^t A)^{-1}.
$$
Thus this difference is strictly positive definite at every proper prefix by comparison with a slightly later one, and decreases to a finite nonnegative limit. This proves (2) and invertibility of $J$. All signs use the future gradient of the remaining time. For a flat past cone at its central foot $B_b=-I/b$.

## 3. Collapse for the entire family

The map $(x,t)\mapsto\gamma_x(t)$ for the feet above and $0<t<h(x)$ is injective. At an intersection, following the other ray instead would still give equality in the remaining-time inequality. This is impossible for a timelike corner by improving a short broken piece and adding the remaining time at its end. Thus the curves agree by uniqueness, and two different starts on an acausal cut are impossible. Each ray runs without repetition.

Here are details permitting the use of the area formula. Take Borel representatives of the gradient and Hessian on the set of Alexandrov points by difference quotients. One may discard null sets. In each relatively compact chart separate points by integer bounds on the relative first derivative estimate for the gradient and a common positive radius on which it holds. One can also impose the bounds using just countably many difference quotients of $h$ by the convex comparison in §2. This covers the good set by countably many measurable pieces where the velocity is Lipschitz. Equivalently one can use the usual countable Lipschitz decomposition for approximately differentiable functions. Flow by the smooth geodesic equation on countably many compact subsets of the regular flow domain. At density points of the pieces their approximate differentials are the ones of §2. In the spacetime volume determinant only the transverse Jacobian enters, since the last column is the future unit velocity. The volume factor of $\Pi$ is $\sqrt{\det(I+D^S h\otimes D^S h)}=\nu$ in an orthonormal frame. Hence
$$
                 \int_D \nu\int_0^s j(\ell-r)\,dr\,d\mu_S\le V(s).                \tag{5}
$$
Indeed $u(\gamma_x(\ell-r))=r$. This is an injection estimate, with no coverage of the whole band assumed.

The Wronskian of $J$ with itself makes $J'J^{-1}$ symmetric. Vacuum Raychaudhuri gives concavity of $j^{1/3}$ on $[0,\ell)$, with starting value one. It has a finite nonnegative limit at the other end. Comparing its value at remaining time $s$ first with the chord to the end gives $\int_0^s j(\ell-r)\,dr\ge s j(\ell-s)/4$. Comparing to the chord from the start to the event of remaining time $r\le s$ gives the supremum factor in (3). Now apply the uniform $V(s)=o(s)$ in [minimal-limits.md, §7](minimal-limits.md). This proves Theorem 1, including almost everywhere collapse by Fatou. A positive concave radius tending to zero eventually has negative derivative.

## 4. Logarithmic index calculation

Fix one of the good rays. For $X=A$ or $J$ use dots for $t$-derivatives here and primes for $z$-derivatives. Set
$$
      S_X=\tfrac12 I+r\dot X X^{-1},\quad
      m_X=\operatorname{tr}S_X/3,\quad W_X=S_X-m_X I .
$$
The Riccati and trace equations for either matrix are
$$
       S'=I/4-S^2-Q_E,\qquad
       m'=1/4-m^2-|W|^2/3.                                          \tag{6}
$$
We use the Frobenius norm. Scalar comparison gives
$-1/2\le m\le\frac12\coth(z/2)$ for $z>0$. A value below the lower barrier forces blow-down in finite forward time. Above the upper barrier, reverse comparison forces blow-up before reaching zero. Integrating the trace equation gives a uniform bound on $\int_b^{b+1}|S|^2\,dz$ for $b\ge1$.

Assume now the finite negative Sobolev norm. Project $F,G$ to symmetric trace-free matrices. Write $L=S+F$, so that $L'=I/4-S^2-G$ weakly. This gives a locally absolutely continuous representative. Its total variation on each late unit interval is uniformly bounded and the same holds for its mean norm, hence $L$ is bounded. With $f(L)=I/4-L^2$,
$$
       L'=f(L)+E_2+E_1,\qquad E_2=LF+FL-G\in L^2,\quad E_1=-F^2\in L^1 .
$$
The bounded function $\Phi(L)=\operatorname{tr}(L^3/3-L/4)$ satisfies
$$
              \Phi'\le -|f(L)|^2/2+|E_2|^2/2+C|E_1|.
$$
Integrating shows $f(L)\in L^2$. Its norm tends to zero since $L$ is uniformly continuous on the tail by its derivative decomposition. Consequently precisely $k_X$ eigenvalues stay close to $-1/2$ and the others to $1/2$, with $k_X$ fixed on the late connected interval. Write $P_X(z)$ for the orthogonal spectral projection onto the first group. Then
$$
               S_X=I/2-P_X(z)+D_X,\qquad D_X\in L^2 .               \tag{7}
$$
Indeed the distance of each late eigenvalue to its chosen root is bounded by a constant times $|f(L)|$. We make no assertion of convergence of the eigenframe.

Put $\delta_X=3/2-3m_X$. It tends to $k_X$, since $F$ is trace-free and $f(L)\to0$. The $L^2$ error in (7) has integral in norm $o(\sqrt z)$ up to $z$, by starting Cauchy–Schwarz on an arbitrarily small tail in $L^2$. Thus
$$
 \log\det X=-k_X z+o(\sqrt z),\qquad
 \delta_X'=-\delta_X+\delta_X^2/3+|W_X|^2 .                          \tag{8}
$$
If $k_X=0$ or $3$, then $W_X\in L^2$. When $k_X=0$ the negative part of $\delta_X$ is integrable by the scalar upper barrier. The positive part satisfies $(\delta_X^+)'\le-\delta_X^+/2+|W_X|^2$ almost everywhere sufficiently late. This gives $\int|\delta_X|<\infty$ and a strictly positive finite limit of $\det X$. When $k_X=3$, write $e=3-\delta_X\ge0$. Then $e'=e\delta_X/3-|W_X|^2\ge e/2-|W_X|^2$ late, giving $\int e<\infty$. This proves the positive finite ratio assertion in that case. In particular $k_J\ne0$ by collapse.

### Why $k_A=0$

A moving eigenspace cannot be treated as a fixed one. Here is the required control. By (2),
$$
                      \int^\infty |(A/\sqrt r)^{-1}|^2\,dz<\infty.                 \tag{9}
$$
In fact $k_A=3$ is excluded even by the determinant. For a nonempty negative spectral group in (7), use that $P_A$ is locally absolutely continuous with derivative in $L^2+L^1$. This follows by differentiating a fixed resolvent contour enclosing the negative group of $L$ on the tail. The contour is uniformly separated from the spectrum. Solve $O'=[P_A',P_A]O$ from an orthogonal matrix. The coefficient is skew and $O^tP_A O=P_0$ is constant by differentiating $P_A^2=P_A$. Hence $Y=O^t A/\sqrt r$ satisfies
$$
              Y'=(I/2-P_0+E)Y,\qquad E\in L^2+L^1 .
$$
If $\operatorname{im}P_0\ne0$, there exists a nonzero solution of this vector system decaying like $O(e^{-z/4})$. Explicitly, for $0\ne v\in\operatorname{im}P_0$, solve on $z\ge b$
$$
 \begin{split}
 y(z)={}&e^{-(z-b)/2}v+
   \int_b^z e^{-(z-w)/2}P_0 E(w)y(w)\,dw\\
 &-\int_z^\infty e^{-(w-z)/2}(I-P_0) E(w)y(w)\,dw .
 \end{split}
$$
In the supremum norm with weight $e^{(z-b)/4}$ the operator norm of the two integrals is at most a constant times the sum of the tail norms in a fixed decomposition of $E$. Use Cauchy–Schwarz against the decaying exponential for the $L^2$ term. This is a contraction for large $b$, and $P_0y(b)=v$. Since $Y$ is a fundamental matrix, this would force $|Y^{-1}|$ to grow at least exponentially, contradicting (9). Therefore $k_A=0$.

It follows that $\det A\to a_*>0$ and
$$
                     \|A\|+\|A^{-1}\|\le \exp(o(\sqrt z)),
$$
the latter by integrating $A'=D_A A$ and the corresponding inverse equation. In (2), bound the tail integral between $r\exp(-o(\sqrt z)) I$ and $r\exp(o(\sqrt z)) I$. For the lower bound keep just $[z,z+1]$ and use the estimate for $A$. For the upper bound integrate $\ell e^{-w}\exp(\epsilon\sqrt w)$ from $z$ onward and then take $\epsilon$ arbitrarily small. The eigenvalue min-max principle applied to $C$ plus this integral, followed by multiplication by $A$, gives the stated singular value asymptotics with $k_0=\dim\ker C$. Comparing determinants in (8) proves $k_J=k_0$.

Finally if $\int^\ell r|\mathcal R|\,dt<\infty$, the Duhamel formula for $A$ with kernel $t-b\le\ell-b$ and Gronwall give boundedness, then convergence by dominated convergence. Its limit is invertible by the determinant assertion. The integral term in (2) is then $r((A_*^tA_*)^{-1}+o(1))$. This proves all of Theorem 2. $\square$

## 5. Tests and scope of the integer conclusion

### Flat quotients

There are simple vacuum models of the smaller integers. None has the marked asymptotically flat end of the problem. For $m=1,2$ take
$$
        -dT^2+T^2 d\chi^2+|dy|^2+|dw|^2,\qquad
       T>0,\quad y\in\mathbb R^m,\quad w\in\mathbb R^{2-m},
$$
with future direction $-\partial_T$. Quotient $(\chi,y)$ by the lattice generated by $(1,\alpha)$ and $(0,\mathbb Z^m)$, choosing $1,\alpha_1,\ldots,\alpha_m$ rationally independent. For $m=1$ one may take $\sqrt2$ and for $m=2$ take $(\sqrt2,\sqrt3)$. The metric is flat by the Milne transformation $(T\cosh\chi,T\sinh\chi)$ and descends. Constant $T$ slices are Cauchy by the speed bounds on every band bounded away from zero and infinity. Use $T=1$ for the initial slice.

The set $Q=\{T>|w|\}$ is a minimal TIP of height one with compact trace, and
$$
                          u=\sqrt{T^2-|w|^2}.
$$
In fact for any sequence in $Q$ with $T'\to0$, the later $w'$ tend to zero. For any fixed initial point with $T>|w|$ and $\epsilon>0$, choose lifts of the later points so $|\Delta y|<\epsilon$ and $|\Delta\chi|\le C_\epsilon$ uniformly. This follows by the density of the translations by $\alpha$ on the torus, taking a finite net by compactness after first reducing $\Delta\chi$ modulo $1$. In the flat cover the squared proper time of the straight connector, when timelike, is
$$
                 T^2+(T')^2-2TT'\cosh(\Delta\chi)
                                  -|\Delta y|^2-|\Delta w|^2.
$$
The straight segment lies in the future Milne wedge of the covering Minkowski coordinates by convexity, traversed toward smaller $T$. For small enough $\epsilon$ this proves chronology eventually and then the lower bound in the distance limit. Projection to $(T,w)$ gives the upper bound and rules out any extra chronological predecessors of $Q$. Every future endless curve staying in $Q$ has $T'\to0$. These observations give the TIP, minimality and the formula for $u$, the last also by the reverse triangle inequality in $(T,w)$. The calibrated rays keep $\chi,y$ fixed and shrink $(T,w)$ proportionally to $r$. In a parallel frame $A=tI$ and $J$ has one factor $r/\ell$ in the $\chi$ direction, $2-m$ such factors in the orthogonal complement of the velocity within $(T,w)$, and $m$ factors one in the $y$ directions. Thus $k_0=3-m$. For $m=1$ this is a proper past with two lateral boundary components. For $m=2$ the past is the entire cosmological spacetime. For the integer three one can take the past of the excised point in [the flat check](minimal-limits.md), where the larger smooth vacuum development exhibits its removability. These tests distinguish the local statement from an exclusion in maximal one-ended vacuum developments.

### Why vanishing translated profiles do not imply the integer conclusion

Here is an example at the level of timelike Jacobi data, realized on an actual vacuum geodesic. Set $\ell=1$, $0<c<1/16$, $q(z)=c/\sqrt{1+z}$ and $Q_E=\operatorname{diag}(q,-q,0)$. Use the plane wave
$$
           -2\,dt\,dv+dx_1^2+dx_2^2
        -\frac{q(-\log(1-t))}{(1-t)^2}(x_1^2-x_2^2)\,dt^2 .
$$
Use $0\le t<1$ with a small open extension to the past. The transverse Laplacian of the profile vanishes. On $v=t/2,\ x=0$ the parameter $t$ is proper time. The transverse coordinate vectors and $\partial_t-\partial_v/2$ are parallel orthonormal spatial vectors there, and yield the claimed matrix. For $J$ take $B_0=0$. If $a_\pm$ are minus the logarithmic derivatives in $z$ of its first two diagonal entries, they solve
$$
       a_\pm'= -a_\pm+a_\pm^2\pm q,\qquad a_\pm(0)=0 .
$$
The interval $[-1/4,1/4]$ is invariant, so these are global and $J$ is invertible. Variation of constants with damping $1-a_\pm\ge3/4$ first gives $a_\pm=O((1+z)^{-1/2})$. Convolution with $e^{-z}$ in the original equation next gives $a_\pm=\pm q+O((1+z)^{-1})$ and then
$$
             a_++a_-=\frac{2c^2}{1+z}+O((1+z)^{-3/2}).
$$
For example the convolution of $q$ differs from $q$ by $O((1+z)^{-3/2})$ by splitting at $z/2$ and using the derivative on the last half. Therefore
$$
                \det J\sim c_0(1+z)^{-2c^2},\qquad c_0>0 .
$$
This bundle collapses with logarithmic rate zero in (4), and $C>0$. Indeed $A=J\int_0^t(J^tJ)^{-1}db$, and that integral has positive definite finite limit by $|a_\pm|\le1/4$ and $dt=e^{-z}dz$. The tidal profiles tend uniformly to zero on translated compact intervals. Their negative Sobolev norm on every tail is infinite, as is seen by testing against the first diagonal entry times smooth cutoffs on a long interval. The pairing grows like $\log z$ and the $H^1$ norm only like $\sqrt{\log z}$. This example tests the matrix inference, without asserting the existence of a compact minimal past for this wave.

The argument narrows the possibilities for the timelike observers inside a compact-trace obstruction. None of the upstream continuation criteria supplies a finite negative Sobolev norm on all those observers, and a finite norm itself allows the three rank alternatives. It would still be necessary to link these possibilities to trapping, extension or failure of stability on the constraint manifold to use them for censorship.
