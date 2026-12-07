# Sharp small-disk mean curvature bounds in Euclidean four-space

Let \(B_R(p)\) be a disk in the hyperbolic plane of curvature \(-1\). For a \(C^2\) isometric immersion into \(\mathbb R^4\), let \(H=\tfrac12\operatorname{tr}_g\mathrm{II}\), \(M=\sup_{B_R(p)}|H|\) and \(E=\int_{B_R(p)}|H|\,dA_g\). There are absolute constants \(c,R_0>0\) such that for \(0<R<R_0\),
\[
 E\ge c R^8,\qquad (1+M)E\ge c R^7,\qquad M\ge c R^5.
\]
The middle inequality is asserted for finite \(M\). The immersion may vary with \(R\). A single real analytic isometric germ attains \(M=O(R^5)\) and \(E=O(R^7)\) on its concentric disks. Thus the power five is optimal over all immersions, and seven is optimal for the integrated estimate under any fixed positive bound on \(M\).

In every complete immersion the lower spatial average of \(|H|\) on large balls would be positive uniformly in their centers. For a smooth immersion the zero set of \(H\) has locally finite length. Its maximum possible order of vanishing at a point is exactly five.

## Reusable core & next barrier

The best normalized \(L^1\) error in approximating \(2/(1-s^2|z|^2)^2\) by the squared norm of four holomorphic functions is \((5/128+o(1))s^8\). Including the bilinear null constraint raises the error to order \(s^7\). The four lowest Taylor vectors fill the target. A symmetric unitary matrix obstructs one further order of contact, and an explicit rational Gram matrix realizes all the preceding orders. A projected Gauss–Codazzi Cauchy problem converts the resulting minimal germ into an exact isometric germ.

Between the general lower bound \(cR^8\) and the example of order \(R^7\), any improvement on the example to \(o(R^7)\) requires concentration with \(M\to\infty\). Determining the unrestricted \(L^1\) infimum in this interval and deciding complete smooth existence in four-space are open here.

## The finite-rank approximation theorem

Let \(D=\{|z|<1\}\), \(dm=dA/\pi\) with \(dA\) Euclidean area, and \(N\ge1\). Let \(b(t)=\sum_{j\ge0}b_jt^j\) be real analytic at zero, with \(b_0,\ldots,b_N>0\). Define
\[
 D_N(s;b)=\inf_{G\in A^2(D,\mathbb C^N)}
       \int_D \big|b(s^2|z|^2)-|G(z)|^2\big|\,dm(z),
\]
where \(A^2\) denotes the square-integrable holomorphic maps and \(s>0\) is sufficiently small. Then
\[
 \boxed{\displaystyle\lim_{s\downarrow0}s^{-2N}D_N(s;b)=4^{-N}b_N.} \tag{1}
\]

**The scalar extremum.** The least \(L^1[0,1]\) norm of a real monic polynomial of degree \(N\) is \(4^{-N}\). Indeed
\(q_N(x)=4^{-N}U_N(2x-1)\) is monic, where
\(U_N(\cos\theta)=\sin((N+1)\theta)/\sin\theta\).
With \(x=(1+\cos\theta)/2\), the norm follows from
\(\int_0^\pi|\sin((N+1)\theta)|\,d\theta=2\).
The sign of \(q_N\) integrates to zero against every polynomial of degree less than \(N\). After substitution, this follows because \(\sin\theta\,P((1+\cos\theta)/2)\) is a linear combination of \(\sin(k\theta)\), \(1\le k\le N\), and the odd square wave \(\operatorname{sgn}\sin((N+1)\theta)\) has Fourier frequencies only at multiples of \(N+1\). Integrating against the sign proves the lower bound for every monic polynomial. Scaling to \([0,t]\) gives \(4^{-N}t^{N+1}\).

Put \(x=|z|^2\), which is uniform on \([0,1]\) under \(dm\). For the upper bound in (1) take the polynomial in \(x\)
\[
 \sum_{j<N} b_j s^{2j}x^j+b_Ns^{2N}(x^N-q_N(x)).
\]
Its degree is at most \(N-1\), and all its coefficients \(c_j\), \(0\le j<N\), are positive for small \(s\). It is the squared norm of \((\sqrt{c_j}\,z^j)_{j<N}\). The resulting error is at most \(4^{-N}b_Ns^{2N}+O(s^{2N+2})\).

**Controlling the Taylor tail.** For any sequence \(s\to0\), consider competitors \(G=\sum_{n\ge0}v_n z^n\) with error \(O(s^{2N})\). By the upper bound we may use such competitors arbitrarily close to the infimum, for example within \(s^{2N+2}\). Write
\[
 T_k^2=\sum_{n\ge k}\frac{|v_n|^2}{n+1}.
\]
Here and below the coefficient vectors can depend on \(s\). For \(k\ge0\) and \(a\ge0\) the bounded polynomial
\[
 L_{k,a}(x)=\frac{x^{-a}}{k!}\frac{d^k}{dx^k}
                      \big[x^{k+a}(x-1)^k\big]
\]
is understood by continuity at zero. Integrating by parts \(k\) times gives the moments
\[
 M_{k,a}(n)=\int_0^1L_{k,a}(x)x^{n+a}\,dx
 =\frac{n(n-1)\cdots(n-k+1)}{(n+a+1)(n+a+2)\cdots(n+a+k+1)}. \tag{2}
\]
The numerator is \(1\) for \(k=0\) and is zero for integers \(0\le n<k\). For \(n\ge k\) the formula also follows by integrating \(x^{n+a}(1-x)^k\) against the factor \(\binom nk\). In particular \(M_{k,0}(n)\ge c_k/(n+1)\) for \(n\ge k\), since \((n+1)M_{k,0}(n)=\prod_{h=0}^{k-1}(n-h)/(n+2+h)\) is positive and nondecreasing there.

Test the metric discrepancy against \(L_{k,0}(|z|^2)\) for \(0\le k\le N\). The circle mean of \(|G|^2\) has coefficients \(|v_n|^2\). The first \(k\) coefficients of the target integrate to zero and the rest contribute \(O(s^{2k})\) by analyticity. Positivity in (2) gives
\[
 T_k=O(s^k)\quad(0\le k\le N),\qquad T_k=O(s^N)\quad(k\ge N). \tag{3}
\]
All integrations of coefficient series follow by \(A^2\) convergence of the Taylor partial sums and \(L^1\) convergence of their squared norms.

**Using the rank.** For fixed \(0\le i<N\) and \(j\ge i\), take angular frequency \(\ell=j-i\), set \(a=\ell/2\), and test against \(e^{-i\ell\arg z}L_{i,a}(|z|^2)\). Use the Hermitian product linear in the first argument. Only pairs \(\langle v_{n+\ell},v_n\rangle\) survive. The moments for \(n<i\) vanish and the coefficient of the desired pair is \(M_{i,a}(i)>0\). The contribution from \(n>i\) is \(O(T_{i+1}T_{j+1})\) by Cauchy–Schwarz, since
\[
 |M_{i,a}(n)|\le\frac{\|L_{i,a}\|_\infty}{n+a+1}
 \le\frac{\|L_{i,a}\|_\infty}{\sqrt{(n+1)(n+\ell+1)}}.
\]
The radial target contributes only at \(\ell=0\). Consequently, with constants allowed to depend on the fixed indices,
\[
 \langle v_j,v_i\rangle
 =\mathbf1_{i=j} b_i s^{2i}
 +O\!\left(s^{2N}+T_{i+1}T_{j+1}+\mathbf1_{i=j}s^{2i+2}\right). \tag{4}
\]
It follows that the Gram matrix of \((s^{-i}v_i)_{i<N}\) tends to \(\operatorname{diag}(b_0,\ldots,b_{N-1})\). For each fixed \(j\ge N\), (3) and (4) give \(\langle s^{-N}v_j,s^{-i}v_i\rangle\to0\) for every \(i<N\). The \(N\) low vectors form a basis of \(\mathbb C^N\) whose least singular value stays bounded below, so \(|s^{-N}v_j|\to0\).

On any \([0,t]\) with \(0<t<1\) this proves
\[
 \int_0^t\sum_{j\ge N}|v_j|^2x^j\,dx=o(s^{2N}).
\]
Indeed each fixed summand has this bound, and terms \(j\ge J\ge N\) have total integral at most \(t^{J+1}T_N^2\). The full \(L^1\) error dominates the \(L^1[0,t]\) norm of the difference of circle means. Up to \(o(s^{2N})\) this last difference is \(b_Ns^{2N}x^N\) plus a polynomial of degree less than \(N\). The scalar extremum gives a lower limit of \(4^{-N}b_Nt^{N+1}\) after division by \(s^{2N}\). Let \(t\uparrow1\) to prove (1).

## From holomorphic approximation to mean curvature

For \(N\ge3\), write \(J_N(R)=\inf_{p,F}E(F,B_R(p))\). We claim
\[
 \liminf_{R\downarrow0}R^{-2N-1}J_N(R)
 \ \ge\ C_N,\qquad
 C_N=\frac{\pi(N+1)}{\sqrt2\,4^N 2^{2N+1}}. \tag{5}
\]
Use the Poincaré coordinate centered at \(p\), with metric \(g=\lambda^2|dz|^2\), \(\lambda=2/(1-|z|^2)\). The disk \(B_R(p)\) corresponds to \(|z|<\tanh(R/2)\). For \(F_z=(F_x-iF_y)/2\), isometry and \(\Delta_g F=2H\) give
\[
 |F_z|^2=\lambda^2/2,\qquad \partial_{\bar z}F_z=\lambda^2 H/2.
\]
Fix \(0<\eta<1\), write \(\tanh(R/2)=(1+\eta)s\), and use the rescaled field \(u(\zeta)=F_z(s\zeta)\) on \((1+\eta)D\). Thus \(|u|^2=b(s^2|\zeta|^2)\) with \(b(t)=2/(1-t)^2\). The zero extension \(f\) of \(\partial_{\bar\zeta}u\) from this disk has unnormalized \(L^1\) norm \(E(F,B_R)/(2s)\). This is the extension of the derivative taken **inside** the disk.

It suffices to consider sequences of immersions with \(R\downarrow0\) and \(E(F,B_R)=O(R^{2N+1})\), since along all other sequences one can restrict to a bounded-ratio subsequence when testing a finite lower limit. For \(w=(1/(\pi z))*f\), the distributional identity \(\bar\partial(1/(\pi z))=\delta_0\) makes \(G=u-w\) holomorphic on \((1+\eta)D\), up to its almost-everywhere representative. For any disk \(D_r\) of Euclidean radius \(r\), layer-cake integration of \(1/|z-\xi|\) gives \(\int_{D_r}|z-\xi|^{-1}dA(z)\le2\pi r\), uniformly in \(\xi\). Hence \(\int_{D_r}|w|\,dA\le2r\|f\|_1\). Applying the mean-value inequality to \(G\) on disks of radius \(\eta/2\) centered in \(D\) yields
\[
 \sup_D|G|\le \sup_{(1+\eta)D}|u|+O_\eta(\|f\|_1)=\sqrt2+o(1).
\]
In particular \(G|_D\in A^2\). Applying the kernel estimate on \(D\) itself and using \(\sup_D |u|\le\sqrt2+o(1)\) now gives
\[
 D_N(s;b)\le\int_D\big||u|^2-|G|^2\big|\,dm
 \le \frac{2\sqrt2+o(1)}{\pi s}\,E(F,B_R). \tag{6}
\]
Here \(b_N=2(N+1)\). Substituting (1) and \(s/R\to1/(2(1+\eta))\) into (6) gives the bound \(C_N/(1+\eta)^{2N+1}\). Letting \(\eta\downarrow0\) proves (5).

## The null constraint in four-space

On \(D\), with \(b(t)=2/(1-t)^2\), define the joint error of a holomorphic \(G:D\to\mathbb C^4\) by
\[
 \delta(G)=\int_D\left(\big||G|^2-b(s^2|z|^2)\big|+|G\cdot G|\right)dm .
\]
The dot is the complex bilinear extension of the Euclidean product. We prove that the infimum of \(\delta\) is comparable to \(s^7\) as \(s\downarrow0\).

**Lower bound.** Suppose \(\delta=o(s^7)\) along a sequence. Repeating the tests (2)–(4) gives \(T_k^2=O(s^{2k}+\delta)\) for \(0\le k\le4\), and the error on the right of (4) is now \(O(\delta+T_{i+1}T_{j+1}+\mathbf1_{i=j}s^{2i+2})\). In particular \(T_4=o(s^{7/2})\). For \(i,j<4\) the scaled Gram matrix still tends to \(\operatorname{diag}(2,4,6,8)\): the worst diagonal tail is \(T_4^2/s^6=o(1)\). For \(j=4\), \(i\le2\), division by \(s^i\) bounds the mixed tail by \(O(sT_4)\). For \(i=3\) it is \(O(T_4^2/s^3)\). Both are \(o(s^4)\), as is \(\delta/s^i\). The basis estimate following (4) gives \(v_4=o(s^4)\).

Passing to a subsequence, \(s^{-i}v_i\to\sqrt{2(i+1)}\,e_i\) for \(0\le i<4\), where the \(e_i\) form a Hermitian orthonormal basis. Each fixed Taylor coefficient of \(G\cdot G\) is \(O(\delta)\), by integration against a conjugate monomial. Divide its coefficients of degrees zero through four by the corresponding powers of \(s\). The symmetric unitary matrix \(S_{ij}=e_i\cdot e_j\) must satisfy
\[
 S_{00}=S_{01}=0,\quad S_{11}=-\sqrt3\,S_{02},\quad
 S_{12}=-\sqrt{2/3}\,S_{03},\quad S_{22}=-(4\sqrt2/3)S_{13}. \tag{7}
\]
If \(S_{03}=0\), the norm of row zero forces \(|S_{02}|=1\), contradicting \(|S_{11}|\le1\). If \(S_{02}=0\), then \(|S_{03}|=1\), row orthogonality gives \(S_{13}=0\), and row one has squared norm \(2/3\).

Otherwise replace \(e_j\) by \(e^{i(\alpha+j\beta)}e_j\), making \(S_{02},S_{03}\) positive real while preserving (7). Then \(S_{11},S_{12}<0\). Orthogonality of rows zero and one gives \(S_{13}>0\), so \(S_{22}<0\). Orthogonality of rows zero and two gives \(S_{23}>0\). The inner product of rows one and two is now \(S_{11}S_{12}+S_{12}S_{22}+S_{13}S_{23}>0\), a contradiction. Thus \(\delta(G)\ge c s^7\) uniformly for small \(s\).

**A null curve attaining that order.** Put \(t=\sqrt{3/2}\) and
\[
 D_0=\operatorname{diag}(2,6,27/2,27),\qquad
 B=\begin{pmatrix}0&0&1&4\\0&-2&-4&2\\1&-4&4&-2\\4&2&-2&1\end{pmatrix}.
\]
Direct multiplication gives \(3B D_0^{-1} B=D_0\). Thus \(S=\sqrt3\,D_0^{-1/2}BD_0^{-1/2}\) is real symmetric orthogonal. With \(P_\pm=(I\pm S)/2\), the matrix \(U=P_++iP_-\) is unitary and \(U^{\mathsf T}U=S\). The columns \(w_j\) of \(UD_0^{1/2}\), indexed from zero, have Hermitian Gram matrix \(D_0\) and bilinear Gram matrix \(\sqrt3 B\).

Set \(a(z,h)=(1,z,z^2,h)^{\mathsf T}\). The polynomial \(a(z,z^3)^{\mathsf T}Ba(z,z^3)\) vanishes through degree three, and the derivative of \(a^{\mathsf T}Ba\) in \(h\) at the origin is 8. The analytic implicit function theorem gives \(h=z^3+O(z^4)\) with \(a(z,h)^{\mathsf T}Ba(z,h)=0\). Let \(W=w_0+w_1z+w_2z^2+w_3 h(z)\) and \(V(z)=W(z/t)\). Then
\[
 V\cdot V=0,\qquad |V(z)|^2=\frac{2}{(1-|z|^2)^2}+O(|z|^7). \tag{8}
\]
Indeed the diagonal entries of \(D_0\) are \(2(j+1)t^{2j}\), and \(|h|^2=|z|^6+O(|z|^7)\). Taking \(G(z)=V(sz)\) proves the matching upper bound.

## Curvature concentration and the sharp supremum estimate

Use the previous Cauchy decomposition on \(2D\), with \(2s=\tanh(R/2)\), and its restriction to \(D\). The identity \(u\cdot u=0\) allows the estimate for the metric error in (6) to control the null error as well: \(|G\cdot G|\le(|G|+|u|)|w|\). If \(E/s\le1\), the mean-value estimate bounds \(G\) on \(D\) by an absolute constant and \(\delta(G)\le C E/s\). The null lower bound yields \(E\ge cR^8\). For \(E/s>1\) the same conclusion holds directly for small \(R\).

Suppose now \(M<\infty\). Fix the real orthogonal projection \(P\) onto the tangent plane at the center and extend it complex linearly. The Gauss equation gives \(|\mathrm{II}|^2=4|H|^2+2\). This identity also holds for a \(C^2\) immersion. Under local \(C^2\) smoothing of the immersion the second fundamental forms converge continuously, while the intrinsic curvature densities converge in distributions by the connection formula and the \(C^1\) convergence of the metrics. Integrating the derivative of the tangent-plane projection along radial geodesics of length at most \(R\) bounds its variation by \(C R(1+M)\): in a parallel orthonormal tangent frame its ambient derivative has norm bounded by \(2|\mathrm{II}|\). Since \(u\) is tangent and \(f=\partial_{\bar\zeta}u\) is a scalar multiple of a real normal vector, we have
\[
 \|(I-P)u\|_\infty\le Cs(1+M),\quad
 \|P f\|_1\le Cs(1+M)\|f\|_1,\quad
 \|f\|_\infty\le CsM.
\]
The disk kernel bound gives \(\sup_D|w|\le Cs M\), \(\int_D|w|\,dm\le C E/s\) and \(\int_D|Pw|\,dm\le C(1+M)E\). Expand \(|u-w|^2-|u|^2\) and \((u-w)\cdot(u-w)\). For either product the mixed term has absolute value at most \(|u||Pw|+|(I-P)u||w|\), and the quadratic term is bounded by \(|w|^2\). Consequently \(\delta(G)\le C(1+M)E\). The lower bound on \(\delta\) proves
\[
 (1+M)E\ge c R^7.
\]
Since \(E\le A(R)M\) and \(A(R)=2\pi(\cosh R-1)=O(R^2)\), this implies \(M\ge c' R^5\) (split at \(M=1\)). All constants here are absolute for sufficiently small \(R\).

## An analytic isometric germ with fifth-order vanishing

Integrate (8) to obtain \(F^0(z)=2\operatorname{Re}\int_0^z V(\xi)\,d\xi\). It is a conformal minimal immersion near zero, with analytic metric \(g^0=2|V|^2|dz|^2\). The target metric \(g\) and \(g^0\) have the same six-jet. In particular \(K_{g^0}(0)=-1\), so some value of its second fundamental form on a repeated tangent direction is nonzero. Choose the \(x\)-direction to be such a direction by rotating the source. Rotate the target so that the tangent plane is horizontal and the third coordinate direction is that nonzero normal vector normalized. Write \(F^0=(X^0,q)\in\mathbb R^3\times\mathbb R\). The projection \(X^0\) is an immersion near zero. With the normal orientation chosen at the origin, its second fundamental coefficient \(A^0=\mathrm{II}^{X^0}_{11}\) is nonzero there.

Keep the fourth component \(q\) fixed and prescribe \(h=g-dq^2\) for the three remaining components, where \(dq^2=dq\otimes dq\). This metric is positive near zero since \(dq(0)=0\), and differs from \(h^0=g^0-dq^2\) by \(O(|z|^7)\). We construct an analytic immersion \(X\) with metric \(h\) and the same six-jet as \(X^0\). For second fundamental coefficients \(A,B_1,C\), the Gauss equation gives \(C=(K_h\det h+B_1^2)/A\). The two Codazzi equations \(\nabla_y\mathrm{II}_{11}=\nabla_x\mathrm{II}_{21}\) and \(\nabla_y\mathrm{II}_{12}=\nabla_x\mathrm{II}_{22}\) put \((\partial_y A,\partial_y B_1)\) in analytic Cauchy form. Their right sides are \((\partial_x B_1,\partial_x C)\) plus terms algebraic in the Christoffel symbols and \(A,B_1,C\). Use \(A=A^0,\ B_1=B_1^0\) along \(y=0\). Since \(A^0(0)\ne0\), Cauchy–Kovalevskaya supplies an analytic solution near zero.

For clarity on the jet count, \(K_h\det h\) agrees with \(K_{h^0}\det h^0\) through degree four, and the Christoffel symbols agree through degree five. All derivatives of \(A,B_1\) through order four therefore agree: for derivatives with positive \(y\)-order use the Cauchy equations, inducting first on total order and then on the number of \(y\)-derivatives. Differentiating \(\partial_x C\) uses at most four derivatives of \(K_h\det h\) in this induction. The algebraic formula for \(C\) then gives the same agreement for \(C\).

The fundamental theorem of surfaces integrates these two forms to a local analytic immersion into \(\mathbb R^3\). Match its initial point, tangent frame and oriented normal to those of \(X^0\). The Gauss–Weingarten equations for the frame have coefficients determined by \(h,h^{-1}\), its Christoffel symbols and the second form. These coefficients agree through order four, hence the frames agree through order five by differentiation. Integrating the frame columns \(X_x,X_y\) gives identical six-jets of \(X,X^0\). Thus \(F=(X,q)\) has metric exactly \(g\) and \(F-F^0=O(|z|^7)\). Since \(F^0\) is harmonic in \(z\) and \(F\) is conformal, the analytic jet agreement yields \(H=\Delta F/(2\lambda^2)=O(|z|^5)\). This proves the two upper bounds in the opening statement. The supremum lower bound forces the order of vanishing to be exactly five.

## Spatial distribution and zeros

Write \(A(R)=2\pi(\cosh R-1)\). Choose \(r>0\) small enough that \(J_N(r)\ge C_Nr^{2N+1}/2\), using (5). For any immersed disk \(B_R(p)\), \(R>r\), integrate \(E(F,B_r(y))\ge J_N(r)\) over \(y\in B_{R-r}(p)\). Each point is counted with area at most \(A(r)\), so
\[
 E(F,B_R(p))\ge \frac{A(R-r)}{A(r)}J_N(r).
\]
In particular the lower limit of the area average as \(R\to\infty\) is bounded below by \(e^{-r}J_N(r)/A(r)>0\), uniformly in the center and the immersion. Any complete immersion has infinite total absolute mean curvature. The same disk estimate applies to disks contained in a horodisk.

For a smooth immersion on an open hyperbolic surface, use a local disk about any zero of \(H\). If all derivatives of the ambient vector \(H\) through order \(2N-1\) vanished there, then Taylor's formula would give \(|H|=o(R^{2N-1})\) uniformly on \(B_R\), violating (5). In four-space the sharper supremum estimate gives a contradiction already if all derivatives through order five vanish. Thus the first nonzero jet in four-space has order at most five, and in general it has order \(k\le2N-1\). Stratify the zero set by this order in a countable atlas. Near any point of the \(k\)-th stratum some derivative of order \(k-1\) of a scalar component of \(H\) has nonzero gradient. That derivative vanishes on the entire stratum within its chart. The implicit function theorem and second countability therefore cover the zero set by countably many smooth curves.

In fact the zero set has locally finite one-dimensional Hausdorff measure. At a zero, choose a scalar component whose first nonzero homogeneous Taylor term has degree \(k\). Choose two orthogonal directions on which this polynomial is nonzero. The two pure directional derivatives of order \(k\) stay nonzero on a sufficiently small coordinate disk. By Rolle's theorem each line parallel to either direction meets the zero set at most \(k\) times in that disk. Apply the one-dimensional area formula to the two orthogonal projections of the rectifiable zero set (or first to finite disjoint pieces of the covering curves). Their tangential Jacobians sum to at least one. The Euclidean length in a coordinate disk of radius \(\rho\) is at most \(4k\rho\), and a smooth chart compares Euclidean and intrinsic lengths locally.

## Sources and verification

Di Scala's Corollary 1 records the classical local impossibility of \(H\equiv0\) for hyperbolic surfaces in finite-dimensional Euclidean space. The estimates above quantify this obstruction uniformly over varying immersions. The analytic germ realizes the optimal order of vanishing. The global existence question in four-space survives both estimates. [Di Scala, author manuscript](https://iris.polito.it/retrieve/handle/11583/1399743/e384c42d-e2c4-d4b2-e053-9f05fe0a1d67/N10.pdf)

The source comparison records the dimensions and curvature hypotheses of earlier results and the scope of the referee pass. [Source comparison and audit](audit.md)

The disk-moment verifier checks the moment identities, Fourier mode selection, quartic extremal polynomial and normalization constants. The null-contact verifier checks the two exceptional Gram rows, the matching rational matrix, the implicit null series and the metric-to-curvature jet loss. [Disk-moment verifier](verify_disk_moments.py) · [Null-contact verifier](verify_null_contact.py)
