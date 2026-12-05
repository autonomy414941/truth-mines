# A sharp bandwidth threshold for jumps in Toeplitz spectral value sets

A cubic polynomial in the unilateral shift, with rank-one input and output, disproves Böttcher and Grudsky's Conjecture 2.3. Its structured spectral value set acquires a whole bounded resolvent component at one feedback radius. The least possible Laurent band span is three. For every analytic polynomial symbol we give a criterion: compact channels can produce a positive locally constant transfer norm exactly when the spectrum has a hole. Each hole can be selected individually.

## The conjecture

Let \(A,B,C\) act on a complex Hilbert space. For \(\varepsilon>0\) let \(U_<(\varepsilon)\) and \(U_\le(\varepsilon)\) denote the unions of \(\sigma(A+B\Delta C)\) over \(\|\Delta\|<\varepsilon\) and \(\|\Delta\|\le\varepsilon\), respectively. Böttcher and Grudsky use the open ball in (1) and in their bilateral example on p. 102. They give the transfer-norm formula in (4) on p. 101 and treat both ball conventions in Appendix A. Their Conjecture 2.3, on p. 102, predicts that for a scalar half-line Toeplitz band matrix \(A\), if at least one channel is compact, then on each resolvent component \(\Omega\) the norm of \(C(A-\lambda I)^{-1}B\) is “either nowhere locally constant in \(\Omega\) or identically zero in \(\Omega\).” Their Theorem 2.4 requires the extra support conditions \(B=P_m\widetilde B,\ C=\widetilde C P_k\), with \(P_j\) the first \(j\) coordinate projection. Their Example 2.2 uses a bilateral shift. [Böttcher and Grudsky, *Linear Algebra Appl.* 351–352 (2002), 99–116](https://doi.org/10.1016/S0024-3795(01)00444-X) · [Full text, §2 and Appendix A](https://www.academia.edu/94922523/Linear_Algebra_and_its_Applications)

## The cubic and its feedback threshold

Identify \(\ell^2(\mathbb N_0)\) with \(H^2(\mathbb D)\), write \(e=1\), and let \(S=M_z\). Take \(A=a(S)\) with
\[
 a(z)=(z+11/10)^3+(z+11/10)/16.
\]
Polynomial spectral mapping gives \(K=\sigma(A)=a(\overline{\mathbb D})\). The three roots are \(-11/10\) and \(-11/10\pm i/4\). Each factor of the monic cubic has modulus at least \(1/10\) on the closed disk, so \(\operatorname{dist}(0,K)\ge1/1000\).

Let \(\gamma(t)=-17/20+it\), for \(-1/2\le t\le1/2\), oriented upwards. Then
\[
 a(\gamma(t))=1/32-3t^2/4+i\,t(1/4-t^2).
\]
The endpoints both map to \(-5/32\). On each half the real part is strictly monotone, and the open halves lie in opposite half-planes. This gives a Jordan curve \(J\). Its only intersection with the positive real ray is an upward crossing at \(1/32\), so its index about zero is \(+1\). Write \(D_J\) for its bounded interior. Since \(J\subset K\), a resolvent component meeting \(D_J\) lies entirely inside it.

Use the complex-linear functional
\[
 L(f)=\frac{1}{2\pi i}\int_\gamma f(z)a'(z)\,dz,\qquad
 Bf=f(0)e,\qquad Cf=L(f)e .
\]
The segment has \(|z|^2\le389/400\), so the Hardy evaluation estimate \(|f(z)|\le\|f\|_{H^2}/\sqrt{1-|z|^2}\) makes \(L\) bounded. The identities \(L(e)=0\) and \(\pi L(z)=-1/16\) follow by integrating the polynomials \(a'\) and \(za'\) between the endpoints. Thus \(B,C\) are both rank one. For \(\lambda\notin K\), \(R_\lambda e=(a-\lambda)^{-1}\), where \(R_\lambda=(A-\lambda I)^{-1}\). Change variables along the parametrized curve to get
\[
 L(R_\lambda e)=\frac{1}{2\pi i}\int_J\frac{dw}{w-\lambda}
              =\mathbf1_{D_J}(\lambda),\qquad
 CR_\lambda B=\mathbf1_{D_J}(\lambda)B.
\]
In particular the transfer norm is identically one on the component containing zero.

For a feedback \(\Delta\), put \(k=(\Delta e)(0)\). Then \(B\Delta C=k eL\), \(|k|\le\|\Delta\|\), and \(\Delta=kB\) attains equality. Off \(K\), invertibility reduces by left multiplication by \(R_\lambda\) to that of \(I+k(R_\lambda e)L\). This rank-one correction has inverse \(I-k(R_\lambda e)L/(1+kL(R_\lambda e))\) when the denominator is nonzero, and otherwise has \(R_\lambda e\) in its kernel. The zero feedback contributes all of \(K\) to both unions. Consequently

| Radius | \(U_<(\varepsilon)\) | \(U_\le(\varepsilon)\) |
| --- | --- | --- |
| \(0<\varepsilon<1\) | \(K\) | \(K\) |
| \(\varepsilon=1\) | \(K\) | \(K\cup D_J\) |
| \(\varepsilon>1\) | \(K\cup D_J\) | \(K\cup D_J\) |

The entire disk \(|\lambda|<1/1000\) belongs to the newly added component containing zero. Both conventions give a Hausdorff jump of at least \(1/1000\), witnessed by zero. Both values in the table are compact since \(J\subset K\).

The channels can both be orthogonal projections. With the inner product linear in its first variable let \(L(f)=\langle f,v\rangle\), so \(v\ne0\) and \(v\perp e\). Keep \(B=P_e\) and set \(C=P_v\). The scalar feedback in the rank-one formula becomes \(k=\langle\Delta v,e\rangle/\|v\|^2\). Its least realizing norm is \(|k|\|v\|\), attained by \(\Delta f=k\langle f,v\rangle e\). Here \(\|P_v R_\lambda P_e\|=\mathbf1_{D_J}(\lambda)/\|v\|\). Thus the same table holds with threshold \(\|v\|\) in place of one.

The unrestricted output in the example matters. With input \(e\), an output functional reading finitely many coefficients has scalar transfer a finite linear combination of Taylor coefficients of \(1/(a(z)-\lambda)\) at \(z=0\). Each is rational in \(\lambda\) and decays at infinity. Their sum cannot take a nonzero constant value on an open set.

## Selecting a single hole for an analytic polynomial

**Theorem.** Let \(a\) be a complex polynomial and \(K=a(\overline{\mathbb D})\). For each bounded component \(G\) of \(\mathbb C\setminus K\) there are rank-one channels for \(a(S)\) with \(CR_\lambda B=\mathbf1_G(\lambda)P_e\) on the entire resolvent set. If the complement is connected, every pair of bounded channels with at least one compact member satisfies Conjecture 2.3.

**Boundary arcs.** We give the details needed when parts of \(a(\mathbb T)\) are traced more than once or meet tangentially. Suppose \(a\) is nonconstant. Put \(X(t)+iY(t)=a(e^{it})\). The real trigonometric polynomial \(X\) is nonconstant: otherwise the harmonic function \(\Re a\) would be constant on the disk, forcing \(a\) to be constant. There are finitely many zeros of \(X'\) in a period. Cut the parameter circle there. Each open piece is a graph of a real-analytic ordinate over an open \(x\)-interval.

Two such graphs on the overlap of their intervals either coincide throughout or meet in finitely many points. Indeed, near a preimage \(t_0\) of an overlap endpoint \(b\), write \(X(t)-b=(t-t_0)^m u(t)\) with \(u(t_0)\ne0\). The coordinate \((t-t_0)|u(t)|^{1/m}\) has a real-analytic inverse near zero. On the chosen side the ordinate is therefore analytic in \(|x-b|^{1/m}\), including at zero in that coordinate. The same holds at a regular preimage with \(m=1\). Taking a common multiple of the two orders makes both ordinates analytic in the same parameter. Accumulating intersections, even at an endpoint, force equality by the identity theorem.

Cut the \(x\)-axis at all critical values and isolated crossings. Each intervening vertical strip contains a fixed ordered family of disjoint graphs, after coincident graphs are identified. Each cut line meets the curve at finitely many points since \(X-b\) is a nonzero trigonometric polynomial. These finitely many points and the intervening arcs form a finite embedded graph. The arcs are rectifiable, as they are images of subintervals of the original analytic parametrization.

The open mapping theorem gives \(\partial K\subset a(\mathbb T)\): an image of an interior point is interior to \(K\). Every component of \(\mathbb C\setminus a(\mathbb T)\) is therefore wholly inside \(K\) or wholly outside it. Each bounded component \(G\) of the complement of \(K\) is one of these faces. Its boundary is made of whole graph edges and their endpoints: in an open strip each side of an edge belongs to a single face, and at a vertex the incident arcs delimit the local sectors. This proves the claimed finite piecewise-analytic description without a general decomposition theorem.

**The functional.** For rational \(F\) with poles off \(K\), set
\[
 L_G(F\circ a)=\frac1{2\pi i}\int_{\partial G}F(w)\,dw.
\]
Orient edges with \(G\) to the left and use signed incidence: an edge adjacent to \(G\) on both sides contributes zero. The pullback determines \(F\) on \(K\), so the definition is unambiguous and linear.

For clarity, take \(F(w)=1/(w-\lambda)\), \(\lambda\notin K\). Cut \(G\) into its finitely many cells in the open vertical strips just constructed. Each bounded cell lies between two distinct graphs over one interval; their closures and the joining vertical segments give a rectifiable Jordan boundary, with a vertical side reduced to a point if the ordinates meet. For \(\Re\lambda\) off the cut lines, the integral divided by \(2\pi i\) around each positively oriented cell is its indicator at \(\lambda\). Sum over the cells. On each cut line, subdivide the vertical sides at every point of the graph. Along a resulting open interval in \(G\), openness gives one incident cell on each side of the line. These cells trace the interval once in opposite directions. The finitely many subdivision points have zero arclength. Shared graph edges cancel whenever both sides belong to \(G\). This recovers the displayed boundary integral and gives \(\mathbf1_G(\lambda)\). Both sides are continuous off \(K\), so the identity holds on the cut lines as well.

Each surviving edge is traced at least once by \(a(e^{it})\). Counting all traversals bounds the absolute value by
\[
 |L_G(F\circ a)|\le\frac1{2\pi}\int_0^{2\pi}
    |F(a(e^{it}))|\,|a'(e^{it})|\,dt
 \le \|F\circ a\|_{H^2}\,\|a'\|_{L^2(\mathbb T)} ,
\]
where the last norm uses normalized measure. The pullbacks are holomorphic near the closed disk. Complex Hahn–Banach extends \(L_G\) from their subspace to \(H^2\). Using \(B=P_e\) and \(Cf=L_G(f)e\) now gives the claimed transfer. Its value on \(G\) makes \(C\) nonzero.

For the converse (Böttcher–Grudsky, Theorem 2.1), assume a positive constant transfer norm \(M\) on an open disk in the connected resolvent set. At its center \(\lambda_0\) the compact operator \(CR_{\lambda_0}B\) attains its norm on a unit vector \(x\). Put \(y=CR_{\lambda_0}Bx/M\). The scalar analytic function \(\langle CR_\lambda Bx,y\rangle\) has a local maximum of its modulus at \(\lambda_0\). It equals \(M\) throughout the resolvent component, contradicting decay at infinity. A zero plateau forces the transfer to vanish identically by analyticity. This also treats a constant symbol.

## Why band span three is sharp

Write the scalar symbol as \(\sum_{j=-p}^{q}a_j z^j\), \(p,q\ge0\), with the smallest such extents. The cubic above has \(p+q=3\) (four diagonals including the main diagonal). For span at most two it suffices by the connected-resolvent argument to check the following cases.

* A constant or analytic linear symbol has spectrum a point or a disk. For an analytic quadratic, completing the square reduces the spectrum, up to an invertible affine change of the range, to the squares of a closed disk \(D\). The inverse image of this set under squaring is \(D\cup(-D)\). Rotate the plane of the roots so the centers lie on the real axis; this rotates the squared image as well. From any point outside both disks, the vertical half-line in the direction increasing the absolute imaginary part stays outside both disks (either direction works on the real axis). Squaring that path joins its square to infinity in the complement. Thus the complement is connected. The coanalytic cases follow by taking adjoints.
* For \(p=q=1\), the symbol curve is a translate of a real-linear image of the unit circle. If the image map is invertible, its winding number on the interior of the ellipse is \(+1\) or \(-1\); if singular, it traces a segment. The scalar Toeplitz spectrum formula (6) in the original paper adjoins precisely the components of nonzero winding. The filled ellipse and the segment both have connected complements.

## Related results and verification

The original authors also discuss the question in their 2005 monograph. Brits's Theorem 2.2 constructs a rank-one hole-filling perturbation for left multiplication on a Banach algebra. The continuity estimate above uses the Hardy Hilbert norm for the fixed Toeplitz realization. Hansmann's inverse theorem selects an underlying operator realizing prescribed spectral configurations. Here each polynomial symbol specifies the underlying operator before the channels are chosen. The accompanying prior-work records give the search terms, sources and results for the conjecture and for rank-one perturbations that fill spectral holes. [Böttcher and Grudsky, Ch. 14](https://doi.org/10.1137/1.9780898717853.ch14) · [Brits (2011), pp. 259–260](https://doi.org/10.4064/sm203-3-3) · [Hansmann (2026)](https://arxiv.org/abs/2610.33630)

For an independent check on the sign and normalization, write \(1/a(z)=\sum c_nz^n\), and put \(s=11/10\). Factor the reciprocal into the three geometric series \((z-\alpha_j)^{-1}=-\sum_{k\ge0} z^k/\alpha_j^{k+1}\) for the three roots \(\alpha_j\). The coefficient of degree \(n\) sums \(\binom{n+2}{2}\) products, each bounded by \(s^{-(n+3)}\). On the segment \(|a'|\le3[(1/4)^2+(1/2)^2]+1/16=1\) and \(|z|\le99/100\), whence \(|\pi L(z^n)|\le(99/100)^n/2\). After degree 300 the resulting positive tail majorant has successive ratios \((9/10)(n+3)/(n+1)\), decreasing for \(n\ge301\). Summing the geometric bound and enclosing \(\pi\) by Machin's formula verifies \(L(1/a)\) to \(10^{-8}\) with rational arithmetic. Its exact value follows from the index identity.

Run both standard-library verifiers from this directory. The independent checks and review findings are recorded in [audit.md](audit.md).

~~~sh
python3 -E -B -O verify.py
python3 -E -B -O independent.py
~~~
