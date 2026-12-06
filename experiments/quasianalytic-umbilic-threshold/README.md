# The quasianalytic threshold for isolated umbilics

**Theorem.** Let \(m_0=1,\ m_n>0\) be log-convex, with \(m_{n+1}/m_n\le C^{n+1}\). Write \(\mathcal C_m\) for the Roumieu class with local derivative bounds \(C_K^{n+1}n!m_n\) on compact subsets. A surface of this class admits regular local parametrizations in the class, or equivalently local graph charts by the inverse function theorem. Within these classes the following are equivalent.

1. \(\mathcal C_m\) is nonquasianalytic.
2. Some positively curved closed \(\mathcal C_m\) surface in \(\mathbb R^3\) has exactly one umbilic.
3. Some immersed \(\mathcal C_m\) surface has an isolated umbilic of index greater than one.

In the nonquasianalytic case the closed example is a strictly convex embedded sphere, analytic off its unique umbilic of index two. For **every** integer \(k\ge1\) there is also a positively curved \(\mathcal C_m\) germ with an isolated umbilic of index \(1+k/2\), analytic on the punctured germ. The implication from 2 to 3 is the index sum on a sphere. The contrapositive of 3 to 1 uses Ivanov’s published analytic index theorem and the Bierstone–Milman distance inequality. The counterexamples are constructed below. [Ivanov (2002)](https://doi.org/10.1023/A:1014797105633) · [Bierstone–Milman, Theorem 6.2](https://arxiv.org/abs/math/0108204)

For example, take \(m_n=\prod_{i=1}^n\log(e+i)^\beta\), \(\beta\ge0\). These weights are log-convex and derivation-stable. Their criterion is convergence of \(\sum 1/[n\log(e+n)^\beta]\), so a one-umbilic ovaloid exists exactly for \(\beta>1\). Taking \(\beta=2\) gives the **same** one-umbilic ovaloid in every \(G^s\) with \(s>1\), since \(\log(e+n)^{2n}\le C_s^{n+1}(n!)^{s-1}\). At \(s=1\) every analytic ovaloid has at least two umbilics.

## Reusable core & next barrier

A periodic Hessian can double its frequency along a path that avoids a fixed ray. Averaging this path in its scale parameter with an analytic kernel gives two simultaneous controls: the traceless Hessian keeps its winding, and the complex radius of continuation can shrink according to a prescribed nonquasianalytic weight. The reciprocal-root sum in the Denjoy–Carleman criterion supplies precisely the finite radial length needed at the pole. The theorem concerns log-convex, derivation-stable Roumieu classes. A condition on individual smooth germs with finite leading jet but without a power lower bound on the eigenvalue gap is a different question.

## A periodic homotopy with a Hessian gap

Use \(Q(f)=f_{xx}-f_{yy}+2i f_{xy}=4\overline{f_{zz}}\) for real \(f\). The index of the larger-eigenvalue line around an isolated zero is half the winding number of \(Q\), since the double angle of the eigenline is the argument of \(Q\). The orthogonal eigenline has the same index.

For \(0\le t\le1\), put
\[
 B_t(x)=(1-t)\sin x+\tfrac t2\sin 2x,\quad D_t=B'_t,\quad
 P_t=(1-D_t^2)^8,\quad H(t)=\frac1{2\pi}\int_0^{2\pi} P_t(x)\,dx.
\]
Let \(A_t\) be the mean-zero periodic solution of \(A_t''=1-P_t/H(t)\), and define
\[
 F_t(x,y)=A_t(x)-A_t(y)+\tfrac1{16}B_t(x)B_t(y).
\]
These functions have a common finite frequency set. The Fourier coefficients are rational functions of \(t\) with no pole on \([0,1]\), hence holomorphic on a fixed complex neighborhood. Each \(F_t\) is invariant under simultaneous negation of its two coordinates. Uniqueness of the prescribed primitive and \(D_1(x)=D_0(2x)\) give
\[
                     F_1(U)=\tfrac14 F_0(2U),\qquad U=(x,y).
\]

Here are the exact bounds on the only integral needed:
\[
             6435/32768\ \le H(t)\le 640723903/1610612736 < 2/5.
\]
For reproducibility, write \(M_{a,b}=\langle\cos^a x\cos^b(2x)\rangle\). Compute it by expanding \(\cos 2x=2\cos^2x-1\), using zero odd moments and \(\langle\cos^{2j}x\rangle=4^{-j}{2j\choose j}\). In the degree-16 Bernstein basis on \([0,1]\), coefficient \(k\) of \(H\) is
\[
 \binom{16}k^{-1}\sum_{i=0}^8\sum_{\ell=0}^{2i}
 (-1)^i\binom8i\binom{2i}\ell\binom{16-2i}{k-\ell}M_{2i-\ell,\ell},
\]
where an out-of-range binomial is zero. Subdivide once at \(1/2\) by successive adjacent averaging. The displayed bounds are the least and greatest coefficients on the two halves. The Bernstein basis is a partition of unity by nonnegative functions. The verifier performs these rational operations, and a second verifier gives a different certificate.

If \(\operatorname{Im}Q(F_t)=0\), one factor of \(B_t'(x)B_t'(y)\) vanishes. The corresponding \(A_t''\) is \(1-1/H(t)\), and the other \(A_t''\) is at most \(1\). As \(|B_t|\le1,\ |B_t''|\le2\),
\[
 \operatorname{Re}Q(F_t)
 = A_t''(x)+A_t''(y)
       +[B_t''(x)B_t(y)-B_t(x)B_t''(y)]/16 < -1/4 .
\]
In fact the distance from \([0,\infty)\) is at least \(1/2048\). If either \(|D_t|\le1/16\), then its \(P_t\ge1-8/256=31/32\) and \(\operatorname{Re}Q(F_t)\le 9/4-(5/2)(31/32)=-11/64\). Otherwise \(|\operatorname{Im}Q(F_t)|=|D_t(x)D_t(y)|/8>1/2048\). Compactness gives uniform bounds for the fixed-order derivatives in space and parameter.

## The radius budget of a nonquasianalytic class

Multiplying \(m_n\) by a fixed exponential does not change the class, so assume \(m_1\ge1\). Log-convexity makes \(M(n)=m_n^{1/n}\), \(n\ge1\), nondecreasing. The Denjoy–Carleman test gives nonquasianalyticity exactly when
\[
               \sum_{n\ge1}\frac{1}{n M(n)}<\infty.                 \tag{1}
\]
Indeed the usual test uses \(a_n=m_{n-1}/(n m_n)\). These are nonincreasing and \(a_n\le(a_1\cdots a_n)^{1/n}\asymp 1/(n M(n))\). Conversely the geometric mean is at most \(e n^{-2}\sum_{i\le n}i a_i\), by arithmetic-geometric means on \(i a_i\) and \(n!\ge(n/e)^n\). Summing gives equivalence. The sequence in the usual test is the full derivative weight \(n!m_n\). [Denjoy–Carleman theorem and proof in Rainer, §3](https://arxiv.org/abs/2107.01061)

The normalized log-convexity and derivative-closure assumptions are the usual ones for the quasianalytic resolution theorem. [Bierstone–Milman, §§2–3](https://arxiv.org/abs/math/0108204)

Fix a half-integer \(p=k/2>0\); for the closed surface take \(p=1\). Assume (1). Fix \(0<\delta<1/(p+1)\) and introduce a length density on the parameter axis:
\[
 a_0(s)=M(\lfloor e^{s/4}\rfloor)^{-1}+(1+s)^{-1-\delta}\quad(s\ge0),
 \qquad a_0(s)=a_0(0)\quad(s<0).
\]
It is positive, nonincreasing and integrable on the positive half-axis by (1) (the \(n\)-th interval has length \(4\log(1+1/n)\)). Define
\[
 K(x)=e^{-\sqrt{1+x^2}},\quad A=K*a_0,\quad U(s)=\int_s^\infty A(y)\,dy,\quad
 \Phi=U^{-p},\quad P=1/\Phi'=U^{p+1}/(pA),\quad B(s)=2^s/P(s).
\]

Here and below constants may depend on \(p\) and the sequence. The following estimates on \(s\ge s_0\) hold for a sufficiently large fixed \(s_0\).
* \(A\) is decreasing and integrable on the positive axis. For the contribution to its integral from \(a_0\) on the negative axis use the finite first moment of \(K\), and for the positive axis use integrability of each factor. Integrating over \([s-1,s]\) in the convolution gives \(A(s)\ge c a_0(s)\); monotonicity and integrability give \(A(s)\le C/s\).
* \(U(s)\downarrow0,\ U(s)\ge c s^{-\delta}\). Consequently \(c s^{1-\delta(p+1)}\le P(s)\le C s^{1+\delta}\), \(P\ge1\), and \(B(s)\ge2^{s/2}\). In particular \(\Phi\) is strictly increasing to infinity.
* In a fixed complex disk \(|\sigma-s|<\eta\), both \(A(\sigma)/A(s)\) and \(U(\sigma)/U(s)\) are \(1+O(|\sigma-s|)\) uniformly. Indeed \(K(x+\zeta)\) and its first derivative are bounded by \(C K(x)\) for real \(x\) and \(|\zeta|\le1/4\), using the positive-real square root and its bounded derivative on the strip. Integrate this estimate and use \(A(s)/U(s)\le C s^{\delta-1}\) from the first two bounds for the primitive \(U\). Thus \(P,B,\Phi'\) also have analytic branches within the disk, each with relative deviation \(O(|\sigma-s|)\). Cauchy's estimate bounds their first and second real derivatives by a constant times their center value.
* \(\Phi^{-1}\) extends holomorphically to a disk about \(\Phi(s)\) of radius \(c/P(s)\); on a disk of radius \(\eta'/P(s)\) for sufficiently small \(\eta'\) its deviation from \(s\) is at most \(2\eta'\). To see this, \(\Phi(s+\zeta)-\Phi(s)=\Phi'(s)(\zeta+O(|\zeta|^2))\) uniformly. Rouché's theorem on \(|\zeta|=2\eta'\) gives a unique preimage counted with multiplicity and hence a local inverse throughout the smaller target disk.

## An analytic gluing of the changing frequencies

Use the polynomial \(\chi(t)=10t^3-15t^4+6t^5\) on \([0,1]\). It increases from zero to one, with first and second derivatives zero at both endpoints. For **all real** \(u\), including negative scales, set
\[
 j=\lfloor u\rfloor,\quad
 V(u,W)=4^{-j}F_{\chi(u-j)}(2^jW).
\]
On every open band \(j<u<j+1\), the spatial frequency \(2^j\) is constant. Differentiation in \(u\) acts only on the parameter of \(F\), so it costs no power of \(|W|\). The seam identity for \(F\) and the endpoint jets imply \(V\) is \(C^2\) in \(u\), including after any fixed number of spatial derivatives. If \(i,\ell\le2\), then for real \(W\in\mathbb R^2\)
\[
             |\partial_u^i D_W^\ell V|\le C 2^{(\ell-2)u}.         \tag{2}
\]
At fixed \(u\), \(Q_W(V)=Q(F_{\chi(u-j)})(2^jW)\) retains the uniform ray gap. Its complexified finite Fourier series satisfies \(|V(u,W)|\le C 4^{-u}\exp(C 2^u|\operatorname{Im} W|)\), where now \(W\) consists of two complexified real coordinates.

Choose a large \(L\ge1\) and determine \(s=s(W)\) on the real plane by
\[
       \Phi(s)=\Phi(s_0)+\sqrt{1+|W|^2}/L .
\]
The following real even function is the seed at infinity:
\[
 h(W)=\sqrt{B(s)}\int_{\mathbb R}
             \exp[-B(s)\cosh(u-s)]\,V(u,W)\,du.                  \tag{3}
\]
We need both a relative Hessian estimate and a complex size estimate. The first controls geometry while the second controls all orders of derivatives.

**Relative Hessian estimate.** Factor \(h=b(s)T(s,W)\), \(b=e^{-B}\), and change integration variable to \(v=u-s\). Then \(T=\int K_s(v)V(s+v,W)\,dv\), where
\[
 K_s(v)=\sqrt B\,e^{-B(\cosh v-1)},\qquad J(s)=\int K_s(v)\,dv .
\]
Uniformly \(0<c\le J(s)\le C\). For the lower bound integrate over \(|v|\le B^{-1/2}\). For \(i=0,1,2\), with \(x=B(\cosh v-1)\), one has \(|\partial_s^i K_s|\le C(1+x)^2\sqrt B e^{-x}\). Since \(\cosh v-1\ge v^2/2\), the integral of this majorant times \(e^{a|v|}|v|^\ell\) is \(O_{a,\ell}(B^{-\ell/2})\) for each fixed \(a,\ell\ge0\), by Gaussian rescaling. Together with (2), these bounds justify differentiation under the integral for \(T\) and give
\[
 |\partial_s^i D_W^\ell T|\le C 2^{(\ell-2)s}\quad(i,\ell\le2),
 \qquad |D_W^2 T-J(s)D_W^2V(s,W)|\le C B^{-1/2}.              \tag{4}
\]
For the error, the difference of the two integrands' Hessians costs at most \(C|v|\) by (2) with \(i=1,\ell=2\). Spatial derivatives in (4) hold \(s\) fixed.

Along the real plane \(|Ds|\le CP/L\), \(|D^2 s|\le C(P/L+P^2/L^2)\), by the chain rule for the inverse \(\Phi\). Also \(|D b|/b\le C2^s/L\) and \(|D^2 b|/b\le C(2^s/L+4^s/L^2)\), using \(BP=2^s,\ B,P\ge1\). In differentiating \(bT\) twice, the terms besides \(bD_W^2T\), after division by \(b\), cost at most
\[
 C\big(2^{-s}|Ds|+4^{-s}(|Ds|^2+|D^2s|)
  + (|Db|/b)(2^{-s}+4^{-s}|Ds|)+4^{-s}|D^2b|/b\big)\le C/L .
\]
One derivative likewise gives \(|Dh|/b\le C 2^{-s}\). Consequently
\[
 |Q(h)/b-J(s)Q_W(V(s,W))|\le C(B^{-1/2}+1/L).                 \tag{5}
\]
The constants may be taken uniformly on an entire terminal half-axis before selecting \(s_0,L\). First increase \(s_0\), then \(L\), to keep the error below half the ray gap times \(\inf J\). Thus \(Q(h)/b\) has positive distance from \([0,\infty)\) on the whole plane.

**Local complex estimate.** At real \(W_0\) let \(s=s(W_0)\). In a complex bidisk of radius \(\eta'/P(s)\) about its real coordinate pair, the continued \(\sqrt{1+W_1^2+W_2^2}\) changes by at most \(C\eta'/P(s)\): its radicand changes by \(O((1+|W_0|)\eta'/P(s))\) from \(1+|W_0|^2\). The inverse estimate for \(\Phi\) gives a complex scale \(\sigma\) with \(|\sigma-s|\le C\eta'\). We can choose \(\eta'\) so small that, for every *real* integration variable \(u\),
\[
       \operatorname{Re}[B(\sigma)\cosh(u-\sigma)]
                   \ge \tfrac12 B(s)\cosh(u-s).
\]
Indeed \(B(\sigma)/B(s)=1+O(\eta')\) and the relative error in the hyperbolic cosine is \(O(\eta')\) uniformly since \(|\sinh x|\le\cosh x\) on the real line. The oscillatory growth in the integrand of (3) costs at most \(C\eta' 2^u/P(s)=C\eta' B(s)2^{u-s}\), which is absorbed by the preceding bound since \(2^v\le2\cosh v\). The integral is holomorphic by local uniform domination, without continuing \(u\mapsto V(u,W)\) off the real axis. Its modulus is at most \(C e^{-c B(s)}\). For example, after extracting a fixed fraction of the damping, integrate \(4^{-u}\exp[-cB\cosh(u-s)]\) and absorb the prefactor \(\sqrt{B}\) into the damping. In particular \(h\) is real analytic on the entire finite plane.

## Inversion, flatness and the index

Set \(W=z^{-p}\) on a local branch of the punctured disk, and \(H_p(z)=h(W)\). Evenness makes this a single-valued analytic function, including for odd \(2p\). As \(r=|z|\downarrow0\) the defining equation for \(\Phi\) gives \(r\asymp U(s)\) and \(s\to\infty\). We claim that near a real center \(z_0\ne0\) the composite extends to a bidisk in the two complexified parameters of radius \(aA(s)\) with modulus at most \(C e^{-c B(s)}\). Indeed \(A/U\to0\) by the preceding power bounds. The two local powers \((x\pm iy)^{-p}\), chosen conjugate at the center, change by at most \(C_p aA(s) r^{-p-1}\le C'a/P(s)\) by the derivative bound for the powers on disks of radius \(r/2\). Their half-sum and their difference divided by \(2i\) are the two continued coordinates of \(W\). Choose the constant \(a\) small and apply the complex estimate for (3).

Cauchy's inequality now gives, for \(n=|\alpha|\),
\[
          |\partial^\alpha H_p|\le C^{n+1} n! A(s)^{-n}e^{-cB(s)}. \tag{6}
\]
We use the two lower bounds on \(A(s)\) for different ranges of derivative orders. When \(n\ge\lfloor e^{s/4}\rfloor\), \(A(s)^{-n}\le C^n M(n)^n=C^n m_n\). For smaller \(n\), use \(A(s)^{-1}\le C s^{1+\delta}\) and \(B(s)\ge2^{s/2}\); since \(e^{s/4}\log s=o(2^{s/2})\), even half the damping absorbs this factor uniformly. Estimate (6) gives the claimed \(\mathcal C_m\) bounds. For fixed \(n\), the right hand side is smaller than every power of \(r\) by \(r\asymp U(s)\ge c s^{-\delta}\). Extending by zero therefore gives a smooth flat germ, as follows inductively by applying difference quotients to the zero extensions of the derivatives.

By the complex chain rule,
\[
 (H_p)_{zz}=(W')^2\big(h_{WW}+(1+1/p)h_W/W\big),\qquad
 (W')^2=p^2 z^{-2p-2}.
\]
By (5), \(h_{WW}/b=\overline{Q(h)}/(4b)\) has positive distance from \([0,\infty)\), and \(|h_W/W|/b\le C2^{-s}/|W|\). Both terms in parentheses are invariant under \(W\mapsto-W\), so they give a single-valued sum. On small circles its quotient by \(b\) avoids the closed ray and therefore has winding zero. Thus \((H_p)_{zz}\) has winding \(-2p-2\). Conjugation reverses this sign, so \(Q(H_p)\) has winding \(2p+2=k+2\) on a positively oriented circle and the Hessian eigenline index is \(1+k/2\).

## Realization as positively curved surfaces

Let \(g\) be the round metric on \(S^2\). For a support function \(\rho\), set
\[
 X(u)=\rho(u)u+\nabla_g\rho(u),\qquad
 \mathcal R_\rho=g^{-1}\nabla_g^2\rho+\rho I.
\]
Differentiation in \(\mathbb R^3\) cancels the two normal terms and gives \(dX=\mathcal R_\rho\) on the tangent plane. If this operator is positive, the principal directions are its eigenlines and its eigenvalues are the principal radii with the outward-convex convention. In a stereographic chart \(z\), write \(D=1+|z|^2\). Since \(g=4|dz|^2/D^2\), the complex traceless component of the covariant Hessian is
\[
         \rho_{zz}+2\bar z\rho_z/D=(D\rho)_{zz}/D .
\]
Thus the principal line index is the Hessian eigenline index of \(D\rho\). The same support-function identity is used by Ando and Umehara and in the earlier Bonnet-coordinate method. [Ando–Umehara, Fact 1.5](https://arxiv.org/html/2610.34036v2) · [Gutiérrez–Mercuri–Sánchez-Bringas, Proposition 2.1](https://emis.de/ft/51968)

Locally take \(\rho=1+\epsilon H_p(z)/D\). Positive definiteness holds on a small closed disk for sufficiently small \(\epsilon>0\), by the unit baseline. Since \(D_{zz}=0\), the computation of the index applies verbatim.

Globally use \(\rho(W)=1+\epsilon h(W)/(1+|W|^2)\) in the plane chart. In the pole chart \(z=1/W\) the perturbation is \(\epsilon |z|^2 H_1(z)/(1+|z|^2)\). It belongs to the prescribed class by (6) and is flat at the pole. Compactness allows one \(\epsilon>0\) with \(\mathcal R_\rho>0\) everywhere and \(\rho>0\). To check global convexity, for a unit-speed great circle \(\gamma\) issuing from \(u\) put \(y(t)=\rho(\gamma(t))-X(u)\cdot\gamma(t)\). It has zero Cauchy data and \(y''+y=g(\mathcal R_\rho\gamma',\gamma')>0\). Integration against \(\sin(t-s)\) gives \(y(t)>0\) for \(0<t\le\pi\). Hence \(X(u)\) satisfies every support inequality, with equality only at normal \(u\). The intersection of the support half-spaces is a compact convex body containing a ball. Every boundary point has an active constraint by compactness of the normal sphere; at that normal, tangential differentiation of the active constraint determines the point uniquely as \(X(u)\). Thus \(X\) embeds the sphere as its boundary. By (5) there are no umbilics in the plane chart, while flatness makes the pole umbilic. The sum of the principal line indices on a sphere is \(2\), giving the index at the pole. One can also read the index directly from \((|z|^2 h(1/z))_{zz}=\bar z z^{-3}h_{WW}(1/z)\): the prefactor has winding \(-4\) and the last factor stays off the ray. The coordinate operations in \(X\) preserve the class by log-convexity for products and analytic factors and by the ratio hypothesis for differentiation. The construction is analytic away from the pole.

## The quasianalytic implication

Suppose \(\mathcal C_m\) is quasianalytic. In a graph chart write the immersion as \((x,y,f(x,y))\), using the inverse function theorem in the class. Gram–Schmidt applied to the two coordinate tangents gives an oriented orthonormal tangent frame on a small disk. Let \(b_{ij}\) be the second fundamental form in this frame and \(g=(b_{11}-b_{22},2b_{12})\). Its entries belong to \(\mathcal C_m\) by the differentiation hypothesis and closure under analytic operations. Near an isolated umbilic at \(0\), the zero set of \(|g|^2\) is \(\{0\}\). Bierstone–Milman Theorem 6.2(III) gives \(|g(z)|^2\ge c|z|^\nu\) after shrinking the disk. Choose an integer \(N>\nu/2+2\) and replace \(f\) by its degree-\(N\) Taylor polynomial. Construct the corresponding pair \(g_N\) in its own Gram–Schmidt frame, with the same coordinate order and normal convention. These frame and curvature formulas are analytic functions of the derivatives of order one and two, with denominators bounded away from zero. Thus \(g_N-g=O(|z|^{N-1})\). Shrink the disk until \(|g_N-g|\le (\sqrt c/2)|z|^{\nu/2}\) there. The straight segment between the two pairs then avoids zero on its punctured interior. Both frames extend over the center, so equality of winding gives equality of umbilic index. Ivanov bounds the index of an isolated umbilic on an analytic surface by one, with no curvature restriction, so the theorem applies directly to the polynomial graph even when its Gaussian curvature vanishes at the center. This Taylor replacement is the analytic reduction of Gutiérrez–Mercuri–Sánchez-Bringas (Theorems 3.3–3.4), here given in graph coordinates. For a connected closed positively curved embedded surface the Gauss map is a covering of the sphere and hence a diffeomorphism. On any immersed topological sphere, the principal line index sum forces an umbilic and gives index two if it is unique. Consequently every quasianalytic immersed sphere has at least two umbilics, regardless of the sign of its curvature. This proves the reverse implications in the theorem. [Bierstone–Milman](https://arxiv.org/abs/math/0108204) · [Gutiérrez–Mercuri–Sánchez-Bringas](https://emis.de/ft/51968) · [Ivanov](https://doi.org/10.1023/A:1014797105633)

Ivanov's published result concerns analytic surfaces. Ivanov cites Hamburger’s 1940–41 papers, Bol’s 1943 proof and Klotz’s 1959 analysis of Bol’s argument. For the historical questions about these proofs see Ghomi–Howard. All uses of analytic rigidity above are confined to the quasianalytic implication. [Ghomi–Howard](https://people.math.sc.edu/howard/Reprints/cc.pdf)

## Relation to the smooth counterexamples

Alpöge's announcement credits John-Paul Smith. Ando–Umehara give finite trigonometric seeds, the inversion \(z^{-k/2}\), the same index prescription and the one-umbilic support construction in the smooth category. We retain their inversion and support realization. The frequency-doubling homotopy, the analytic averaging in the scale parameter, and the radius budget (1) supply the prescribed nonquasianalytic class. [Announcement](https://x.com/__alpoge__/status/2089971359921156203) · [Ando–Umehara, introduction and §§1–2](https://arxiv.org/html/2610.34036v2)

In fact the fixed seed (0.1) in their local formula (0.3) \(e^{-|z|^{-k/4}}F(z^{-k/2})\) cannot give this simultaneous estimate. Taylor's formula on a radius for a flat \(G^s\) function gives \(|f(z)|\le C^{n+1}(n!)^{s-1}|z|^n\) for every \(n\). Choosing \(n=\lfloor(2C|z|)^{-1/(s-1)}\rfloor\) gives \(|f(z)|\le C'\exp(-c|z|^{-1/(s-1)})\). On the positive ray at \(z^{-k/2}=\pi/2+2\pi l\), their seed takes the value \(4\). This excludes \(1<s<1+4/k\) for that function. Likewise, along the reciprocal sequence, the perturbation of their global support with damping (2.2) decays as a nonzero constant times \(r^2\exp[-\delta(1+r^{-2})^{1/4}]\), excluding \(1<s<3\). These are obstructions for the stated formulas. [Ando–Umehara, v2](https://arxiv.org/html/2610.34036v2#Sx1.E3)

Smyth–Xavier study index restrictions on Hessian fields. Guilfoyle–Klingenberg proposed a proof for smooth convex surfaces; the smooth counterexamples above preclude that conclusion. Neither is an input to the construction. [Smyth–Xavier](https://www.cambridge.org/core/journals/bulletin-of-the-london-mathematical-society/article/abs/eigenvalue-estimates-and-the-index-of-hessian-fields/74929EEEDE9A4BC10EC8E9AC917DBE62) · [Guilfoyle–Klingenberg](https://arxiv.org/abs/0808.0851)

## Exact replay

Run both scripts with the Python standard library.

~~~sh
python3 -E -B -O verify.py
python3 -E -B -O independent.py
~~~

The first certifies the Bernstein hulls. The second obtains the mean from Fourier constant terms and gives a continuum certificate by a derivative bound and an exact rational mesh. Both exercise failing controls. The derivative estimates, topology and embedding arguments are analytic proofs.
