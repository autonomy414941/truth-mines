# Projected photons III. A Maxwell limit of the compact Wilson foil across the exponential window

This is a continuum interface check for [the separated test in Theorem 7](all-g-block-step-and-os-continuum-reconstruction.md) and thermal nonentry. Use the **ordinary compact U(1) Wilson law in 4D** with plaquette weight \(\exp(b\cos F_p)\), F the principal angle. Set \(Y=\sqrt b\sin F\). Count two-form components once.

Let \(a\downarrow0,\ b\to\infty,\ \log(1/a)\le5b\). At each b take periodic tori whose shortest physical period tends to infinity, or any thermodynamic limit from such tori at that b. For smooth compactly supported two-forms on \(\mathbb R^4\) put
\[
              X_a(f)=a^2\sum_{x,i<j} f_{ij}(a x)Y_{ij}(x).
\]
Then \(X_a\) converges in joint law and all joint moments to the centered Gaussian Maxwell field with covariance
\[
             {\bf E}X(f)X(g)=\langle f,P_{\rm ex}g\rangle_2,\qquad
 P_{\rm ex}(\xi)=\frac{(\xi\wedge)\,\iota_\xi}{|\xi|^2}.                      \tag{1}
\]
The same statement holds on the unit four-torus with \(a=1/L\) and \(P_{\rm ex}(0)=0\). There is no choice of gauge or conditioning on a small-field event. In particular the range includes the exponential length with coefficient \(3\pi^2/11\) and any fixed power correction. No identification of the scale of the non-Abelian theory is assumed.

There are bounded thick magnetic observables satisfying **both** a strictly positive separated covariance and a strictly positive ratio at the two separations in Theorem 7. Their limiting statistics are non-Gaussian, while the underlying linear field is Gaussian and the gap is zero. This distinction matters when interpreting a bounded-observable reconstruction test.

## 1. Inputs from the Wilson cylinder

Use §§2–3 of the variational tests V. We recall the precise volume-uniform estimates, all prior to taking a time limit.

* For any real array c and real t,
\[
   {\bf E}e^{t\langle c,Y\rangle}\le e^{t^2\|c\|^2/2},\qquad
 \|\sqrt b\langle c,F-\sin F\rangle\|_{L^2}\le O(b^{-1/4})\|c\|.              \tag{2}
\]
Here and below the unmarked norm of a lattice array is counting square norm. The first bound follows by shifting the angles in each plaquette Fourier series and dropping phases. The shifted weight parameter increases by at most \(t^2c_p^2/2\). For the second, V (3)–(4) give the unscaled squared bound \(O(b^{-3/2})\|c\|^2\), using opposite signs of physical and dual off-diagonal insertions and the four-link contour displacement around a marked face. In particular this estimate has no factor of the volume.
* There is a bounded integral two-form K of fixed support radius at each face, equivariant under translations, coordinate reflections and charge reversal, such that \(G=F-2\pi K\) satisfies
\[
 \begin{split}
 \Pr(K_p\ne0)&\le C e^{-5.10 b},\\
 \Pr(K_p K_q\ne0)&\le C e^{-10.20 b}\quad\text{for sufficiently separated faces},\\
 \Pr((dG)_c\ne0)&\le C e^{-80 b}.
 \end{split}                                                               \tag{3}
\]
Specifically fill the connected dual current components of total absolute multiplicity at most 100 as in V. The component and all incident edges are tested locally. The projection vertex can be chosen by largest four-cell action so that K has the stated reflection signs. The estimates use only marked faces. They hold for all sufficiently large periods. The sign for reflecting *either* index of \(K_{ij}\) is minus. The tori are not required to be free of monopoles.
* We use \(\sup_p {\bf E}(1-\cos F_p)=O(1/b)\). For example, halve the parameter of a single marked face. The ratio of the resulting partition function to the original is at most the ratio of the two normalized zero Fourier coefficients of \(\exp[-b(1-\cos F)]\), which stays bounded. Indeed each Bessel coefficient divided by \(I_0\) increases in b, by the product of increasing consecutive-order ratios. This also follows from the single face tilt in V.

## 2. Two successive reflection estimates

Here is the point that allows arbitrary smooth test functions on the exponential window. For coefficients c of the component ij let m be the size of the projection of their support onto the two **other** axes. Then
\[
       {\bf E}|\langle c,K_{ij}\rangle|^2
             \le C(e^{-5.10 b}+m e^{-10.20 b})\|c\|^2.                       \tag{4}
\]
The number of sites along i and j is absent.

For the first step, regard the whole i-layer of \(K_{ij}\) at once, retaining arbitrary other coordinates. Let \(C_l\) be the cross second moment matrix of layers at displacement l. By reflection through their midpoint it is symmetric, with \(C_{-l}=C_l\). When the cyclic distance exceeds a fixed D, \(C_l\le0\) in matrix order. Indeed the functions fit on opposite sides of the reflection and acquire a minus sign. Site reflection positivity follows by conditioning, and for a link wall by the positive temporal convolution after fixing the crossing links, exactly as in V §3. One may use both wall types on the same torus. The assertion applies to every linear combination on the layer. We may first take finite tori.

For a test vector v set \(c_l=v^* C_l v\). We have \(|c_l|\le c_0\), and \(\sum_l c_l\ge0\) by positivity at frequency zero. Thus the absolute sum over distant l is at most \((2D+1)c_0\). At **every** layer frequency the covariance is bounded above by \(2(2D+1) C_0\). Fourier inversion bounds the original form by this factor times the sum of the individual layer forms. The same argument in j applies on each fixed i-layer. Reflection in j preserves this restriction and also reverses the orientation sign. Now only the two other axes remain. By (3) the absolute row sum on a set of size m there is bounded by \(C(e^{-5.10 b}+m e^{-10.20 b})\), proving (4). This proof also works for masks without any periodicity in the two other variables. Limits of local expectations are allowed because cuts and the finite tie sets have probability zero by local absolute continuity.

On a bounded physical support \(m=O(a^{-2})\). Consequently (4) makes \(\sqrt b K\) negligible in square mean against any such coefficients of bounded square norm. In particular \(b a^{-2} e^{-10.20 b}\to0\). This argument uses reflection positivity of the full Wilson law. Discarding all configurations on which any K is nonzero would cost a volume factor on the wrong scale.

## 3. Identification of the law

First take any exact real lattice array c of uniformly bounded square norm, \(c=d h\), using the unscaled forward exterior differences. Translation of link angles by \(-t h/\sqrt b\) preserves Haar measure. Hence
\[
      1={\bf E}\exp\{t\langle c,Y\rangle-\tfrac12t^2\|c\|^2+R\},\qquad
 |R|\le \tfrac{t^2}{2}\sum c_p^2(1-\cos F_p)
              +\tfrac{|t|^3}{6\sqrt b}\sum |c_p|^3 .
\]
The remainder is uniformly bounded and tends to zero in \(L^2\), by the single-face estimate. Cauchy–Schwarz and (2) at \(2t\) therefore give
\[
                {\bf E}\exp(t\langle c,Y\rangle)=e^{t^2\|c\|^2/2}+o(1).      \tag{5}
\]
This step needs no size restriction on h. For a continuum exact form \(f=d\phi\), with \(\phi\) a smooth compactly supported one-form, take \(h(x)=a\phi(ax)\). Then \(c_p=a^2 f_p(ax)+O(a^3)\) on the scaled support. The norm error tends to zero.

For \(f=\delta\beta\), with \(\beta\) a smooth compactly supported three-form, take \(c=\delta[a\beta(a\,\cdot)]\) on the lattice. The same approximation holds for the backward adjoint. By (2), (4), and summation by parts, the only remaining term is \(\sqrt b\langle a\beta(a\,\cdot),dG\rangle\). Since \(dG\) is bounded, its contribution in square mean norm is at most \(C\sqrt b\,a^{-3}e^{-40b}=o(1)\) by (3).

The sum of these two classes of smooth tests is dense in the square-integrable two-forms on \(\mathbb R^4\). Any orthogonal complement is distributionally closed and coclosed, hence has Fourier transform supported at zero and vanishes. The classes are orthogonal and their projections are the stated symbol and its complement. Use the uniform second moment bound in (2), Riemann sums and this density to obtain (1) for arbitrary smooth compactly supported tests. Only fixed approximants are used before passing to the limit. Linear combinations give the joint assertion. The first inequality in (2) supplies uniform integrability of every fixed moment. The same reasoning gives convergence as random distributions by the characteristic-functional continuity theorem on the nuclear space of smooth compactly supported tests.

On the unit torus take periodic potentials and add the constant two-forms. With probability tending to one, \(dG=0\) everywhere by (3) and the union bound. On that event \(L^{-2}\sum_x G_{ij}(x)\) is an integer multiple of \(2\pi\), since coordinate planes have the same flux by closure, the plaquette products telescope on each plane and K is integral. Its second moment is \(O(1/b)\) by (2) and (4), so it is zero with probability tending to one. The same zero limit in probability holds after multiplication by \(\sqrt b\). Return to Y using (2) and (4) once more and then use uniform integrability for moments. This proves the zero-mode assertion.

As a further consequence, on the four-torus, for **every** array c of norm at most one the characteristic function at fixed t differs by \(o(1)\), uniformly in c, from
\[
              \exp(-t^2\|P_{{\rm ex},L}c\|^2/2)
\]
with the finite lattice orthogonal projection onto exact forms. Indeed decompose by the finite-dimensional Hodge splitting. For the coexact part use \(dG=0\) on the same high probability event, without inverting a derivative. The constant part uses the same six fluxes simultaneously, and (5) is already uniform. Uniformity in this assertion concerns deterministic tests, without taking a random supremum inside an expectation.

## 4. A bounded magnetic probe and its separated covariance

On \(\mathbb R^4\) let f have only component 12, nonnegative, supported in the unit ball, of integral one and even in time (axis 4). It can be a smooth weight in a thick planar annulus. For fixed nonzero \(\lambda\), take \(O_a=\cos(\lambda X_a(f))\) and its translates. These are bounded, gauge invariant probes of smeared magnetic flux. They are functions of plaquettes throughout a physical region, without perimeter renormalization.

In the limiting field put \(v={\bf E}X(f)^2\), \(c(t)={\bf E}X(f)X(f(\,\cdot-te_4))\). Off the origin the 12-to-12 kernel in (1) is
\[
    -(\partial_1^2+\partial_2^2)\frac{1}{4\pi^2|x|^2}
              =\frac{|x|^2-2(x_1^2+x_2^2)}{\pi^2 |x|^6}.
\]
For \(t\ge8\), \(c(t)\ge[1-8/(t-2)^2]/[\pi^2(t+2)^4]>0\) and \(c(t)\sim1/(\pi^2 t^4)\) as t increases. By joint convergence, for lattice translations approximating t in physical units,
\[
       C_a(t)\ \longrightarrow\
       e^{-\lambda^2 v}\big(\cosh(\lambda^2 c(t))-1\big)=C(t).              \tag{6}
\]
In particular \(C(16)>0\) and \(C(16)/C(8)>0\), and any smaller positive ratio is a valid eventual lower bound. Each limiting probe is bounded, nonconstant and non-Gaussian. Yet \(C(t)\sim e^{-\lambda^2 v}\lambda^4/(2\pi^4 t^8)\), excluding exponential clustering with a positive gap. In fact for \(\lambda=1\), \(C(16)/C(8)>1/20000\) by the kernel bounds and \(x^2/2\le\cosh x-1\le x^2\) on \([0,1]\). The Maxwell covariance has full orthogonal covariance including the rational 3-4-5 rotation. These facts are consistent with the bounded-observable test. That test alone cannot distinguish a composite of a free field from interactions of an elementary field, or replace a uniform mass estimate. The proof of (1) uses the Abelian closed two-form and translations of additive link angles. Neither is a hypothesis-free step for SU(2).

## 5. Checks

In `research/ym-gear1-shell` on `fork/ym-gear1-shell-7d21` with `MaxwellFoil.md` run

    python3 -E -B -O -W error maxwelltest.py
    python3 -E -B -O -W error photontest.py

The first checks 306 cyclic sign examples, the exact four-dimensional Hodge symbol on 256 frequencies and the explicit two-distance ratio. The second uses `perim.cpp` for 4D U(1) at N=6,8,12 with 60 warmup and 240 measurement sweeps, a heatbath and two overrelaxations each. For component ij take the lowest axial nonzero frequency in k. The second moment of the complex normalized Fourier coefficient goes to one for k in the plane (exact), to zero for k outside it (coexact). The fourth moment statistic uses the two real quadratures each scaled by the square root of two, divided by the squared empirical second moment. The last column is the zero-mode second moment.

|N|b|exact|fourth ratio|coexact|constant|
|---|---:|---:|---:|---:|---:|
|8|4|.960736|2.87887|.00152393|.00154349|
|8|64|.991741|2.86582|.00000515|.00000506|
|12|4|.928545|3.01106|.00156955|.00154257|
|12|64|.968790|2.97228|.00000506|.00000515|

These short cold-start runs are normalization checks. In particular they do not certify sampling of the rare flux sectors. All estimates in the proof are for the original unrestricted law.

## Appendix. The two volume-uniform inputs in §1

Here are details so the estimates can also be checked without the earlier notes. Write \(W(u)=\exp[b(\cos u-1)]\) and \(a_n=\widehat W(n)>0\) with normalized circle measure. The coefficients \(a_n/a_0\) are increasing functions of b for \(n\ne0\). Indeed the consecutive Bessel ratio \(I_{k+1}/I_k\) is the logarithmic derivative of \(I_k(b)/b^k\), proportional inside that derivative to \(\int_{-1}^1e^{bx}(1-x^2)^{k-1/2}dx\). Thus reducing a parameter on any set of faces raises the partition function by at most the product of the ratios of zero coefficients. In particular an event forcing action at least D on m specified faces has probability at most \(a_0^{-m}e^{-bD}\) by deleting those weights.

For the second bound of (2), put \(f(u)=u-\sin u\) on the principal interval and \(i v_n=\widehat{Wf}(n)/a_n\). The dual law has weights \(\prod a_{n_p}\) on integer face indices of zero boundary. For distinct indices the physical expectation of \(f_p f_q\) equals \(-{\bf E}_* v_{n_p}v_{n_q}\) by the Fourier expansion. Thus the unscaled squared norm of \(\sum c_p f_p\) is at most
\(\sum |c_p|^2({\bf E} f_p^2+{\bf E}_* v_{n_p}^2)\).
One can first use Fejér sums of Wf in the two marked insertions and pass to the limit by the bounds below. Halving one parameter gives \({\bf E} f_p^2=O(b^{-3})\), since \(f^2\le C(1-\cos u)^3\).

For \(x=|n|/b,\ h(x)=x\,{\rm asinh}(x)+1-\sqrt{1+x^2}\), we have
\[
 \Pr_*(n_p=n)\le(a_n/a_0)\exp(-20 b h(x/5)),\qquad
 a_n\ge c (b+|n|)^{-1}\exp(-b h(x))\quad (b\ge1).
\]
Remove the weight on p and shift its four link contours by \(s={\rm asinh}(x/5)\) in imaginary directions damping the character by \(e^{-4|n|s}\). Twenty other faces each involve one changed link and cost at most \(e^{b(\cosh s-1)}\) apiece. Use the zero index term for the denominator. For the lower bound use the representation of \(a_n\) as probability of difference n of two independent Poisson variables of mean \(b/2\). Tilt their means by the factors \(e^{\pm{\rm asinh}(x)}\) with the appropriate assignment. Their new means differ by n, so their two floors realize the exact difference with the stated lower bound by Stirling and untilting.

Shifting the single-face contour by \({\rm asinh}(x)\), the horizontal integral for \(W f\) is bounded by
\(P(x)b^{-1/2}e^{-b h(x)}(b^{-3/2}+x^3)\)
for a fixed polynomial P. Indeed \(|z-\sin z|\le C |z|^3 e^{|\Im z|}\), with Gaussian decay from the real part of the cosine in the weight. The two vertical sides cost at most \(P(x)e^{-2b}\). For their squared contribution after division by \(a_n^2\) and multiplication by the probability, use \(h(x)-20 h(x/5)<2\) through \(x=2\), and thereafter its derivative is bounded above by a strictly negative constant (differentiate twice). The horizontal contribution is bounded by
\(C b\sum_n P_1(x)e^{-b h(x)}(b^{-3}+x^6)=O(b^{-3/2})\),
using quadratic decay up to one and linear beyond. This proves (2).

Finally \(dF/(2\pi)\) is integral and dual to a circulation. For a connected component of total absolute multiplicity J take its signed indicator u with entries \(0,1,-1\) on dual edges. On at most \(6J\) incident faces its discrete curl converted back to a primal two-form s satisfies
\[
         \sum s_p F_p=2\pi J,\quad |s_p|\le4,\quad \sum s_p^2\le16J .
\]
The last inequality follows by the flat cubical Hodge identity on u and the norm at most two of each directional difference. Take
\(g(t)=\max_{0\le y\le\pi}(ty-1+\cos y)\).
For \(0\le t\le.72\) the two candidates \(\pi t-2\) and \(t\arcsin t-1+\sqrt{1-t^2}\) are at most \(.53 t^2\) (divide by \(t^2\), use monotonicity and check .72). Hence the required local action is at least
\((.18\cdot 2\pi-16\cdot .53\cdot.18^2)J>.856 J\).
At sufficiently large periods there are no components below J=6 except an oriented elementary square at J=4. Here the nonzero absolute coefficients are one 4 and twenty 1's. Taking \(s_0=\sin(\pi/5)\), the analogous lower
\(8\pi s_0-g(4s_0)-20g(s_0)=2+20(1-\cos(\pi/5))>5.81\)
suffices. Through any fixed dual vertex use at most \(8^J\) Euler words and the marked estimate above with \(a_0\ge c/\sqrt b\).

Fill each component of size at most 100 by projecting its edges successively onto the four coordinate planes through the chosen vertex (one coordinate fixed at a time), taking oriented swept strips. For an edge parallel to the projection direction take the degenerate strip. The boundaries telescope since the input is a cycle, and the final image is a point. Take the dual integral K of these strips with the sign giving \(dK=dF/(2\pi)\) on the filled components. This is a bounded local rule once periods are large, using unique local lifts. For the equivariant vertex choice in §1, ties between two distinct four-cell energies have probability zero by analyticity and full density on every fixed block. Reversing an axis just reverses the appropriate strip orientations, with the duality orientation sign occurring twice. This proves (3) by summing the preceding bounds, using disjoint marked sets for two far-apart faces and requiring \(J>100\) for a closure failure.
