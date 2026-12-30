# The signed replica estimate XIV. One ordinary trigger and derivatives through the physical side on the weak tail

We separate two issues. For a **compact** crossover one can try the divergent series of XIII. For the **asymptotic tail** we give a different sufficient estimate, using only real finite-volume derivatives of the ordinary pressure difference through a finite order proportional to the side in running units. It gives a lower gap bound at the two-loop scale. A second option uses Fisher poles in the tail alone. Both require new estimates for Wilson theory. We prove the implications, including uniformity of the rate as the bare coupling increases.

## 1. Inputs and result

Use the isotropic 4D SU(2) Wilson action, III and XI, with
\[
 Y_n(b)=n^{-4}\log Z_n(b)-(2n)^{-4}\log Z_{2n}(b),
 \qquad D_L=\log Z(L/2,L,L,L)-\tfrac12\log Z_L .
\]
The \(Z_n\) are ordinary periodic cubes. Choose \(b_*\ge0\) with some even \(L\ge28\) satisfying \(D_L(b_*)<d=.01981\). A non-strict input is enough after one doubling by III. For \(b\ge b_*\) write
\[
 \Xi(b)=b/\alpha-\kappa\log(1+b/2),\quad
 \alpha=11/(3\pi^2),\quad\kappa=51/121,\quad
 x=\Xi(b)-\Xi(b_*),\quad b=b(x),\quad f_n(x)=Y_n(b(x)).
\]
Use \(r=\pi/2\). Let \(0<\sigma\le1\) be so small that \(D_L(b(x))\le d\) from zero through \(x_2=\operatorname{arsinh}(2\sigma)\). Such a number exists by continuity. The initial slit is \(I=[\operatorname{arsinh}\sigma,x_2]\).

**Real derivative test.** Suppose there is \(\nu>0\) such that for every positive integer X there is a subsequence of integer n tending to infinity with
\[
 \max_{\substack{0\le j<X\\j\le x\le j+1\\0\le h\le m_j}}
     \frac{r^h}{h!}|f_n^{(h)}(x)|\le\exp(o_X(n)),\qquad
         m_j=2+\left\lceil\nu n e^{-j-1}\right\rceil .                          \tag{1}
\]
Here j and h are integers and X is held fixed when taking the limit. These are real pressure cumulant combinations with the chain rule for \(b(x)\). No zero exclusion, convergence of Taylor series or control above \(m_j\) is presumed. For \(j\le x\le j+1\), \(m_j-2\) is the rounded side in physical units up to fixed factors. Set
\[
                         c=\min\{1/(16L),\nu/240\}.
\]

**Alternative pole test.** Instead of (1), suppose that on every compact subset of
\[
                 x=\Xi(z)-\Xi(b_*),\qquad \Re x>0,\quad|\Im x|<\pi/2
\]
in the inverse branch of XII §4, the number of **distinct** poles of \(Y'_n(z)\) is \(o(n/\log n)\) on some subsequence. Here one may use \(c=1/(16L)\). No corridor reaching all the way to the origin in the bare coupling is required.

Under either test, at all \(x>x_2\),
\[
     \boxed{\qquad \gamma(b(x))\ \ge\ \frac{3c\sigma}{\sinh x}
                              \ \ge\ 6c\sigma\,e^{-x} .\qquad}                  \tag{2}
\]
The bound is for the thermodynamic physical log transfer gap at each fixed cutoff. On the initial interval III gives at least \(2\log(1/(26d))/L\). In particular
\(\liminf_{b\to\infty}\exp(b/\alpha)b^{-\kappa}\gamma(b)>0\).
The logarithmic correction matters in this consequence. The choice of running law is an input, with the same normalization as XII. This is a lower bound, not identification of a continuum spectrum or proof of a beta function.

## 2. A harmonic weight with controlled decay at the horizontal edges

On \(w=x+iy\) in the half strip \(x>0,\ |y|<r\), cut along I, put \(s=\sinh w\) and
\[
 H(w)=\int_1^2 \log\left|\frac{s+\sigma t}{s-\sigma t}\right|dt,\qquad
 M_\ell(w)=\exp\left(\ell\int_1^2\log\frac{s+\sigma t}{s-\sigma t}\,dt\right)
                      \quad(\ell=0,1,\ldots).
\]
The exponential is single valued. Use log branches continued together from a real point to the right of I. In the right half-plane of s, a closed loop misses the connected segment \([\sigma,2\sigma]\), so the change of the logarithm is the same multiple of \(2\pi i\) for every t. The integration interval has length one. Hence \(M_\ell\) is holomorphic off I, \(|M_\ell|=\exp(\ell H)\). H extends continuously across I by integrability of the logarithm, is nonnegative, and vanishes on the straight outer edges. In detail the integrals near a possible singularity over an interval of length h are bounded in absolute value by \(O(h(1+|\log h|))\) locally for fixed \(\sigma\), by projecting the singularity to the real line. For \(x>x_2\) real,
\[
 H(x)\ge\int_1^2\frac{2\sigma t}{\sinh x}\,dt
         =\frac{3\sigma}{\sinh x}.
\]
Two useful global upper bounds are
\[
                H\le4,\qquad H\le80 e^{-x}(1-|y|/r).                          \tag{3}
\]
If \(|s|/\sigma\le4\), bound the numerator after scaling by 6. The mean of \(-\log|s/\sigma-t|\) is at most \(1+\log2\), attained at the midpoint. Otherwise the ratio is at most 3. This gives 4. For the other estimate, each integrand is at most \(2\sigma t\Re s/|s-\sigma t|^2\) by the log inequality. For \(\sinh x\ge4\) use \(|s-\sigma t|\ge\sinh x/2\) to bound this by \(16\cos y/\sinh x\), with \(1/\sinh x\le(33/16)e^{-x}\). For \(|y|\ge\pi/4\) instead use \(|\Im s|\ge\cosh x/\sqrt2\), giving \(16 e^{-x}\cos y\). Now \(\cos y\le r(1-|y|/r)\). In the remaining rectangle \(e^x<9,\ |y|/r<1/2\), the bound 4 suffices.

## 3. The real derivative proof

By XI (5) and (6), on I
\[
         |Y_n|\le\frac{2}{3n^4}\rho^{2R},\qquad |Y'_n|\le29\rho^R,\quad
         R=2^{\lfloor\log_2(n/L)\rfloor}>n/(2L),\quad \rho=26d<e^{-1/2}.
\]
Indeed the image of I has fixed positive length, sufficient for the derivative estimate once n is large. Use \(\ell=\lfloor cn\rfloor\). Since \(4c\le1/(4L)\), \(|M_\ell|\) times either input is bounded on both sides of I. The derivative here is in the bare coupling.

Fix an integer \(X>x_2\) and take the subsequence for (1). In each open cell \(j<x<j+1\), define
\[
 F_j(x+iy)=\sum_{a=0}^{m_j-1}f_n^{(a)}(x)\frac{(iy)^a}{a!},\qquad
 2\bar\partial F_j=f_n^{(m_j)}(x)\frac{(iy)^{m_j-1}}{(m_j-1)!}.
\]
The identity is a direct telescoping. Write \(u=|y|/r\). For \(0\le u\le1\), by (3),
\[
 |M_\ell|u^{m_j-2}\le1,\qquad
    80cn e^{-j}\le \nu n e^{-j-1}\le m_j-2 .
\]
Use \(\log u\le u-1\). Therefore throughout each cell
\[
 |F_j|\le e^{o_X(n)},\qquad
 |\bar\partial(M_\ell F_j)|\le u e^{o_X(n)}.                                     \tag{4}
\]
Polynomial factors in n are absorbed in the little-o term. Across \(x=j>0\) inside the rectangle the weighted jump \(|M_\ell(F_{j-1}-F_j)|\) is at most \(u e^{o_X(n)}\) as well. The common Taylor terms cancel and the remaining powers start at \(m_j\), the smaller order. At the straight outer sides the bound on \(|M_\ell F_j|\) is \(e^{o_X(n)}\), except at \(x=X\), where \(e^{80cn e^{-X}}\) is an additional factor. On I, \(F_j=f_n\) and the initial estimate applies.

Fix a real \(x_2<x<X\). Apply the Cauchy–Pompeiu formula to the piecewise functions \(M_\ell F_j\), summing the cells. In the interior area integrals the kernel \(1/|w-x|\) is locally integrable. Across a vertical seam even the kernel at an evaluation point on that seam is harmless, since \(u/|w-x|\le1/r\). Formally, first take a real evaluation point off the seam and then use the same uniform bound and continuity of the common real value. The two slit boundary integrals have bounded length and stay separated from x. One may delete a thin rectangle about I and let its thickness go to zero at fixed n, using continuity of H, of the polynomials up to each edge and the common real value there. The short end edges disappear. This gives
\[
       |f_n(x)|e^{\ell H(x)}\le \exp(80cn e^{-X}+o_{X,x}(n)).
\]
Only boundary magnitudes are used, with no sign assumption on either side of the slit.

Since \(D_{2n}\le8n^4 Y_n\), whenever \(H(x)>80e^{-X}\) we eventually have a III trigger at \(2n\). Each such trigger gives
\[
             \gamma(b(x))\ge n^{-1}\log(1/(26D_{2n})).
\]
Take the limit along the indicated subsequence and then let X tend to infinity. The resulting bound is \(cH(x)\), proving (2). This order of limits avoids a uniform remainder assumption in X.

## 4. The pole alternative

For this proof use \(G_n(w)=Y'_n(b(w))\), a meromorphic function on the open half strip, with the prime still in the bare coupling. Work on the closed rectangle
\(\epsilon\le\Re w\le X,\ |\Im w|\le r-\epsilon\)
containing I and the target in its interior. Take the larger compact rectangle obtained by replacing \(\epsilon\) by \(\epsilon/2\) and X by \(X+1\). Multiply \(G_n\) by \(\Pi_n=\prod_\omega(w-\omega)/A\) over its distinct poles in the larger rectangle, where A exceeds the larger diameter. By the subtracted Hadamard and Jensen argument of XI–XII,
\[
                    \sup|\Pi_n G_n|\le C_{\epsilon,X}(1+\log n)
\]
on the smaller rectangle. Indeed for inside poles use the bounded divided quotient \((w-\omega)/(b(w)-b(\omega))\) on the larger compact set, by injectivity. Other factors have modulus at most one. Outside poles at bounded distance in the bare plane are separated from the smaller image by a fixed positive distance, and the subtractions at zero cost at most \(O(1+\log n)\). At large bare radius the subtracted sum is uniformly bounded by the linear residue count of XI.

On the real segment from \(x_2\) to the target,
\(\log|\Pi_n|^{-1}=o_{\epsilon,X}(n)\)
uniformly along the chosen subsequence. Each factor costs \(O_{\epsilon,X}(1+\log n)\) by the elementary Wilson zero strip of width \(1/(64n^4)\) in XI and the bounded derivative of the inverse map on the larger rectangle. Apply the maximum principle to \(M_\ell\Pi_nG_n\) off I. The slit input is bounded as above, and the other edges cost at most
\[
 \exp\big(cn(80e^{-X}+\eta_X(\epsilon))+o_{\epsilon,X}(n)\big),
       \qquad \eta_X(\epsilon)\longrightarrow0
\]
by the vanishing of H on the left and horizontal edges. Along the stated real segment, H is at least \(3\sigma/\sinh x\) using its value bound at the right target x and continuity at \(x_2\). Remove \(\Pi_n\) on that segment and integrate \(Y'_n\) in the bare coordinate. The starting value is exponentially smaller than required since \(H\le4\) and \(c\le1/(16L)\). Use III as in §3, then let \(\epsilon\) decrease to zero before sending X to infinity. This proves (2) under the alternative test.

These two sufficient conditions can be checked independently. In particular a narrow complex neighborhood at the strong crossover is compatible with a wider asymptotic tail. Neither test follows from analyticity in blocked **field** variables alone. Even with (2), separated continuum probes, nontriviality, and control of the vacuum limits would need separate verification.

Run slitstep.py with standard Python for the rational comparisons and vertical differentiation checks. These do not make a claim about large-order Wilson derivatives.
