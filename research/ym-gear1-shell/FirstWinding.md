# The signed replica estimate XII. The first winding coefficient, a conformal gap bound from Fisher zeros and the two-loop width

The period-n pressure difference in XI vanishes to order **exactly \(4n\)** at bare coupling zero. Continuing its meromorphic derivative after removing one pole per distinct uncancelled zero gives a different route to the periodic Bridge A criterion. The form of the necessary concentration is also quantitative on an interval of failures, where it costs order n distinct poles. The weak-scale application below is conditional on a new analytic estimate.

## 1. The first term on ordinary equal cubes

Here allow spacetime dimension \(D\ge3\), with \(Z_n\) the equal cube and \(Y_n=\log Z_n/n^D-\log Z_{2n}/(2n)^D\). Use \(e^{z\operatorname{Re}P}\), normalized trace. Set \(J_D=D\binom{D-1}2\). For **every integer \(n\ge5\)**,
\[
 \boxed{\qquad Y_n(z)=\frac{J_D g}{n}(z/a)^{4n}+O_n(z^{4n+1}),\qquad
       (g,a)=
       \begin{cases}(2,2)&U(1),\\(1,4)&SU(2).\end{cases} \qquad}               \tag{1}
\]

Here is a finite Taylor proof. Divide each plaquette weight by its Haar mean, which cancels from Y. Write the result \(1+B_p\) so that \(B_p=O(z)\) has zero Haar mean as a function of any single incident link. Give the B's separate formal markers. In the logarithm of the expectation of their product of factors \(1+B_p\), a monomial has support connected by shared links. Indeed upon turning off all other markers the integral factors across components and its logarithm adds. Each contribution to a coefficient is a product of moments of sets of distinct plaquettes, with repetitions permitted between sets. In each nonzero moment every used link occurs at least twice by the zero-mean property.

Cut in an axial direction at one of its layers. The plaquettes in a moment crossing that layer draw a simple graph on the transverse vertices, each edge recording one crossing plaquette. The degrees count incidences with the links in the cut direction. Any nonempty graph has minimum nonisolated degree two, so contains at least four edges, and with four it must be one elementary square since \(n\ge5\). The same counting holds at period \(2n\).

Below order \(4n\) a surviving monomial misses at least one cut in each direction, counting layers modulo n even on the larger torus. It lifts to the larger torus with \(2^D\) choices, one per choice of a lift of an initial vertex. Indeed the support lies in a product of n-vertex paths after the missing cuts are deleted. The corresponding components upstairs are disjoint copies. Connectivity forces a single such copy, so projection and lifting preserve all link incidences, multiplicities and moment factors. This argument is independent of which missing layers are used, since the initial lift fixes all paths. Normalization by volume cancels these contributions.

The same applies at order \(4n\) unless in one direction every cut modulo n is used. Then all factors have order one, with exactly four crossings per layer modulo n and no other plaquettes. Each occupied physical layer uses just one square in just one moment. Each transverse link of the square must appear again within that moment, forcing the next and previous layers to carry the same square in the same moment. This is impossible on the larger torus at this order and gives precisely a straight winding tube on the smaller one. All layers belong to that one moment. The logarithm therefore gives coefficient one multiplying its expectation. There are \(J_D n^{D-1}\) tubes, each with only one winding axis.

For SU(2) orient the torus surface consistently, possible because the normalized trace is real. The integrand is \(2^{-4n}\) times the product of fundamental characters. Schur orthogonality on each of the \(8n\) links gives a factor \(1/2\), with one two-valued color index loop at each of \(4n\) vertices. The result is \(4^{-4n}\). For the circle the two coherent orientations survive, giving \(2\cdot2^{-4n}\). This proves (1).

Use \(\mathcal Z_n\) for the distinct uncancelled zeros and poles of \(Z_n^{2^D}/Z_{2n}\). Write \(m_\zeta\) for the signed residue of \(Y_n'\), including its volume normalization. From the subtracted Hadamard expansion in XI,
\[
      \sum_{\mathcal Z_n} m_\zeta\zeta^{-j}
       =\begin{cases}
            0&2\le j<4n,\\
            -4J_Dg\,a^{-4n}&j=4n .
         \end{cases}                                                           \tag{2}
\]
These sums are absolutely convergent. Multiplicities occur in (2) and are **not** needed in the pole costs below.

## 2. A conformal criterion

In a proper simply connected complex domain \(\Omega\) invariant under conjugation and containing \([0,b]\), \(b>0\), use a conformal map \(\phi:\Omega\to\mathbb D\), \(\phi(0)=0,\ \phi'(0)>0\). It is real and increasing on the indicated segment by uniqueness. Put
\[
 r=\phi(b),\quad r<R<S<1,\quad
 E_{n,S}=\{\phi(\zeta):\zeta\in\mathcal Z_n\cap\Omega,\ |\phi(\zeta)|\le S\},
 \quad N=|E_{n,S}|.
\]
With \(p=4n-1\), define
\[
  B_n(r,S)=5N\log2+
     \max\left\{N\log(2/r),\,\sum_{a\in E_{n,S}}\log\frac{2}{|a-r|}\right\}.
\]
There is a constant depending only on \(\Omega,R,S,D\) such that if \(N\le p\),
\[
 \boxed{\qquad
       |Y_n(b)|\le C(1+\log n)\, r\, (r/R)^p e^{B_n(r,S)} .
       \qquad}                                                               \tag{3}
\]

Use \(z(u)=\phi^{-1}(u)\) and set
\[
    H_n(u)=\left(\prod_{a\in E_{n,S}}\frac{u-a}{1-\bar a u}\right)
                    z'(u)Y'_n(z(u)).
\]
It is holomorphic up to radius R with \(\sup_{|u|\le R}|H_n|\le C(1+\log n)\). To check uniformity, the normalized residue count in a disc of radius t at zero is bounded by \(C_D t\) by Jensen, and \(|\zeta|\ge c_D n^{-D}\) by the real-part estimate in XI with \(\binom D2\) plaquettes per site. Each Blaschke factor has modulus at most one. On the compact disc of radius S the quotient \((z(u)-z(a))/(u-a)\) is bounded away from zero by injectivity, continuity and the nonvanishing derivative. Thus for an inside pole, its factor divided by \(z(u)-\zeta\) is bounded by a common constant. The terms subtracted at zero in the Hadamard difference cost \(O(1+\log n)\) by partial summation. Outside the S disc in mapped coordinates, all poles in a fixed large physical disc are a fixed distance from the image of the R disc and from zero. Farther poles cost \(O(\sum |m_\zeta|/|\zeta|^2)\) over that exterior, bounded uniformly as in XI. The value of the derivative at zero vanishes. This proves the bound.

By (1) and Schwarz's lemma on the R disc we gain the factor \((|u|/R)^p\). Integrate the log derivative from 0 to r along two straight segments through a point w uniform in \(|w|\le r\), choosing a good w as in XI. From the first endpoint the angular density is \(1/(2\pi)\), from the second at most \(2/\pi\). Thus the sum of all negative log sine penalties can be taken at most \(5N\log2\). Along the segment from zero, \(|u-a|\ge |u|\,|\sin(\arg w-\arg a)|\) by resolving perpendicular to a. This costs at most \((2/|u|)^N\) apart from the angular penalty. Use \(p\ge N\) to evaluate the resulting radial power at r. On the segment from r use \(|u-a|\ge|r-a|\) times the sine factor for that endpoint. The total path length is at most \(3r\), and real parts of the integrated derivatives recover \(Y_n(b)\) exactly. This gives (3).

For **four-dimensional SU(2)**, if \(N\le4n-1\) on a subsequence with \(\limsup B_n(r,S)/n\le a_0\), we have the fixed-cutoff physical thermodynamic log gap bound
\[
           \boxed{\qquad \gamma(b)\ge 4\log(S/r)-a_0
                                 \qquad\text{if this is positive}.\qquad}      \tag{4}
\]
Indeed take \(R\uparrow S\) after applying (3), \(D_{2n}\le8n^4Y_n\), and III with the obtained seed, whose gap lower bound is \(\log(1/(26D_{2n}))/n\). No uniformity of the constants in \(R,S\) is needed. A subsequence suffices because the conclusion from **each** seed covers all sufficiently large spatial periods.

A simple sufficient hypothesis for \(a_0=0\) is \(N=o(n/\log n)\) on the subsequence, by the elementary zero strip and the bounded derivative of z on the S disc. More generally \(N=o(n)\) and a sublinear endpoint logarithmic sum suffice. If the first sufficient condition holds on every compact subdisc, with the subsequence allowed to depend on the subdisc, (4) becomes
\[
                            \gamma(b)\ge4\log(1/\phi(b)).                      \tag{5}
\]
One also has a necessary density statement. If there is no seed at b then for any \(S>r\),
\[
                          \liminf N\log n/n\ge (4/D)\log(S/r)
\]
in the four-dimensional case. Otherwise a subsequence would have \(N=O(n/\log n)\) and cost strictly below \(4n\log(S/r)\) by the same elementary strip, forcing a seed. Here and below n tends through all integers.

There is a separate check at the origin. Put \(c_\Omega=z'(0)\) and \(a_{\rm rep}=a\) of (1). Comparison of the leading coefficient of \(H_n\) to its Cauchy estimate gives
\[
     \liminf_{n\to\infty}\frac1n\sum_{a\in E_{n,S}}\log(1/|a|)
                                \ge 4\log(S c_\Omega/a_{\rm rep}).
\]
Indeed the leading coefficient in the mapped derivative has magnitude \(4J_Dg(c_\Omega/a_{\rm rep})^{4n}\), and the Blaschke factor contributes the product of the moduli at zero. Use the estimate at R and then take \(R\uparrow S\). In particular the subdisc condition of (5) requires \(c_\Omega\le a_{\rm rep}\) by the elementary zero strip. This is a restriction on how wide one can take a candidate domain around the high-temperature end.

## 3. A linear lower count for an interval of failures

Suppose in some dimension that throughout \([b_1,b_2]\), \(0<b_1<b_2\), \(Y_n(b)\ge c n^{-D}\) for a fixed \(c>0\) and all sufficiently large n. With \(r_i=\phi(b_i)\) and \(S>r_2\), one has
\[
 \liminf N/n\ \ge\
 \min\left(4,\frac{4\log(S/r_2)}
 {5\log2+\max\{\log(2/r_1),\,1+\log(4/(r_2-r_1))\}}\right).                     \tag{6}
\]
Indeed select r by averaging the log cost over the interval \([r_1,r_2]\), using XI's midpoint bound. Apply (3) at that r and use uniformity of its constant. If \(N>p\), the cap of 4 takes care of that subsequence. Then let \(R\uparrow S\).

For example the Wilson circle foil gives \(D_{2n}>.105\) for all \(b\ge8,\ n\ge14\), hence the hypothesis for the four-dimensional circle on \([8,9]\). For the disc \(|z|<20\), take \(r_1=.4,\ r_2=.45\) and \(S\uparrow1\) to deduce
\[
              \liminf \#\{\zeta\in\mathcal Z_n:|\zeta|<20\}/n>.360 .
\]
More significantly, (6) gives a strictly positive lower linear rate in **every fixed thin complex neighborhood of the whole segment** \([0,9]\), by fitting a symmetric simply connected domain inside. The numerical rate depends on the domain. The common vanishing order (1) does not by itself imply a positive gap. Formula (6) would apply to the five-dimensional group as well with the corresponding interval input. No such finite-b interval is assumed proved here for that foil.

## 4. A domain which would give the two-loop scale

Return to four-dimensional SU(2) and write
\[
      \alpha=11/(3\pi^2),\quad \kappa=51/121,\quad
      \Xi(z)=z/\alpha-\kappa\log(1+z/2).
\]
Consider the inverse image of the half strip
\(\operatorname{Re}w>-1,\ |\operatorname{Im}w|<\pi/2\)
under \(\Xi\) in \(\operatorname{Re}z>-1\). This is an admissible \(\Omega\). In fact \(z\mapsto\alpha(w+\kappa\log(1+z/2))\) maps the closed right half-plane \(\operatorname{Re}z\ge-1\) strictly inside itself with Lipschitz constant \(\alpha\kappa<.16\). Use the principal logarithm. The unique inverse is holomorphic by the nonvanishing derivative. The normalized disc map is
\[
       \phi(z)=\frac{\sinh(1+\Xi(z))-\sinh 1}{\sinh(1+\Xi(z))+\sinh 1}.
\]
Indeed sinh maps the indicated translated half strip conformally onto the right half-plane, as follows also by taking its principal inverse there.

**If** the compact subdisc sparsity condition of §2 holds on this domain, then at every \(b>0\)
\[
 \gamma(b)\ge4\log(1/\phi(b))
       \ge8(1-e^{-2})\,e^{-b/\alpha}(1+b/2)^\kappa .                            \tag{7}
\]
Use \(\log((1+x)/(1-x))\ge2x\) at \(x=\sinh1/\sinh(1+\Xi(b))\). In particular \(e^{P(b)}\gamma(b)\) stays bounded below as \(b\to\infty\) for \(P(b)=b/\alpha-\kappa\log b\). The upper boundary height v at large real b solves \(v/\alpha-\kappa\arctan(v/(b+2))=\pi/2\), so
\[
              v=\frac{\pi\alpha}{2}(1+\alpha\kappa/b+O(b^{-2})).
\]
Its limiting value is between .583568 and .583569. Increasing the physical log scale \(\Xi\) by \(\log2\) increases b by \((\alpha+17/(3\pi^4 b))\log2+O(b^{-2})\). The corresponding descent in the variable \(1/g^2=b/4\) has the opposite sign and one quarter of the magnitude. This is a design of a **sufficient** domain for the already specified running law. It does not derive that law from Fisher zeros.

The width in §4 is in the complex **bare coupling**. It does not follow from a b-independent complex neighborhood in the blocked field variables. Even (7) would still require nontrivial separated continuum observables and reconstruction for a continuum mass-gap theorem. There is no proof here that the required sparsity holds for the SU(2) Wilson pairs. The algebraic coefficient in §1 is independent of any analytic continuation hypothesis.

Run firsttube.py with standard Python. It checks the transverse four-cycles, tube incidence, coefficients and zero moments at four periods in both controls and the target, and the scalar constants above. The count for the circle is a consequence of the cited real pressure lower bound, not an extrapolation of a finite root search.
