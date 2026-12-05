# A uniformly separated set with logarithmic convex dispersion

**Theorem.** For every \(d\ge2\) there are a Delone set \(Y\subset\mathbb R^d\) and a constant \(C_d\) such that every convex body \(K\) with
\[
                |K|\ \ge\ C_d\log(2+\operatorname{diam}K)
\]
contains a point of \(Y\) in its interior. The same set works for every translate, orientation and aspect ratio. Once the finitely many integer constants for a fixed dimension have been chosen, its points can be specified by finite searches and uniformly convergent series.

**Corollary.** There is a uniformly discrete dense forest in every \(d\ge2\) with Euclidean visibility
\[
                   V(\varepsilon)\ll_d
                 \varepsilon^{-(d-1)}\log(1/\varepsilon)
                 \qquad(0<\varepsilon<1/2).
\]
Indeed, a rectangular box of length \(V\) around the segment with transverse side lengths \(\varepsilon/\sqrt d\) has volume \(V(\varepsilon/\sqrt d)^{d-1}\). Its diameter is at most \(V+1\). Taking the implied constant sufficiently large gives the result. Uniform separation bounds the number of points in any radius-\(R\) ball by \(O_d((1+R)^d)\).

Kashkan proved this visibility rate at finite density in Theorem 1.1 of his paper. Chapter 4, p. 45 of his thesis draft asks whether a uniformly discrete forest achieves the same order. Alon, following a discussion with Gady Kozma, gives a planar uniformly discrete bound with one further iterated logarithm and outlines an argument by successive random perturbations. Danzer's volume-one problem requires a volume bound independent of diameter and remains open. [Kashkan, Theorem 1.1](https://arxiv.org/abs/2407.01633) · [Kashkan, thesis, Ch. 4, p. 45](https://www.mathematics.utoronto.ca/sites/www.mathematics.utoronto.ca/files/Copy%20of%20Kirill%20Kashkan%27s%20Thesis.pdf#page=52) · [Alon, concluding remarks](https://web.math.princeton.edu/~nalon/PDFS/forest2.pdf) · [Solomon and Weiss](https://arxiv.org/abs/1406.3807)

In Kashkan's terminology the theorem gives a uniformly discrete *relaxed Danzer set* with logarithmic error. For a box of volume \(v\), shortest side \(0<\varepsilon\le1\) and longest side \(L\), one has \(L\le v/\varepsilon^{d-1}\). Thus \(v\ge C'_d\log(2+1/\varepsilon)\) implies \(v\ge C_d\log(2+\sqrt d L)\) upon increasing \(C'_d\), since \(\log(2+v)=o(v)\). Kashkan's thesis gives this order of error at finite density in Theorem 3.1.2. The additional property here is a fixed positive spacing, uniform over all scales. [Thesis, Definition 3.1.1 and Theorem 3.1.2](https://www.mathematics.utoronto.ca/sites/www.mathematics.utoronto.ca/files/Copy%20of%20Kirill%20Kashkan%27s%20Thesis.pdf#page=39)

For example, in dimension three the set constructed here hits every rectangular plate with sides \(L,L,C\log L/L^2\) for all sufficiently large \(L\) and sufficiently large fixed \(C\). Its volume is \(C\log L\), and its diameter is asymptotic to \(\sqrt 2 L\).

## Construction

Write \(m=d-1\). Choose one coordinate as longitudinal and list the other \(m\) coordinates in their original order. In this chart start with the array
\[
                 (n,k+\omega n^2),\qquad (n,k)\in\mathbb Z\times\mathbb Z^m,\qquad
                 \omega=(\theta,\ldots,\theta^m),\quad\theta=2^{1/d}.
\]
Each point will receive a transverse displacement of sup norm \(<1/8\). We use finitely many copies of the array in each chart. A periodic coloring assigns their points to disjoint regions of physical space. Within each copy we perturb periodically in **both** labels \(n,k\). This gives independent trials even across a wide cross-section of a long box. The quadratic term supplies enough points near every target before the next perturbation, independently of all earlier choices.

All distances in the construction are sup-norm distances unless specified. Write \(e(t)=\exp(2\pi i t)\). Constants in intermediate estimates may depend on fixed masks and on \(d\).

### Protected regions for the different copies

For any fixed integer \(B\ge1\) use \(dB\) colors, one for each chart and each of its \(B\) copies. Color the unit cubes of the integer grid periodically with an integer period \(T\) in each coordinate. For color \(i\) let \(U_i\) be the interior of the union of its closed cubes. The coloring can be chosen with periodic smooth functions \(0\le\psi_i\le1\), supported where the distance from \(U_i^c\) is at least \(7/4\), and constants \(W\in\mathbb N,\ c>0\) such that, in the chart of color \(i\),
\[
 x_l=(t+l,y+a l),\quad t\in\mathbb Z,\ y\in\mathbb R^m,\ |a|_\infty\le1
 \quad\Longrightarrow\quad
 \sum_{0\le l<N}\psi_i(x_l)\ \ge\ cN\qquad(N\ge2W).                    \tag{1}
\]

To see this, set \(T=4W\) and choose independent uniform colors on the torus of cubes. Mesh \(t\bmod T\) exactly, \(y\bmod T\) to accuracy \(1/8\) and \(a\) to accuracy \(1/(8W)\), including the slope endpoints. Here and below a mesh accuracy is a bound on the distance to the nearest grid point. The uniform grids just specified give at most \(dB\,T(8T)^m(16W+1)^m\) tests. At each \(l=0,10,20,\ldots<W\) require all cubes with indices within \(4\) of \(\lfloor x_l\rfloor\) to have the specified color. These events use disjoint longitudinal coordinate ranges modulo \(T\), each with probability \((dB)^{-9^d}\) for \(W\ge10\). The probability that any test fails is at most the number of tests times \( (1-(dB)^{-9^d})^{\lceil W/10\rceil}\), which tends to zero as \(W\to\infty\). Passing to the true trajectory changes the sample by at most \(1/4\), leaving its distance from the complement greater than \(3\). Convolving the indicator of the region of depth \(>2\) with a nonnegative smooth unit-mass bump supported in the radius-\(1/4\) cube gives a mask supported at depth at least \(7/4\). Each run of \(W\) supplies a value \(1\), so \(c=1/(2W)\) works. Smoothness gives \(\sum_v|\widehat\psi_i(v)|<\infty\) by integration by parts in the variable of largest frequency.

For a copy with color \(i\), keep precisely the labels whose **original** point is at depth at least \(1/2\) in \(U_i\). After all perturbations these points have depth \(>3/8\). The open balls of radius \(3/8\) around points of distinct colors lie in disjoint interiors, so their centers are at least \(3/4\) apart. Within a copy, unequal longitudinal coordinates are at least \(1\) apart, and distinct transverse labels on the same plane are at least \(3/4\) apart after displacement. This proves uniform separation as soon as the displacement bound is verified.

### Candidates before a periodic perturbation

Fix one chart and its mask \(\psi\). Let \(u(n,k)\in\mathbb R^m\) be any table of common integer period \(P\ge1\) in all \(d\) labels. Let \(s,t\in\mathbb Z\), \(y,\beta,\gamma,z\in\mathbb R^m\), and \(|a|_\infty\le1\). For \(0\le l<N\) put
\[
  x_l(z)=(t+l,y+a l+z),\qquad
  w_{l,k}=k+\omega l^2+\beta l+\gamma+u(s+l,k).
\]
There are constants \(c_0,C_0>0\) and an exponent \(E=20(m+1)^2\) such that, for \(0<r\le1/8\) and \(N\ge C_0(P/r)^E\),
\[
 \sum_{l,k}\psi(x_l(z))\,{\bf1}_{\{|w_{l,k}-z|_\infty<r\}}
                   \ \ge\ c_0 N r^m.                                    \tag{2}
\]
The exponent is independent of the coloring and all constants are uniform in the table, target and affine phases.

**Proof.** Take \(C_0\ge 2W\) so that (1) applies. Fix \(k_0\bmod P\) in each transverse coordinate. For this class \(u_l=u(s+l,k_0)\). The presence of a nearby \(k\) is tested on the unit torus at
\[
         (\omega l^2+\beta l+\gamma+k_0+u_l-z)/P.
\]
Minorize its indicator by the product of periodic triangular tents \(g_\delta\) of height \(1\) and half-width \(\delta=r/(2P)\) in each coordinate. A nonzero value ensures one label within \(r/2\). In one coordinate the Fourier coefficients are \(\delta(\sin(\pi h\delta)/(\pi h\delta))^2\), with value \(\delta\) at zero. They are nonnegative, sum to \(1\) by absolute convergence and evaluation at zero, and have tail \(O(1/(\delta K))\) for \(|h|>K\). The product has mean \(\delta^m\), Fourier norm \(1\) and sup-frequency tail \(O_m(1/(\delta K))\). Choose \(K=\lceil C\delta^{-(m+1)}\rceil\) to bound that tail by \(c\delta^m/4\). The zero mode contributes at least \(cN\delta^m\) by (1), before splitting the longitudinal residues.

For each \(0<|h|_\infty\le K\), expand the mask in its Fourier series and split \(l\) modulo \(P\). Every mask mode introduces only a constant and a linear phase in \(l\). Each progression now has a constant table entry. It remains to bound a normalized sum of \(L=\lfloor N/P\rfloor\) or \(\lceil N/P\rceil\) terms with phase
\[
                      P(h\cdot\omega)j^2+\xi j .
\]
For \(1\le H\le L\), its squared absolute value is
\[
             \ll_m H^{-1}+(HPK)^m/L .                                   \tag{3}
\]
Indeed, extend the exponential by zero outside the summation interval, average its first \(H\) translates and apply Cauchy–Schwarz over at most \(L+H\) indices. Upon squaring, the diagonal contributes \(O(1/H)\) after normalization and the other terms are bounded by the greatest normalized correlation at gaps \(1\le u<H\), times an absolute constant. Each correlation is a geometric sum with ratio \(e(2uP h\cdot\omega)\). Its modulus before normalization is at most \(1/(2\|2uP h\cdot\omega\|_{\mathbb R/\mathbb Z})\). Subtract the nearest integer from \(2uP h\cdot\omega\). The result is a nonzero algebraic integer by Eisenstein's criterion for \(X^{m+1}-2\), and all its other \(m\) conjugates have modulus \(O_m(HPK)\). Its nonzero integer norm gives (3).

Take \(H=\lceil C'\delta^{-(2m+2)}\rceil\). Uniformly for the retained modes, the square root in (3), multiplied by \(\sum_v|\widehat\psi(v)|\), is at most \(c\delta^m/4\) once \(C',C_0\) are large. In fact with \(X=P/r\), the requirements \(L\ge H\) and \(L\gg(HPK)^m\delta^{-2m}\) follow from \(N\ge C_0X^E\), since \(P\le X,\ K\ll X^{m+1},\ H\ll X^{2m+2}\) and \(E>1+(3m+4)m+2m\). Recombining the progressions by their lengths and using Fourier norm \(1\) bounds the nonzero retained contribution by \(cN\delta^m/4\). Thus each transverse residue class supplies at least \(cN\delta^m/2\). Summing over \(P^m\) classes proves (2). In particular the longitudinal residues need no separate lower bounds for the mask. \(\square\)


### A finite perturbation for a whole band of diameters

Let \(j\) index longest side lengths in \([2^j,2^{j+1})\), put \(N_j=\lfloor 2^j/(32d)\rfloor\), and put \(\Delta_j=2^{-(m+2)j}\). At one stage the copy serves the entire band \(b\le j<2b\), with \(b\) a sufficiently large integer. The period of its new table is \(M=2^{4b}\) in each label. Suppose \(P\mid M,\ |u|_\infty\le1/8\), and \(r\le1/8\) satisfies \(N_b\ge C_0(P/r)^E\). Add independent vectors uniform on \([-r,r]^m\), one \(\xi_{n,k}\) for each label modulo \(M\).

Fix a test given by \(j\), a start \(s\bmod M,\ t\bmod T\), affine parameters \(y,a,\beta,\gamma\) as in (2), and an open transverse parallelepiped \(S=G'(-1,1)^m\) of diameter \(O_d(2^j)\). A label succeeds if, with \(z'=w_{l,k}+\xi_{s+l,k}\), one has \(z'\in S\) and \(x_l(z')\) at depth \(>1\) in the given color. By integrating the uniform density of each displacement and using (2), the sum of its success probabilities over labels is at least
\[
 \frac{1}{(2r)^m}\int_S \sum_{l,k}\psi(x_l(z))
             {\bf1}_{\{|w_{l,k}-z|_\infty<r\}}\,dz
       \ \ge\ c_1 N_j |S|,\qquad c_1=c_0/2^m .                        \tag{4}
\]
The mask is supported at depth \(>1\) by its construction. The potentially successful labels satisfy \(0\le l<N_j\) and \(\operatorname{dist}_\infty(w_{l,k},S)<r\), so there are only finitely many. They use distinct entries of the random table. Indeed \(N_j<M\), and for the same \(l\) any two eligible \(k\)'s differ by at most \(\operatorname{diam}_\infty S+2r+2\|u\|_\infty<M\). Thus the probability of no success is at most \(\exp(-c_1N_j|S|)\). This is the reason to put the transverse index in the random table.

Here is a finite set of tests that suffices for **all** locations. Use the mesh accuracies below, with rational grids and nearest representatives on each indicated torus. A matrix entry bound \(D_d 2^j\) with \(D_d=10d\) will suffice.

| Parameter | Range | Accuracy per coordinate |
| --- | --- | --- |
| \(s,t\) | integer residues modulo \(M,T\) respectively | exact |
| \(y\) | modulo \(T\) | \(\Delta_j\) |
| \(a\) | \([-1,1]^m\) | \(\Delta_j/N_j\) |
| \(\gamma,\beta\) | modulo \(M\) | \(\Delta_j,\ \Delta_j/N_j\) respectively |
| \(G'\) | \(m\)-by-\(m\) matrices with the stated entry bound | \(\Delta_j\) |

Keep tests with \(N_j|S|\ge A j\). Here \(A\) is a constant fixed below. Adding an integer multiple of \(M\) to any entry of \(\beta,\gamma\) merely relabels \(k\) by multiples of \(M\), possibly depending on \(l\). Both tables are unchanged. Physical positions have their own translation parameter \(y\bmod T\). In particular no assumption relating \(T\) and \(M\) is needed.

There are at most \(\exp(C_2 j)\) tests at level \(j\), for a constant depending only on \(d,T\). Indeed \(M\le 2^{4j}\), \(N_j\le2^j\), every range and inverse mesh in the table is at most a fixed power of \(2^j\) times a fixed constant, and the number of coordinates is fixed. Choose an integer \(A\) with \(c_1A>C_2+2\), uniformly over the finitely many colors. The sum of the failure probabilities for \(b\le j<2b\) is less than one. Thus a single periodic perturbation succeeds on every retained test. The successful inequalities are open in the finitely many real table entries, so the entries may be chosen rational and of norm strictly below \(r\).

### Returning to the same copy at a finer scale

Choose \(B\) so that
\[
                     2^B>E(4+2(m+2)).
\]
This choice precedes the coloring, which fixes \(T,W,c_0,C_0,C_2,A\). For a sufficiently large integer \(b_0\) use the bands beginning at \(b=b_0 2^i\), \(i=0,1,\ldots\), assigning band \(i\) to copy \(i\bmod B\) of **every** chart. For a copy's first band use \(u=0,P=1,r=1/16\). For each later band, if \(h\) began this copy's previous band, take
\[
                  b=2^B h,\qquad P=2^{4h},\qquad r=2^{-2(m+2)h-8}.
\]
The sum of all earlier table increments has period \(P\), since all periods are powers of two. The strict inequality for \(B\) gives \(N_b\ge C_0(P/r)^E\) for every \(h\ge b_0\) by increasing \(b_0\) once. It covers the initial stage as well. Thus (4) applies inductively with arbitrary earlier successful choices. The total displacement of a label is less than \(1/8\), and after a band beginning at \(b\) the entire remaining displacement has norm at most \(2^{-2(m+2)b-7}<\Delta_j\) for each of its levels. The series is uniformly convergent over labels. Write its limit as \(u_\infty(n,k)\).

### From the tests to convex bodies

First consider an orthogonal box with longest side \(L\in[2^j,2^{j+1})\) and volume \(v\ge1\). Orient its longest unit vector \(v_1\) so its largest coordinate is positive and use that chart. Write a point as \((s,x')\), set \(\lambda=(v_1)_s\ge1/\sqrt d\) and \(a=(v_1)'/\lambda\), so \(|a|_\infty\le1\). Define the shear \(D(w)=w'-aw_s\); it kills \(v_1\). On \(v_1^\perp\) it has smallest singular value at least \(1\), since \((0,Dw)=w-(w_s/\lambda)v_1\) is an orthogonal sum. Its operator norm is bounded in terms of \(d\).

Let \(L_h,v_h\), \(2\le h\le d\), be the transverse side lengths and orthonormal directions. Let \(G\) have columns \(D(v_h)L_h/(32d^2)\). Choose \(N_j\) successive integer planes in the central longitudinal interval of radius \(\lambda L/8\), starting at \(n_0\). Let \(y_0\) be the transverse coordinate of the central axis on that plane. Then at every one of those planes the interior of the box contains
\[
                 (n_0+l,\ y_0+a l+G(-1,1)^m).                           \tag{5}
\]
Indeed a transverse vector \(\sum_{h\ge2} t_h v_h L_h/(32d^2)\), \(|t_h|\le1\), changes the longitudinal coordinate by at most \(L/(32d)\); one compensates along \(v_1\), using strictly less than half its side length. The singular value estimate gives
\[
 N_j|\det G|\gg_d v,\qquad
 \|G\|_{\rm op}\ll_d 2^j,\qquad \|G^{-1}\|_{\rm op}\ll_d 2^{mj}.       \tag{6}
\]
For the last bound the smallest side is at least \(v/L^m\ge L^{-m}\). In particular each entry of \(G/2\) lies strictly inside the mesh range above.

Round \(G/2\) to \(G'\) at accuracy \(\Delta_j\). By (6),
\(\|G^{-1}G'-I/2\|_{\infty\to\infty}\ll_d 2^{-2j}\). In particular \(G'[-1,1]^m\) has volume \(\gg_d|\det G|\) and lies in \(G[-3/4,3/4]^m\). Every transverse error of norm \(3\Delta_j\) still leaves it inside \(G(-1,1)^m\) for \(j\ge b_0\), after increasing \(b_0\) once if necessary. Thus the test for this shape is retained if \(v\ge C j\).

Use the exact starting residues of \(n_0\) and round the physical slope \(a\) as well as
\[
             y=y_0,\qquad \beta=2n_0\omega-a,\qquad
             \gamma=\omega n_0^2-y_0.
\]
A successful test supplies \(l,k\) and \(z'\in S\). Restore the true parameters, relabeling \(k\) by multiples of \(M\) when taking torus representatives. The displacement \(z'\) relative to the true line changes by at most \(2\Delta_j\) at this stage, from the errors in \(\beta,\gamma\). The relabeling preserves both the previous table and the current increment because their periods divide \(M\). For the restored label, the uniform tail bound makes the contribution from later stages at most \(\Delta_j\). At the true parameters the identity
\[
       k+\omega(n_0+l)^2+u_\infty(n_0+l,k)
       = y_0+a l+\big(k+\omega l^2+\beta l+\gamma+u_\infty(n_0+l,k)\big)
\]
identifies the transverse coordinate of the physical point. It belongs to (5). Compared with the test's physical location, the final point moves by at most \(5\Delta_j\) modulo the color period, including the errors in \(y,a\). The test location had depth \(>1\); the original, undisplaced label is within a further \(1/8\). Its depth exceeds \(1/2\), so this label was kept. This proves the hitting claim for boxes with \(j\ge b_0\) and \(v\ge\max(1,Cj)\).

For completeness, any convex body \(K\) contains an orthogonal box of volume \(\gg_d |K|\). Choose a maximum-volume inscribed simplex \(p_0,\ldots,p_d\), and let \(A\) have columns \(p_i-p_0\). Replacing \(p_i\) by an arbitrary \(x\in K\) shows \(|(A^{-1}(x-p_0))_i|\le1\) by maximality. Hence \(|K|\le2^d|\det A|\). The unit simplex contains a Euclidean ball of radius \(1/(4d)\) about \((1/(2d),\ldots,1/(2d))\); its image under \(A\) contains an orthogonal box of the desired volume, by the singular value decomposition. Translating back gives the box inside \(K\). Its longest side is at most \(\operatorname{diam}K\). Enlarging \(C_d\) in the theorem makes the hypothesis vacuous for inscribed boxes with longest side \(<2^{b_0}\) (their volume is bounded). For the other boxes the preceding argument supplies an interior point. Finally, balls of a sufficiently large fixed radius satisfy the volume hypothesis at every center. This gives relative density and completes the proof. \(\square\)

### Finite specification

For each fixed dimension the finite integer constants can be fixed once. Enumerate colorings on finite tori until all the finite patch tests succeed. At each band enumerate rational displacement tables until each retained test has a successful label at depth \(>1\) with transverse position in the open parallelepiped. The coordinates used in these tests are real algebraic numbers, the depth predicate is membership in a finite periodic union of rational cubes with a rational erosion, and the lists of potentially successful labels are finite and bounded by the displayed formulas. The positive probability and openness arguments prove termination. The tail estimate gives a uniform modulus for the resulting points; label admission uses only their original algebraic coordinates. This is an existence proof with an exhaustive-search specification. The sizes of its finite searches can be enormous.

## Reproducing the finite checks

Run both scripts from this directory with the Python standard library.

```sh
python3 -E -B -O verify.py
python3 -E -B -O independent.py
```

For each fixed dimension, the proof supplies estimates uniform in location, shape and scale. The finite checks exercise the identities on which those estimates depend.

- `verify.py` checks 240 changes of label at translated starting points, four transverse integrals by two exact methods, 48 slices of tilted three-dimensional boxes and the scale inequalities through dimension 33. On an 80-plane quadratic array with period-two displacements, 2,219 dyadic intervals cover the entire real affine-slope parameter modulo two. Integer square-root enclosures and circular gap tests certify two nearby labels for every slope and intercept. Removing the quadratic term produces an explicit missed target.
- `independent.py` exhaustively enumerates small periodic displacement tables. It checks 2,422 exact miss probabilities by grouping forbidden outcomes by residue. In 1,426 cases a residue is reused and multiplying the individual miss probabilities gives a different answer. This tests the role of the distinct-label hypothesis in (4).
