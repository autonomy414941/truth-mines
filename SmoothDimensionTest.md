# A single smooth subvariety detects a Lefschetz inverse, and the dimension 2i+1 test for numerical versus homological equivalence

Paper proof in arbitrary characteristic. Use geometric rational etale cohomology for one invertible prime, and rational algebraic cycles. All base fields for the statements are algebraically closed. Omit Tate twists. Write \(D_i(A)\) for equality of numerical and homological equivalence for **dimension i** cycles on A. Write \(B_i(X,L)\) for algebraicity, by a rational correspondence, of the inverse to \(L^{n-i}:H^i(X)\to H^{2n-i}(X)\), with \(n=\dim X>i\). No support requirement is imposed in the definition of \(B_i\).

## 1. Results

**Theorem 1 (one subvariety).** Suppose \(2\le i<n\) and \(B_j(X,L)\) holds for \(0\le j<i\) on a smooth connected projective X with very ample L over k. There is a smooth connected i-fold \(Z\subset X^2\) over k and a positive rational c as follows. Put \(H=L_1+L_2\) on \(X^2\), \(r=2(n-i)-1\). Take the geometric generic complete intersection Y in a general projective **r-dimensional** family of r-tuples of high equal degree through Z, as specified in Section 2. It is smooth of dimension \(2i+1\), over \(\overline{k(t_1,\ldots,t_r)}\). Write h for \(H|_Y\). Then
\[
 [Z]\equiv_{\rm num} c\,h^{i+1}\quad\text{on }Y,\qquad
 B_i(X,L)\quad\Longleftrightarrow\quad
            {\rm cl}_Y[Z]=c\, h^{i+1}.                                    \tag{1}
\]
The coefficient c is the ratio \(\deg_h Z/\deg_h Y\). The center comes from a numerical inner inverse and a degeneracy locus on the original square, without a cohomological inverse as input.

**In particular**, in every characteristic, \(B_2\) on any n-fold is detected by a single smooth surface on a fivefold on which the surface is already numerically a multiple of an ample cube. There are \(2n-5\) independent parameters. For a threefold it suffices to take an ordinary pencil through the surface. In this case (1) is a test for **all of B on X**, since degrees zero and one are classical. No standard conjecture or recent Tate preprint is an input to this assertion.

**Theorem 2 (dimension test).** Fix a characteristic, \(i\ge1\) and the cohomology prime. The comparison in dimension zero separately holds by degree. Universally over algebraically closed fields of this characteristic, the following are equivalent.

* \(D_i\) holds on smooth projective varieties of all dimensions.
* On every smooth connected projective \((2i+1)\)-fold Y, for any very ample h and smooth connected i-fold Z, numerical proportionality of \([Z]\) to \(h^{i+1}\) implies the same cohomological proportionality.

Either assertion implies \(B_j\) for **every \(j\le i\)** in every dimension where the inverse is required. In particular the surface test in dimension five suffices for \(D^3\) on fivefolds, for the comparison on surfaces as cycles on varieties of all dimensions, and for all degree-two Lefschetz inverses. The proof of these universal implications uses geometric generic fibers. On a fixed sufficiently large algebraically closed base of infinite transcendence degree, descent of finite data and embedding the needed extensions gives the same conclusions as detailed below. We do not assert that the universal hypothesis can be checked just on varieties over the algebraic closure of a finite field. For \(i=1\) the one-cycle comparison in characteristic zero already follows by hard Lefschetz, the Lefschetz theorem on \((1,1)\)-classes and the divisor index theorem after passage to a complex model. In positive characteristic the stated reduction for one-cycles does not use the recent claimed divisorial Tate theorem or its one-cycle consequence.

For the classical trace and implication arguments compare Jannsen, *Motives, numerical equivalence, and semi-simplicity*, Lemma 1 and Corollary 1, and Kleiman, *The Standard Conjectures* (1994), Theorem 4-1 and Proposition 5-1. We use ordinary hard Lefschetz as in Deligne, *Weil II*, and the classical inverses for degrees zero and one. For the smoothing precedent see Kleiman, *Geometry on Grassmannians and applications to splitting bundles and smoothing cycles* (1969), and the discussion in Kollár–Voisin, Corollary 2.7. What matters here is a single connected representative with a prescribed polarization correction.

Alderliefste, hexagon:2612.04457v2, Corollary 2 uses the entire codimension \(n+1\) comparison on \(X^2\). Corollary 4 uses a critical algebraic Lefschetz surjectivity test on an unrestricted geometric generic divisor of the square, with an asymmetric polarization or an extra hypothesis in the indicated equal-weight case. Wang, DOI 10.5281/zenodo.25234082, uses a sign projector on a very general high hypersurface of the square. His Corollary 5.1 obtains projectors on smooth complete intersections of dimension \(2i+1\) **after** the sign hypothesis has supplied B. The question here is how to transport a **numerically zero class of a prescribed dimension** to a much smaller smooth ambient variety while retaining both numerical vanishing and the entire cohomological obstruction. A complete intersection containing a cycle of that dimension need not automatically preserve numerical vanishing. We prove a transport statement using only as many parameters as equations. It applies also to classes unrelated to correspondences.

## 2. Transport through a small system with fixed base locus

Let A be smooth connected projective of dimension \(a=2i+1+r\), \(r\ge1\), H very ample, and Z a smooth i-dimensional closed subvariety. Use one sufficiently large integer m. Choose r equations of the form
\[
          s_j(x,t)=\sum_{l=0}^r t_l s_{jl}(x),\qquad
          s_{jl}\in H^0(A,\mathcal I_Z(mH)),
                  \quad 1\le j\le r,                                     \tag{2}
\]
with all coefficients general over k. Put \(P=\mathbf P^r\), \(t=c_1(\mathcal O_P(1))\) when used as a cohomology class, \(W=A\times P\), \(I=\{s_1=\cdots=s_r=0\}\subset W\). Let \(j:Y\hookrightarrow A\) denote the inclusion of the geometric generic fiber, after extending the base for A as well.

**Lemma 3.** The fiber Y is smooth connected of dimension \(2i+1\). For every rational codimension-i cycle u on Y there is a rational codimension-i cycle v on A over k, and a cohomology class \(b\in H^{2i-2}(A)\), such that
\[
                   {\rm cl}_Y u=j^*({\rm cl}_A v+H b).                   \tag{3}
\]
A negative-degree group means zero. There is no assertion that b is algebraic.

**Geometric estimates.** Take m large enough that \(\mathcal I_Z((m-1)H)\) is generated. Thus at any point off Z the system generates first jets by multiplication by the very ample system, and on Z its normal derivatives fill the conormal fiber after twisting. On W outside \(Z\times P\) the system in (2) generates first jets as well. Indeed fix a parameter chart with \(t_0=1\) after relabeling. By a linear change of coordinates put the chosen parameter at the origin. Prescribe the value and X-derivatives by the coefficient at \(t_0\), and prescribe the parameter derivatives independently by the values of the other coefficients. On Z the coefficient at \(t_0\) alone fills the conormal fiber. Off \(Z\times P\) a nontransverse common zero has codimension \(r+(\dim W-r+1)=\dim W+1\) in the tuple of jets. On \(Z\times P\) the possible derivatives constitute r independent conormal vectors in a space of dimension \(a-i\). The bad-rank condition has codimension
\[
                             a-i-r+1=i+2.
\]
Consequently the bad locus S on I has dimension at most \(i+r-(i+2)=r-2\) by incidence and the dimension of general fibers. This includes emptiness for a pencil. No component of I can be contained in the base, which has codimension \(a-i>r\) on W. I is a complete intersection of dimension a, smooth off S. The geometric generic Y is smooth, as are its partial intersections: for a fixed parameter take general equations on A, using the same conormal count with at most r rows, then use openness. Connectedness follows by weak Lefschetz.

**Cohomology across the singular set.** Write \(I^\circ=I\setminus S\). The two restrictions
\[
                  H^{2i}(W)\ \longrightarrow\ H^{2i}(I)\
                           \longrightarrow\ H^{2i}(I^\circ)              \tag{4}
\]
are isomorphisms. For the first, \(W\setminus I\) is the union of r affine opens, the complements of the ample equations of bidegree \((mH,1)\). Their finite nonempty intersections are affine. By affine vanishing and the cover spectral sequence, the cohomology of the complement is zero above \(\dim W+r-1\). Duality on the smooth complement and localization give the first isomorphism since \(2i+1<a\).

For the second we give the exact depth argument. In perverse degrees the constant complex \(\mathbf Q_\ell[a]\) on I is in degrees at least zero, the usual lower bound for a local complete intersection. Directly start with \(\mathbf Q_\ell[\dim W]\) on W, perverse by smoothness. At each of the r equations, restriction to its zero scheme followed by shift \([-1]\) preserves the lower bound zero. Indeed the complementary open immersion is affine, its extension by zero is perverse t-exact, and the assertion follows from the localization triangle. This argument also works locally. For the closed inclusion of S, exceptional restriction preserves the same lower bound. Since S has dimension at most \(r-2\), the ordinary cohomology sheaves of this exceptional restriction vanish below \(-(r-2)\). These are the usual affine-immersion and support properties of the perverse t-structure (BBD, Chapters 2 and 4). Thus
\[
                   H^q_S(I)=0\quad\text{for }q<a-(r-2)=2i+3.
\]
Localization gives the second isomorphism. In particular this step does not use smoothness of the total space along the entire fixed center.

**Extracting an algebraic coefficient.** Spread u by pushing down from a finite extension of the parameter function field, dividing by the degree and taking closure. Its cohomology class on the geometric generic fiber is unchanged: by weak Lefschetz in degree \(2i<\dim Y\), that entire group comes from the constant variety A, so the Galois action over \(k(P)\) is trivial. Purely inseparable degrees enter with their multiplicities. The resulting codimension-i cycle on I restricts to a cycle on \(I^\circ\). More explicitly, shrink to a nonempty parameter open avoiding the proper image of S on which the family is smooth projective and every dominating component of the spread cycle is flat, discarding the images of vertical components. Cycle class then restricts to the geometric generic fiber by the usual compatibility with base change (SGA 4½, *Cycle*). The normalized trace above counts purely inseparable factors by the lengths in flat base change, as in Fulton, *Intersection Theory*, Section 1.7. By (4) its class there is the restriction of
\[
                   V=\sum_{\nu=0}^r t^\nu v_\nu\in H^{2i}(W).
\]
Consequently the class of u on Y is \(j^*v_0\).

The pushforward of the closure to W has cohomology class \((mH+t)^r V\). Indeed this holds on \(W\setminus S\) by the projection formula for the closed immersion of the smooth complete intersection there. It holds on W since S has codimension at least \(a+2\) in W, which is greater than \(i+r\). Restriction is injective in degree \(2(i+r)\) by purity, or by stratifying S into smooth locally closed pieces. Now push along \(W\to A\). The resulting rational cycle v has class
\[
           {\rm cl}_A v=[t^r]\big((mH+t)^r V\big)
              =v_0+\sum_{\nu=1}^r\binom r\nu(mH)^\nu v_\nu .
\]
For example in (3) take \(b=-\sum_{\nu=1}^r\binom r\nu m^\nu H^{\nu-1}v_\nu\). This need not be an algebraic class. Thus (3) holds. In particular just r parameters suffice for coefficient extraction despite the fixed base and the failure of a projective-bundle description for the r equations over the whole complement.

**Two comparisons.** For completely independent full systems through Z, over the complement of Z the incidence is a product of projective bundles. The omitted locus has codimension \(i+1\) in the total incidence, so localization and vanishing of parameter hyperplanes on the generic fiber give full cycle extraction in codimension i. The argument above treats a general linear family of simultaneous tuples in only r parameters. If no simultaneous family is required, one can also use r successive independent pencils. At each stage in dimension \(a'\ge2i+2\) the total incidence of one pencil through the center is smooth, as the rank failure on \(Z\times\mathbf P^1\) has codimension \(a'-i\ge i+2\) there. The error in (3) is divisible by H. On the preceding cut each lower error lifts cohomologically by weak Lefschetz, so iteration still gives (3). This comparison does not assert that a particular number of parameters is necessary.

**Corollary 4.** Let w be a rational i-cycle on A, numerically zero, with \(H\,{\rm cl}_A w=0\). Suppose a rational i-cycle \(w_Y\) on Y satisfies \(j_*{\rm cl}_Y w_Y={\rm cl}_A w\). Then \(w_Y\) is numerically zero, and
\[
                 {\rm cl}_Y w_Y=0\ \Longleftrightarrow\ {\rm cl}_A w=0.
\]
Indeed for any test u the pairing reduces by (3) to \(\int_A {\rm cl}_A w\,({\rm cl}_A v+H b)=0\). Gysin is injective in degree \(2i+2\) by dual weak Lefschetz. This proves the corollary.

## 3. One smooth center

Let \(i\ge1\), \(a\ge2i+1\), \(k_0=a-i\), and let w be any rational i-cycle on A. There is a smooth connected i-fold Z with
\[
                 [Z]=\lambda w+\mu H^{k_0}
                     \quad\text{in }{\rm CH}^{k_0}(A)_{\mathbf Q},
                           \qquad\lambda\ne0,\quad\mu>0.                  \tag{5}
\]
We include the construction for control of the field and connectedness. After clearing denominators take the corresponding integral sum of structure sheaves of the supports. In vector-bundle K-theory this class has character zero below \(k_0\) and character in that index a nonzero integer multiple of w by the leading term formula (Fulton, *Intersection Theory*, Chapter 15). Resolve it into \([U_+]-[U_-]\). Embed \(U_-\) into \(\mathcal O(lH)^s\) by dual generation for large l, with locally free quotient. Add the quotient to \(U_+\), obtaining G. The virtual class has rank zero, so G has rank \(R=s\). Enlarge the target sum first so that \(R\ge k_0\), then fix G. For \(x=[G]-[\mathcal O(lH)^R]\) the product \(\operatorname{ch}(x)e^{bH}\) still vanishes below \(k_0\) and has unchanged component in \(k_0\). Thus the virtual twist has zero Chern classes in positive indices below \(k_0\) and the same \(k_0\)-th Chern class by Newton identities. Multiplication by \(c(\mathcal O((l+b)H)^R)\) now gives
\[
                c_{k_0}(G(bH))=\lambda w+\mu(b)H^{k_0},
\]
with \(\lambda\) the chosen integer multiple times \((-1)^{k_0-1}(k_0-1)!\), and \(\mu(b)\) of leading term \(\binom R{k_0}b^{k_0}\).

Choose b large enough simultaneously for positive degree, generation of first jets and Serre vanishing for the finitely many \(\omega_A\otimes\Lambda^jG(jbH)\) with \(1\le j\le R\). Use \(R-k_0+1\) general sections and take their first dependence locus. It has this class by the maximal-minor formula. First jets are generated by taking products of generating sections at \(b-1\) with sections of H. A second rank drop costs \(2(k_0+1)>a\) conditions, and a nontransverse first drop costs \(k_0+(a-k_0+1)=a+1\) conditions in the jets. Thus the locus is smooth of the expected dimension, nonempty by positive degree. On \(A\times\mathbf P^{R-k_0}\) the incidence of a relation is isomorphic to this locus by solving scheme-theoretically for the unique relation on nonvanishing maximal-rank minor charts of the drop locus. It is the regular zero scheme of \(G(bH)\boxtimes\mathcal O(1)\). Its Koszul terms in positions \(-j\), \(1\le j\le R\), have cohomology only possibly in degree \(a+R-k_0\), by duality and Serre vanishing for the finitely many exterior powers on A, and cohomology of negative twists on projective space. The least possible total degree from these terms is \(a-k_0=i>0\). Hence the locus has just constant global functions. This proves (5).

For \(a=2i+1+r\), \(r\ge1\), use (2) through this Z. Then
\[
                    w_Y=[Z]-\frac{\mu}{m^r} h^{i+1}
       \quad\text{has}\quad j_* w_Y=\lambda w
\]
in rational Chow, since \([Y]=(mH)^r\). If w is numerically zero and cohomologically killed by H, Corollary 4 applies. For \(a=2i+1\) use (5) directly with \(Y=A\).

## 4. The numerical arrow that tests B

On X as in Theorem 1 put \(d=n-i\). By the lower-degree assumptions there is an algebraic projector Q commuting with L onto the sum of the Lefschetz strings starting in degrees at least i. Here and throughout this section identities of operators mean identities in cohomology unless marked numerical. To construct Q start with the identity and remove strings in ascending order. At degree j compress a given complementary inverse by the current projector on both sides. On the remainder only the highest degree \(2n-j\) can map nontrivially, and it maps isomorphically onto the bottom degree j. With this compressed inverse \(u_j\), subtract the projector
\[
                     \sum_{s=0}^{n-j} L^s u_j L^{n-j-s}
\]
from the remainder. The string basis checks the assertion including commutation with L. The same construction gives the algebraic lowering maps and endpoint inverses on all the removed strings.

Take a rational representative of the correspondence
\[
                              f=L^d Q .
\]
It is a cycle of dimension i on \(A=X^2\). In cohomology it acts only from the primitive part in degree i onto its string endpoint in degree \(2n-i\). In particular \(fL=Lf=0\).

Choose a rational correspondence g of shift \(-2d\) with \(f g f=f\) **numerically**. For clarity, the finite-dimensional rational algebra of correspondences on X in all shifts modulo numerical equivalence is semisimple. This follows from the numerical motive theorem, or directly as follows. Numerical spaces are finite dimensional by the rank bound on rational intersection matrices from cohomology. The trace pairing by composition is nondegenerate on this algebra: the supertrace of the composite is the intersection number with the transposed correspondence. This applies to a sum of shifts as well. Every shift is even, hence preserves the parity splitting, and each nonzero total shift in any power is strictly off the cohomological degree diagonal. Only shift zero contributes to either its supertrace or the degree of its intersection with the diagonal. A numerically nilpotent element has zero trace. Indeed for any lift all sufficiently high power supertraces vanish, so the signed multiplicity of every distinct nonzero eigenvalue vanishes by the Vandermonde matrix over a splitting field. This also makes the first supertrace zero. If an element belongs to the Jacobson radical, all its products have zero trace, so it is zero. Semisimplicity supplies an inner inverse by matrix algebra over division rings, and taking the indicated homogeneous part preserves the equation. Lift this part to a rational cycle.

Let b be any positive integer at least the total Betti number of X. Form, by composition in the rational correspondence algebra,
\[
                            w=(1-fg)^b f .                              \tag{6}
\]
Associativity gives \((1-fg)^b f=f(1-gf)^b\) already in the rational correspondence ring. It is numerically zero, and its cohomology satisfies \(Lw=wL=0\), the latter by its expression with f at both ends. Thus \(H{\rm cl}_A w=0\) for \(H=L_1+L_2\) by the kernel convention, with no odd-degree sign since L has even degree.

We have the exact equivalence
\[
                      {\rm cl}_A w=0\quad\Longleftrightarrow\quad B_i(X,L).
                                                                            \tag{7}
\]
If w vanishes, set \(g'=g\sum_{a'=0}^{b-1}(1-fg)^{a'}\). Then \(f g' f=f\) on cohomology. Compress \(g'\) by Q on both sides: on the remaining endpoint this gives the inverse to \(L^d\), since on \(QH^i\) this power is injective. The shift \(-2d\) on the remaining degree interval \([i,2n-i]\) forces these to be the only source and target. On a removed level \(L^s P^j\), \(i-j=2s\), the inverse there is \(L^s u_j L^s\). Adding these realizes \(B_i\).

Conversely, under \(B_i\), compression gives a rational inverse u on the remaining endpoint, supported from \(QH^{2n-i}\) to \(QH^i\) by the degree bounds. Thus \(p=f u\) projects onto \({\rm im}(f)\) and is supported on one cohomological degree. The algebraic operator
\[
                        (1-fg)p=(f-fgf)u
\]
is numerically zero and supported on this same single degree. Its positive powers have zero supertrace, hence zero ordinary trace. By Newton identities it is nilpotent with exponent at most b. Its restriction to \({\rm im}(f)\) is \(1-fg\), preserving that space. Thus (6) vanishes. The power in (6) is included to make (7) valid for **any** choice of the numerical inner inverse and its lift. This proof does not assume a numerically zero operator to be homologically zero.

Apply Section 3 with \(a=2n\) and Section 2 with \(r=2(n-i)-1\) to (6). Corollary 4 gives (1) with \(c=\mu/m^r\), proving Theorem 1. In particular when \(i=2\) only the classical degree-zero and Picard inverses were used to begin the construction.

## 5. Proof of the dimension test

The forward implication in Theorem 2 is immediate. For the converse, first obtain \(D_i\) on all smooth \((2i+1)\)-folds by (5), with \(i=0\) handled by degree. This gives \(D_{i-1}\) on all \((2i-1)\)-folds for positive i by taking the product with a projective plane and the external product of a cycle with a line. The external product of a numerically zero cycle with that line is numerically zero by projection, and in cohomology the operation is injective. Iterate to obtain the same middle-adjacent statement in every smaller index.

Proceed by induction on i to prove \(D_i\) on all smooth projective varieties, the degree case being classical. In dimensions \(a<2i+1\) take the product with \(\mathbf P^{2i+1-a}\) and a point, and argue as before. In dimension \(a>2i+1\), let w be a numerically trivial i-cycle. Then \(H w\) is a numerically trivial \((i-1)\)-cycle, so its cohomology is zero by induction. Sections 2 and 3 now transport w to the middle-adjacent dimension and give its vanishing. This proves the equivalence. Theorem 1 applied successively in increasing degree gives all the indicated B assertions. Equivalently use (6) and \(D_j(X^2)\) in each successive degree.

Over a fixed algebraically closed k of infinite transcendence degree over its prime field, take all initial data over the algebraic closure of a finitely generated subfield, including the finitely many algebraic witnesses to lower inverses when needed. All new choices of general coefficients can be made there. Each required finite set of independent parameters can be embedded back into k. Numerical vanishing is unchanged by algebraically closed extensions: in the upward direction spread each test cycle and specialize to a point in a nonempty open over the smaller algebraically closed field, using constancy of the intersection number, and in the reverse direction use the original tests. Smooth proper cohomology is also unchanged. This justifies the same implication on such a fixed field. In particular the threefold pencil test itself only requires the single indicated generic parameter over the original field.

## 6. What remains

The construction does not decide whether the surface in (1) has its predicted cohomology class. This is a particular obstruction in the remaining \(D^3\) problem, with a prescribed proportional numerical class, smooth connected representative, and explicit control of the field of parameters. It avoids the stronger condition of comparison of equivalences on the whole original square. Numerical positivity in codimension two alone would not kill a cohomological class with zero numerical image.
