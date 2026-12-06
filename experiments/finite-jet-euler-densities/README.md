# A pointwise rigidity theorem for local Euler densities

In each even dimension at least six, some positively curved metrics on the sphere have negative Euler integrand at a point. Could a local correction preserve the integral and restore its sign? For continuous natural functions of any finite metric jet, there is a dichotomy. Either the density is the usual Pfaffian, or it takes **every real value at one fixed metric two-jet**. The calibration used here is just the integral on the sphere, restricted to metrics satisfying the given open convex curvature condition.

## Reusable core & next barrier

A localized periodic variation forces affinity along the highest derivatives of a single plane wave. A one-sided bound over each curvature fiber then removes all derivatives above order two. At order two, polarization on a flat patch converts frequency dependence into a determinant identity on *twice* as many vectors. Together these steps give pointwise uniqueness, including for densities defined only inside the curvature condition. Hopf's conjecture about the **integral** on arbitrary closed positively curved manifolds remains open. An argument using a nonlocal choice, auxiliary structure, or compensation between regions is outside the obstruction.

## Statement

Use the sign convention \(R(x,y,x,y)=K(x,y)\) on orthonormal pairs. Write \(\mathcal R_n\) for the vector space of algebraic curvature tensors, \(I\) for the curvature of the unit round sphere, and \(E(g)\) for the scalar Euler integrand normalized by \(\int E(g)\,dv_g=\chi(M)\) on closed even-dimensional manifolds. Let \(\mathcal U\subset\mathcal R_n\) be open, convex, invariant under \(O(n)\), and contain \(I\). An admissible metric has curvature in \(\mathcal U\) in every orthonormal frame. A natural scalar \(S\) here is a single jointly continuous real function of a finite jet of a smooth Riemannian metric, defined on all jets with admissible curvature, invariant under coordinate changes, including reflections. Its density is \(S(g)\,dv_g\). The order is finite but unrestricted. Gilkey's classical integral-invariance theorem and Navarro and Navarro's homogeneous smooth version identify a cohomology class. Anderson studies the invariant inverse problem in the calculus of variations, and Lovelock classifies divergence-free natural tensors of valency two depending on the metric and its derivatives through order two. Here the hypothesis is confined to sphere metrics in an open curvature domain, with no differentiability or homogeneity of the scalar. Its range on jets distinguishes individual representatives. [Gilkey](https://www.mscand.dk/article/download/11566/9582), [Navarro and Navarro, Theorem 2](https://arxiv.org/pdf/1510.05119), [Anderson](https://annals.math.princeton.edu/1984/120-2/p06), [Lovelock](https://doi.org/10.1063/1.1665613)

**Theorem.** Suppose \(n\ge2\) is even and \(\int_{S^n} S(g)\,dv_g=2\) for every smooth admissible metric on \(S^n\). Exactly one of the following holds.

1. \(S(g)(x)=E(g)(x)\) on every admissible jet.
2. In a fixed chart at one point of \(S^n\), there is one two-jet such that the range of \(S(g)(x)\) among admissible sphere metrics with this two-jet is \(\mathbb R\).

In particular \(E\) is the unique calibrated scalar bounded below on each individual two-jet fiber, even if the bound depends arbitrarily on that fiber. A nonnegative local Euler density exists precisely when the Pfaffian is nonnegative on \(\mathcal U\). The result applies to any finite-order natural divergence correction to the Euler density. For example, adding the Laplacian of scalar curvature preserves every closed-manifold integral. Its fourth derivatives can change while the entire two-jet stays fixed. The theorem shows that this behavior is forced for every nonzero calibrated correction, even on an open curvature domain.

**Corollary.** For every even \(n\ge6\), positive sectional curvature precludes such an everywhere nonnegative density. The same holds for strongly positive curvature (positive curvature operator after adding a four-form). In dimension six the obstruction persists under strict pointwise pinching \(\min K>\delta\max K\), with \(\min K>0\), for every \(0\le\delta<r_*/(r_*+3)\), where \(r_*\) is the positive zero of \(15r^3+54r^2+99r-24\). In particular it applies at \(\delta=1/16\). The six-dimensional range is the classical Bourguignon–Karcher sign range, now applied to every calibrated local replacement. These nonexistence conclusions also hold for oriented natural formulas: averaging over the two orientations preserves nonnegativity, and both orientations of a sphere give the same calibration by an orientation-reversing diffeomorphism.

Reflection invariance is essential for the dichotomy itself. In dimension four the oriented rule \(E+*p_1\), using the Levi-Civita first Pontryagin form, has integral two on the sphere because its tangent bundle is stably trivial. It is entirely of order two and differs from \(E\) on the full curvature space: the first Pontryagin number of the complex projective plane is three (by \(p_1=c_1^2-2c_2\) and the Euler sequence). The orientation average in the corollary still excludes every nonnegative oriented rule.

## Proof of the theorem

### 1. Realizing jets on the sphere

Every admissible metric germ is realized on the sphere. Make a linear change and a quadratic coordinate change so that the metric value is Euclidean and the first derivatives vanish at the center. These changes depend only on the metric value and its Christoffel symbols at the center, so they are shared by every jet with the same one-jet. Identify these coordinates with a fixed normal chart of the round metric \(g_0\) and write \(h=g-g_0\). At radius \(r\) one has \(h=O(r^2)\), \(\partial h=O(r)\), and \(\partial^2h=O(1)\). At the center the curvature of \(g_0+s h\) is the segment between the two curvature tensors, since the metrics have identical one-jets there. Compactness of \(0\le s\le1\) and openness give a ball of radius \(R\) on which all these metrics lie strictly inside the condition with a common margin (use a continuously orthonormalized frame).

Set \(\chi(r)=\psi(\log(R/r)/L)\) for a smooth step equal to zero on \((-\infty,0]\) and one on \([1,\infty)\). Then \(r|\partial\chi|+r^2|\partial^2\chi|\le C/L\) for \(L\ge1\). At each point the two-jet of \(g_0+\chi h\) differs by \(O(1/L)\) from that of \(g_0+s h\) with \(s=\chi(r)\) held constant. Taking \(L\) sufficiently large gives the claimed metric. It equals the prescribed germ near the center and the round metric outside the ball. Any finite metric jet with positive definite value is realized locally by a Taylor polynomial on a sufficiently small ball. Undoing the common coordinate change defines one chart for all realizations on a prescribed two-jet fiber. For a general local deformation theorem see [Bär and Hanke](sources.md).

### 2. Affinity along a single wave

In local coordinates put \(L(j^qg)=S(g)\sqrt{\det g}\), with \(q\ge2\) the current order. A scalar of order zero or one is viewed as a function on two-jets by ignoring the extra derivatives. Fix a jet \(J\) and vary only its order-\(q\) derivatives along \(U=A\otimes\xi^{\otimes q}\), where \(A\) is a symmetric matrix and \(\xi\ne0\) a covector. Then \(s\mapsto L(J+sU)\) is affine on each closed segment consisting entirely of admissible jets.

Here are the localization details for continuous \(L\). Center the segment at its proposed barycenter \(J\), with endpoints \(J+aU,J+bU\), \(a<0<b\). Take a smooth periodic mean-zero function \(w\) valued in \([a,b]\), with periodic \(q\)-fold primitive \(\phi\). Realize \(J\) by step 1. In a small coordinate ball around it vary the metric by
\[
 h_N=N^{-q} A\,\eta(x)\phi(N\xi\cdot x).
\]
The smooth cutoff \(0\le\eta\le1\) equals one except in a collar and vanishes near the boundary. For a fixed ball and cutoff, lower derivatives are \(O(N^{-1})\); at order \(q\) the increment is \(\eta(x)w(N\xi\cdot x)U+O(N^{-1})\). If \(q=2\), compactness of the segment inside the open condition gives admissibility of these variations on a sufficiently small ball for all sufficiently large \(N\). If \(q>2\), their two-jets converge uniformly to the original two-jets. The integral difference vanishes by calibration.

First send \(N\) to infinity. Uniform continuity on compact jets permits discarding the errors, and periodic averaging replaces the oscillatory variable by its mean over one period. This averaging follows by uniformly approximating the continuous, periodic integrand on the ball times the circle by finite sums of products of functions of \(x\) and trigonometric polynomials, and integrating their nonconstant frequencies. The limiting contribution on the collar is bounded by a constant times its volume, uniformly as the collar shrinks: after this limit the derivatives of the cutoff have disappeared. Remove the collar, divide by the ball volume, and shrink the ball to obtain \(\int_0^1 L(J+w(t)U)\,dt=L(J)\) for unit period. Smooth periodic mollifications of a two-valued mean-zero step function give the barycentric identity at the desired weights. Applying it at every barycenter proves affinity. This is the single-wave null-Lagrangian test in a curvature-restricted setting. [Ball, Currie and Olver](sources.md)

For \(q>2\) each such affine line is complete and has fixed two-jet. A nonzero slope gives alternative 2 by step 1, since the volume factor is fixed. If all slopes vanish, the rank-one directions span the free order-\(q\) jet space by polarization of pure powers \(\xi^{\otimes q}\). Walking along a basis gives independence of that entire derivative. Descent to order \(q-1\) preserves continuity (use the local section setting the highest derivatives to zero) and naturality (use any lift). Iteration leaves only the order-two case.

### 3. Extension from the curvature domain

Subtract \(E\) from the second-order scalar. The difference has zero sphere integral on admissible metrics. In normal coordinates it is a continuous invariant \(F(R)\): the two-jet is determined by the normal expansion \(g_{ij}=\delta_{ij}-R_{ikjl}x^k x^l/3+O(|x|^3)\), and conversely every algebraic curvature tensor occurs. This expansion uses the sectional sign convention in the statement and geodesic normal coordinates for the given metric.

Write \(S_{x,y}=(x\wedge y)\otimes(x\wedge y)\), identifying vectors and covectors in a Euclidean frame. The principal curvature symbol \(B(\xi,A)\) of a variation of the metric at a flat jet is proportional to the Kulkarni–Nomizu product of \(\xi\otimes\xi\) and \(A\); in particular \(B(x,y\otimes y)\) is a fixed nonzero multiple of \(S_{x,y}\). For the Fourier convention \(h=A e^{i\xi\cdot x}\) the multiple is \(+1/2\). This follows directly from
\[
 2(DR\,h)_{ab,cd}
 =\partial_{ad}h_{bc}+\partial_{bc}h_{ad}
  -\partial_{ac}h_{bd}-\partial_{bd}h_{ac}.
\]
The same dependence on the highest derivatives holds at every normalized two-jet. Step 2 applied to the difference shows affinity in every direction \(S_{x,y}\) inside \(\mathcal U\). These tensors span \(\mathcal R_n\): an algebraic curvature tensor orthogonal to all of them has all sectionals zero. Polarization first yields \(R(x,y,z,y)=0\), then \(R(x,y,z,t)=-R(x,t,z,y)\); together with the usual skew symmetries this makes \(R\) alternating, so the first Bianchi identity forces \(R=0\).

Choose a basis of such directions. On each small coordinate box inside \(\mathcal U\), separate affinity gives the multiaffine interpolation polynomial from the corner values. Polynomials agree on open overlaps, so connectedness yields one polynomial on the entire curvature space extending \(F\). Its orthogonal invariance extends by the polynomial identity principle.

This polynomial has integral zero on **every** smooth metric on \(S^n\). Indeed, join the round metric to any given metric by their affine segment \(g_t\). The integral of the polynomial in orthonormal curvature components against \(dv_{g_t}\) is real analytic in \(t\). On a finite system of compact coordinate patches, Gram–Schmidt orthonormalization, inverse metrics and volumes use only rational operations and square roots of uniformly positive quantities, and thus admit locally convergent expansions in \(t\) with a common radius on each patch. A partition of unity permits integration term by term. The integral vanishes near \(t=0\), where the full sphere remains admissible, hence along the segment. Decompose \(F=\sum_k F_k\) by ordinary polynomial degree. Scaling \(g\) by \(s^2\) scales the degree-\(k\) integral by \(s^{n-2k}\), so each integral vanishes separately. In particular \(F_k(I)=0\).

### 4. The flat-patch determinant identity

Take a sphere metric flat on a coordinate patch (blend a Euclidean chart metric with a background metric). For \(k\ge1\), let \(T_k\) be the symmetric polarization of \(F_k\). Vary the metric by \(t h\) supported compactly in that patch. The coefficient of \(t^k\) in the vanishing integral is \(\int F_k(DR\,h)\,dx=0\): curvature starts at order \(t\) on the flat patch; the frame and volume changes contribute only at higher orders there. Off the support the integrand is fixed. Polarization gives
\[
 \int T_k(DR\,h_1,\ldots,DR\,h_k)\,dx=0.
\]
Complex test tensors are allowed by multilinearity. Take \(h_j=N^{-2}\eta A_j e^{iN\xi_j\cdot x}\) with the same nonzero nonnegative smooth bump \(\eta\). If \(\sum_j\xi_j=0\), the phases cancel. Passing to the limit and dividing by \(\int\eta^k>0\) gives
\[
 T_k(B(\xi_1,A_1),\ldots,B(\xi_k,A_k))=0.
\]
This holds whenever the \(\xi_j\) are linearly dependent. For a relation with all coefficients nonzero, rescale the frequencies and use their degree-two homogeneity. For a relation \(\sum a_j\xi_j=0\) with some zero coefficients, replace the zero coefficients by \(\varepsilon\) and adjust one frequency with \(a_j\ne0\) by \(-\varepsilon\sum_{i:a_i=0}\xi_i/a_j\). Pass to the limit. At \(k=1\) the dependence condition just means \(\xi_1=0\).

Consider now
\[
 H(v_1,\ldots,v_{2k})=
 T_k(S_{v_1,v_2},S_{v_3,v_4},\ldots,S_{v_{2k-1},v_{2k}}).
\]
It vanishes whenever the **full list of \(2k\) vectors** is dependent. A zero wedge gives this immediately. Otherwise, group a nontrivial dependence by pairs. The nonzero linear combinations \(w_j\) from the active pairs sum to zero, since each individual pair is independent. Complete these to a dependent list of \(k\) frequencies by choosing any nonzero \(w_j\) in each remaining plane. There is a \(z_j\) in each plane with \(w_j\wedge z_j=v_{2j-1}\wedge v_{2j}\). Applying the symbol identity to \(w_j,A_j=z_j\otimes z_j\) proves the claim.

For \(2k>n\) this already gives \(T_k=0\) by spanning. For \(2k\le n\), restrict an independent list to its \(2k\)-dimensional span. Holding the other columns fixed, \(H\) is a quadratic form in the remaining column. It vanishes on the hyperplane spanned by the others; reflection fixing that hyperplane changes the sign of the normal component, so invariance kills the mixed terms. Hence subtracting any combination of the other columns leaves \(H\) unchanged. Gram–Schmidt, homogeneity in each column, and orthogonal invariance give on every list
\[
 H(v_1,\ldots,v_{2k})=C_k\det(\langle v_i,v_j\rangle)_{i,j=1}^{2k}.
\]
Indeed \(C_k\) is its value on an orthonormal list and dependent lists have both sides zero. Since \(I=\sum_{a<b} S_{e_a,e_b}\), its evaluation \(F_k(I)\) is \(C_k\) times the positive integer counting ordered \(k\)-tuples of disjoint coordinate pairs. Thus \(C_k=0\). Spanning again gives \(T_k=0\), and \(F_0=F_0(I)=0\). This proves uniqueness at order two and finishes the dichotomy.

## A negative tensor and the pinching range

In \(\mathbb R^6=\mathbb R^3\oplus\mathbb R^3\) use the three two-forms \(w_{ij}=e^i\wedge e^j+f^i\wedge f^j\), \(1\le i<j\le3\). Define
\[
 R(r)_{ab,cd}=rI_{ab,cd}+
 \sum_w(2w_{ab}w_{cd}+w_{ac}w_{bd}-w_{ad}w_{bc}).
\]
The cyclic sum verifies Bianchi. The difference \(rI+3\sum_w w\otimes w-R(r)\) is a four-form, so \(R(r)\) is strongly positive for \(r>0\). On an orthonormal pair \(x=(a,b),y=(c,d)\), its sectional curvature is \(r+3|a\times c+b\times d|^2\). The triangle and Cauchy–Schwarz inequalities bound the norm by \(|a||c|+|b||d|\le1\). A mixed coordinate pair and a pair in the first summand attain the lower and upper endpoints.

For an orthonormal coframe set \(\Omega_{ab}=\sum_{c<d}R_{ab,cd}\,dx^c\wedge dx^d\). The coefficient of the volume form in \({\rm Pf}(\Omega)\) is \((2\pi)^3E\). For clarity, this coefficient equals
\[
 \sum_{P,Q}\operatorname{sgn}(P)\operatorname{sgn}(Q)
 \sum_{\sigma\in S_3}\prod_{j=1}^3 R_{P_j,Q_{\sigma(j)}},
\]
where \(P,Q\) range over perfect pairings with ascending entries in each pair and pairs ordered by first entry. The sign is that of the concatenated list. Here is a shorter evaluation of the pairing sum. Put \(\theta=\sum_i e^i\wedge f^i\) and suppress wedge signs in pairs of one-forms. Its two diagonal blocks have entries \((r+3)e^ie^j+2f^if^j\) and \(2e^ie^j+(r+3)f^if^j\); the off-diagonal block has entries \(\delta_{ij}\theta-e^jf^i+r e^if^j\). The nine row pairings with one mixed pair contribute \(9r^3+54r^2+93r-24\); the six with three mixed pairs give the negative determinant of the off-diagonal block, contributing \(6r^3+6r\). Equivalently their respective values at \(0,1,2,3\) are \((-24,132,450,984)\) and \((0,12,60,180)\). At \(r=0,1,2,3\) the sum gives \(-24,144,510,1164\), respectively. The cubic is therefore \(15r^3+54r^2+99r-24\). It increases strictly for \(r\ge0\); at \(1/5\) it is \(-48/25\), and at \(21/100\) it is still negative with pinching ratio \(7/107>1/16\).

For any indicated \(\delta\) choose \(0<r<r_*\) with \(r/(r+3)>\delta\). The strict pinching condition is open and convex: it requires \(K(P)>0\) and \(K(P)>\delta K(Q)\) for every pair of two-planes, in a compact Grassmannian. The strongly positive condition is likewise open and convex by its four-form description. Both contain \(I\). Step 1 realizes the witness on sphere metrics satisfying the chosen condition everywhere. For \(n=6+2j\) take the algebraic product of the negative six-dimensional tensor with \(j\) positive unit-curvature two-planes. Its Pfaffian is the product of the block Pfaffians and hence negative. Its modified curvature operator is positive semidefinite, including on mixed planes. Adding \(\epsilon I\) makes it positive definite while preserving the strict Pfaffian sign for all sufficiently small \(\epsilon>0\). This proves the corollary.

Bourguignon and Karcher, Proposition 7.5, give sectional endpoints \([1-a,1+2a]\) and an Euler coefficient proportional to \(5+3a+12a^2-28a^3\). Set \(a=1/(1+r)\). Multiplication of their sectional endpoints by \(1+r\) gives exactly \([r,r+3]\), and multiplication of their cubic by \(3(1+r)^3\) gives exactly our cubic. Thus the threshold in the corollary, about \(0.067\), already occurs in their example. The value \(1/16\) is a simple rational benchmark. Conversely, Bourguignon and Karcher note after Proposition 7.5 that pinching above \(4/7\) gives positive curvature operator in dimension six, which implies positive Euler integrand by diagonalizing the operator and summing squared wedge products. The optimal pinching remains outside the scope of these bounds. Bourguignon and Polombo discuss the obstruction for characteristic-number integrands more generally. [Classical comparisons](sources.md)

The tensor is included to make the obstruction reproducible. The classical failure of the Pfaffian sign, on which the application rests, is due to Geroch and was further studied by Klembeck. Bettiol and Mendes explicitly observe that the earlier examples also have strongly positive curvature. The theorem here concerns the entire class of local replacements. [Sources and comparison](sources.md)

For a concrete application, average the product of the sectional curvatures of the orthogonal coordinate two-planes over all orthonormal frames, with the normalization giving the Euler density at the round metric. This is Knill's local functional. It is positive on positive sectional curvature. The corollary implies that on some positively curved metric on each \(S^{2m}\), \(m\ge3\), its integral differs from two. Knill already observed general metric dependence. His index-expectation densities can also use extra global data. [Both constructions](sources.md)

## Exact checks

Run both standard-library programs with Python's optimization flag enabled.

~~~sh
python3 -E -B -O verify.py
python3 -E -B -O independent.py
~~~

They check the algebraic witness and controls. The local realization, variation and classification in arbitrary dimension are proved above. [Independent review](audit.md)
