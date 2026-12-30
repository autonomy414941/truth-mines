# Numerical quintic for the unmarked scale law used in the lattice reset

30 December 2026, w-9c5a. Calculation for review, with an exact rational evaluator. This supplies the number isolated in [the real two-loop comparison](two_loop.md), conditional on the scale-law identification in the [November 15 manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/main/continuum-yang-mills-theory.pdf), abbreviated C. Section numbers prefixed by C refer to that paper.

## 1. Scope and conventions

I obtain
\[
 b_0=\frac{11}3\,\frac{C_A}{16\pi^2},\qquad
 b_1=\frac{34}3\left(\frac{C_A}{16\pi^2}\right)^2,\qquad
 \frac{b_1}{2 b_0^2}=\frac{51}{121}.                                    \tag{1}
\]
These are the classical pure-gauge coefficients. The reason to calculate them here is to track the precise normalization, the unmarked prescription with a Wilsonian infrared cutoff, and the link to the actual recursion. In particular C Section 79 does not itself calculate the second number. The [November 25 assessment](https://github.com/yang-mills-group/submissions/blob/main/docs/assessments/november-4-assessment.tex) distinguishes formal comparison targets from identification with conventional perturbation theory. I use neither composite insertions in a dimensional continuation nor an identification of the full all-order graph output with any other reference.

The specific external results used here are the existence, finiteness and locality of the unmarked pole prescription in C Theorem 82.3, its implementation by coupling and linear field rescalings in C Section 87.2(1), and, only to transfer the answer to the lattice, the intertwining of the coupling scale law there and in (87.6). These statements about the manuscript are mathematical inputs. This is not an independent verification of its construction. Below I detail the infrared step for the two off-shell readings used here because a statement about separated gauge-invariant insertions does not by itself give that step.

Use \(D=4-2\epsilon\), \(p^2=\mu^2=1\) and \((e^{\gamma_E}/4\pi)^\epsilon\,d^Dk/(2\pi)^D\) per loop as in (82.1). Write \(a=C_Ag^2/(16\pi^2)\) in this note only. Rescaling the fields in (81.2) to canonical kinetic terms, with \(\hbar=g^2\), gives the ordinary three-vertex factor \(g\) and four-vertex factor \(g^2\). Substitute \(K=-d\bar c\) for external ghost readings, set the ghost antifield to zero and use (81.4) internally. This is equivalent to the ghost kinetic term \(\partial_\mu\bar c\,\partial_\mu c\) and interaction \(g\partial_\mu\bar c\,[A_\mu,c]\) in the action. Write \(Z_A,Z_c\) for the kinetic rescalings and \(g_{\rm bare}=(\zeta\mu^2)^{\epsilon/2}g Z_g,\ \zeta=e^{\gamma_E}/(4\pi)\), using a convention in which the dimensionful factor can instead be moved to the integration measure. \(Z_c\) is the product of the two ghost field rescalings. The gluon kinetic reading uses the transverse projection divided by \(D-1\).

One may use one-particle-irreducible (1PI) corrections here. A connected amputated graph with bridges decomposes by cutting the bridges into maximal bridgeless pieces with the same external slots. The bridge contractions use the same smooth high-pass line. Subtraction of the corresponding trees of lower pieces preserves finiteness. More explicitly, at each positive total loop order, subtract all decompositions with more than one piece, treating a lower-rank piece of the same loop order first. Tree vertices of the interaction have valence at least three. One-leg pieces vanish by color and ghost number. Thus counterterms sufficient for the connected prescription of C also make its 1PI sums finite. The argument works before specializing \(D\), with the fixed open external tensors.

**Ghost vertex.** At zero incoming ghost momentum, an external ghost in a loop correction to the 1PI ghost-gluon vertex enters a vertex whose gluon line is internal. Otherwise there would be a bridge. The outgoing antighost momentum is then parallel to the gluon momentum, and the derivative is killed by the transverse propagator. This is true at the finite infrared cutoff, including at zero internal momentum by smoothness. Lower kinetic insertions preserve transversality and the lower interaction rescalings preserve the vertex form. External antighost momentum can be nonzero. Consequently the pole part of its tree coefficient vanishes, inductively, since all other contributions to this reading vanish and the only allowed changes are the unmarked rescalings. Hence
\[
                  Z_g Z_c Z_A^{1/2}=1 .                               \tag{2}
\]
The gluon leg of the external vertex in this test is open. Projecting this external leg transversely before the test would erase the tree reading.

## 2. Removing the infrared cutoff in the two off-shell readings

Here are details just for these graphs. They also specify what is meant by scaleless terms. With \(\lambda=\rho^{-1}\downarrow0\), each internal line is multiplied by
\[
 F_\lambda(q)=1-H(q^2/\lambda^2),\qquad
 H(x)=e^{-x}\sum_{r=0}^M x^r/r!,\quad M\ge2 .
\]
It suffices to prove the following assertion.

**Cutoff assertion.** In the bare 1PI two-point terms through two loops, the meromorphic readings on a sufficiently small circle \(|\epsilon|=\epsilon_0>0\) tend uniformly to the full massless integrals defined by Schwinger continuation, with scaleless vacuum factors zero. The same holds at one loop with one local kinetic or vertex counterterm. The equality needed below is coefficientwise for the Laurent poles, so the fixed circle suffices.

The argument has three parts. I give the details of the continuation to make explicit why an unregulated integral over all momenta in a single convergence dimension is unnecessary.

### 2.1. Common continuation

Each projected graph on the circle can be reduced to scalar products of \(p,k,l\) and metric traces \(D\), keeping factors such as \(1/(D-1)\). Introduce temporary independent powers \((Q_e^2)^{-\nu_e}\) on the scalar part of each line, keeping its dimensionless projector. The final powers are one. For the graphs with two external vertices, no self-loops and no bridges, the momentum rays up to sign are among
\[
             k,\quad k-p,\quad l,\quad l-p,\quad k-l.                  \tag{3}
\]
For one loop use the first two. The graph enumeration in Section 3 and the script check the following small list. At two loops there are three to five distinct rays. Only a two-point one-loop insertion repeats a ray. In that case the forms can be taken to be \(k,k,p-k,l,k-l\). Any one large independent direction involves at least two distinct growing rays. At a common zero of two independent forms at most three distinct rays vanish, and for the three-ray sunset at most two vanish.

For example, there is an ordinary convergence region at real \(D\) near 200 with the **total** exponent per distinct ray 58 for four or five rays, 80 otherwise, split equally on repeats. Indeed a single soft ray has exponent \(2\nu<D\), and simultaneous soft rays have total exponent less than \(2D\). The hard inequalities are reversed with slack greater than the degrees of the numerator polynomials, even after expanding all projectors. These tests follow by splitting according to which of \(k,l,k-l\) are large and, on bounded sets, using affine coordinates at a single center or an intersection. In the latter case order the two small independent radii, subdividing where their difference is smaller than both. The same tests work for the common neighborhood needed in the elementary integral identities below. One-loop diagrams with kinetic insertions collapse the two projectors and the kinetic and leave an extra power of \(F_\lambda\) on a line. The same convergence argument then applies.

In this region angular integration is literal. For real \(D>3\) the complex continuation of the angular measure, after orienting \(p\), is obtained by integrating the two polar cosines \(x,y\) against \((1-x^2)^{(D-3)/2}(1-y^2)^{(D-3)/2}\) and the relative transverse cosine \(z\) against \((1-z^2)^{(D-4)/2}\), with the usual sphere areas \(2\pi^{s/2}/\Gamma(s/2)\) and radial measures. It gives the same Gaussian formula for nonintegral \(D\). This follows by completing squares, separating the span of \(p\) and the first variable for the second integral and doing radial Gaussians on the complement. Differentiation gives the polynomial moments. Absolute values on compact subsets are bounded by a constant times the measure for \(\Re D\). In particular, at fixed first momentum \(q\), the other variable can be translated and rotated in the span of \(p,q\) with the complementary radius unchanged, including for nonintegral real dimension.

For clarity, the continuation from this common region to the prescription in C can be constructed as follows. On a high-pass line use
\[
 \frac{1-H(Q^2 T)}{(Q^2)^a}
  =\frac{(Q^2)^{M+1-a}}{M!}\int_0^T t^M e^{-tQ^2}\,dt,\qquad
 T=\lambda^{-2},\quad a=1,2 ,
\]
where \(a=2\) includes separately the two numerator components of the projector. For the additional power \((Q^2)^{1-\nu}\) convolve this density with \(w^{\nu-2}/\Gamma(\nu-1)\) on \(w>0\). In the resulting variable \(u=t+w\) the density for \(u<T\) is \(u^{M+\nu-1}/\Gamma(M+\nu)\). For \(u>T\) it is
\[
 \frac1{M!\Gamma(\nu-1)}
 \sum_{j=0}^M {M\choose j}(-1)^j u^{M-j}
 \frac{u^{\nu-1+j}-(u-T)^{\nu-1+j}}{\nu-1+j}.
\]
This tail is locally integrable holomorphically around \(\nu=1\), zero there, and for \(u>2T\) is \(u^{\nu-2}\) times a smooth function of \(1/u\) vanishing at \(\nu=1\). Multiple coincident filters on a one-loop line can equivalently be treated by multiplying the two Schwinger integrals before this convolution.

Here and for the full lines use the Gaussian integral with the resulting positive parameters. One elementary sector argument gives the needed meromorphic continuation. Order parameters decreasingly and split at fixed positive thresholds separating zero, a compact middle, and infinity. In each end use the adjacent ratios, with the scale next to the compact interval measured against the endpoint. For the determinant of the loop quadratic form, factoring out the product of the first independent rows' parameters leaves a smooth function bounded below by a positive constant. Indeed the sum of squared maximal minors times monomials is nonnegative, and the greedy independent rows maximize the product simultaneously in all ordered ratio powers. The same applies to the augmented matrix with the external column. Hence the minimized quadratic form at \(p^2=1\) is either zero or the parameter of the first extra pivot of the augmented matrix times a smooth strictly positive function. Its exponential is smooth up to the faces, flat if that parameter tends to infinity. The Gaussian polynomial moments use only rational functions of the parameters with powers of the same loop determinant in the denominator. Thus after extraction of finitely many monomials the integrands are smooth on the ratio cubes, with the displayed integrable middle factors at \(T\). Taylor subtraction at the end faces gives meromorphic continuation by the elementary integral of a power. The argument for full lines uses \(u^{\nu+a-2}/\Gamma(\nu+a-1)\) without a cutoff. Differentiation and the algebraic rewritings of scalar products are valid by continuation from the common region.

In specializing the cutoff formula to \(\nu_e=1\), the large-parameter faces are regular. In detail, each large line has \(2M\) momentum factors from the above representation, counting its projector numerator. The covariance on that line is bounded by \(C/u_e\) by quadratic domination, and its Gaussian mean in norm by \((S/u_e)^{1/2}\), where \(S\) is the minimized form. Factors polynomial in \(S\) are absorbed by the exponential. Thus each large line saves \(u_e^{-M}\) against the tail density. This power bound persists after small-parameter subtraction: in ordered coordinates the scaled covariances and means have the same bounds with derivatives in the small ratios. For the covariances this follows by factoring the pivot monomials in the adjugate formula (or applying Cauchy–Schwarz to two diagonal entries). For the means use Cramer's rule, which writes the solution as a determinant-weighted average of the finitely many solutions at pivot sets. A pivot solution violating a given row must pay the ratio of the first inconsistent length to that row's length if the latter is larger: exchanging one of its rows using the dependence in the augmented system gives that ratio in the minors, equivalently by the bound \(u_e|\mathrm{mean}_e|^2\le S\) and the rational monomial expansion. In the latter argument a bounded rational function with smooth unit denominator and a Laurent polynomial numerator has no negative powers at a face, also after passing to square roots of ratios. Small-ratio derivatives therefore preserve the large-ratio bound. The remaining possible poles from small parameters are on a discrete list in \(D\) at unit exponents, since a singular Gaussian determinant requires a shrinking pivot and thus carries \(D\). These facts allow the specialization at generic \(D\) near four. It gives the finite-Schwinger prescription of C Lemma 82.2 on the nose. A scaleless factor of a full integral is zero by splitting its free radial scale at one and continuing the two halves, which have opposite values.

### 2.2. The cutoff difference without a repeated propagator

Expand the difference of the product of filters and one, so at least one \(H\) occurs. Call its momentum \(q\). It is exponentially localized to \(|q|\lesssim\lambda\), in the sense \(H(q^2/\lambda^2)\le C_M e^{-|q|^2/(2\lambda^2)}\). At one loop no other integration is left. The other ray is nonsingular at zero and its singularity at distance one is integrable. This proves decay at least \(O(\lambda^{\Re D-2})\) near four, also for an extra coincident filter.

At two loops split the remaining momentum \(k'\) at \(R=8(1+|q|)\). For the exterior, any remaining \(H\) depending on \(k'\) gives exponential decay. With no such factor, Taylor-expand the remaining rational tensor integrand in the inverse radius through all nonintegrable powers and one further order, integrating each subtracted power explicitly on \([R,\infty)\). The coefficients have polynomial growth in \(1+|q|\), apart from the explicit line \(q\) and a possible parallel companion \(q\pm p\). This works also with the auxiliary powers, using the binomial expansion since the offsets divided by radius have norm less than \(1/2\). In particular this subtraction continues the exterior from the common region, with bounded coefficients on a sufficiently small puncture circle. Its integral with the \(q\)-line tends uniformly to zero there.

For the interior the absolute angular estimate above applies directly. At unit powers the \(k'\)-dependent denominators have distinct centers in one of the sets
\[
           \{0,p,q\},\qquad \{0,p,q,q+p\}
\]
up to translations or sign changes of coordinates and \(p,q\), by (3). At most two approach one another at a time. If two centers are distance \(s<1/4\) apart, integrating their two inverse squares near them costs at most \(C s^{-\tau}\) for any small fixed \(\tau>|\Re D-4|\) bounded away from that endpoint. Split into distances \(\le 2s\) from one center, rescaling there, and the remaining shells, where one integrates \(r^{\Re D-5}\). The bound is polynomial in \(R\) elsewhere. Thus besides the \(q\)-line and possible companion the only losses are small powers of \(|q|\) and \(|q\pm p|\). The \(q\)-integral tends to zero at least as fast as \(O(\lambda^{\Re D-2-\tau})\) plus an exponentially small term. These bounded-region integrals also give the continuation just used: the strict affine local-integrability inequalities in \(\Re D,\Re\nu_e\) hold along the segment from the common region to a neighborhood of the circle, by the soft-ray counts. This proves the assertion for these graphs.

### 2.3. Insertions and tadpoles

For a repeated line the two-point insertion has two internal lines \(l,k-l\) and two derivative vertices. First subtract the full result by changing **only the outer filters**, with the inner integral full. The latter is homogeneous of degree \(D-2\) in \(k\), including its tensor factors, with bounded angular coefficient on the circle by the one-loop formula below. Thus \(|k|^{-4}\) from the repeated scalar line is multiplied by \(|k|^{\Re D-2}\) near zero. The other possible singularity \(p-k\) is simple. The difference contains a Gaussian at zero or at \(p\) and tends uniformly to zero. With auxiliary powers the inner degree is \(D+2-2(\nu_l+\nu_{k-l})\), giving the same continuation by the soft tests.

Now retain all outer filters and take the difference in the inner integral. In each term put \(q\) on a line carrying \(H\). The large-\(k\) argument of Section 2.2 applies. At bounded \(k\) and \(|q|\le1/4\) the only new region is \(|k|\le1/2\). The bound there, with \(d'=\Re D\) and angular measure as above, is a constant times
\[
 \int e^{-|q|^2/(2\lambda^2)} |q|^{-2}
 \int_{|k|\le1/2}
   \frac{F_\lambda(k)^2}{|k|^4}
   \left(1+\frac{|q|^2}{|k-q|^2}\right)d^{d'}k\,d^{d'}q .
\]
Indeed both vertices of the inner subgraph use only \(q,k\), giving a numerator bounded by \(C(|k-q|^2+|q|^2)\). On \(|k|>2|q|\) the parentheses are bounded, and the \(k\) integral costs at most \(C\lambda^{-\tau}\) by \(F_\lambda(k)\le C\min(1,(|k|/\lambda)^{2M+2})\). On \(|k|\le2|q|\) rescale by \(|q|\). The corresponding integral is bounded by
\[
 C |q|^{d'-4}\big(1+(|q|/\lambda)^{4M+4}\big)
\]
using the vanishing at \(k=0\) and integrability at \(k=q\). After \(q\) integration the two bounds are \(O(\lambda^{d'-2-\tau}+\lambda^{2d'-6})\). For \(|q|>1/4\) any polynomial losses in \(1/\lambda\) from the outer filters are harmless. The remaining simple pole in momentum is locally integrable. At fixed \(\lambda\) the same bounds with the vanishing factors retained give the analytic continuation along the indicated segment. This proves decay for insertions. In contrast, removing the outer filters and bounding the inner difference by a constant times \(\lambda^{D-2}\) at \(k=0\) would leave the nonintegrable radial power \(r^{-1}\) at \(D=4\).

A self-loop on a trivalent vertex vanishes by antisymmetry. A quartic tadpole with the filters has tensor size \(O(\lambda^{d'-2})\) on the circle by scaling its one radial integral. When inserted on another line, the outer integral has the same repeated-line cost \(O(\lambda^{-\tau})\) just obtained, plus its continued large-radius part. For this last one-loop continuation one can integrate the large-radius Taylor terms directly as in Section 2.2, or use the Gaussian formula with a temporary power on the repeated line. A graph with both external slots at one quartic vertex is independent of the external momentum before projection and scales as \(\lambda^{2-2L\epsilon}\) at loop order \(L\). This includes a one-loop tadpole with a local counterterm. All full scaleless contributions are zero. Local kinetic insertions in a one-loop graph leave just the extra filter described earlier, by idempotence of the transverse projector or scalar kinetic cancellation. These checks exhaust the cases through two loops and prove the cutoff assertion.

The cutoff and full formulas at unit powers have no other poles in a sufficiently small punctured disk, by the monomial continuations above. The circle can be chosen once for this finite graph list. Laurent coefficient extraction therefore commutes with the limit, including multiplication by a fixed lower counterterm. In particular the full massless two-point integrals may be used to calculate the poles of the prescribed **finite-IR-scale** counterterms. No convergence of an individual dimensionally continued integral at \(D=4\) has been assumed.

## 3. Graph and color conventions for reproduction

Strip the coupling powers. Take all momenta incoming. Use the exponent \(-S\), hence these vertex tensors.

* A cubic vector vertex with slots \((a,i,p),(b,j,q),(c,k,r)\) gives \(i_{\rm im} f^{abc}[\delta_{ij}(p-q)_k+\delta_{jk}(q-r)_i+\delta_{ki}(r-p)_j]\), where \(i_{\rm im}^2=-1\).
* At a quartic vertex sum over the three pair splits \((a,i),(b,j)\mid(c,k),(d,l)\), using \(-f^{abx}f^{cdx}(\delta_{ik}\delta_{jl}-\delta_{il}\delta_{jk})\).
* At a ghost vertex in antighost, vector, ghost order use \(-i_{\rm im} f^{abc}p_j\) with \(p\) the antighost momentum. Each closed ghost cycle gives a minus sign.

These follow by differentiating the canonical kinetic and interaction polynomials in (81.2) with the above substitution and Fourier sign. A line \(Q\) contributes \(1/Q^2\) and, for vectors, also \(\delta_{ij}-Q_iQ_j/Q^2\).

Let \(n_T,n_Q,n_C\) count those three vertex types. At loop order \(L\) enumerate \(n_T+2n_Q+n_C=2L\). Label vertices within types. Assign the two ordered external slots, pair the remaining ghosts with antighosts by permutations, then enumerate undirected multigraphs with the residual vector degrees. Omit self-pairs and common external vertices as justified above and require connectivity after deleting any one edge. Each labelled assignment has weight
\[
            \frac1{n_T!n_Q!n_C!\,\prod_{i<j}m_{ij}!}
\]
where \(m_{ij}\) counts interchangeable internal **vector** lines. The vertex slot factorials cancel their gluon-slot bijections and each ghost slot has a prescribed role. Sum weights under permutations within the three types, keeping ordered external slots. There are respectively \(2,1\) surviving graph types at one loop and \(12,5\) at two loops for vector and ghost. The two orientations of a mixed diagram are kept when they act differently on the ordered external slots.

Every color network after quartic splitting has two or four trivalent tensors. Strip \(C_A^L\) and the external Kronecker delta. The two-edge bubble contracts by the defining Casimir equality. For a triangle,
\[
                f^{axy} f^{byz} f^{czx}=\tfrac12 C_A f^{abc}.
\]
For instance take the trace of the three skew adjoint matrices, antisymmetrize using transposition and cyclicity, then apply the adjoint commutator and the same Casimir equality, with \(f^{axy}\) the negative of the adjoint matrix in the \(x,y\) order. In a four-tensor network without a bubble, a simple graph of five edges on four vertices contains a triangle. Repeated slots give zero. The evaluator uses precisely these reductions and also compares every term with direct three-color epsilon sums at \(C_A=2\). The proof of the color rule is independent of this test.

For each labelled graph choose a tree, assign independent momenta to its complementary edges and solve conservation on the tree. A unit-Jacobian choice realizing (3) is verified for each graph. Contract open indices by following delta wires. A closed wire contributes \(D\). Each open component pairs two momenta. Expand their dot product using \(p^2=1\) and the five squared forms (3). This produces the scalar integrals below, with integer powers including nonpositive powers.

## 4. Scalar reduction

Write \(A=k^2,B=(k-p)^2,C=l^2,D'=(l-p)^2,E=(k-l)^2\) and let \(I(a,b,c,d,e)\) have these denominator powers in order. Strip \(1/(16\pi^2)\) per loop. For all five powers positive, integrate the \(k\)-divergence in the direction \(k-l\). This yields
\[
 (D-a-b-2e) I
 =a\,A^+(E^--C^-) I+b\,B^+(E^--(D')^-) I,                            \tag{4}
\]
where superscripts shift the corresponding power by one. Integration by parts is valid by continuation, for example starting with large dimension and exponents as in Section 2.1 before integer specialization. If \(a=b=e=1\), exchange the two loop variables first, unless all powers are one. In that last case the graph converges around four dimensions by the strict soft and hard counts, so its pole part is zero. Otherwise division in (4) is regular at four dimensions and decreases \(c+d+e\) on the right. After any initial exchange the raised pair cannot both become one. There is no singular coefficient multiplying the finite master.

For the other graphs integrate bubbles using a tensor moment. With squared denominators of powers \(a,b\) at \(k,k-p\), numerator \((k\cdot u)^n\), and \(r\) pairs of fluctuation factors, the coefficient of
\((p^2)^{D/2-a-b}(p\cdot u)^{n-2r}(p^2u^2)^r\) is
\[
 \frac{n!e^{\gamma_E\epsilon}}{(n-2r)!\,4^r r!}
 \frac{\Gamma(a+b-D/2-r)\Gamma(D/2-a+n-r)\Gamma(D/2-b+r)}
 {\Gamma(a)\Gamma(b)\Gamma(D-a-b+n)}.                                 \tag{5}
\]
Combine the two denominators with Feynman parameter \(x\), shift \(k\) by \(xp\), take the \(2r\)-th centered Gaussian moment and integrate \(x\) against the resulting beta density. This proves (5), also for an outer first power \(a=a_0+\epsilon\). When a denominator is missing entirely, a single remaining line with polynomial numerator gives a scaleless shifted integral.

For \(e\le0\) expand \((k^2+l^2-2k\cdot l)^{-e}\) and integrate first \(k\), then \(l\), using \(2p\cdot l=C+1-D'\). For \(e>0\) with a missing outside denominator, order the loops and reverse both \(k,l\) about \(p\) if necessary to put the nonpositive power in \(b\). Expand \((k^2+1-2k\cdot p)^{-b}\), using \(l\) as the anchor of the first bubble and \(p\) as its tensor direction. The remaining power of \(l^2\) in the denominator is \(c+a-i+e-2+\epsilon-r\) before expanding the dot products, where \(i\) is the chosen power of \(k^2\) in this expansion. The evaluator uses only the residue and constant term of each bubble. The gamma recurrence reduces them to rational operations since the remaining gamma factors at one cancel the linear Euler term in the exponential. Each used bubble has at most one pole, checked from the integer shifts. Corrections from \(D=4-2\epsilon\), the projection rank and (4) are included through the required next power.

## 5. Results and subtractions

In units of \(p^2\), write the inverse two-point functions as \(1-\sum_L a^L\sigma_{i,L}\) before renormalization, using the sign from the connected exponent correction. The numbers from (3)–(5) are

| reading | one-loop residue | one-loop finite | two-loop double pole | two-loop simple pole |
| --- | ---: | ---: | ---: | ---: |
| transverse vector | \(13/6\) | \(97/36\) | \(13/8\) | \(371/48\) |
| ghost | \(3/4\) | \(1\) | \(35/32\) | \(125/32\) |
| longitudinal vector | \(0\) | \(0\) | \(0\) | \(0\) |

By the cutoff assertion and the rescaling prescription the poles must cancel in
\[
 Z_i\big[1-a Z_g^2\sigma_{i,1}-a^2 Z_g^4\sigma_{i,2}\big]\quad
                  \text{through order }a^2.
\]
Write \(Z_i=1+a z_i/\epsilon+a^2(w_i/\epsilon^2+v_i/\epsilon)\). Then \(z_i\) is the one-loop residue. Put \(B_0=z_A+2z_c=11/3\). By (2) the second-order subtraction uses the pole part of \(\sigma_{i,2}+(z_i-B_0)\sigma_{i,1}/\epsilon\). This gives
\[
       (w_A,v_A)=(-13/8,59/16),\qquad (w_c,v_c)=(-35/32,95/96).
\]
The coefficient of \(\log(\mu^2/p^2)/\epsilon\) cancels separately since the two-loop double pole is \((B_0-z_i)z_i/2\). Consequently
\[
 Z_g^2=1-\frac{a B_0}\epsilon+
     a^2\left(\frac{B_0^2}{\epsilon^2}-\frac{B_1}{2\epsilon}\right),
                  \qquad B_1=2(v_A+2v_c)=34/3.
\]
Differentiating \((\zeta\mu^2)^\epsilon a Z_g^2\) at fixed bare value gives \(\mu\, da/d\mu=-2\epsilon a-2B_0 a^2-2B_1 a^3+\cdots\), proving (1) for the unmarked prescription. As a failure test, changing just the explicit trace factors and the projection rank to their four-dimensional values before extracting the poles gives \(B_0=11/3,\ B_1=53/6\). A correct one-loop number and even double-pole cancellation would miss this error.

Finally, C Section 87.2(1) identifies the inverse-length scale action with the position action under the near-identity coupling conversion of (87.6). The two generators have no quartic term. A nonzero quadratic conversion coefficient would introduce such a term since \(b_0\ne0\), so it is zero. The cubic conversion has equal contributions on both sides of the chain rule at order five. Thus (1) applies to the generator in [the real comparison](two_loop.md) under the stated intertwining input. Together with the other cited inputs there this selects the exact bare path (5) of that note with \(d=51c/121\), on the homogeneous periodic lattices. The finite-volume conclusion also needs the period and observable arguments. This calculation gives no information on a large-distance disorder threshold.

The companion file `vacuum_poles_checks.py` uses only the Python standard library. It generates the graphs, verifies the color and routing tests, performs the rational pole calculation, checks the subtractions and runs the premature-specialization counterexample. It does not test the analytic estimates in Section 2 or the external scale-law identification.
