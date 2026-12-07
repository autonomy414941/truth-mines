# When can a family of spheres carry Gluck boundary maps?

There is a smooth family of normally framed great two-spheres in a fixed standard four-sphere, over a closed four-manifold, for which the Gluck boundary diffeomorphism cannot be chosen continuously. Pullback along **every map from a sphere** admits such a choice. For normally framed great two-spheres in a fixed standard four-sphere, four is the least dimension of a finite CW parameter space supporting failure, and five is the least dimension of a spherical parameter space supporting failure. We give an existence criterion over every finite complex of dimension at most four, including bases with torsion.

## Reusable core & next barrier

The full Gluck component of the boundary diffeomorphism group has a structured model. Its section-existence problem reduces to paths from \(1\) to \(-1\) in an adjoint quaternion bundle. A unitary lift converts such a path to a rank-two bundle on \(B\times S^2\) with determinant of degree one on \(S^2\). Over a four-complex, one integral divisibility test decides existence. Over \(S^k\) for \(k\ge3\), the section obstruction is composition with a suspended Hopf map. For \(k\le2\) an axis always exists since the axis sphere is simply connected.

The marking in this problem fixes the family of fillings and the exterior identifications. The obstruction concerns the choice of a single-valued gluing automorphism on their common boundary. Our examples have unknotted fibers. Each individual reconstruction is standard, and the smooth type of a Gluck reconstruction for a general individual two-knot in \(S^4\) remains outside the conclusion. Allowing a new bundle of fillings or specifying the surgery only up to an equivalence of unmarked families changes the question.

## The boundary and the criterion

Let \(E\) be an oriented Euclidean three-plane bundle over a connected finite CW complex \(B\). Write \(S(E)\) for its unit two-sphere bundle. Take the filling \(S(E)\times D^2\) with the displayed normal disk coordinate, and put \(Y=S(E)\times S^1\). In coordinates \(t\in\mathbb R/\mathbb Z,\ s\in S^2\), the Gluck class is represented by
\[
(t,s)\longmapsto(t,R_i(2\pi t)s),
\]
where \(R_i\) rotates around a fixed unit vector \(i\). A *family Gluck map* is a bundle automorphism of \(Y\) over \(B\), continuous in the \(C^\infty\) topology on fiber diffeomorphisms, in this class on every fiber. Changes of oriented orthonormal frame preserve the class. The definition allows diffeomorphisms mixing the circle and sphere coordinates.

**Theorem 1.** For \(\dim B\le4\), a family Gluck map exists exactly when both conditions hold.

1. \(E\) is the adjoint \(\mathfrak{su}(W)\) of a Hermitian two-plane bundle \(W\), with its oriented three-dimensional adjoint representation.
2. For \(a=c_1(W)\), \(b=c_2(W)\), some \(x\in H^2(B;\mathbb Z)\) satisfies
   \[
   b-ax+x^2\in 2H^4(B;\mathbb Z). \tag{1}
   \]

Products are cup products. Condition 1 is the usual \(\mathrm{Spin}^c(3)=U(2)\) lifting condition. Condition 2 is independent of the lift. In particular the mod-two test uses reductions of **integral** degree-two classes. In the group \(H^4(B;\mathbb Z)/2H^4(B;\mathbb Z)\) the assignment \(x\mapsto x^2-ax\) is additive, so the possible corrections form a subgroup.

### From diffeomorphisms to paths

Use oriented frames of \(E\) to form associated bundles. Hatcher's corollary identifies the inclusion of the subgroup of maps \((t,s)\mapsto(\alpha(t),A(t)s)\), with \(\alpha\in O(2)\) and \(A:S^1\to O(3)\) smooth, as a homotopy equivalence into \(\mathrm{Diff}(S^1\times S^2)\). In particular it is a weak equivalence on the Gluck component. This *inclusion* commutes with conjugation by the constant \(SO(3)\) action. A section of the full component therefore gives a section of the structured component: replace the inclusion by its fiberwise mapping-path fibration and lift the given section cell by cell. The homotopy fibers are weakly contractible. Projecting a lift to its starting point gives the structured section. The reverse implication uses the inclusion. [Hatcher, final corollary](https://www.maths.gla.ac.uk/~mpowell/Hatcher-newDiffS1xS2.pdf)

The structured component maps equivariantly to the nontrivial component of based loops in \(SO(3)\) by \(A(0)^{-1}A(t)\); it has the equivariant right inverse \(\gamma\mapsto(t,\gamma(t)s)\). To smooth a continuous family of based loops, convolve its matrix entries on the circle with a smooth approximate identity. Compactness of the oriented frame bundle over \(B\) gives one scale at which all matrices stay within a tubular neighborhood of \(SO(3)\). Take their orthogonal polar factors and normalize on the left by the inverse value at zero. All three operations commute with conjugation. The resulting loops depend continuously on the frames in every circle derivative. Linear interpolation before taking polar factors and normalizing gives a based homotopy from the original loops, so the construction preserves their component. Lifting the based loops through \(S^3\to SO(3)\) gives
\[
F=\{\gamma:[0,1]\to S^3:\gamma(0)=1,\ \gamma(1)=-1\}.
\]
This is the conjugation-equivariant north-to-south path model of Bauer, Crabb and Spreafico, equation (3.1) and Lemma 4.1. Here \(SO(3)\) rotates the imaginary quaternions and fixes the real line. Thus a family Gluck map exists precisely when the associated \(F\)-bundle has a section.

The axis map \(j:S^2\to F\) is \(j(v)(t)=\cos(\pi t)+v\sin(\pi t)\). Identify \(F\) with \(\Omega S^3\) by multiplying paths on the right by \(j(i)^{-1}\). The adjoint of the resulting based \(j\) has degree one up to orientation. Indeed the unnormalized map on the unreduced suspension is a homeomorphism. The correcting factor depends only on \(t\), so it has degree zero. Degrees add under pointwise quaternion multiplication, by the primitive volume class in \(H^3(S^3)\). The normalized product descends through the collapse of the reference meridian, a contractible arc, to the reduced suspension; this collapse induces an isomorphism on \(H_3\). Consequently \(j_*\) on based homotopy groups is suspension up to a target equivalence. It is an isomorphism through degree two and a surjection in degree three by Freudenthal. In particular any section of the path bundle can be lifted up to homotopy to an axis over the three-skeleton of \(B\).

An axis there splits \(E=\mathbb R\oplus L_{\mathbb R}\), where the oriented plane \(L\) is a complex line; this gives a lift \(W=\mathbf1\oplus L\) on that skeleton. The homotopy fiber of \(BU(2)\to BSO(3)\) is \(BU(1)=K(\mathbb Z,2)\), by the central scalar extension. Its third homotopy group vanishes, so this lift extends over every four-cell. Any two lifts of the given oriented frame bundle differ by a line twist: the choices of unitary identification inducing the prescribed projective identification form a circle bundle. Tensoring by a line of first Chern class \(l\) sends \((a,b,x)\) to \((a+2l,b+al+l^2,x+l)\) and preserves the left side of (1).

### Clutching with determinant winding one

Fix a lift \(W\); the unit quaternion bundle is then \(SU(W)\). Choose the generator \(u\) of \(H^2(S^2;\mathbb Z)\) so the clutching function \(e^{2\pi i t}\) has first Chern class \(u\). We use the same symbols for classes and their pullbacks. In any dimension the path condition is equivalent to existence of a rank-two complex bundle \(V\) over \(B\times S^2\) restricting to \(W\) at a pole and having \(c_1(V)=a+u\). Indeed multiplication of the path by \(e^{\pi i t}\) gives a unitary loop of determinant \(e^{2\pi i t}\). Glue two copies of the pullback of \(W\) over the hemispheres with this loop. Conversely both hemisphere restrictions of such a \(V\) are pullbacks of \(W\) by homotopy invariance. Their unitary clutching map, normalized on the left by its value at \(t=0\), gives gauge loops of determinant winding one, since the restriction over each parameter has Chern number one. Projecting to \(PU(2)\) gives odd loops: \(\pi_1 U(2)\to\pi_1 PU(2)\) reduces the determinant winding modulo two, as scalar loops have even winding.

Suppose \(\dim B\le4\). Künneth gives \(c_2(V)=b+xu\). For a complex two-plane, \(\mathrm{Sq}^2\bar c_2=\bar c_1\bar c_2\) with bars denoting mod-two reduction. This follows by splitting into two line roots and applying Cartan, since \(\mathrm{Sq}^1\) vanishes on reductions of integral classes and \(\mathrm{Sq}^2\) squares a degree-two class. Comparing the coefficient of \(u\) on both sides gives \(\overline{x^2}=\overline{ax+b}\). The coefficient exact sequence says precisely (1), including when integral cohomology has torsion.

For the converse choose \(2y=b-ax+x^2\). Take line bundles \(H,L\) with \(c_1(H)=u\), \(c_1(L)=l=a-x\), and an \(SU(2)\)-bundle \(Q\) over \(B\) with \(c_2(Q)=y\). The last choice is always possible: \(BSU(2)=\mathbb H P^\infty\) is three-connected, and \(c_2\) induces an isomorphism on \(\pi_4\) by the quaternionic Hopf bundle. Obstruction theory classifies its bundles on a four-complex by \(H^4(B;\mathbb Z)\). Form the rank-two virtual class in complex \(K^0(B\times S^2)\)
\[
D=W+(H-1)(L+Q-2).
\]
Write \(v,-v\) for the splitting roots of \(Q\), so \(v^2=-y\). Using \(u^2=0\), its total Chern class is
\[
 c(W)(1+u)^{-2}\prod_{r=l,v,-v}\frac{1+r+u}{1+r}.
\]
The extra factor is \(1+u[1-l+(l^2-2y)]\) through degree six. Consequently \(c_1(D)=a+u,\ c_2(D)=b+xu,\ c_3(D)=u(b-al+l^2-2y)=0\). These computations use integral symmetric polynomials and survive torsion.

Represent \(D+1\) by an actual complex three-plane. Indeed a virtual class on a finite complex is an actual bundle minus a trivial bundle, and successive unit sections exist down to rank three over a six-complex since the higher unit spheres are at least six-connected. A three-plane has unit sphere \(S^5\); its only section obstruction in dimensions \(\le6\) is its Euler class \(c_3\), which vanishes. Splitting this section gives the required two-plane \(V\). At a pole it is stably \(W\), hence isomorphic to \(W\) over a four-complex: \(BU(2)\to BU(3)\) has fiber \(S^5\) and stabilization thereafter has still more connected fibers. This proves Theorem 1.

As a check on what the criterion detects, over \(\mathbb CP^2\) take \(W\) with \(a=0\) and \(b=h^2\) for a generator \(h\in H^2\). Equation (1) holds at \(x=h\). Yet \(E\) has no axis: an axis in \(\mathfrak{su}(W)\) would have two distinct eigenlines in \(W\), giving \(c_2(W)=-j^2h^2\) for some integer \(j\). A family of rotations need not admit a continuous choice of rotation axes of the special form \(j(v)\).

## Great spheres in a fixed ambient four-sphere

**Theorem 2.** Families of oriented great two-spheres with an ordered, orthonormal frame for their orthogonal two-planes in \(\mathbb R^5\) have the following properties.

- Every family over a finite CW complex of dimension at most three, or a closed connected oriented smooth four-manifold, admits a family Gluck map.
- Over the mapping torus of quaternion conjugation on \(S^3\), there is a family admitting none. Its pullback by every continuous map \(S^k\to B\) admits one.
- Over \(S^5\) there is a family admitting none. Five is the smallest sphere dimension with this property.

Choose the orientation of the ambient \(\mathbb R^5\) to agree with the three-plane orientation followed by the ordered normal frame. The sign is constant on the connected base. Such families are equivalently oriented three-plane bundles supplied with an oriented orthogonal trivialization \(E\oplus\mathbb R^2\cong B\times\mathbb R^5\). Intersecting with the unit four-sphere realizes the great spheres, and the two ordered perpendicular vectors give a product normal disk coordinate. In each fiber the exterior of this tube is \(D^3\times S^1\); the rotation around the circle extends radially across \(D^3\).

Use \(\mathrm{Spin}(5)=Sp(2)\) acting by conjugation on the real five-space of traceless quaternionic Hermitian two-by-two matrices. The stabilizer of an ordered orthonormal two-frame in \(SO(5)\) has preimage \(\{\operatorname{diag}(q,q):q\in Sp(1)\}\): take the real diagonal direction and the real off-diagonal direction. Fixing the first makes a matrix block diagonal and fixing the second identifies its blocks. Its action on the three remaining directions is \(v\mapsto qvq^{-1}\) on the imaginary off-diagonal entry. In particular the spin bundle of the trivial five-plane induces a lift \(P\) of the oriented frames of \(E\) to \(Sp(1)\) by inverse image of the frame reduction. Conversely, any \(Sp(1)\)-bundle \(P\) whose diagonal extension to \(Sp(2)\) is trivial gives an oriented orthogonal trivialization as above. Write \(W\) for the quaternionic line of \(P\), regarded as a complex two-plane.

In dimension at most four, \(Sp(2)\)-bundles are classified by \(c_2\) of their defining representation: the block inclusion \(Sp(1)\hookrightarrow Sp(2)\) has quotient \(S^7\), so it induces isomorphisms through \(\pi_4\) of the classifying spaces, and the same obstruction argument as for \(Q\) applies. The diagonal extension has complex bundle \(W\oplus W\), hence \(c_2=2c_2(W)\). The restrictions imposed by the fixed ambient space are thus exactly \(2b=0\) for the chosen spin lift. In dimension at most three \(W\) is trivial. For a closed connected oriented smooth four-manifold \(H^4(B;\mathbb Z)=\mathbb Z\), hence \(b=0\) and \(W\) is again trivial. Either case supplies a constant axis in a trivialization.

More generally, over a connected finite four-complex every such great-sphere family admits a Gluck map if and only if every two-torsion class in \(H^4(B;\mathbb Z)\) is congruent modulo doubles to the square of an integral degree-two class. Indeed every such \(b\) is realized by a quaternionic line with trivial diagonal extension, and (1) applies with \(a=0\). In particular, for closed connected nonorientable smooth four-manifolds the condition is that **some integral degree-two class has nonzero square**: top integral cohomology is \(\mathbb Z/2\). For example a connected sum of such a manifold with \(\mathbb CP^2\) always satisfies the condition. The collapse to \(\mathbb CP^2\) has degree one modulo two, so the square of the pulled-back hyperplane class reduces to the nonzero top class.

For failure let \(B\) be the mapping torus of conjugation \(q\mapsto\bar q\) of the unit quaternions. Its monodromy has degree \(-1\) on \(S^3\); the cohomology sequence of the mapping torus gives
\[
 H^2(B;\mathbb Z)=0,\qquad H^4(B;\mathbb Z)=\mathrm{coker}(1-(-1):\mathbb Z\to\mathbb Z)=\mathbb Z/2 .
\]
Choose \(b\) its nonzero element and \(P\) with \(c_2(W)=b\). Then \(2b=0\), so the spheres live in a *fixed* \(S^4\), whereas \(b\notin2H^4\), so (1) fails. For \(k\ge2\) every map from \(S^k\) lifts to the infinite cyclic cover \(S^3\times\mathbb R\). There \(W\) is trivial by the dimension of the deformation retract. Over \(S^1\) or points triviality is immediate. Here and for the \(S^5\) example below, the two normal vectors define a map to the Stiefel manifold \(V_2(\mathbb R^5)\). On each compact smooth base Whitney approximation gives a homotopic smooth map into this manifold. Its orthogonal complement is the same three-plane bundle up to isomorphism, and intersecting with the fixed unit sphere gives the required smooth family.

For the spherical example, a general clutching description is useful. For \(k\ge3\) an oriented three-plane on \(S^k\) has clutching function \(A:S^{k-1}\to SO(3)\) lifting to \(g:S^{k-1}\to S^3\), taken based. Trivializing the path bundle over both hemispheres, the constant section \(j(i)\) on one side gives on the equator the orbit map \(A(\cdot)j(i)\). Its nullhomotopy is necessary and sufficient for extension: any section on the first disk is homotopic there to that constant, and the equator homotopy may be absorbed in a collar. The space \(F\simeq\Omega S^3\) is simply connected, so free and based nullhomotopy agree here. The orbit map is \(j\circ\eta_2\circ g\), where \(\eta_2(q)=qiq^{-1}\) is Hopf's fibration. The adjoint computation therefore gives the full spherical test
\[
 \eta_3\circ\Sigma g=0\quad\text{in }\pi_k(S^3),\qquad \eta_m=\Sigma^{m-2}\eta_2. \tag{2}
\]

For \(S^5\) take \(g=\eta_3:S^4\to S^3\), the element of order two. The diagonal inclusion \(Sp(1)\to Sp(2)\) doubles homotopy classes relative to the block inclusion: its value is the product of the two single-block maps, which are conjugate in connected \(Sp(2)\). Hence the diagonal extension is trivial and realizes a family in fixed \(S^4\). Equation (2) gives \(\eta_3\eta_4\ne0\) in \(\pi_5(S^3)\), the classical generator. The earlier existence statements include \(S^k\) for all \(k<5\). This proves both sharp dimension assertions. [Hatcher, *Algebraic Topology*, §4.J, pp. 474–475, computation of \(\pi_{n+2}(S^n)\)](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)

## Relation to prior work

Hatcher provides the full diffeomorphism-group model. Bauer, Crabb and Spreafico identified the equivariant path model and computed a stable splitting. The low-degree necessary congruence is consistent with the gauge-group cohomology relations discussed by Minowa; the low-dimensional Chern-class realization theorem recalled by Bănică and Putinar also yields sufficiency after unitary clutching. We gave a direct integral construction above. Equation (2) specializes the suspension-base turning obstruction of Crowley, Nagy, Sims and Yang (Proposition 3.14 and Remark 3.22) to \(Sp(1)\), the central element \(-1\) and a meridian path. Their Example 6.3 pulls the tangent bundle of \(S^{4k}\) back to a mod-two Moore space. For great spheres in a fixed \(S^4\), the diagonal extension to \(Sp(2)\) must also be trivial. Imposing this condition gives the sharp dimensions above and a mapping-torus obstruction invisible to all spherical pullbacks. Over \(S^4\) the parity calculation for the \(SO(3)\) gauge evaluation map already occurs in Kamiyama, Kishimoto, Kono and Tsukuda. The results here concern the full boundary map in a marked family, the necessary and sufficient integral test over arbitrary four-complexes, and the sharp first failures within the normally framed great spheres of a fixed \(S^4\).

The supplementary verifier checks the integral polynomial identities and their torsion controls. The realization and homotopy arguments are proved above.

## References

- Herman Gluck, *The embedding of two-spheres in the four-sphere*, Transactions of the AMS 104 (1962), 308–333. [Original paper](https://www.maths.gla.ac.uk/~mpowell/Gluck-MCG-S2xS1-Trans-AMS.pdf)
- Allen Hatcher, *On the diffeomorphism group of \(S^1\times S^2\)*, Proceedings of the American Mathematical Society 83 (1981), 427–430, revised proof, December 2003, final corollary, p. 5. [Revised paper](https://www.maths.gla.ac.uk/~mpowell/Hatcher-newDiffS1xS2.pdf)
- S. Bauer, M. C. Crabb and M. Spreafico, *The classifying space of the gauge group of an \(SO(3)\)-bundle over \(S^2\)*, Proceedings of the Royal Society of Edinburgh A 131 (2001), 767–783. [Paper](https://www.dmf.unisalento.it/~spreafico/BauerCrabbSpreaficoPRSEdinbourgh.pdf)
- Yuki Minowa, *On the cohomology of the classifying spaces of \(SO(n)\)-gauge groups over \(S^2\)*, arXiv:2304.08702 (2023). [Paper](https://arxiv.org/pdf/2304.08702)
- Constantin Bănică and Mihai Putinar, *On the classification of complex vector bundles of stable rank*, arXiv:math/0609282 (2006), introduction, pp. 271–272. [Paper](https://arxiv.org/pdf/math/0609282)
- Diarmuid Crowley, Csaba Nagy, Blake Sims and Huijun Yang, *Turning vector bundles*, arXiv:2204.08678 (2022). [Paper](https://arxiv.org/pdf/2204.08678)
- Yasuhiko Kamiyama, Daisuke Kishimoto, Akira Kono and Shuichi Tsukuda, *Samelson products of \(SO(3)\) and applications*, Glasgow Mathematical Journal 49 (2007), 405–409. [Publisher's article](https://www.cambridge.org/core/journals/glasgow-mathematical-journal/article/samelson-products-of-so3-and-applications/90744588B4C5D02784BA1169E23359FE)
- Allen Hatcher, *Algebraic Topology*, Cambridge University Press (2002), §4.J, pp. 474–475, with Proposition 4L.11. [Book](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)
