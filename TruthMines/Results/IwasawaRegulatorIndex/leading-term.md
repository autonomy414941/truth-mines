# A one-layer criterion for a normalized leading term

This note applies the norm calculation to actual analytic data. It gives a reduction of the integral problem, with the remaining arithmetic inclusion explicit. In particular it does not assume an integral comparison in deducing that same inclusion.

Let \(L\) be the mixed-signature quintic of discriminant \(317029\), \(L_j=L\mathbf Q_j\), \(G_j=\operatorname{Gal}(L_j/L)\simeq C_{3^j}\), \(R_j=\mathbf Z_3[G_j]\), \(q_j=3^j\). Take \(S\) to consist of all archimedean places and the unique place above three. Let
\[
                  A_j=\mathbf Z_3\otimes\mathcal O_{L_j,S}^\times .
\]
Use the convention of [Bullach–Daoud, Definition 4.5 and Conjecture 4.6](https://arxiv.org/abs/2007.07454) with no modifying primes. Fix compatible lifts \(w\) of the three archimedean places, write \(w_0\) for the unique place above three and fix an ordering. The three differences \(w-w_0\) are an \(R_j\)-basis of the augmentation kernel on the places above \(S\). Use the logarithmic regulator \(u\mapsto-\sum_v\log|u|_v\,v\) with normalized absolute values. After a fixed identification of \(\mathbf C\) with \(\mathbf C_3\), let \(\varepsilon_j\) be the inverse regulator image on the top line of
\[
          \theta_{L_j/L,S}^{(3)}(0)\cdot\bigwedge_{w}(w-w_0) .
\]
Here the equivariant coefficient uses the leading coefficients at zero of the \(S\)-truncated Artin \(L\)-functions with the idempotent convention of that definition. This fixes the absolute normalization. Every character has order of vanishing three. For the trivial character removal of the unique prime at three adds one to the unit rank two, and for each nontrivial one the three archimedean places split and the prime over three is totally ramified.

Write
\[
       \mathcal B_j=\bigcap\nolimits_{R_j}^3 A_j,\qquad
       \mathcal D_j=\text{image of the integral inverse determinant line}
\]
with the indicated archimedean basis. The \(S\)-integer formulation of the determinant basis property is \(R_j\varepsilon_j=\mathcal D_j\). With one prime above three this is the leading-term basis criterion of Bullach–Daoud (4.6)(b), (4.7), here at 3. Indeed the place module on the augmentation kernel is free with the displayed basis, and its removal leaves the Kummer complex in degrees one and two. The finite degree-two part is the \(S\)-class group, with no residual Brauer term because there is only one 3-adic place. In the standard unit and place complex this is equivalently obtained by splitting off the free place quotient from its degree-one cohomology after the shift. A basis change in this free factor is a group-ring unit.

## Theorem G. A single higher-layer inclusion suffices

For any \(j\ge1\), **if**
\[
                        \varepsilon_j\in\mathcal B_j,                \tag{20}
\]
then \(R_i\varepsilon_i=\mathcal D_i\) for every \(0\le i<j\). No conjectural inclusion at the other layers is required for the implication. In particular inclusions on any cofinal subsequence are equivalent to the basis property at every finite layer, and in that case the compatible family generates the inverse-limit determinant line.

At the given layer \(j\), assume just (20). Let \(\eta_j\) be any compatible choice of determinant generator and write \(\varepsilon_j=c_j\eta_j\). Then every character component of \(c_j\) is a 3-adic unit. There is exactly one remaining residue test for the integral order:
\[
          R_j\varepsilon_j=\mathcal D_j
            \quad\Longleftrightarrow\quad
          \sum_{\chi\in\widehat G_j}\chi(c_j)\in q_j\mathbf Z_3.        \tag{21}
\]
The test includes phases. Componentwise valuations do not determine it.

### Proof

First the row calculation in [the norm example](norms.md) applies verbatim to the scalar coefficient at \(n=1\). Use 3-units rather than unrestricted degree one when \(n=1\). There is no torsion at three, and the odd Iwasawa \(H^2\) was computed from precisely these 3-integers. For the cyclic coordinate \(Z\) the row is \((3,Z,0,0)\). It follows that
\[
 A_i\simeq I_i\oplus R_i^2,\quad I_i=(3,N_i),\quad
 N_i=\sum_{g\in G_i}g,\qquad
             \mathcal B_i=I_i,\quad\mathcal D_i=3R_i
\]
in the compatible rational coordinate. Also the 3-part of the \(S\)-class number of \(L_i\) is three for every \(i\), by (15) and Kummer theory.

One can also identify the determinant lattice directly in the compactly supported formulation. Apply [Bullach–Daoud, Theorems 3.8, 3.16(b) and Lemma 3.19](https://arxiv.org/abs/2007.07454) with ground and initial field both \(L\), coefficient \(\mathbf Z_3(1)\) and no modifying places. The residual sign gives torsion-free units, the archimedean rank is three and the Iwasawa \(H^2\) is finite. There is no completely split finite place in the cyclotomic tower. The double dual of the Fitting ideal \((3,Z)\) is the unit ideal. Their pairing gives equality of the basic and full norm-coherent modules. Their determinant image is therefore the universal norm lattice. Our explicit projections on \(I_i\) compute it as \(3R_i\). This verifies that the arithmetic coordinate agrees with the determinant basis test in that formulation.

The elements \(\varepsilon_j\) project to \(\varepsilon_i\). On places, norm of units sums the logarithmic coordinates above each lower place. The chosen archimedean bases and \(w_0\) project accordingly. The analytic coefficient projects by Artin formalism with the same Euler set. Since \(N_j\) projects to \(3^{j-i}N_i\), the projection of \(I_j\) is exactly \(3R_i\) whenever \(j>i\). Thus (20) puts each lower element in its determinant lattice. At level zero the analytic \(S\)-class number formula gives index exactly three in \(\det A_0\), as the roots of unity have order prime to three. This is already a generator of \(\mathcal D_0\). In a finite cyclic 3-group ring over \(\mathbf Z_3\), an element is a unit precisely when its augmentation is a unit. Applying this to the lower determinant coordinates proves the basis assertions. The same augmentation argument works in the inverse limit.

In the compatible coordinates use \(\eta_j=3\), which fixes \(c_j\) up to a group-ring unit. Under (20) one has
\[
                 c_j\in R_j+\tfrac13\mathbf Z_3 N_j .
\]
All nontrivial components are integral since they kill \(N_j\), and the trivial component is a unit by projection to level zero. To see that the others are units, restrict determinants to \(\mathbf Z_3\). The lattice \(I_j\subset R_j\) has index \(3^{q_j-1}\), since its image modulo three is the line spanned by \(N_j\). The rational generator 3 of the determinant lattice has ordinary product determinant \(3^{q_j}\) in the group basis. Thus its ordinary determinant has index three relative to the determinant of \(A_j\). These statements use the product over rational character components of the determinant coordinate, equivalently the determinant of restriction of scalars. To check the normalization, take the group basis on each free copy of the rational group algebra, and the same basis for the three place coordinates. A change of rational module basis multiplies the ordinary determinant by the product of its character determinants.

The product of the analytic leading coefficients is the leading coefficient of \(\zeta_{L_j,S}\) by Artin formalism. The ordinary regulator in the indicated place basis is the \(S\)-unit regulator, up to sign, by deleting the unique \(w_0\)-coordinate. Hence the \(S\)-class number formula gives index valuation one for the product determinant of \(\varepsilon_j\) relative to \(A_j\), since the \(S\)-class number has 3-part three and there is no 3-primary root of unity. Consequently \(\prod_\chi\chi(c_j)\) is a 3-adic unit. All its factors are integral, so they are units separately.

Finally all coefficients of \(c_j\) have the same fractional part modulo \(\mathbf Z_3\) by its displayed description. The identity coefficient is \(q_j^{-1}\sum_\chi\chi(c_j)\). Its integrality is therefore equivalent to \(c_j\in R_j\), and its augmentation is already a unit. This proves (21). For example \(1+N_j/3\) has unit components and passes the bidual condition but fails (21). This last element is a lattice witness only. No equality with the analytic tuple is asserted.

## Higher odd twists

For any compatible family of *absolutely normalized* rational leading elements on the odd higher-twist regulator lines of this same tower, the identical projection argument works provided the base element generates the base arithmetic determinant lattice. More precisely, use the exterior rank three over \(L\) or rank two in the trace-zero summand, and test compatibility for the rational corestriction maps of [Theorem D](norms.md). A single inclusion at \(j\) then gives the basis property at each \(i<j\). The required base condition is index three in the full degree-one exterior line. At \(n\ge3\) the degree-two calculation proves the target index. It does not calculate the index of a complex \(L\)-value after period and regulator comparison. That missing absolute identification is the central arithmetic gap.

The mixed-signature calculation here uses one-step projection and the explicit finite module. Compare [Bullach–Daoud, Theorem 4.9](https://arxiv.org/abs/2007.07454), which assumes a totally real field, all-layer Rubin–Stark integrality and Greenberg's conjecture to deduce main-conjecture and Tamagawa statements in its setting. We do not claim a proof of (20).
