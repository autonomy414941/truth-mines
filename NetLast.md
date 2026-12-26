# A net and a single Kunneth component detect the last Lefschetz inverse

## 1. Statement

Let \(X^n\) be smooth projective connected over an algebraically closed field k, \(n\ge2\), with very ample L. Cohomology is geometric rational etale cohomology for an invertible prime, and twists are implicit. Use rational algebraic correspondences. Assume that the complementary inverses for L are algebraic through degree \(n-2\). This is automatic in dimensions two and three. Put
\[
          A=X^2,\qquad D=2n,\qquad T=N(L_1+L_2),\qquad N\ge1 .
\]
Choose any net of divisors of class T whose base \(Z\) is a smooth complete intersection of dimension \(D-3\) with smooth successive cuts, and whose geometric generic member \(Y^{D-1}\) is smooth. For example one can take a general net for any such N, by the ordinary smooth Bertini theorem. Let \(j:Y\hookrightarrow A\) denote the inclusion after scalar extension to the algebraic closure of the two-parameter function field. Write \(\pi_a\) for the projector on ordinary degree a, zero elsewhere.

**Theorem.** The following are equivalent.

1. All the Lefschetz inverses on X for L are algebraic.
2. \(\pi_{D-2}(Y)\) is algebraic.
3. All the Kunneth projectors on Y are algebraic.

Thus for a threefold the single projector to degree four on a fivefold suffices, with only two independent parameters. There is no need to pass to a high multiple, impose an assumption on the first Betti number or use a monodromy theorem. The proof of the reverse implication is a commutator calculation on the two-point incidence. It needs the indicated single degree, since the even projector fixes both adjacent even degrees and its commutator with cup product would vanish.

The following consequence uses only the companion theorem on cutting by small linear systems in addition. Given \(2\le i<n\), assume the complementary inverses for X strictly below i. Cut down to a geometric generic \((i+1)\)-fold W in \(n-i-1\) parameters by Theorem A of *Lefschetz inverses on generic cuts with one parameter per equation*. Omit this step for \(i=n-1\). It preserves the assertion through degree i in both directions. The theorem above on W tests \(B_i(X)\) by the single degree \(2i\) projector on a smooth \((2i+1)\)-fold, using a total of \(n-i+1\) independent parameters.

For comparison, the full-system approach to the standard sign conjecture on high hypersurfaces of a square is due to Hanyong Wang, *The standard sign conjecture and Lefschetz inverses on the square*, DOI 10.5281/zenodo.25234082. The one-degree net criterion below treats the last missing degree and needs just a plane of divisors. Its smaller system changes the argument, since over the locus of proportional evaluations there need not be an ambient Chow lift. The usual background on the standard conjectures is as in Kleiman (1994).

## 2. A commutator eliminates the proportional evaluations

Use \(U=j^*,\ V=j_*,\ l=j^*T\) for the two maps and the multiplication operator on Y. Then
\[
                    VU=T,\qquad lU=UT,\qquad Vl=TV.
\]
Here and below the rightmost operation is applied first. A correspondence on A of codimension \(D-1\) has shift \(-2\).

**Lemma.** Let \(\Pi\) be a degree-preserving algebraic correspondence on Y whose cohomological action is invariant over the parameter field. There is a rational algebraic correspondence b of shift \(-2\) on A over k such that in cohomology
\[
                        [l,\Pi]=U[T,b]V+\mathcal E,                      \tag{1}
\]
where \(\mathcal E\) is a sum of correspondences supported on \(Z\times Y\) or \(Y\times Z\). The same conclusion applies in particular to any algebraic degree projector.

**Proof.** Spread a rational representative after normalized field trace. More precisely take a finite extension of definition, push down and divide by the extension degree, then take closure on the two-point incidence over the parameter plane. Invariance preserves the cohomological action under trace, and purely inseparable multiplicities enter by the degree formula. Since the incidence is smooth over the open of smooth members, this gives a cycle of codimension \(D-1\) there.

On \(A-Z\) the chosen three sections define a morphism \(\phi:A-Z\to\mathbf P^2\), with T the pullback of the hyperplane class. For ordered pairs off the base with \(\phi(x)\ne\phi(y)\), the parameter plane contains exactly one point whose member goes through both points. More precisely the two-point incidence is isomorphic over this open to that open by the line through the two images in the target plane. The assertion holds scheme-theoretically by the rank-two condition on the evaluation matrix. Thus the cycle there is pulled back from a cycle on an open in \(A^2\), and we may take a closure b of this cycle on \(A^2\). Pullback to \(Y^2\) gives the ambient action \(U b V\), and localization shows that the difference has a representative supported on pairs meeting the base or having equal images under \(\phi\). For clarity, on the independent-pair open the incidence is an open immersion to \(A^2\), so ordinary Chow pullback is its restriction there. On passage to the generic fiber this agrees with the restriction of the ambient pullback to the product of the two generic hypersurfaces. This justifies using a closure b even if the cycle meets the excluded locus improperly.

On \((Y-Z)^2\), the two hyperplane line bundles on the remaining support are isomorphic since they come from the same target under equal maps. Multiplication by the difference of their first Chern classes annihilates these cycles by the projection formula. That multiplication is precisely the commutator with l. Another localization leaves only the two base supports, proving (1). This argument includes the diagonal and does not even require that the proportional-pair locus be irreducible. \(\square\)

## 3. Two algebraic preparations

First, the single projector in the theorem implies algebraicity of the parity projectors on X and A. In fact let \(a:Y\to X\) be the first projection and for each even \(0\le j'\le 2n-2\) consider
\[
      a_* L_2^{j'/2}\ \pi_{D-2}(Y)\ L_2^{n-1-j'/2} a^* .
\]
The input must have degree \(j'\), and by the projection formula this gives
\[
                   \left(N\int_X L^n\right)\pi_{j'}(X).
\]
The top projector is given by a point and the fundamental class. The cohomological conclusion on the constant X descends to k by spreading the finite data of each cycle on the constant product, taking a connected smooth parameter open and specializing to a k-point. Consequently even and odd projections on X, and by exterior products on A, are algebraic. For any numerically zero degree-preserving algebraic endomorphism on A, ordinary traces of all its positive powers on each parity therefore vanish by using the parity projectors in the categorical trace. It is nilpotent by Newton identities.

Second, we construct a special self-transpose projector R on X using only the lower inverses assumed in the theorem. Let Q remove the entire Lefschetz strings starting in degrees through \(n-2\). To construct it, at each bottom degree j compress the given inverse between the two remaining endpoints by the current remainder projector. The shift leaves only this primitive bottom and top. With this compressed inverse \(v_j\), the projectors to subtract are
\[
                  L^c v_j L^{n-j-c},\qquad 0\le c\le n-j.
\]
They select the indicated string levels by the hard Lefschetz decomposition. The whole string is self-dual under Poincare pairing and its projector commutes with L. Thus Q is self-transpose and supported in degrees \(n-1,n,n+1\). On it L maps the two extreme levels isomorphically to one another and is otherwise zero. Write \(f=LQ\), with \(f^t=f\).

In the rational algebra of numerical correspondences in all shifts take an inner inverse g with \(f g f=f\) numerically. This exists by numerical semisimplicity (Jannsen, 1992), for example by treating f as a single morphism between twists. Take g homogeneous of shift \(-2\), compress by Q and average with its transpose. These operations preserve the identity. Replace g by \(g f g\) to have also \(g f g=g\) numerically. Lift to a rational symmetric g compressed by Q. Its cohomology is supported only from the remaining top to the remaining bottom.

In the product \(x*y=x f y\), the idempotence error \(g*g-g\) acts after right multiplication by f as a numerically zero endomorphism supported in a single degree. It is nilpotent there by its ordinary power traces. Since \(x\mapsto x f\) is faithful on these compressed endpoint maps, the error is nilpotent in the product \(*\). Iterating \(x\mapsto3x*x-2x*x*x\) thus gives a symmetric e with \(e f e=e\) in cohomology. Indeed the idempotence error squares up to a polynomial factor at each step. This keeps \(f e f=f\) numerically.

Now set
\[
                       R=Q-e f-f e.
\]
The two subtracted projectors have disjoint degree supports and transpose to each other. The remaining R is a self-transpose idempotent commuting with L. Moreover
\[
                  L^2 R=0,\qquad L R=f-f e f\equiv_{\rm num}0.           \tag{2}
\]
Let \(\delta\) be the remaining bottom dimension. L identifies this bottom with the remaining top. If \(\delta=0\) the inverse in degree \(n-1\) is algebraic. Indeed e then gives the inverse on the two extreme levels of Q, and the already removed levels have the inverse by the matrix units of their strings.

## 4. The two-end trace

Let \(P=R\boxtimes R\) on A. It is a self-transpose algebraic projector commuting with T. Its degree range is \(D-2,\ldots,D+2\). By (2),
\[
                       T^3P=0,\qquad TP\equiv_{\rm num}0.
\]
Here exterior products preserve numerical vanishing by the projection formula. On P the two extreme degrees have dimension \(\delta^2\), and \(T^2\) takes the bottom to the top by \(2N^2 L\otimes L\), an isomorphism. The factor 2 is harmless also in characteristic two with our coefficients.

The restriction of the P-space to Z is zero. In fact its Gysin back to A is \(T^3 P=0\) and Gysin from Z is injective in all degrees strictly above \(\dim Z=D-3\), by dual weak Lefschetz. Since P is self-transpose it also kills the Gysin image from Z. Hence
\[
                              PV\mathcal E UP=0.
\]
For the support on the first factor this follows by restriction to Z, and on the second by Gysin out of Z. These assertions use the ordinary projection formula for cycles on a smooth product with the smooth center.

Apply \(PV\) on the left and \(UP\) on the right of (1), with \(\Pi=\pi_{D-2}(Y)\). On the P-bottom the left hand side is \(T^2\), since \(\Pi\) fixes its restriction and kills the image after one multiplication by l. Writing \(B=P b P\), the right hand side gives exactly
\[
                      T^2=T^2 B T-T B T^2
                 \qquad\text{from the P-bottom to the P-top}.          \tag{3}
\]
Both \(BT\) and \(TB\) are numerically zero by \(TP\equiv_{\rm num}0\). They are nilpotent by Section 3. They preserve degrees and the P-space. After identifying the ends by \(T^2\), the right side of (3) is the difference between the restriction of \(BT\) to the bottom and the conjugate of the restriction of \(TB\) to the top. It has trace zero. The left side has trace \(\delta^2\). Thus \(\delta=0\), giving the last inverse.

Finally B on X gives B on the product, by taking the sum of the two algebraic lowerings for the sum polarization and rescaling. For a smooth section, below its middle the primitive inverse tensors restrict by weak Lefschetz and equality of the pairings, giving the inverses on the section. In detail the ambient primitive endpoints are selected by the string projectors as in Section 3. Restriction identifies the primitive spaces below the middle by orthogonality to the preceding L-images for the complementary pairings. Restricting the inverse tensor on both factors then supplies the primitive endpoint inverse, and restoring levels gives the required maps. Subtracting the full strings gives the last primitive middle projector. Thus the section has all degree projectors. This proves the remaining implications and the theorem.
