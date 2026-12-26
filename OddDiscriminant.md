# The intermediate Jacobian form need not be principal in odd characteristic

*Proposed counterexamples. All cycle groups in the integral parts of the argument have integral coefficients. In particular, an isogeny of abelian varieties will not be identified with an isomorphism.*

## 1. Statement

Let k be an algebraically closed field of characteristic \(p>2\). For a smooth connected projective threefold X write
\[
                  \phi:A^2(X)\longrightarrow A(k),\qquad A=\mathrm{Ab}^2_X
\]
for the universal regular homomorphism on codimension-two cycles algebraically equivalent to zero, modulo rational equivalence. Suppose \(\mathrm{CH}_0(X)_{\mathbf Q}\) is universally supported on a point. This means that after every field extension the degree on zero-cycles modulo rational equivalence is an isomorphism with rational coefficients. For \(\ell\ne p\) let
\[
             \iota_\ell:T_\ell A\xrightarrow{\ \sim\ }
                 H^3_{\rm et}(X,\mathbf Z_\ell(2))/\mathrm{tors}
\]
be the isomorphism of Benoist–Wittenberg [BW, (2.4)], by the inverse regular homomorphism and the second Bloch map on Tate modules. Their Property 2.4 asks for a principal polarization class \(\theta\) on A such that
\[
       c_{1,\ell}(\theta)(a,b)
               =-\int_X\iota_\ell(a)\smile\iota_\ell(b)
                         \quad\text{for every }\ell\ne p.                  \tag{1}
\]
Here \(H^2(A,\mathbf Z_\ell(1))=\bigwedge^2 (T_\ell A)^\vee(1)\). At most one rational Néron–Severi class can satisfy even one of these identities. Benoist and Wittenberg prove this property in characteristic zero [BW, Proposition 2.5] and explicitly ask about positive characteristic after that proposition.

**Theorem.** For every supersingular elliptic curve B over k and every smooth double cover \(H\to\mathbf P^1\) of genus \(g\ge1\) with ordinary Jacobian J, the smooth resolution X of the even sign quotient of \(B\times B\times H\) constructed below has universally trivial \(\mathrm{CH}_0\) with **rational** coefficients. Its algebraic representative A is ordinary of dimension \(4g\). There is an integral ample class \(\theta\) satisfying (1). Its polarization has degree
\[
                                   p^{4g}.
\]
The kernel has nontrivial geometric points of order p. In particular there is no principal polarization satisfying (1), nor even a purely inseparable polarization satisfying (1).

Already an ordinary elliptic curve H suffices in every odd characteristic. The theorem concerns the specified form. It makes no claim that the underlying abelian variety does not admit some other principal polarization.

The issue is integral at p. The rational intersection form in the example has the expected sign. No open case of a standard conjecture, Tate conjecture or positivity theorem is used in the proof. In particular this example gives no counterexample to rational numerical or homological standard conjectures.

### The obstruction

Four explicit families give an isogeny \(u:J^4\to A\). Its pullback of (1) involves the integral trace pairing on the endomorphism ring of B, of discriminant \(p^2\). An inseparable factor in u could remove the obstruction. The main step below proves that **the degree of u is prime to p**. The argument has two separate parts.

* On geometric points, logarithmic de Rham–Witt cohomology detects products of the four mixed divisors with ordinary p-torsion.
* For entire algebraic families, integrality in ordinary slope summands gives divisibility of certain maps on the full p-torsion group schemes. The regularity condition in the definition of the algebraic representative then excludes even a connected p-kernel.

The proof distinguishes \(\mathbf F_p\)-linear independence from k-linear independence in de Rham cohomology. The latter would be false.

## 2. Geometry of the quotient

Write \(W=B^2\times H\). On the two elliptic factors take the inversion involutions and on H take the covering involution \(\iota\). Let G be the group of four elements reversing an even number of factors. Resolve the quotient in two stages.

First blow up \(B^2\) at its sixteen points of order dividing two and divide by simultaneous inversion. The resulting surface S is the smooth Kummer surface. The involution \((-1,1)\) on the original product descends to an involution \(\tau\) of S. Its fixed locus consists of the eight disjoint smooth rational curves coming from the two sets of coordinate elliptic curves over the two-torsion points. Indeed, before taking the quotient and off the exceptional locus the fixed-point condition is membership in one of those curves. Near a point of the blowup over a two-torsion pair, use odd local parameters x,y and the chart \(x,t=y/x\). On the quotient the coordinates are \(x^2,t\) with action \(t\mapsto -t\). The other chart supplies the other direction. The two directions on each exceptional line are distinct.

Now blow up \(S\times H\) along \(\operatorname{Fix}(\tau)\times\operatorname{Fix}(\iota)\) and divide by the lifted \((\tau,\iota)\). The centers are disjoint rational curves. The action is multiplication by \(-1\) in the two normal coordinates before the blowup. The same local computation as in the surface case, with an extra fixed coordinate, shows that the quotient X is smooth. Both quotient maps are finite of degree two, and X is projective.

Denote by \(a:W\rightsquigarrow X\) the integral correspondence given in order by pullback under the first blowup times H, pushforward under the first quotient times H, pullback under the second blowup and pushforward under the second quotient. With transpose denoted by a superscript t,
\[
                     {}^t a\, a=\sum_{s\in G}\Gamma_s.                  \tag{2}
\]
Indeed each quotient satisfies \(q^*q_*=1+\sigma\) by its fiber product as a cycle and each blowup satisfies \(b_*b^*=1\). The lifts used in the first step are equivariant for the second involution, so the equalities compose. These are identities of correspondences, including on Chow groups. For example the quotient fiber product is pure in its top-dimensional part with the two generic graphs each of multiplicity one, and \(q_*q^*=2\). One may use finite flatness here by smoothness of the quotient and source.

Here and below a Betti number or a rational cohomology decomposition without further qualification uses an invertible prime. The two blowup formulas and the invariant projectors give
\[
 \begin{split}
 b_1(X)&=0,\\
 H^3(X)&\simeq H^1(B)\otimes H^1(B)\otimes H^1(H),\\
 b_3(X)&=8g.                                                          \tag{3}
 \end{split}
\]
In detail \(H^1(S)=H^3(S)=0\), and the negative space of \(\tau\) on \(H^2(S)\) is the cross term \(H^1(B)\otimes H^1(B)\). The old coordinate classes and all exceptional classes are fixed. The last blowup contributes no \(H^3\), and \(\iota\) acts by \(-1\) on \(H^1(H)\). The isomorphism in (3) is induced from the indicated summand by a, with inverse \({}^ta/4\).

For completeness, S has universally trivial rational zero-cycles. One can use unirationality of the supersingular Kummer surface, or the following motivic argument. Its second cohomology is spanned by divisors, since the two coordinate classes, four mixed classes described in Section 3 and sixteen exceptional classes give the full space with invertible intersection matrix. Its rational Chow motive is finite-dimensional in the sense of Kimura, being a direct summand of the motive of the blown-up product of two curves. Subtract from the diagonal the two point projectors (using a fixed point of S) and the divisor projector given by the inverse intersection matrix. They are mutually orthogonal Chow projectors, and the remaining idempotent is homologically zero. Kimura nilpotence makes that idempotent zero. Thus S has a sum of Tate motives, which implies the assertion after every field extension.

Consequently projection gives an isomorphism
\(\mathrm{CH}_0(S\times H)_{\mathbf Q}\simeq\mathrm{CH}_0(H)_{\mathbf Q}\)
universally. The second blowup leaves it unchanged. On the right the invariants of the involution are the pullbacks from \(\mathbf P^1\), by the two quotient identities. Hence X has the required zero-cycles, also over arbitrary extensions. This proof uses only the well-known theorems on finite-dimensionality for curves, closure under taking sums, summands and products, and nilpotence [Ki].

## 3. The integral lattice of mixed divisors

Choose a \(\mathbf Z\)-basis \(\alpha_1,\ldots,\alpha_4\) of \(\operatorname{End}(B)\). On \(B^2\) take
\[
       D_i=\Gamma_{\alpha_i}-B\times0-\deg(\alpha_i)\,0\times B
\]
in divisor classes, normalized if necessary by subtracting the restrictions to the two axes. Equivalently use just the mixed part of the graph, trivialized on both axes. The possible change in the displayed representatives lies in \(\operatorname{Pic}^0\) from the axes. The mixed divisors change sign under each individual inversion, by the homomorphism interpretation of normalized divisors. Write \(G_0=(D_iD_j)_{ij}\). Then
\[
       (G_0)_{ij}=\deg(\alpha_i-\alpha_j)-\deg(\alpha_i)-\deg(\alpha_j),
       \qquad -G_0>0,\qquad \det(G_0)=p^2.                            \tag{4}
\]
The formula follows by intersecting the graphs, using the self-intersection zero when they coincide. By the classical endomorphism theorem of Deuring the ring is a maximal order in the definite quaternion algebra of discriminant p and degree is reduced norm. Thus \(-G_0\) is the reduced trace pairing with conjugation. The determinant in absolute value of the trace pairing on a maximal order is the square of the reduced discriminant. Conjugation preserves the integral order. This proves (4).

Let \(R=W(k)\) be the Witt ring, let F denote crystalline Frobenius and put
\[
                 M=H^1_{\rm cris}(B/R)\otimes_R H^1_{\rm cris}(B/R).
\]
This crystal is isoclinic of slope one. Two integral facts will be important:
\[
 \begin{array}{ll}
 \text{(a)}& \overline{c_1(D_1)},\ldots,\overline{c_1(D_4)}
                  \text{ in }M/pM\text{ are independent over }\mathbf F_p,\\
 \text{(b)}& M^{F=p}=\bigoplus_i\mathbf Z_p c_1(D_i).
 \end{array}                                                          \tag{5}
\]
For (a), acting on \(H^1\) by the transposes of the graphs gives the pullbacks by the endomorphisms and the axes act as zero. If an integral combination has class divisible by p, that endomorphism acts by zero on \(H^1_{\rm cris}(B/R)/p\). This is the contravariant Dieudonné module of \(B[p]\) with the induced endomorphism. Faithfulness of Dieudonné theory over the perfect field implies that the morphism kills the whole group scheme \(B[p]\). It therefore factors through \([p]:B\to B\), so all four coefficients are divisible by p. This proves (a). We use here the standard functorial identification of the first crystalline cohomology of an abelian variety with the contravariant module of its p-divisible group.

For (b), the four classes give a basis over \(R[1/p]\) by (4). Each has Frobenius p times itself. The coefficients of an \(F=p\) vector in that basis are fixed by Witt Frobenius and hence belong to \(\mathbf Q_p\). A negative valuation would contradict (a) after clearing the minimum valuation.

For instance, for \(p=3\) take \(B:y^2=x^3-x\), \(I(x,y)=(-x,\sqrt{-1}\,y)\) and the degree-three Frobenius \(\Pi\) from its prime-field model. For computations at 3 one may use \(1,I,\Pi,I\Pi\), with trace matrix \(\mathrm{diag}(2,2,6,6)\), a basis locally at 3. Indeed \(\Pi^2=-3\), \(I^2=-1\), \(\Pi I=-I\Pi\), and the index computed from (4) is four. These four elements need not be a global integral basis.

## 4. Four families on X

Let \(U_i\in\mathrm{CH}^2(H\times X)\) be the correspondence taking a divisor on H first to its exterior product with \(D_i\) and then applying a. Define
\[
 \begin{split}
 P=J^4,\qquad w:P(k)&\longrightarrow A^2(X),&
      (x_i)&\longmapsto\sum_i U_{i*} x_i,\\
 \psi:A^2(X)&\longrightarrow P(k),&
      z&\longmapsto({}^tU_{i*} z)_i .
 \end{split}
\]
Here \(\mathrm{Pic}^0(H)(k)\) is used as degree-zero divisor classes. The family w is induced by cycles, using the Poincaré bundle on \(J\times H\) with a base point chosen on H. The map \(\psi\) is regular by the Picard functor. By (2)
\[
                          \psi w=4G_0=:M_0                             \tag{6}
\]
on \(P(k)\) and the same matrix acts on the four first cohomology groups by the corresponding composites. Indeed \(D_i\times x_i\) is invariant under G, and the last contraction is intersection with \(D_j\). Thus w has finite kernel on points.

The map w is surjective. One can deduce this from [BW, Proposition 2.3] and (3), (6), since \(\phi w\) is then an isogeny and \(\phi\) is bijective on points. We include a separate Chow argument to avoid relying on any p-primary result about \(\phi\). The rational motive of X is finite-dimensional by the same blowup and quotient argument as for S. The even cohomology of X is spanned by algebraic classes, from the description of S, the product with H and the blowups along rational curves, followed by the finite quotient. Let L be the sum of exterior products of complementary even classes giving the cohomological identity on even degrees, using dual rational cycle bases. Such bases exist by perfect duality and spanning. Write U for the row of the four families. The correspondence
\[
                    D=\Delta_X-L-U M_0^{-1}{}^tU
\]
is zero in cohomology **on odd degrees** by (3), (6). To ensure vanishing on even degrees too, insert the degree-one Chow projector of H on both sides of \(M_0^{-1}\) in this formula, separately in each copy. This does not change its action on degree-zero divisors or on \(H^1\). The resulting D is homologically zero. By Kimura nilpotence a power of D vanishes as a rational Chow correspondence. Each exterior product in L acts by zero on \(A^2(X)\), and the other term factors through w. After expanding the nilpotence identity, clearing denominators and killing the torsion in that one identity of integral correspondences, a nonzero integer multiple of \(A^2(X)\) is contained in \(w(P(k))\). Since algebraically trivial cycles form a divisible group over k (use families over curves), this proves surjectivity.

### 4.1. Detection on p-torsion points

We claim
\[
                            \ker(w)\cap P(k)[p]=0.                     \tag{7}
\]
Applying \({}^t a\) and (2), it suffices to detect \(\sum_i D_i\times x_i\) on W for \(x_i\in J(k)[p]\), since 4 is a unit at p.

We give details of the cohomology used for detection. Write
\[
 H^j_{\log}(T,\mathbf Z_p(r))
       =\varprojlim_n H^{j-r}_{\rm et}(T,W_n\Omega^r_{T,\log}).
\]
There is a map to \(H^j_{\rm cris}(T/R)\) given by the inclusions of logarithmic forms, as closed forms in degree r, into the de Rham–Witt complexes and crystalline comparison. On the smooth projective varieties used here the finite-level hypercohomology systems satisfy Mittag–Leffler by finite length. This map respects products and Chern classes, and in level one sends a logarithmic differential to its de Rham class. We need no assertion of integral equality between logarithmic cohomology and a Frobenius eigenspace. Torsion in the source may be discarded since the crystalline groups on our products of curves are free.

Use the p-adic Bloch map of Gros–Suwa on Tate modules
\[
       T_p\mathrm{CH}^r(T)\longrightarrow
                         H^{2r-1}_{\log}(T,\mathbf Z_p(r))/\mathrm{tors}.
\]
For \(r=1\) this is Kummer, and it commutes with the exterior product by a divisor class. These are [GS, III, Propositions 2.9 and 3.1, Corollary 3.2], also [ACMV1, Propositions A.23, A.25]. For the exterior product one simply pulls back from H and multiplies by the first Chern class of the divisor on \(B^2\).

Lift the points \(x_i\) to compatible sequences \(\widetilde x_i\in T_p J(k)\) of p-power torsion. If \(\sum_i D_i\times x_i=0\), the sequence \(\sum_i D_i\times\widetilde x_i\) in \(T_p\mathrm{CH}^2(W)\) is divisible by p. Indeed, a sequence with first component zero can be shifted one place to the left to divide it by p. Therefore
\[
                \sum_i c_1(D_i)\otimes b(\widetilde x_i)
                            \in p H^3_{\rm cris}(W/R),                 \tag{8}
\]
where b denotes Kummer followed by the map to crystalline cohomology. This only uses a homomorphism out of the Chow group. Injectivity of the p-adic Bloch map is unnecessary.

The reductions of \(b(\widetilde x_i)\) in \(H^1_{\rm dR}(H/k)\) are the logarithmic forms of the points \(x_i\), with a common possible sign from the Kummer convention. Explicitly, if \(\operatorname{div}(f)=pD\) and D represents x, then \(df/f\) is regular and determines x. Its vanishing implies \(f\in k(H)^p\), hence D is principal. These differentials embed \(J(k)[p]\) over \(\mathbf F_p\), and the images of an \(\mathbf F_p\)-basis are independent even over k. To see this, they are fixed by the Cartier operator. Apply Cartier to a shortest k-linear dependence normalized to have one coefficient 1 and subtract. All coefficients must be fixed by inverse Frobenius, contradicting independence over \(\mathbf F_p\). Also global regular one-forms inject into de Rham cohomology on H.

Expand the \(x_i\) in that basis. Reducing (8) modulo p and using integral Künneth for the product of curves, the coefficient of each basis differential is an \(\mathbf F_p\)-linear relation in (5)(a). All the coefficients vanish, giving (7). This reasoning does not promote the four divisor classes to a k-independent set.

## 5. The full group scheme at p

For any smooth connected projective curve C and \(\Gamma\in\mathrm{CH}^2(C\times X)\), let
\[
             q_\Gamma=\psi\Gamma_*:J(C)\longrightarrow P
\]
be the map induced by the four divisor correspondences \({}^t U_i\Gamma\). We prove the stronger divisibility assertion
\[
              M_0^{-1}q_\Gamma
                   \in\operatorname{Hom}(J(C),P)\otimes\mathbf Z_{(p)}. \tag{9}
\]
It is important here to use arbitrary C, including curves with nonordinary Jacobian.

Use the integral crystalline class of \({}^t a\Gamma\) on \(C\times B^2\times H\), and take its component
\[
                    z\in H^1_{\rm cris}(C/R)\otimes M
                                           \otimes H^1_{\rm cris}(H/R).
\]
The tensor is integral and \(Fz=p^2z\). By Künneth, contraction with the \(D_i\) gives the mixed crystalline classes of the four divisor correspondences above. It suffices that these equalities hold after inverting p, as all the groups concerned here are torsion-free.

Over the algebraically closed field the p-divisible group of a Jacobian splits into its étale, multiplicative and local-local parts. Indeed one can split off the reduced part over a perfect field and then apply the same argument to the dual of the connected part. Consequently \(H^1_{\rm cris}(C/R)\) splits **integrally** into summands \(C_0,C_1,C_*\) for the slopes \(0,1,(0,1)\), with bases of the first two on which F acts on the basis vectors by 1 and p. The analogous splitting for H consists only of \(H_0,H_1\), by ordinariness. We use the usual identification for the first cohomology of a curve via its Jacobian.

Since M has slope one, only \(C_0\otimes M\otimes H_1\) and \(C_1\otimes M\otimes H_0\) can contribute to z. This can first be checked in isocrystals and then integrally by the direct sums. Expand in the indicated bases of the outer two factors. Every intervening coefficient belongs to \(M^{F=p}\), so (5)(b) gives
\[
                       z=\sum_{i=1}^4 c_1(D_i)\otimes z_i,\qquad
                   z_i\in H^1_{\rm cris}(C/R)\otimes H^1_{\rm cris}(H/R),
                                                                         \tag{10}
\]
with the factors reordered. Thus the four mixed divisor tensors of \(q_\Gamma\) are \(G_0(z_i)_i\). Application of \(M_0^{-1}\) leaves \((z_i/4)_i\), integral over R.

We spell out why this proves (9). For a divisor on \(C\times H\), the mixed tensor gives the map on first cohomology by contraction with the perfect integral pairing on the curve. These are the maps of the Jacobians, up to the integral principal dualities and taking the transpose. For example the normalized divisor is obtained from the Poincaré bundle by its classifying map \(C\to J(H)\), which factors through \(J(C)\). Equivalently its transpose acts on \(H^1(H)\) by pullback via the induced homomorphism, using the Abel maps to identify first cohomology. Hence an integral multiple of a rational homomorphism whose tensor is divisible by \(p^e\) acts by a map divisible by \(p^e\) on the first crystalline modules. Modulo \(p^e\) this says the corresponding map on the finite group schemes of \(p^e\)-torsion is zero, by Dieudonné faithfulness. Factoring through multiplication by \(p^e\) divides the homomorphism by \(p^e\). Applying this to the numerator after clearing denominators proves (9). This step would not follow by testing only the geometric p-adic Tate module.

More concretely let \(m\) be the prime-to-p part of \(|\det M_0|\). Since the original rational matrix has denominator dividing \(|\det M_0|\), (9) shows that \(m M_0^{-1}q_\Gamma\) is always an actual homomorphism.

## 6. Regularity and the degree of the isogeny

By (6), (7), m kills the kernel of w on points. By surjectivity we have a well-defined abstract group homomorphism
\[
                   s:A^2(X)\longrightarrow P(k),\quad s(w(x))=mx.
\]
Thus \(M_0s=m\psi\). For every curve family as in Section 5,
\[
                    s\Gamma_* = m M_0^{-1}q_\Gamma
                             \quad\text{on }J(C)(k).                    \tag{11}
\]
Indeed the right side is a morphism by (9), and the difference maps a divisible group into the finite kernel of \(M_0\). In particular s is regular on all such families, including after restriction to smooth open curves since cycles extend by closure to a smooth projective completion.

For clarity, we give the curve test that makes this a **regular homomorphism**. This also handles the possible inseparability in families of parameters.

**Lemma.** Let T be a smooth connected variety over an algebraically closed field of characteristic p, let \(v:P\to P'\) be an isogeny and \(f:T(k)\to P(k)\) a function. Suppose vf is induced by a morphism and for every smooth connected curve mapping to T the composite with f is induced by a morphism. Then f is induced by a morphism.

**Proof.** Form \(T'=T\times_{P'}P\) using vf. On its geometric k-points the difference of f pulled back from T and the second projection is in the finite group \(\ker v(k)\). It is constant on every connected component of \(T'\). Indeed it is constant along smooth curves, and points in a connected variety of finite type over k can be joined by chains of integral curves, which can be normalized. Here one can first work over affine opens in T, where \(T'\) is affine, and use the usual curve connectivity of an irreducible quasi-projective variety through any two closed points. Nilpotents do not affect this assertion.

Take the reduction Z of a component dominating T. Translation of the second projection by the corresponding constant gives a morphism \(h:Z\to P\) inducing f on all fibers. The finite surjection \(Z\to T\) has only one point over each closed point, since the first and second coordinates determine points of the fiber product. It is radicial. For instance its off-diagonal fiber product has no closed k-point and is empty. We can take a single dominating irreducible component, so Z is integral.

It remains to descend through this finite purely inseparable map. Locally on T, h lands in an affine open, since the map on underlying spaces is a homeomorphism. Each coordinate b of h has some \(p^e\)-th power in \(\mathcal O(T)\) on such an affine open, by pure inseparability of the function field extension and normality of T. If \(e>0\), the differential of that power as a function on T vanishes on all tangent vectors at all closed points. Indeed each such direction can be tested on a smooth curve using étale coordinates, and on that curve the function is a \(p^e\)-th power by the hypothesis about f. Hence the differential vanishes identically. The kernel of the differential on \(k(T)\) over k is \(k(T)^p\). Normality makes the root regular, and uniqueness identifies it with \(b^{p^{e-1}}\). Repeating descends b. Equations and gluing can be checked after pullback or on k-points. This proves the lemma.

Apply the lemma with \(v=M_0\) to the map obtained by taking differences from a base point in any smooth parameter family of cycles on X and applying s. Its composite with \(M_0\) is regular by \(m\psi\), and its restriction to a smooth curve is regular by (11), adding a constant as necessary. Hence s is regular.

By the defining property of \(\phi\) it induces a homomorphism \(\sigma:A\to P\). Let \(u=\phi w:P\to A\), a homomorphism of abelian varieties since w comes from a family. We have
\[
                                \sigma u=[m]_P.                         \tag{12}
\]
This is an identity of morphisms by equality on k-points of the smooth source. The map u is surjective by the surjectivity of w and \(\phi\). By (12) its scheme kernel is contained in \(P[m]\), of order prime to p. We have proved the crucial degree assertion and also ordinariness of A.

## 7. The polarization class

Let \(\lambda_J\) be the canonical principal polarization of J and use the product polarization to identify \(P\) with its dual. Let \(\eta\in\operatorname{NS}(P)\) be the class given by the symmetric matrix
\[
                                   -M_0=-4G_0 .
\]
Such matrices give integral classes, by pullbacks of \(\lambda_J\) under projections and addition of pairs of coordinates. The class is ample by positive definiteness in (4). For example diagonalize over the rationals and clear denominators to reduce by an isogeny to a product of positive multiples of \(\lambda_J\).

For every invertible prime the pullback along \(T_\ell u\) of the right side of (1) is \(c_{1,\ell}(\eta)\). Indeed by functoriality of the Bloch map, \(\iota_\ell T_\ell u_i\) on the i-th copy of J is exactly \(U_{i*}\) on \(H^1(H,\mathbf Z_\ell(1))\), under the usual Kummer identification. Contraction of the two families gives the cup product of H times \(4(G_0)_{ij}\) by (2). Here the divisor degrees are even. Under Kummer the ordinary curve cup product is the first Chern form of the theta divisor on J, with the positive sign. This last sign can also be checked by pulling the Poincaré bundle back by the Abel curve, when the mixed class is the normalized diagonal and the negative of half its self-product integrated over the curve is theta. Thus it is the minus sign in (1) that produces \(-4G_0\).

Define the rational class \(\theta\) by \(u^*\theta=\eta\). This exists since u is an isogeny, or directly by \(\theta=m^{-2}\sigma^*\eta\) from (12). It is ample and satisfies (1) rationally at every \(\ell\ne p\). It is p-integral by (12). At the other primes (1) is an integral alternating form by [BW, Proposition 2.3 and (2.4)] and the cup product. The image of \(\operatorname{NS}(A)\otimes\mathbf Z_\ell\) in \(H^2(A,\mathbf Z_\ell(1))\) is saturated by the Kummer sequence, with torsion-free cokernel \(T_\ell\operatorname{Br}(A)\). Thus \(\theta\) is integral everywhere and is an ample integral Néron–Severi class.

The right side of (1) is unimodular for \(\ell\ne p\) by Poincaré duality on the torsion-free quotients. Consequently the degree of the polarization of \(\theta\) is a power of p. On the other hand
\[
      (\deg u)^2\deg\phi_\theta=\deg\phi_\eta
                 =|\det(4G_0)|^{2g}=(4^4p^2)^{2g}.
\]
Use (12) to get \(\deg\phi_\theta=p^{4g}\). Moreover u and its dual are isomorphisms on p-divisible groups. The integral matrix \(-4G_0\) has determinant divisible by p. Acting on the étale p-torsion of \(J^4\) it has a nonzero kernel since J is ordinary of positive dimension. This proves the last claim of the theorem.

## 8. Scope and comparison

The degree failure is intrinsic to (1). Negating a symmetric homomorphism, or changing the choice of sign between a Poincaré bundle and the induced map to the dual, does not affect either its degree or the presence of geometric p-torsion in its kernel.

There is an apparent conflict with the purely inseparable conclusion of [ACMV2, Theorem 12.12(2)] if it is applied to the form in [BW, Property 2.4(i)]. A rational decomposition of the diagonal gives the hypothesis with coefficients \(\mathbf Z[1/N]\) for some N by clearing denominators. In the present example (1) determines the class uniquely and the degree and étale part calculated above rule out this purely inseparable conclusion, independently of the sign. There are specific integral issues in trying to deduce it from the geometric p-adic Tate module.

* At p the geometric torsion points used in \(T_p\) see only the étale part of a p-divisible group. The identity \(T_\ell\widehat A=(T_\ell A)^\vee(1)\) at invertible primes has no such general continuation with geometric \(T_p\) and \(T_p\mu_{p^\infty}\). The latter Tate module of geometric points is zero. Cartier duality of finite group schemes in [ACMV2, Appendix A.1] does not justify this passage.
* Divisibility of the induced linear map on geometric \(T_p\) need not give divisibility in the abelian group of homomorphisms, as needed for a p-part of the argument following (12.5) there. The identity of a supersingular elliptic curve already demonstrates this issue. In contrast, (9) used the full finite group schemes.

The proof here uses the usual invertible-prime statement of [BW], the ordinary Kummer and correspondence properties of the Bloch map, and Dieudonné theory. It does not assume the later p-integral conclusions just mentioned. The examples do not have an integral strict decomposition of the diagonal. Indeed if the decomposition could be taken after inverting an integer prime to p, the curve factorization [ACMV2, Theorem 4.2] and its transpose would give a p-integral inverse to the form, as explained below.

### A direct check of the boundary at p

Suppose for a threefold satisfying the zero-cycle assumption that the diagonal minus the two point projectors factors through smooth projective curves with coefficients in \(\mathbf Z_{(p)}\), as in that theorem. Let \(f:J_0\to A\) and \(b:A\to J_0\) be the induced maps in this localization, where \(J_0\) is a product of Jacobians. Write \(f',b'\) for the maps induced by the transposed correspondences in the reverse directions. Then \(fb=1_A\) and \(b'f'=1_A\). Let \(Q:A\to\widehat A\) be the rational polarization map of the class (1), if this class exists, and \(\lambda:J_0\to\widehat J_0\) the product principal polarization. By transposition for the cup pairings on rational Tate modules at an invertible prime,
\[
                  \lambda f'=-\widehat f Q,\qquad
                         Q b'=-\widehat b\lambda .
\]
These identities use the negative cup sign on A and the positive one on \(J_0\). They hold as rational morphisms by faithfulness. It follows that
\(Q=-\widehat b\lambda f'\) and \(Q^{-1}=-f\lambda^{-1}\widehat{b'}\)
are both p-integral. For the second formula, dualize the second identity to get \(\widehat{b'}Q=-\lambda b\). In the examples the calculated degree precludes this. This distinction leaves the prime-to-p decomposition results intact.

## References and inputs

* [BW] O. Benoist and O. Wittenberg, *The Clemens–Griffiths method over non-closed fields*, Algebraic Geometry 7 (2020), 696–721, especially Proposition 2.3, (2.4), Property 2.4 and the question after Proposition 2.5. arXiv:1903.08015.
* [ACMV1] J. Achter, S. Casalaina-Martin and C. Vial, *On the image of the second l-adic Bloch map*, arXiv:2007.07180v2, Appendix A.
* [ACMV2] The same authors, *Decomposition of the diagonal, intermediate Jacobians, and universal codimension-2 cycles in positive characteristic*, Astérisque 455 (2025).
* [GS] M. Gros and N. Suwa, *Application d'Abel–Jacobi p-adique et cycles algébriques*, Duke Math. J. 57 (1988), especially Part III.
* [Ki] S.-I. Kimura, *Chow groups are finite dimensional, in some sense*, Math. Ann. 331 (2005), 173–201.
* Standard background: Deuring's endomorphism theorem for supersingular elliptic curves, the discriminant formula for maximal quaternion orders, crystalline Dieudonné theory over a perfect field (Berthelot–Breen–Messing and the comparison with first crystalline cohomology for abelian schemes), and Illusie, *Complexe de de Rham–Witt et cohomologie cristalline*, Ann. Sci. ÉNS 12 (1979).
