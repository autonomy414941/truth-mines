# What the losses measure on higher K-groups

We give three applications of [the interpolation theorem](README.md), using \(S\) above 3 and infinity. In the first two \(r=1\), so the statements concern the actual odd \(K\)-groups modulo torsion and no exterior comparison is needed. For any number field \(E\) put
\[
                   V_n(E)=(K_{2n-1}(\mathcal O_E)\otimes\mathbf Z_3)/\mathrm{tors}.
\]
An integral family here is an element of the degree-one cohomology \(W\) in the statement. For \(r=1\) its determinant image is \(J\), so allowing the bidual as source gives exactly the same tuples.

## An explicit obstruction to lifting a primitive regulator twice

Take \(y=(1-\sqrt5)/2,\ t^2=3y,\ C=\mathbf Q(y,t)\) and let \(L\) be the splitting field over \(C\) of
\[
                         z^3-3z-2(y-1).
\]
The [field and unit calculation](../MixedDihedralETNC/README.md#1-fields-and-minimal-cohomology) gives \(H=\operatorname{Gal}(L/C)=C_3,\ r_2(C)=1,\ H^2(G_{C,3},\mathbf F_3)=0\). Inertia over two in the full dihedral extension has order two. Thus \(L/C\) is unramified outside three and infinity. The Frobenius over \(41,y=35\) maps to the identity of \(H\) and has \(\chi^2=41^2\), a generator of \(1+3\mathbf Z_3\). Hence \(b=0,\ h=h_1=1\), and \(x_n=41^n-1,\ d_n=1+v_3(n)\) for even \(n\ge2\).

At any one such weight specialization fills \(V_n(L)^H=3^{d_n-1}\mathbf Z_3 N\). At two or more distinct weights (4) forces divisibility by three in **each** \(V_n(L)^H\). The element \(XN\) of \(J\) gives a family with divisibility exactly three at all even weights at once. At weights two and four the joint index is nine. At weights two and eight it is \(27\), since \(v_3(41^8-41^2)=2\). Thus a congruence between the divided values can be necessary even when both are multiples of three.

In particular take the \(K_3\) cycle \(A\) and \(U_2\) of the [signed presentation](../MixedDihedralETNC/audit.md). It proves \(3U_2=\operatorname{res} A\) in \(W_2\). Modulo torsion \(U_2\) is invariant and maps to a basis over \(C\) by corestriction, so is primitive. The real coordinate of \(U_2\) on the invariant line is \(r(A)/3\) times the norm. Any simultaneous lift including a unit multiple of this primitive class and **any** invariant class at a second even weight is impossible. Only the identification with a specific real regulator uses the cycle calculations. The primitive obstruction itself uses the field and unit calculation alone.

### Cochain formulation

In [the closed statement](Statement.lean) a family is a series of continuous integral cochains on the absolute group \(G_L\), giving cocycles at all even weights. Its bounded coefficients give uniform convergence at \(x_n\). This is equivalent, up to specifying the cochain representative, to a cocycle for the formal action \((1+X)^\ell\). Indeed the formal cocycle identity can be tested at infinitely many \(x_n\) by Weierstrass preparation. Each specialization is unramified off three. On inertia at a place of norm \(q\) away from three the possible tame image would be multiplied by both \(q\) and \(q^n\) under conjugation by arithmetic Frobenius, so it vanishes. The same infinite-zeros argument then kills those inertias in the family, and the cochains factor through the required global quotient.

Every individual cocycle lifts, since the specialized cokernel of (5) is the actual cohomology and a discrepancy by a coboundary lifts by taking a constant zero-cochain. Clearing a power of three in the conjugation test and divisibility test exactly removes torsion. Invariants in the torsion-free module are saturated, so divisibility of an invariant can be tested in the ambient torsion-free module. These observations give all clauses of the arithmetic statement, also after applying an embedding to the chosen algebraic roots.

## Losses of arbitrary size above a non-Galois quintic

Take \(k=\mathbf Q(t)\) for \(t^5-2t^3-t^2+1=0\), discriminant \(-4511\). The normal closure has group \(S_5\). The [three unit rows](../QuinticBlochVolume/arithmetic.md#1-the-prime-3) prove the vanishing hypothesis and \(r=1\). Since the abelianization of the free group in (5) is \(\mathbf Z_3^2\), fix a direction complementary to \(\ell\) and let \(E_h/k\) be its layer of degree \(3^h\). Thus \(b=0\), \(H=H_0=C_{3^h}\) for \(h\ge1\). Here \(u=4\) is allowed by disjointness from the cyclotomic tower and \(d_n=1+v_3(n)\).

For even \(n\ge2\) the restriction of a primitive element of \(V_n(k)\) is divisible by exactly \(3^{\min(d_n,h)}\) on the invariant line of \(V_n(E_h)\). Indeed restriction in the Shapiro complexes for \(k\) and \(E_h\) is induced by multiplication by \(N\) on coefficients. With the same two generators the base column is \((x_n,0)\), so the restriction of a generator has determinant coordinate \(x_n N\) up to a unit. The assertion now follows by (1). In particular at weight two the [explicit dilogarithm cycle](../QuinticBlochVolume/README.md) gives the primitive invariant \(\operatorname{res} B_F/3\) at **every** nontrivial layer. The interpolation assertion is independent of this additional identification of a generator.

At any two distinct weights with \(3^{h-1}\mid n\) each primitive invariant can be reached separately, and the best simultaneous divisibility at both is exactly \(3^h\). The phenomenon thus has no bound independent of the layer, even at rank one. In contrast, for \(d_n=1\) throughout, the first list size at which simultaneous primitivity fails is \(h+1\). The constant interpolant one in (2) works up to size \(h\).

## A strict three-step inclusion

Take \(k=\mathbf Q(\theta)\) with \(\theta^5-\theta-1=0\). The [ray class calculation](../QuinticRegulatorDescent/arithmetic.md) gives \(r=2,\ H^2(G_{k,3},\mathbf F_3)=0\), with abelianization \(\mathbf Z_3^3\). Use the two directions complementary to \(\ell\) modulo three. The resulting field has \(H=H_0=C_3^2\). At every positive even weight prime to three,
\[
 (\operatorname{sp}_n\mathcal B^H)=3\mathbf Z_3 N
   \ \subsetneq\ (\operatorname{sp}_n\mathcal B)^H=\mathbf Z_3 N
   \ \subsetneq\ \mathcal B_n^H=\tfrac13\mathbf Z_3 N .
\]
In (9) the ideal \(F\) is the maximal ideal, so the entire gap between the finite bidual and the ordinary exterior image has order three and is visible on this line. The displayed negative exponent would be missed by replacing the finite Rubin lattice by the image of wedges.
