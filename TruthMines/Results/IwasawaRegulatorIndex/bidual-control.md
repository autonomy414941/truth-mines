# Effective control of top exterior biduals in a cyclic tower

This result isolates the role of a finite Iwasawa submodule in the integral norm maps themselves. It applies to the [explicit quintic](norms.md) and explains the [arbitrarily delayed obstruction](delayed.md). The calculation works with a two-term complex and hence does not require a conjectural zeta element.

For the codescent and the finite-level quotient compare [Bullach–Daoud, Theorem 3.8 and Proposition 3.21](https://arxiv.org/abs/2007.07454). We include the calculation to identify the maps between levels and the exact cutoff for their images. [Prior-art boundaries](prior-art.md).

Let \(\mathcal O\) be the ring of integers of a finite extension of \(\mathbf Q_p\), \(A=\mathcal O[[Z]]\), \(\omega_i=(1+Z)^{p^i}-1\), \(S_i=A/(\omega_i)\). Write \(\nu_{j/i}=\omega_j/\omega_i\) for \(j>i\) and \(\nu_{i/i}=1\). Take a complex in degrees one and two
\[
                    C=[A^{r+b}\xrightarrow{D} A^b]
\]
with torsion cokernel \(M\). Assume \(M/\omega_i M\) finite for all \(i\), as is the case if its characteristic power series \(f\) is nonzero at every finite-order character. Put \(F=M_{\rm fin}\), \(J=\operatorname{Fitt}_A F\) (initial Fitting ideal), \(P_i=H^1(C\otimes S_i)\). Use \(\mathcal B_i=\bigcap_{S_i}^r P_i\) with the exterior bidual convention of [the norm example](norms.md). All rationalizations below invert \(p\), and the norm maps in this model are induced on the rational exterior lines by \(S_j\to S_i\). With Shapiro's regular representation these give the exterior corestriction convention used there.

## Theorem E

The norm maps carry \(\mathcal B_j\) into \(\mathcal B_i\). Write \(\eta_i\) for the compatible inverse determinant generators in the rational lines given by bases of \(C\), and \(f_i\) for the image of \(f\) in \(S_i\). The image of the inverse limit in \(\mathcal B_i\), equivalently the intersection of higher norm images, is the free lattice
\[
                    \mathcal L_i=S_i f_i^{-1}\eta_i .
\]
Write \(E_i=\mathcal B_i/\mathcal L_i\). Then
\[
        E_i^\vee\simeq A/(J,\omega_i),\qquad
        (E_j\longrightarrow E_i)^\vee:
        A/(J,\omega_i)\xrightarrow{\ \nu_{j/i}\ } A/(J,\omega_j).       \tag{16}
\]
Here the dual is into \(\operatorname{Frac}(\mathcal O)/\mathcal O\) over \(\mathcal O\). We use the commutative module action through the product pairing. In particular the exact criterion for the image from \(j\) to be \(\mathcal L_i\) is
\[
                              \nu_{j/i}\in J .                         \tag{17}
\]
If \(\mathfrak m_0^u\subseteq J\), where \(\mathfrak m_0\) is the maximal ideal, \(u\) further layers suffice uniformly in \(i\). For all large \(i\) the sharp number of further layers is the least \(s\ge0\) with \(p^s\in J\). In particular there is no extra lattice at any level if \(F=0\).

### The determinant and its exterior bidual

The module \(M/F\) has depth at least one if nonzero, and hence a square free presentation with determinant \(f\) up to a unit. It follows that
\[
                         \operatorname{Fitt}_A M=fJ.
\]
For a direct verification choose generators of \(F\) and lift the generators of \(M/F\). Use the relations of \(F\) and the lifted columns of the square presentation of \(M/F\), corrected by elements of \(F\). These generate the relations by projection to \(M/F\). The resulting block triangular presentation has maximal minors precisely the determinant of the square block times the maximal minors of the relation matrix of \(F\), together with zeros. The same reasoning works when either module vanishes. Fitting ideals commute with the indicated base changes. Finiteness of \(M/\omega_i M\) implies that \(f_i\) is invertible rationally.

For \(S=S_i\) put \(J_i=J S_i\) and \(J_i^{-1}=\{u\in S[1/p]: uJ_i\subset S\}\). Then
\[
                            \mathcal B_i=J_i^{-1}f_i^{-1}\eta_i .     \tag{18}
\]
To see this, \(S\) is the group ring of a cyclic group and is self-dual over \(\mathcal O\) by the identity-coefficient pairing. Every \(S\)-linear functional on \(P_i\) extends to \(S^{r+b}\), because the quotient is the image of the differential and is free over \(\mathcal O\). Extend the corresponding \(\mathcal O\)-linear functional and use self-duality. Thus the \(r\)-fold wedges of restricted coordinate functionals generate the exterior power of \(P_i^*\). On \(\eta_i\) they give exactly the complementary \(b\)-row minors of the differential up to sign, by Laplace expansion in each rational component. Their ideal is \(f_i J_i\). An element of the rational line belongs to the bidual precisely when all these values are integral. Indeed the torsion in the exterior power of the dual is killed by homomorphisms into \(S\). This proves (18), including when the integral kernel is not projective.

### Norm maps and exact cutoff

Rational projection takes \(f_j^{-1}\eta_j\) to \(f_i^{-1}\eta_i\). It takes \(J_j^{-1}\) into \(J_i^{-1}\) by lifting multipliers from \(J_i\). The quotient \(J_i^{-1}/S_i\) is dual to \(S_i/J_i\) via the identity coefficient of the product modulo \(\mathcal O\). This is a perfect pairing by the unimodular pairing on \(S_i\). Here integrality of the coefficient against an ideal is equivalent to integrality of the whole product, by testing all translates. The adjoint of projection \(S_j\to S_i\) is multiplication of any lift by the sum of the group elements in the kernel, exactly \(\nu_{j/i}\). This proves (16) for the lattice \(S_i f_i^{-1}\eta_i\).

The adjoint is zero exactly when \(\nu_{j/i}\in J+(\omega_j)\). Since \(\omega_j=\omega_i\nu_{j/i}\) and \(1-u\omega_i\) is a unit for every \(u\in A\), this is equivalent to (17). If \(F\ne0\) the ideal \(J\) is of finite colength. Each one-step norm lies in the maximal ideal, so the adjoint vanishes after a bounded number of layers. The free sublattices project surjectively and have compatible generators. This proves the assertions about the intersection and inverse limit. For large \(i\), \(\omega_i\in J\), hence \(\nu_{i+s/i}\equiv p^s\bmod J\). This proves the sharp eventual cutoff.

At level zero (16) gives the familiar index \(|F/ZF|=|F[Z]|\) since \(\mathcal O\) is a discrete valuation ring. At higher levels the order of the bidual defect uses the **Fitting ideal** of \(F\), which need not give the order of \(F\) itself. For example with \(\mathcal O=\mathbf Z_p\), \(F=(A/(p,Z))^u\), the eventual dual length is \(u(u+1)/2\) from \(J=(p,Z)^u\). This is the number of monomials of total degree below \(u\) in the associated graded ring. Such a complex is obtained from \(u\) copies of the row \((p,Z)\).
