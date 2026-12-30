# Semisimple coefficients, induction and overlapping twists

We prove (2) and (3) of [the statements](README.md) for any semisimple rational \(V\). We use neither residual semisimplicity nor a vanishing conjecture. In this note \(D\) is a finite splitting field of coefficients, \(\mathcal O\) its integers, and \(\mathcal D\) a compact evaluation set.

## Reduction to orbits

Let \(G=G_{K,S}\) and \(G^0=\ker(\chi:G\to\mathbf Z_p^\times)\). Work first over \(\overline{\mathbf Q}_p\). The restriction of an absolutely simple constituent to \(G^0\) is semisimple. Indeed the translates of a simple submodule span the constituent, and each is simple on the normal subgroup. Its distinct isomorphism types form one finite transitive orbit. The sum of the isotypic spaces is direct, and the stabilizer \(G'\) of one of them is open. The associated field \(K'\) is inside the cyclotomic extension. One may use \(G'=G_{K',S'}\) since \(K'/K\) is unramified outside \(S\).

The isotypic space is simple for \(G'\), since translating a proper submodule would contradict simplicity of the original constituent. It is also simple for \(G^0\). To see the latter point, write the space on \(G^0\) as \(W_0\otimes D^m\) over a sufficiently large coefficient field. A lift of a topological generator of the procyclic group \(G'/G^0\) acts by an intertwiner on \(W_0\) tensored with a matrix on the multiplicity space. This follows from the scalar commutant on \(W_0\). A line spanned by an eigenvector in the multiplicity space would give a \(G'\)-stable subspace by density and continuity. After extending coefficients this forces \(m=1\). All the subspaces, matrices and splittings used here are defined over a single finite extension \(D\) by finite dimensionality. The same argument for any other constituent in this orbit gives a representation of \(G'\) differing from the first one by a character of \(G'/G^0\).

Thus for each orbit choose one representation \(W\) of \(G'\), absolutely simple on \(G^0\), of dimension \(d'\). The original constituents in this orbit have the form
\[
                    \operatorname{Ind}_{G'}^G(W\otimes\eta_s)
\]
with characters \(\eta_s\) of \(\chi(G')\), possibly repeated. This is the usual coset induction from the isotypic space. Choose invariant lattices, using the bounded change of precision from [the common kernel argument](common-kernel.md). We retain the common \(N\) from the full representation, so it acts trivially on each \(W\).

Write \(\chi(G')=\Delta'\times(1+p^{b'}\mathbf Z_p)\), \(\delta'=|\Delta'|\), \(u'=1+p^{b'}\). In a branch \(\epsilon\bmod\delta'\) on \(G'\) use the family in (6) for \(W\). The relevant points for \(W\otimes\eta_s\chi^n\) are
\[
       x_{s,n}=\eta_s(u')(u')^n-1,\qquad
       \tau^\epsilon=\eta_s|_{\Delta'}\,\tau^n .
\]
The value of a continuous character on the indicated pro-\(p\) generator belongs to \(1+\pi\mathcal O\). For each \(s\) its points in **each** branch are dense in the same coset translated by \(-1\), since \(\delta'\) is a unit at \(p\). Thus use
\[
                       \mathcal D=\bigcup_s
                 \left(\eta_s(u')(1+p^{b'}\mathbf Z_p)-1\right).        \tag{11}
\]
Equal disks are taken only once. This rule also treats a change of the choice of \(W\) in its orbit by a character, since that just reparametrizes the family.

## Integral families modulo coboundaries

For each branch we construct \(r'\) cocycle families with \(r'\) the generic rational cohomology rank. Their specializations span the rational cohomology off a finite set and their indices in the integral free quotients there are uniformly bounded.

First suppose \(W\) is nontrivial on \(G^0\). Choose finitely many \(g_i\in G^0\) such that \(v\mapsto ((g_i-1)v)_i\) is injective over \(D\), possible since the invariants vanish. Choose an integral linear combination of the coordinates giving a left inverse up to a factor \(p^c\). Applying the same operator to cocycle values gives a linear map \(\beta\) with \(\beta(\partial v)=p^c v\), uniformly in \(X\), where \(\partial\) is the coboundary. In (6) append the rows \(\beta=0\) to the matrix. Its free kernel has rank \(r'\). At any specialization a cocycle can be replaced, after multiplying by \(p^c\), by \(p^c z-\partial\beta(z)\) satisfying the extra equations. The kernel specialization bounds following (6) give the assertion about a basis of the free kernel.

If \(W\) is trivial on \(G^0\), take the trivial extension for \(W\) by absorbing its character into the \(\eta_s\). It has rank one. For a nontrivial \(\Delta'\)-branch use evaluation at a lift of a torsion element on which the scalar is nontrivial, so \(\beta\partial\) can be normalized to the identity. In the trivial branch take \(\beta\) to be evaluation at a lift of \(u'\). The cocycle \(\partial(1)/X\) is integral over \(\mathcal O[[X]]\), with \(\beta\)-value one. Away from \(x=0\) it is a rational coboundary, so subtracting multiples normalizes the cocycles without any loss in the free quotient. Add \(x=0\) to the finite exceptions in this case. This proves the assertion also for the trivial restriction. The \(r'\) used here equals the generic \(H^1\)-rank, since the only rank exceptions come from minors and from the possible trivial character.

## Upper bound on the joint image

For one family of \(r'\) classes on \(G'\), take their simultaneous restriction to \(N\). This gives values in \(d'r'\) copies of \(\mathcal O[[X]]\). Shapiro identifies the corresponding cocycles on \(G\), when restricted to \(N\), with their values on the conjugates \(t^{-1}wt\) for coset representatives \(t\). This follows from the formula on the finite set of cosets and the trivial action on \(N\). Changing from the induced twist to the twist of the induced representation can multiply a coordinate by the unit \(\chi(t)^{\pm n}\). These units can be removed separately in each target before computing the joint image. Thus one uses \([K':K]d'r'\) power series evaluated on (11), including all constituents in the orbit. Repeated evaluations add no length.

This description gives an upper bound of \([K':K]d'r' E_{\mathcal D}(a)+O(a)\) for that branch and orbit. Indeed increasing precision by a fixed constant suffices by the index bound for the chosen families, since torsion and coboundaries vanish on \(N\). Each of the finitely many exceptional points has finite cohomological rank, contributing at most \(O(a)\). The precision shift changes the main count by \(O(a)\) by (7). Scalar extension is measured by the normalized length of the span as explained after (6).

## Matching lower bound

Use **only** the chosen families, so their restriction is a projection of the full integral cocycle evaluation, up to the bounded initial change of lattice. Work on \(N\) with these families before evaluation, collecting the coset coordinates for the different orbits. The \(\mathcal O\)-span of their values is stable under \(G^0\) by conjugation. In all these coordinates \(G^0\) acts by the simple \(W_0\)'s and their conjugates. Different pairs (orbit, coset) are pairwise inequivalent on \(G^0\). The algebra spanned over \(D\) is the product of full matrix algebras, acting identically on the multiplicities within each such pair. This is the density theorem for a direct sum of pairwise nonisomorphic absolutely simple modules. Equivalently, quotient the finite-dimensional image algebra by its radical and use its faithful semisimple module. Its integral span contains \(p^c\) times that product of integral matrix algebras for a fixed \(c\), by choosing finitely many spanning matrices. In particular one can separate the pairs with a bounded cost.

In one chosen pair the stabilizer \(G'\) acts by \(W(g)\) times the branch scalar \(\tau^\epsilon(1+X)^{\ell'(\chi(g))}\), with \(\ell'\) the logarithmic exponent for \(u'\). In a conjugate coordinate one uses the corresponding conjugate matrices. For any \(v\in\chi(G')\), lift it to \(g\) and apply the integral span to remove \(W(g)\) up to the **same** factor \(p^c\). Thus we can project to a single branch by the torsion idempotents, and multiply by any \(\mathcal O\)-polynomial in \(X\), with a bounded overall loss. Explicitly for a power \((1+X)^l\) use the lift of \((u')^l\) and remove its one matrix, then take linear combinations. This avoids a cost proportional to the degree of the polynomial. All these operations can first be performed on the families for \(W\) and then evaluated on the common disks. The adjusted coset coordinates transform by the same actions since the removed factors were scalar units.

In each pair and branch, the \(d'r'\)-row family of restrictions has a nonzero full-size minor \(f(X)\) formed from finitely many columns \(w\in N\), unless \(r'=0\) in which case there is nothing to prove. Indeed choose a specialization on the disk where the families form a rational basis and where (10) holds for the image \(G'/N\) and the representation \(W\). The group is compact \(p\)-adic Lie and still has open cyclotomic image. Restriction to \(N\) is injective on rational \(H^1\), and absolute simplicity forces the span of the simultaneous restricted values to be all the \(r'\) copies by the scalar-row argument. This proves the minor assertion also in any conjugate coordinate.

The adjugate of the minor now gives the entire image of \(p^c f(X)\mathcal O[[X]]^{d'r'}\) in that coordinate under simultaneous evaluation, allowing an increased fixed \(c\). For power series multipliers this follows by polynomial truncation at each finite precision on the compact disk. Separated coordinates contribute additively. Estimate (9) shows that the losses from \(p^c f\) are only \(O(a)\) per coordinate. For clarity, the greedy points used in (9) need not be actual weights. The image of a continuous family modulo the tested precision has the same length on a dense subset as on the full compact set. This gives the matching lower bound, and (5) proves (3).

If \(V\) is absolutely simple on \(G^0\) and used just once, \(K'=K\) and there is just the disk \(p^b\mathbf Z_p\). Thus \(E_{\mathcal D}=C_b\) and the formula reduces to (2).

[Examples including exact finite-character counts](characters.md)
