# Exact simultaneous degree and the integral complex

Use the notation and hypotheses in [Theorem A](README.md). Work with the maximal extension unramified outside \(S\) and inflate cocycles when working on absolute groups. We give the construction, including the integrality of the cochain representatives. The residual hypotheses do not require \(p\nmid|\operatorname{im}\bar\rho|\).

## The two-term model

Fix a branch for the moment. Set \(\mathfrak m=(p,X)\), \(V=T_{\Lambda,\epsilon}\), \(\bar V=V/\mathfrak m V\), \(h_i=\dim_{\mathbf F_p} H^i(G,\bar V)\). These dimensions are finite, \(h_0=0\) by hypothesis, and \(G\) has \(p\)-cohomological dimension at most two by the number-field cohomological dimension theorem. We use the usual continuous cochains, with degree-zero differential \(u\mapsto(g\mapsto gu-u)\).

There are finite free modules \(P=\Lambda^{h_1}, Q=\Lambda^{h_2}\), a matrix \(A:P\to Q\) with entries in \(\mathfrak m\), and a map of complexes
\[
        [P\xrightarrow A Q]_{1,2}\longrightarrow C^\bullet(G,V)       \tag{3}
\]
inducing cohomology isomorphisms over \(\Lambda\), on finite coefficient quotients, and at every \(X=x\in p\mathbf Z_p\). In particular the map sends a vector in \(\ker A(x)\) to an **actual** integral cocycle, giving an isomorphism with \(H^1(G,V_x)\).

Here is a direct construction. Lift a residual basis of \(H^2\) to continuous two-cocycles \(b_j\) over \(\Lambda\), progressively modulo \(\mathfrak m^u\). The successive kernels are sums of \(\bar V\), with \(H^3=0\). Lift the residual basis of \(H^1\) to one-cochains \(c_i\) and lift the zero matrix to \(A\) so that
\[
                            \delta c_i=\sum_j A_{ji}b_j.
\]
At a successive step the error of arbitrary lifts is a two-cocycle in the kernel. Correct its class by the next digits of \(A\) and the remaining coboundary by a one-cochain. Lifts of continuous cochains between finite coefficient quotients exist by taking set-theoretic sections. Passing to the inverse limit gives the stated identities. Modulo \(\mathfrak m\), (3) induces isomorphisms in every degree by construction. Dévissage on finite-length coefficient modules gives the same conclusion after such coefficient changes, since finite coefficient sequences give exact sequences of cochains. The inverse limits for \(\Lambda\) and for a specialization have surjective transitions on cochains and finite cohomology at each finite stage, so the derived inverse-limit error vanishes. This proves (3), without requiring \(h_2=0\).

Write
\[
        R=\ker A,\qquad M=\operatorname{coker} A,\qquad
        Y=\operatorname{coker}(A^*:Q^*\longrightarrow P^*)
\]
with star the \(\Lambda\)-linear dual. For \(x\in p\mathbf Z_p\) put \(Z_x=\ker A(x)\). Pairing with \(Z_x\) gives a surjection
\[
                \pi_x:Y\longrightarrow Z_x^*
                    =\operatorname{Hom}_{\mathbf Z_p}(Z_x,\mathbf Z_p).  \tag{4}
\]
Indeed \(Z_x\) is saturated in \(P_x\), hence a direct summand over \(\mathbf Z_p\), and rows of \(A(x)\) vanish there. Equivalently the target is \((Y/(X-x)Y)_{\rm tf}\), by Smith form. Regarding the tuple of cochains \(c_i\) as one cochain in \(V\otimes P^*\), reduce it in \(V\otimes Y\). Its differential is zero by the relation with the \(b_j\). In this tensor product the action on \(Y\) itself is trivial. This universal cocycle pairs via (4) with all the actual classes, including classes present only at specializations of increased rank.

## Surjectivity on the common kernel

Now take all branches and write
\[
 N=\ker(G\twoheadrightarrow H),\qquad
 U=\bigoplus_\epsilon T_{\Lambda,\epsilon}\otimes_\Lambda Y_\epsilon .
\]
Let \(\Phi:G\to U\) be the collection of the universal cocycles. Then
\[
               \Phi(N)=U,\qquad(\Phi,\rho,\chi):G\twoheadrightarrow
                         U\rtimes H.                                \tag{5}
\]
The first image is a compact additive subgroup, hence a closed \(\mathbf Z_p\)-submodule, stable under \(H\) by the cocycle law. We spell out why it is stable under considerably more operations.

The integral span of \(\rho(\ker\chi)\) is the full matrix algebra on \(T\). Modulo \(p\) this follows from absolute simplicity by the density theorem for a simple module (or Burnside after extension of scalars). Lift by Nakayama. For any \(u\in\mathbf Z_p^\times\) take a lift \(g\) under \(\chi\). After acting by \(g\), apply the common matrix \(\rho(g)^{-1}\). Thus the image on \(N\) is stable under simultaneous scalar actions \(u^\epsilon(1+X)^{\ell(u)}\). The prime-to-\(p\) Teichmüller idempotents split the branches. Taking \(u=1+p\) and subtracting the constant then gives stability under \(X\), hence under \(\Lambda\) by closure.

In one branch \(Y/\mathfrak mY=P^*/\mathfrak mP^*\), since \(A\) reduces to zero. Modulo \(\mathfrak m\) the image of \(N\) is all \(h_1\) copies of \(\bar V\). If proper it would be annihilated by a nonzero scalar row, since a direct sum of simple modules is semisimple and \(\operatorname{End}_H\bar V=\mathbf F_p\). But a nonzero residual combination of the \(c_i\) cannot restrict to zero on \(N\), by inflation-restriction and \(H^1(H,\bar V)=0\). Nakayama proves the assertion on each branch. The second assertion of (5) now follows from surjectivity onto \(H\).

## The exact finite quotient

For a bounded collection of exponents \(s\ge0\) and classes \(z\in Z_{x_n}\) to be divided by \(p^s\) at the corresponding \(n\), put
\[
   J_\epsilon=\{y\in Y_\epsilon:
         \pi_{x_n}(y)(z)\in p^s\mathbf Z_p\ \text{for all prescriptions
              in the branch}\}.
\]
Regard the classes at \(K\) through (3), with the coefficient identifications at \(x_n\). These classes have no torsion, since the residual invariants vanish. If \(s\le a\), \(a>0\), this intersection contains \((p^a,X^a)Y_\epsilon\). It is a \(\Lambda\)-submodule. Let
\[
  W=\bigoplus_\epsilon T_{\Lambda,\epsilon}\otimes_\Lambda
                    (Y_\epsilon/J_\epsilon),\qquad \Psi=\Phi\bmod J.
\]
The exact minimum degree for these prescriptions is
\[
                         |W|=\prod_\epsilon |Y_\epsilon/J_\epsilon|^d. \tag{6}
\]
For Theorem A take all classes with \(s=a\), so \(J_\epsilon\) is the simultaneous kernel of the maps (4) reduced modulo \(p^a\). The same proof works for sparse sets of twists or nonuniform bounded prescriptions.

To prove necessity, pull back (5) to \(G_K\). Use \(N'\) for the full inverse image of \(N\). On \(N'\cap G_E\) the coefficients \(T(n)\) are trivial as Galois modules. Restriction to this subgroup maps cohomology to a torsion-free module of continuous homomorphisms. Consequently any required divisibility in \(R_n(E)\) forces pointwise divisibility there, even though the condition in the question discards torsion. Hence \(N'\cap G_E\subseteq\ker(\Psi|_{N'})\), and
\[
           [E:K]=[H:\operatorname{im}G_E]\,[N':N'\cap G_E]
\]
is divisible by \(|W|\).

For sufficiency take the inverse image in \(G_K\) of \(\{0\}\rtimes H\) in \(W\rtimes H\). It fixes a field \(B\) of degree \(|W|\), linearly disjoint from the field cut out by \(H\). On this subgroup every prescribed cocycle has values in \(p^s T(n)\), so pointwise division is a continuous integral cocycle. It factors through \(G_{B,S_B}\) since the original cocycle vanishes on the inertias outside \(S\) and division preserves this. The same divisibility holds at the normal closure. Moreover any further requirement holds at \(B\) precisely when the corresponding linear map kills \(J_\epsilon\) modulo the prescribed exponent. Necessity follows from (5) on the part of \(N'\) above \(B\).

Every finite quotient \(Y_\epsilon/J_\epsilon\) has a finite filtration by powers of \(\mathfrak m\). The corresponding factors of \(W\) are sums of \(\bar T(\epsilon)\). Thus \(H^1(H,W)=0\) by exactness. At equality the subgroup for \(E\) contains the kernel of \(G_K\to W\rtimes H\), projects onto \(H\) and intersects translations trivially in the quotient. It is the full inverse image of the graph of a continuous cocycle \(H\to W\). Continuity follows from compactness. It is conjugate to the zero graph by a translation. This proves the conjugacy assertion.

Finally, in a finite Galois solution the normal image in \(W\rtimes H\) must project into the kernel of the action on \(W\), by commuting with translations. Hence the least Galois degree is \(|W|\cdot|\operatorname{im}(H\to\operatorname{Aut}W)|\), attained by the normal closure of \(B\). This uses the core of the zero graph, which is the subgroup with zero translation and linear part acting trivially on \(W\).

[Growth and finite-submodule contributions](asymptotic.md)
