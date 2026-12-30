# First failure of integral exterior norms at an arbitrary prescribed layer

Retain the quintic \(L\) of discriminant \(317029\) and the lattice \(T\) of [the first-layer example](norms.md). Write \(\ell(u)=\log\langle u\rangle/\log 4\) on \(\mathbf Z_3^\times\). For any positive integer \(h\) take
\[
       \zeta=\zeta_{3^h},\qquad
       \mathcal O=\mathbf Z_3[\zeta],\qquad
       \xi_h(g)=\zeta^{\ell(\chi(g))}.
\]
This character has order \(3^h\). Twist the rank-four nonmonomial \(S_5\) lattice by \(\xi_h\) and use **any odd \(n\ge3\)**. The rank over \(\mathcal O\) stays four. The coefficient ramification degree \(e=2\cdot3^{h-1}\) increases with \(h\). This dependence is relevant to what the example excludes.

Use the fields \(\mathbf Q_i,L_i\) of [the norm calculation](norms.md), put \(q_i=3^i\), \(S_i=\mathcal O[C_{q_i}]\) with compatible generators \(\gamma_i\), and define
\[
     U_i=H^1(G_{\mathbf Q_i},(T\otimes\mathcal O)(\xi_h)(n)),
  \qquad \mathcal B_i=\bigcap\nolimits_{S_i}^{2}U_i .
\]
The exterior norm convention is rational projection with corestriction on classes. The lattice \(U_i\) is the integral étale Bloch–Kato target in this twist and equals the trace-zero scalar cohomology over \(L_i\). No integral idempotent for a character of 3-power order is assumed. The residual sign at complex conjugation gives torsion-free scalar degree one.

## Theorem F

The following assertions hold for the **same** \(h\) throughout these higher twists.

* For \(0\le i<j<h\), \(U_i,U_j\) are free of rank two over their respective group rings. Corestriction and the induced map on top exterior biduals are surjective. Every base generator lifts to a compatible family of generators through layer \(h-1\).
* If \(j>i\) and \(j\ge h\), the image on top exterior biduals is the determinant sublattice of the arithmetic complex after removal of the free scalar summand. Its index in \(\mathcal B_i\) is
\[
                            3^{\min(q_i,e)} .                        \tag{19}
\]
The same formula holds for the index on degree-one modules. In particular the first nonsurjective transition is from \(h\) to \(h-1\), of index \(3^{3^{h-1}}\). The first obstruction to projecting a generator to level zero also occurs at \(h\), with index three there.
* For \(i\ge h\) the rank-one rational exterior line has a nonfree integral bidual over \(S_i\). Its quotient by the determinant sublattice has order \(3^e\).

Thus arbitrarily many successful integral norm lifts at the beginning of the tower cannot certify primitive lifts to the full tower uniformly over this family of pure motives. This holds even if tested simultaneously at all indicated \(n\). It concerns **unmodified** integral projection and the bare degree-one exterior line.

## Calculation

For scalar cohomology over \(L\) use the two-term normal form \((3,X,0,0)\) in odd parity from [the first-layer example](norms.md). Specialize its coefficient action by
\[
                  1+X\longmapsto 4^{n-1}\zeta\gamma_i .
\]
The generator \(\gamma_i\) denotes the action of one in the regular quotient of \(\ell(\chi)\). Using the inverse generator would give the same results. This substitution is continuous since \(\gamma_i-1\) and \(\zeta-1\) lie in the maximal ideal of \(S_i\). The finite-coefficient construction (3) and passage to the inverse limit give the actual cohomology after the substitution, by Shapiro. In particular the result includes the specializations where the row has a nontrivial finite cokernel. Since \(4^{n-1}\equiv1\bmod3\), a column operation and a unit scaling replace the row by
\[
                        (3,\gamma_i-\alpha,0,0),
               \qquad \alpha=\zeta^{-1}.
\]
The operations can be chosen uniformly in \(i\). The arithmetic \(H^2\) over \(L_i\) with these scalar coefficients is therefore
\[
 S_i/(3,\gamma_i-\alpha)=\mathcal O/(3,1-\alpha^{q_i}),
\]
of length \(\min(q_i,e)\) over \(\mathcal O\), using \(v_{\zeta-1}(3)=e\) and \(v_{\zeta-1}(1-\alpha^{q_i})=q_i\) when \(i<h\).

Write \(d_i=\gamma_i-\alpha\). The cohomological kernel of the first two columns identifies by its second coordinate with
\[
                       I_i=\{y\in S_i:d_i y\in3S_i\}.
\]
The scalar \(H^1\) over \(L_i\) is \(I_i\oplus S_i^2\). The analogous scalar module for \(\mathbf Q_i\) is \(S_i\) from the residual dimensions over \(\mathbf Q\). Trace and restriction split by five and commute with the tower transitions. The argument with self-duality in [the norm proof](norms.md) now identifies \(\mathcal B_i\) with \(I_i\), compatibly with the maps on rational exterior lines. In these coordinates the inverse determinant generator of the scalar complex corresponds to \(3\), up to a unit, by the minors of its row. The scalar summand for \(\mathbf Q_i\) is free with unit determinant correction.

For \(i<h\), \(d_i\) is a rational unit in the sense of being invertible after inverting 3. The product of \(d_i\) with \(\sum_{t=0}^{q_i-1}\gamma_i^{q_i-1-t}\alpha^t\) is \(1-\alpha^{q_i}\), a divisor of 3. Hence
\[
             I_i=(3/d_i)S_i\quad(i<h).
\]
It is free and its indicated generator projects to the indicated generator at every lower level. The projection of \(U_j\) onto \(U_i\) is surjective for \(i<j<h\) by the direct sum description. The \(U_i\) for \(i<h\) are free since they are projective over a local ring. At these levels the exterior maps carry generators to generators.

For \(i\ge h\), let \(u_i=\gamma_i/\alpha\), now satisfying \(u_i^{q_i}=1\). This is another group-ring coordinate. Modulo three the kernel of \(u_i-1\) consists of constant coefficient vectors over \(\mathcal O/3\), even though that coefficient ring has nilpotents. Thus
\[
             I_i=(3,N_i'),\qquad N_i'=\sum_{t=0}^{q_i-1}u_i^t
                          \quad(i\ge h).
\]
This ideal is nonprincipal. For instance \(S_i/(3,N_i')\) has finite length, and the two generators remain independent modulo the maximal ideal times \(I_i\). Indeed a dependence with unit coefficient at 3 would express 3 as a multiple of \(N_i'\), impossible in the nontrivial rational character components for \(u_i\). A unit coefficient at \(N_i'\) would imply \(N_i'\in3S_i\), false by its coefficients. Since the ideal has full rational rank one, it cannot be free.

Under projection from \(j\ge h\) to \(i<j\), the element \(N_j'\) goes to zero for \(i<h\) by the geometric sum and invertibility of \(d_i\) over the fraction algebra. If \(i\ge h\), it goes to \(3^{j-i}N_i'\). Hence the image of \(I_j\) is precisely \(3S_i\) in both cases. For \(i<h\), \(I_i/3S_i\simeq S_i/d_i S_i\) has length \(q_i\). For \(i\ge h\) the quotient is the line spanned by \(N_i'\) over \(\mathcal O/3\), of length \(e\). This proves (19) for the exterior line. The same indices follow on degree one by the two free coordinates in scalar cohomology and the surjectivity on the split scalar summand.

## The cutoff from the finite module

Here the Iwasawa \(H^2\) after the fixed character change is \(A/(3,1+Z-\alpha)\), \(A=\mathcal O[[Z]]\). Its characteristic ideal is a unit. In [(17)](bidual-control.md) the norm to level zero evaluates at \(1+Z=\alpha\) as
\[
        \sum_{t=0}^{3^j-1}\alpha^t\equiv
                  (\alpha-1)^{3^j-1}\pmod3 .
\]
It vanishes modulo three precisely for \(3^j-1\ge e\), i.e. \(j\ge h\). More generally for a finite module with initial Fitting ideal \((3,Z-b)\) and \(b\) in the maximal ideal of \(\mathcal O\), the criterion for reaching the limiting image at level zero from \(j>0\) is \((3^j-1)v_\pi(b)\ge v_\pi(3)\). Here \(\pi\) is a uniformizer and \(v_\pi(0)=+\infty\). This gives a sharp ramification bound in this cyclic finite-module model. The example realizes the maximal delay with \(v_\pi(b)=1\).

[Checks over the truncated coefficient rings](checks/delayed.py)

## Coordinates of the closed arithmetic target

In the [statement file](Statement.lean), the lattice \(\mathcal O\) of the character is presented without an integral character idempotent. Write \(q=3^h\), \(d=q/3\), and use the cyclic basis of \(\mathbf Z_3[u]/(u^q-1)\). The kernel of projection onto the group ring of order \(d\) has the three-term coefficient sums zero. Multiplication by \(u^d-1\) identifies it with
\[
        \mathbf Z_3[u]/(1+u^d+u^{2d})=\mathbf Z_3[\zeta].
\]
Indeed its image is the projection kernel and its annihilator is the ideal of \(1+u^d+u^{2d}\), by cancellation in the polynomial ring. Translation on coefficients by \(k\) is multiplication by \(\zeta^k\). The unique exponent \(k\bmod 3^h\) with \(\chi(g)\equiv\pm4^k\bmod3^{h+1}\) is \(\ell(\chi(g))\bmod3^h\). Tensoring with \(T(n)\) gives exactly the arrays and action in the target.

The condition on a cocycle with domain the \(i\)-th subgroup is tested only there. Its restriction to the \(j\)-th subgroup must agree modulo a coboundary with the sum of the \(3^{j-i}\) translates of a class there. A lift with \(\chi(\sigma)=4^{3^i}\) exists and generates the indicated relative quotient. Restriction is injective since the lattice has no invariants on the \(j\)-th subgroup. Thus the condition is precisely membership in the corestriction image. Counting the cosets on cocycles gives the same index as on cohomology. For the finite kernel test use \(\mathcal O/3=\mathbf F_3[t]/(t^e)\) with \(t=\alpha-1\). The equation \((\gamma_i-\alpha)y=0\) there is the cyclic recurrence of the statement. Its solutions are \(I_i/3S_i\), and summing coefficients over the fibers is group-ring projection.
