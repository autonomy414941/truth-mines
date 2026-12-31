# From global cohomology to the three lattices

We use the notation in [the statement](README.md). The key distinction is between the image of \(\bigwedge^r W_n\) in its rational line, the Rubin bidual \((\bigwedge^r W_n^*)^*\), and the full inverse determinant of the complex. In general even reflexivity of the ordinary exterior image does not identify it with the Rubin bidual.

## A single column at every weight

Write \(U=G_{k,S}\). Its maximal pro-\(p\) quotient is free of rank \(r+1\). Indeed the kernel has no invariant homomorphism to \(\mathbf F_p\), since its normal index-\(p\) kernel would give a larger pro-\(p\) quotient. Hence inflation in degree two is injective on the trivial residual coefficient, and the vanishing hypothesis gives freeness. The generator count is the global Euler characteristic. The comparison with the free group is now an isomorphism in all degrees on the residual coefficient. The groups have cohomological dimension at most two at this odd prime. Dévissage by trivial residual factors and passage to inverse limits of finite modules give the same conclusion for the Shapiro modules below. Here each action on a finite coefficient quotient factors through a finite \(p\)-group, and the relevant finite cohomology groups satisfy the Mittag-Leffler condition.

Choose free generators \(g_0,\ldots,g_r\) with \(\ell(g_0)=1\) and \(\ell(g_i)=0\) for \(i>0\). Put \(\gamma=\bar g_0\in H\). The other images generate \(H_0\). They can be chosen to generate the \(t\) independent cyclic factors \(H_i=\langle s_i\rangle\) of \(H_0\), with the remaining images trivial. To see this, split the surjection to \(\mathbf Z_p\) in the abelianization and apply elementary divisors to the kernel mapping onto \(H_0\). Lift the resulting basis. Its reduction is a Frattini basis, so the lifts are free generators. In particular \(t\le r\). The element \(\gamma\) need have order \(p^b\) only modulo \(H_0\).

Use the Shapiro module with action \(g\mapsto(1+X)^{\ell(g)}\bar g^{-1}\) and select the identity coefficient after restriction. The resulting group action on cohomology is the usual one. Evaluation of a cocycle on the chosen generators gives the global complex in degrees zero and one. Rescaling rows by units of \(R\), it is
\[
    R\xrightarrow{w}R^{r+1},\qquad
    w=(f,y_1,\ldots,y_t,0,\ldots,0)^{\mathsf T},\quad
       f=(1+X)\gamma^{-1}-1,\quad y_i=s_i-1.                        \tag{5}
\]
Its specialization at \(x_n\) has the identical description over \(S_H\). In both cases \(f\) is a non-zero-divisor even after killing any subgroup of \(H\). This follows by evaluating characters, since \(1+x_n\) is not a root of unity. Thus there is no cohomology except the cokernel, \(W\) or \(W_n\).

Use the inverse determinant coordinate given by adjoining \(w\) as the first column to \(r\) lifted classes and taking determinant. This convention gives the full order for the inverse determinant, while the image of the ordinary exterior power is the ideal
\[
          J=(f,y_1,\ldots,y_t),\qquad J_n=J(x_n).                   \tag{6}
\]
Indeed its generating determinants are precisely the entries of \(w\) up to sign. The same coordinate is used on the biduals after passing to the generic algebra in each case. The zero rows after the first \(t+1\) add free summands and may be suppressed in the top exterior calculations.

## Over the weight algebra

There is an isomorphism
\[
                 R/J=\mathbf Z_p[H/H_0],\qquad X\mapsto\bar\gamma-1.
                                                                    \tag{7}
\]
Here \(\bar\gamma\) generates \(H/H_0\). Power series evaluation converges since \(\bar\gamma-1\) is topologically nilpotent. This quotient, as a \(\Lambda\)-module, is \(\Lambda/((1+X)^{p^b}-1)\). Thus \(J\) is finite free over \(\Lambda\) by the two free presentations and locality of \(\Lambda\).

We claim
\[
                              \mathcal B=J .
\]
The coefficient-of-identity pairing identifies \(R\) with its \(\Lambda\)-dual, so \(\operatorname{Hom}_R(-,R)\) on finite modules is also \(\Lambda\)-duality. Such duals are reflexive over the two-dimensional regular local ring \(\Lambda\), for instance by dualizing a free presentation and using depth. Hence we can check the equality in codimension one over \(\Lambda\). At the prime \((p)\), \(f\) is a unit after localization since modulo \(p\) its augmentation \(X\) is invertible there and the augmentation ideal is nilpotent. The column splits. At every other height-one prime \(p\) is invertible and the finite group algebra is étale, locally a product of discrete valuation rings after completion. There the top Rubin bidual equals the ordinary exterior image in the rational line by elementary divisors. These comparisons prove the claim. Equivalently both lattices are the intersections of their localizations.

Each element of the universal bidual is therefore represented by an ordinary exterior sum, and specialization in this coordinate gives precisely \(J_n\). It is well-defined on the bidual, as two sums with the same determinant have zero difference also after evaluation. Moreover \(J/(X-x_n)J\simeq J_n\) since \(X-x_n\) is regular on (7). This explains the specialization map without using an incorrect general commutation of exterior biduals with base change.

## At a finite weight

In this section \(A=S_H\), \(f=f(x_n)\), \(x=x_n\), \(d=d_n\). Let
\[
 N_i=\sum_{g\in H_i}g,\quad N_P=\prod_{i\in P}N_i,\quad N_0=N_{[t]}.
\]
When \(t=0\), the finite bidual is \(f A=J_n\), by the free summands and the torsion summand \(A/fA\) in the presentation. For \(t\ge1\) define the integral ideal
\[
     F=\sum_{P\subsetneq[t]} N_P (f,y_i:i\notin P)^{t-1-|P|}.      \tag{8}
\]
For \(t=1\) this is \(A\). There is an equality in \(\mathbf Q_p[H]\) and a perfect duality of finite modules
\[
 \mathcal B_n=(F+A N_0/f)^{-1},\qquad
                    (\mathcal B_n/J_n)^\vee\simeq A/F .             \tag{9}
\]
Here \(I^{-1}=\{z:zI\subseteq A\}\). On the right we use the product pairing, or apply the involution if the contragredient convention is used.

To prove this, the dual of the cokernel of the active column is the module of row relations on \(f,y_1,\ldots,y_t\). These are generated by the Koszul rows \(w_i e_j-w_j e_i\) and the norm rows \(N_i e_i\) for \(1\le i\le t\), with \(w_0=f\). Indeed reduction modulo the \(y_i\) shows the first coefficient is in their ideal since \(f\) acts injectively on \(A/(y_i)\). Subtract the Koszul rows with index zero. The remaining presentation is the ordinary tensor product of the cyclic periodic resolutions over \(\mathbf Z_p[H_0]\), extended to \(A\), which is free over that order.

Evaluate \(t\) such row relations on the rational determinant line. Their scalar on the coordinate is the determinant after deleting column zero divided by \(f\), as follows by testing on \(e_1,\ldots,e_t\). If the selected norm rows have indices \(P\), they contribute \(N_P\), leaving the other columns. One may set \(y_i=0\) for \(i\in P\). The nonzero remaining rows are scalar coordinate rows with coefficient \(f\), and the edge boundary on the remaining variables. Selecting \(j\) edge rows gives the usual \(j\)-minors on a set of \(m=t-|P|\) variables and \(f^{m-j}\). For \(m>0\) the edge rows have rank at most \(m-1\) over the formal function field. Every monomial of degree \(j\le m-1\) in the remaining variables occurs up to sign, by the [rooted forest construction](../IwasawaSyzygyMinors/README.md#two-triangular-constructions). Fill unused columns with scalar rows. These contributions after division by \(f\) give (8). The all-norm choice gives \(N_0/f\). Testing the lattice against the exterior power of the dual proves the first assertion of (9).

For the second, \(J_n^{-1}=A+A N_0/f\). To see this, if \(f z=a\in A\), the remaining requirements are \(y_i a=0\) in \(A/fA\). The common annihilator there is the image of \(A N_0\). Use the exact sequence
\(0\to A\xrightarrow{f} A\to A/fA\to0\)
and \(H^1(H_0,A)=0\) by freeness over the smaller group ring. Thus invariants lift and are exactly the claimed image. Also \(A\cap A N_0/f=A N_0\), since \(f\) is regular and \(A^{H_0}=A N_0\). This intersection belongs to \(F\). Now the identity coefficient of a product taken modulo \(\mathbf Z_p\) gives the perfect pairing of the two quotient lattices. Indeed the pairing is unimodular on \(A\), and testing against an ideal is equivalent to testing all translates. This proves (9).

## Invariant lines

In (7) the image of \(N\) is \(p^h\) times the norm of \(H/H_0\). Thus in the universal lattice a multiple \(t(X)N\) is possible exactly when \(t(0)=0\). At weight \(n\) the quotient by \(J_n\) is \(\mathbf Z_p/((1+x)^{p^b}-1)\) with \(\gamma\mapsto 1+x\). The image of \(N\) is
\[
                    p^h\,\frac{(1+x)^{p^b}-1}{x}.
\]
Consequently \(J_n^H=p^{(d-h)_+}\mathbf Z_p N\).

To test \(aN\) against the finite exterior functionals, take augmentations of their ideal. This has valuation
\[
                 -d+\sum_{j=1}^t\min(d,h_j) .
\]
Indeed each of the \(t\) factors before dividing by \(f\) can give either \(p^{h_j}\) or \(x\), and every choice occurs. All \(y_j\) augment to zero. For \(t=0\) the same valuation comes from \(1/f\). This proves (1), including the possibly negative exponent of the finite bidual. For example \(H_0=C_p^2,\ d=1\) gives \(p^{-1}\mathbf Z_pN\) in the bidual, \(\mathbf Z_pN\) after unrestricted specialization, and \(p\mathbf Z_pN\) by specialization of universal invariants.
