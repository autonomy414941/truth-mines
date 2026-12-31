# Translates and the first failure of primitivity

We prove the specialization assertions in [the statement](README.md) using [the norm-system calculation](cohomology.md). The algebra below applies to arbitrary odd \(p\), \(D\ge1\) and \(h\ge1\). Write \(q=p^h,\ H=\langle\sigma\rangle\) of order \(q,\ A=\mathbf Z_p[H],\ N=\sum_{a=0}^{q-1}\sigma^a\). Use distinct \(y_i\in p\mathbf Z_p\setminus\{0\}\) for \(1\le i\le m\). In the arithmetic examples \(p=5\) and \(y_i=6^{b_i}-1\) with positive distinct Hecke powers \(b_i\). Put
\[
 d_i=v_p(y_i),\quad E=\sum_i d_i,\quad Q(Y)=\prod_i(Y-y_i),
 \qquad z_i=(1+y_i)\sigma^{-1}-1 .
\]
The source is \(I=(p^D,Z)\subset\mathbf Z_p[[Z]]\). An allowed set of translates \(U\subseteq\{0,\ldots,q-1\}\) gives the tuple
\[
                     \sum_{a\in U}\sigma^a F_a(z_i),\qquad F_a\in I.      \tag{7}
\]
Each \(F_a\) is fixed for the whole list. A translate here is by a constant finite group element **after** twisting. Translating a system in the tower before twisting would just replace it by another single system.

## One system

Define the polynomials and scalars
\[
 P_i(Z)=\sum_{a=0}^{q-1}\left(\frac{1+Z}{1+y_i}\right)^a,\quad
 P=\prod_iP_i,\qquad c_i=\prod_{j\ne i}P_j(y_i).
\]
The scalars \(P_i(0)\) and \(P_j(y_i)\) for \(i\ne j\) have valuation \(h\) by the valuation of the geometric sum on \(1+p\mathbf Z_p\). In particular \(v_p(c_i)=h(m-1)\).

A specialization \(F(z_i)\) is invariant exactly when all its nontrivial character values vanish. Equivalently the series \(F\) vanishes at \((1+y_i)\zeta-1\) for all nontrivial \(q\)-th roots of unity \(\zeta\). These points from the different \(i\) are distinct because \(1+p\mathbf Z_p\) is torsion-free. They are precisely the roots of \(P\). Its leading coefficient is a unit and its reduction is \(Z^{m(q-1)}\) modulo \(p\). By Weierstrass division the simultaneous vanishing therefore says \(F=P G\) for some integral series \(G\). Conversely \(P_i(z_i)=N\), so
\[
             F(z_i)=N\, c_i G(y_i),\qquad
             F\in I\ \Longleftrightarrow\
                    G(0)\in p^{(D-mh)_+}\mathbf Z_p .                  \tag{8}
\]
Multiplication by a single fixed translate in (7) changes none of these conditions, since \(N\) is invariant.

Thus for prescribed \(t_iN\), interpolate the values \(t_i/c_i\) by the polynomial \(g_1\) of degree \(<m\). A system exists if and only if
\[
            g_1\in\mathbf Z_p[Y],\qquad
            v_p(g_1(0))\ge\min(E,(D-mh)_+).
\]
Indeed divide \(G\) by \(Q\) and adjust the constant by \(Q(0)\) times a scalar. The minimum possible coefficient valuation at \(i\), with the other invariant values free, is
\[
                      h(m-1)+\min(d_i,(D-mh)_+).                    \tag{9}
\]
For sharpness at that component take \(G=p^{(D-mh)_+}\) or \(G=Z\). When \(D\le h\) the choice \(G=1\) attains (9) at every component. A single system invariant at infinitely many distinct weights is zero by the same root argument and preparation for a nonzero integral series.

## All translates

Put \(R=A[[Y]]\) and map \(1+Z\mapsto(1+Y)\sigma^{-1}\). This identifies \(R\) with \(\mathbf Z_p[[Z]][H]\) by the inverse substitution \(1+Y\mapsto(1+Z)\sigma\). The substitutions converge in the local topologies because the augmentation ideal modulo \(p\) is nilpotent. Consequently (7) with all translates is the evaluation of the ideal
\[
                        J=IR=(p^D,Y-(\sigma-1)).
\]
In particular every class in \(J\) is a sum of actual systems and their translates.

Let \(g\) interpolate the \(t_i\) in degree \(<m\). An element of \(R\) evaluating to \(t_iN\) at all \(y_i\) exists exactly when \(g\) is integral, and the possible elements are
\[
                             N g(Y)+Q(Y)V(Y),\quad V\in R,
\]
by coefficientwise division by \(Q\). In \(R/J\) put \(T=\sigma-1\), so \(Y=T\) and \(NT=0\). Such a lift in \(J\) exists exactly when
\[
     g(0) N\in(p^D,Q(T))\subset A .
\]
The [norm calculation (6)](smith.md#the-exact-norm-calculation) proves that the joint criterion is
\[
                  g\in\mathbf Z_p[Y],\qquad v_p(g(0))\ge C_D.         \tag{10}
\]
Here \(C_D\le E\) also follows directly by multiplying \(N\) by \(Q(T)\).

The least valuation at \(i\) is \(\min(d_i,C_D)\), using a constant or \(Y\). For \(m=1\) use \(C_D\le E=d_1\). The index of the simultaneous tuples in the product of finite invariant lattices, expressed as its base \(p\) logarithm, is
\[
    \sum_{i<j}v_p(y_i-y_j)+C_D-\sum_i\min(d_i,(D-h)_+).             \tag{11}
\]
Indeed the evaluation determinant is Vandermonde, the constant term has the extra index \(p^{C_D}\), and (E) gives the last correction. The proof uses the coordinates in (C). Applying an order unit to a tuple preserves each invariant lattice.

## Which sets of translates suffice?

Assume \(m\le q\). Form the matrix
\[
             B_U=\left(\binom{a}{j}\bmod p\right)_
                      {0\le j<m,\ a\in U}.
\]
If it has row rank \(m\), the set \(U\) realizes **every** tuple allowed by (10). In fact after reducing modulo \(Q(Y)\) in \(R\), the elements \(\sigma^a\) for \(a\in U\) generate \(R/(Q)\) as a module over \(\mathbf Z_p[[Z]]\). To see this, the module is finite since \(R\) is free of rank \(q\) over that ring. Modulo \((p,Z)\) it becomes
\[
             \mathbf F_p[Y]/(Y^m,Y^q)=\mathbf F_p[Y]/Y^m
\]
with \(\sigma=1+Y\). The matrix is precisely the coefficient matrix of the proposed generators there, so Nakayama gives the assertion. Multiplying by \(I\) proves it for \(J\). In particular \(U=\{0,1,\ldots,m-1\}\) works by triangularity.

Conversely suppose (7) is invariant at all weights and at least one \(t_i\) is a unit. By (10) the interpolant is integral, and \(g(0)\) is a unit because \(y_i\equiv0\bmod p\). Reduce the equality in \(R/(Q)\) modulo \(p\), giving
\[
         \mathbf F_p[Y,Z]/(Y^m,Z^q).
\]
Indeed \((1+Y)^q=(1+Z)^q\) and \(m\le q\). The term from position \(a\) is \((1+Y)^a\) times a function of \(Z\) only. The target in these coordinates is
\[
       g(Y)\frac{(Y-Z)^{q-1}}{(1+Z)^{q-1}}
        =\frac{g(Y)}{(1+Z)^{q-1}}\sum_{j=0}^{m-1}Y^j Z^{q-1-j}.
\]
The equality uses the geometric sum in characteristic \(p\). Its coefficient matrix on the bases in \(Y,Z\) has rank \(m\), because the two unit factors are invertible changes of basis and the displayed monomials use distinct exponents in each variable. All its columns must lie in the span of \(B_U\). This proves necessity. The rank condition involves the positions themselves, so cardinality alone can be insufficient. For instance if \(m=2,\ h>1\), positions \(0,p\) fail.

If \(D\le h\), each finite invariant lattice has basis \(N\). Formula (6) gives the first jump at \(m=p^{h-D+1}\), from the term \(j=D-1\). Before it, taking \(g=1\) gives a simultaneous primitive tuple. Hence the least number of positions is exactly \(m\), and a prescribed set works precisely under the matrix test. At and after the jump no set works. In particular all the superset obstructions concern actual systems while the individual primitive targets exist.

For \(D=1\) the first failure also has a short explicit witness. For \(m<q\), take \(T=\sigma-1\) and
\[
                     N-Q(Y)T^{q-1-m}\in R.
\]
Its values are all \(N\). It belongs to \(J\), since modulo \(p,Y-T\) it reduces to \(T^{q-1}-T^m T^{q-1-m}=0\). At \(m\ge q\) the correction by \(Q\) is always zero modulo \(p,Y-T\), whereas \(N=T^{q-1}\) is nonzero there. The constant \(pN\in J\) realizes the sharp loss.
