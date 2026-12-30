# Restriction to one fixed algebraic extension

Continue with [the general setup](README.md) and [(6)](common-kernel.md). Work in one branch \(\epsilon\) and let \(x\in p^b\mathbf Z_p\) be **any** parameter, so that integer weights correspond to \(x=(1+p^b)^n-1\). Write \(T_x\) for the resulting lattice and \(V_x=T_x[1/p]\). For \(\mathcal E/K\) an algebraic extension inside a fixed algebraic closure, put \(D=G_{\mathcal E}\subset G_K\). Neither Galoisness nor a ramification restriction is assumed. Define \(R_x(E)\) and \(\mathcal D_x(\mathcal E)\) by the formulas in the statements with \(T_x\) in place of \(T(n)\).

## Finitely many rows

Write \(P=\Lambda^m\), \(\Lambda=\mathbf Z_p[[X]]\), and \(A=A_1\) for the cochain matrix in (6). Denote by \(C(g)\) the \(d\) rows of the cochain map at \(g\in G_K\), and by \(B(g)\) the \(d\) rows of the family action of \(g\) minus the identity. Each has coefficients in \(\Lambda\). Form a finite matrix
\[
                           [C\ \ B]
\]
by choosing finitely many rows from the pairs \([C(g)\ \ B(g)]\) for \(g\in D\) generating their entire \(\Lambda\)-row span. This is possible by Noetherianity. Let \(l\) be the row count. Also choose a matrix \(B^0\) of generators of the row span of \(B(g)\) for \(g\in G_K\). The matrices depend on the tower and choice of branch. Finiteness is an existence assertion even if the extension is given without effective generators.

At \(x\) put
\[
  Z_x=\ker A(x),\qquad
  L_x=\mathbf Z_p^l/\big(\operatorname{im}_{\mathbf Q_p}B(x)\cap\mathbf Z_p^l\big).
\]
The cochain map identifies \(Z_x\) with integral cocycles. Let \(B^{\rm sat}_x\subseteq Z_x\) denote the intersection with the space of rational global coboundaries. Then \(R_x(K)=Z_x/B^{\rm sat}_x\). Consider
\[
           \phi_x:R_x(K)\longrightarrow L_x,\qquad
                         v\longmapsto [C(x)v]                         \tag{20}
\]
using a representative of \(v\). It is well defined since a rational global coboundary has evaluations in the rational column space of \(B(x)\).

The defect in question equals
\[
     \mathcal D_x(\mathcal E)
       = \{v\in R_x(K)[1/p]: \phi_x[1/p](v)\in L_x\}/R_x(K).           \tag{21}
\]
In fact a rational cocycle \(c\) becomes integral in degree-one cohomology modulo torsion over some finite subfield exactly when there is \(z\in V_x\) such that
\[
                          c(g)-(g-1)z\in T_x\qquad(g\in D).
\]
Necessity follows by restricting an integral representative. Conversely the zero set of this adjusted cocycle modulo \(T_x\) is an open subgroup containing \(D\), by continuity and the cocycle identity. Its fixed field is a finite subfield of \(\mathcal E\). On this subgroup the adjusted cocycle has integral coefficients and is zero on inertia outside the allowed places, hence defines the required class. Here rational cohomology is the localization of integral cohomology by compactness of the cochain domains. The finite paired rows test exactly this condition, including the use of a **single** \(z\) on all of \(D\). This proves (21).

Let \(r_x\) be the rank of \(R_x(K)\), \(k_x\) the rank of \(\phi_x\), \(u_x=r_x-k_x\), and let \(s_1(x)\le\cdots\le s_{k_x}(x)\) be the nonnegative exponents of its nonzero Smith factors, including zero exponents. Then
\[
  \mathcal D_x(\mathcal E)\simeq
          (\mathbf Q_p/\mathbf Z_p)^{u_x}\ \oplus\
                  \bigoplus_{i=1}^{k_x}\mathbf Z/p^{s_i(x)} .         \tag{22}
\]
In particular the unbounded directions are exactly the rational kernel of restriction to \(D\) in degree one. A direction here means a whole \(\mathbf Q_p\)-line of classes satisfying the numerator of (21).

## Computing the exponents before taking a quotient

All required ranks and exponents can be read from power-series minors. Write \(\alpha=\operatorname{rank}A(x)\), \(\eta=\operatorname{rank}B(x)\), \(\eta_0=\operatorname{rank}B^0(x)\), so \(r_x=m-\alpha-\eta_0\). In
\[
                          \begin{pmatrix}A(x)&0\\ C(x)& B(x)\end{pmatrix}
\]
take the minimum valuation \(m_j(x)\) of minors of size \(\alpha+\eta+j\) with **exactly** \(\alpha\) rows from the top and \(\eta\) columns from the right. Use \(+\infty\) for zero determinants or no minors, and determinant one in size zero. Then
\[
  k_x=\max\{j:m_j(x)<\infty\},\qquad
             \sum_{i=1}^j s_i(x)=m_j(x)-m_0(x)\quad(0\le j\le k_x).     \tag{23}
\]
In particular this calculation imposes the saturated rather than the unsaturated coboundary condition.

To prove it, use independent integral changes of basis on the two row blocks and the two column blocks. These preserve the ideals of the indicated minors by multilinearity and invertibility. Put \(A(x)\) and \(B(x)\) separately in Smith form. In every nonzero indicated minor the top rows must include all the \(\alpha\) pivots of \(A(x)\), with their columns, and the right columns must include all the \(\eta\) pivots of \(B(x)\), with their rows. Expanding there leaves precisely the \(j\)-minors of the submatrix of \(C(x)\) on the kernel columns of \(A(x)\) and the rows remaining modulo the saturated image of \(B(x)\). Its nonzero Smith factors are unchanged by dividing the source by the saturated global coboundaries on which the map is zero. This gives (23), including the case of no nonzero factors.

## Variation and the Lie condition

The matrix entries are integral power series. The nonzero minors of all sizes and all the indicated types have at most finitely many zeros on the disk by preparation. Away from the resulting finite set the ranks and the finite exponents are locally constant. At each point \(x_0\), on a sufficiently small punctured disk, each nonzero power series among these minors has valuation \(c+t v_p(x-x_0)\) with \(t\) its order there. This follows by factoring out its first power of \(X-x_0\). Any finite minimum of such functions is eventually affine, so by (23) each finite exponent is eventually of the form
\[
                           c_i+b_i v_p(x-x_0),\qquad b_i\in\mathbf Z_{\ge0}. \tag{24}
\]
The slopes are nonnegative by nonnegativity at arbitrarily close points. They are in increasing order, with ties allowed. The value at the center itself is computed by (23) with the actual ranks there. In weight coordinates \(x=(1+p^b)^z-1\) one has \(v_p(x-x_0)=b+v_p(z-z_0)\).

Suppose now \(\mathcal E/K\) is Galois with compact \(p\)-adic Lie group \(\mathcal G\). The joint image \(P\) of \(G_K\) in \(H\times\mathcal G\) is a compact \(p\)-adic Lie group. If a rational class is zero on \(D\) in cohomology, it is zero pointwise on \(D\cap N=\ker(G_K\to P)\). Hence it inflates from \(H^1(P,V_x)\), by the cocycle formula. Inflation from \(G_{K,S}\) to \(G_K\) is injective in degree one. By [(10)](quadratic.md) this forces \(u_x=0\) off a finite set of parameters. No semisimplicity is needed.

The [dimension theorem](lie-towers.md) gives a further constraint on the slopes, including a criterion ensuring uniform boundedness. [Finite matrix tests](checks/profile.py)
