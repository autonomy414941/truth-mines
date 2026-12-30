# From the dual complex to the degree expansion

We prove (1) and (2) of [Theorem A](README.md) from [the exact quotient formula](degree.md). Work in a single branch, suppress its subscript, and write \(\ell_p\) for \(\mathbf Z_p\)-length. Thus the branch contribution to \((\log_p h(a))/d\) is the length of the simultaneous reduction of \(Y\) in the free targets \((Y/(X-x_n)Y)_{\rm tf}\) modulo \(p^a\). The points \(x_n\) in the branch are distinct and dense in \(p\mathbf Z_p\), since \(p-1\) is a unit and \(1+p\) generates \(1+p\mathbf Z_p\).

## The finite cokernel

Retain \(R=\ker A\), \(M=\operatorname{coker} A\), \(Y=\operatorname{coker} A^*\). Then \(R\) is free of rank \(r\). Indeed \(P/R\) is \(p\)-torsion-free, so \(R/pR\) embeds in \(P/pP\) and is free over the discrete valuation ring \(\mathbf F_p[[X]]\). Lift a basis and use Nakayama to generate \(R\). A relation reduces to zero modulo \(p\) and can be divided by \(p\) repeatedly, so is zero.

Dualize the two exact sequences obtained by breaking \(P\to Q\) at its image. The result is
\[
  0\longrightarrow\operatorname{Ext}^1_\Lambda(M,\Lambda)
   \longrightarrow Y\longrightarrow R^*
   \longrightarrow D=\operatorname{Ext}^2_\Lambda(M,\Lambda)
   \longrightarrow0.                                                \tag{7}
\]
In detail, the cokernel of \(Q^*\to(\operatorname{im} A)^*\) is the first Ext group, and the cokernel of \(P^*\to R^*\) is \(\operatorname{Ext}^1(\operatorname{im} A,\Lambda)=D\). The first Ext group is torsion by passage to the fraction field. Write \(Y_{\rm tor}\) for the \(\Lambda\)-torsion of \(Y\). Then \(U=Y/Y_{\rm tor}\) identifies with the image in \(R^*\simeq\Lambda^r\).

The ring \(\Lambda\) is a complete two-dimensional regular local ring. Local duality identifies \(D\) with the Matlis dual of the maximal finite submodule \(F=H^0_{\mathfrak m}(M)\). In particular \(D\) is finite and
\[
              \ell_p(D/(X-x)D)=\ell_p(F[X-x]) .                       \tag{8}
\]
Only length duality is needed. Equivalently, \(M/F\) has depth at least one if nonzero, so has projective dimension at most one by Auslander–Buchsbaum. Thus \(D=\operatorname{Ext}^2(F,\Lambda)\). The two-element Koszul resolution of the residue field shows that this contravariant functor on finite modules is exact and length preserving, giving (8) from the kernel and cokernel of multiplication. This also shows that if \(\mathfrak m F=0\) then \(D\cong\mathbf F_p^{\dim F}\).

For \(x\in p\mathbf Z_p\) write \(L_x=U(x)\subset\mathbf Z_p^r\) for the lattice obtained by evaluation in \(R^*\). The free quotient of \(U/(X-x)U\) is exactly this image. The kernel before killing torsion is a quotient of \(D[X-x]\), which is finite. The cokernel is \(D/(X-x)D\). Thus
\[
          [\mathbf Z_p^r:L_x]=|F[X-x]|,\qquad p^c\mathbf Z_p^r
                                      \subseteq L_x\subseteq\mathbf Z_p^r
\]
for a fixed \(c\), for example any \(c\) killing \(D\) by \(p^c\). Modulo \(p^c\), evaluating integral power series depends only on \(x\bmod p^c\). Hence the lattices \(L_x\) are locally constant, even as embedded lattices.

## The exceptional weights

Put \(Z_x=\ker A(x)\). Reduction modulo \(X-x\) in the free complex gives
\[
           0\longrightarrow R/(X-x)R\longrightarrow Z_x
                    \longrightarrow M[X-x]\longrightarrow 0.
\]
Thus the rank excess \(t_x=\operatorname{rank}_{\mathbf Z_p}Z_x-r\) is \(\operatorname{rank}_{\mathbf Z_p}M[X-x]\). It is positive at only finitely many \(x\) in the disk. A nonzero maximal-rank minor of \(A\) has finitely many zeros there by power-series preparation, and if \(A\) has rank zero there is no jump.

The free target \(Z_x^*\) in (4) maps surjectively to \(L_x\) by \(Y\to U\). Its kernel \(K_x\) is free of rank \(t_x\). Away from the finite exceptional set of tested points this is an isomorphism. Choose integral splittings at the exceptional points. In the product of all targets modulo \(p^a\), the length of the image of \(Y\) equals the length of the simultaneous image of \(U\) in \(L_x/p^a L_x\), plus
\[
                            a\sum_{x\ \mathrm{tested}}t_x+O(1).      \tag{9}
\]
Indeed the extra part can have at most this linear term, and the image of \(Y_{\rm tor}\) in \(\bigoplus_x K_x\) has finite index. To see this last fact, invert \(p\). Right exactness gives surjectivity to each kernel after inversion, and the distinct linear factors \(X-x\) are pairwise comaximal in \(\Lambda[1/p]\), giving joint surjectivity by interpolation. This proves (9). When all \(t_x=0\) the extra part is exactly zero.

## A lattice version of the evaluation count

Define
\[
 B_L(a)=\{f\in\Lambda^r: f(py)\in p^a L_{py}
                                  \text{ for all }y\in\mathbf Z_p\}.
\]
By density and local constancy the same condition is obtained using the tested weights alone. Put \(I_a=\{f\in\Lambda:f(py)\in p^a\mathbf Z_p\ \forall y\}\), so
\[
                      I_{a+c}^r\subseteq B_L(a)\subseteq I_a^r .
\]
Here a superscript \(r\) denotes a direct product of \(r\) copies. The length sought for \(U\) is \(\ell_p(U/(B_L(a)\cap U))\). This differs from \(\ell_p(\Lambda^r/B_L(a))\) by at most \(\ell_p D\), by (7). The precise correction is \(\ell_p(\Lambda^r/(U+B_L(a)))\), subtracted.

Write \(d_j=d_{p,j}\), \(P_j(X)=\prod_{0\le i<j}(X-pi)\). The \(P_j\) up to degree \(b-1\) are a triangular integral basis for polynomials of degree less than \(b\), and \(X^b\) vanishes on the disk modulo \(p^b\). The relation
\[
                         P_j(py)=p^j j!\binom yj
\]
together with the unit triangular binomial-value matrix at \(0,1,\ldots,b-1\) gives
\[
                    \ell_p(\Lambda/I_b)=C_p(b).
\]
The binomial functions are integral and continuous by density. This part alone handles a free \(Y\) without exceptional weights.

For the varying lattice, the extra length \(\ell_p(I_a^r/B_L(a))\) is the length of the projection of the normalized functions \(p^{-a}f(py)\), \(f\in I_a^r\), to the variable quotients \(\mathbf Z_p^r/L_{py}\). Modulo \(p^c\) these normalized functions contain every vector of binomial polynomials of degrees less than \(J=J_p(a)\), and are contained among those of degrees less than \(J+c\). Indeed expand in the \(P_j\) through degree \(a+c-1\). For \(d_j\le a\) the normalized coefficient is arbitrary. For \(d_j\ge a+c\) it vanishes, and the \(d_j\) are strictly increasing. If \(c=0\) there is nothing to count.

Here is the needed uniform count, including the effect of nonconstant lattices. Let \(V_b(e)\) be the module of functions on \(\mathbf Z_p\) modulo \(p^e\) spanned by \(\binom yj\) for \(0\le j<b\), of length \(eb\). Choose \(q=p^k\) so \(L_{py}\) is constant on every residue ball modulo \(q\). For \(1\le e\le c\) the restriction of \(V_b(e)\) to a single ball has length
\[
                               eb/q+O(1) .                            \tag{10}
\]
Translation preserves this module by the binomial addition law, so the length is the same on every ball. Restricting to all the balls gives the lower bound \(eb/q\). Conversely the indicator of a ball is a binomial polynomial modulo \(p^e\) of degree less than \(eq\). On \(q\)-periodic functions the \(q\)-th forward difference maps into \(p\) times the functions by the binomial theorem modulo \(p\). Thus the \(eq\)-th difference is zero modulo \(p^e\), giving the claimed polynomial by Newton interpolation on the nonnegative integers and continuity. Products of integral binomial polynomials have integral binomial expansions of degree at most the sum, as seen by forward differences. Gluing the individual restrictions by these indicators puts their entire direct sum inside \(V_{b+eq}(e)\), giving the upper bound. This proves (10).

On each ball diagonalize \(L_{py}\) by a constant invertible change over \(\mathbf Z_p\), writing its elementary exponents as \(e_i\in[0,c]\). The local contribution from \(V_b(c)^r\) has length \(b(\sum_i e_i)/q+O(1)\) by (10). The joint length is bounded above by the sum of these lengths. For the matching lower bound use degree cutoff \(b-cq\) on individual balls, lift the local answers and glue with indicators at precision \(c\). This realizes their direct sum with cutoff \(b\) when \(b\ge cq\). Hence the projection of \(V_b(c)^r\) has length
\[
                     b\int_{\mathbf Z_p}\ell_p(D/(X-py)D)\,dy+O(1).
\]
Use \(b=J\) and \(b=J+c\) and the preceding inclusions, then (8). Together with (9) and (6) this gives (1). In particular \(J_p(a)=\frac{p-1}p a+O(\log(a+1))\) by Legendre's formula. Keeping \(J_p(a)\) unexpanded in (1) gives a bounded remainder.

## Lower bound, equality and the exact small finite term

The unconditional lower bound on the branch is \(r C_p(a)\). Use the points \(0,p,2p,\ldots\), permissible for the \(L\)-part by density. At the \(j\)-th point, elements of \(P_j U\) vanish at all preceding points and give \(p^j j! L_{pj}\) at this one. They add length at least \(r(a-d_j)_+\). This proves the bound by successive kernels. When \(F\ne0\), each element \(X-py\) acts nilpotently on \(F\), so \(s>0\). Any nonzero \(s\) or \(t\) therefore gives an unbounded excess by (1).

If \(\mathfrak m F=0\), let \(l=\dim_{\mathbf F_p}F\). After a constant basis change, \(U\) in \(\Lambda^r\) is \(\mathfrak m^{\oplus l}\oplus\Lambda^{r-l}\) by (7). Each of the first \(l\) coordinates has evaluation lattice \(p\mathbf Z_p\), so the image length from one is
\[
                     \ell_p(\mathfrak m/I_{a+1})=C_p(a+1)-1.
\]
Here \(I_{a+1}\subset\mathfrak m\) by evaluation at zero. The others contribute \(C_p(a)\) apiece. Since \(C_p(a+1)-C_p(a)=J_p(a)\), this proves (2) when \(t=0\), including the case \(F=0\). This finishes both implications of the equality criterion.
