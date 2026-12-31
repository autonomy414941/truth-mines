# Simultaneous invariant interpolation in higher Tate twists

An integral class at one weight may be primitive on the invariant regulator line and may itself be the specialization of a class over the weight algebra. Can a single such class be primitive on two invariant lines at distinct weights? We compute the obstruction for finite abelian \(p\)-extensions over fields with vanishing residual global \(H^2\). The answer can be negative with no \(H^2\) at any weight. The lift is allowed to be noninvariant.

Here is an instance. Use the [mixed-signature dihedral example](../MixedDihedralETNC/README.md) and write \(C\) for the quartic field, \(L\) for the sextic extension of the real quadratic base and \(H=\operatorname{Gal}(L/C)=C_3\). For every even \(n\ge2\) let
\[
    V_n= (K_{2n-1}(\mathcal O_L)\otimes\mathbf Z_3)/\mathrm{tors}.
\]
The invariant part \(V_n^H\) is a line. Each element of each such line is obtainable by specialization of an integral degree-one cyclotomic cohomology class. **Whenever a single integral family is invariant modulo torsion at two distinct even weights, it is divisible by three on both invariant lines.** This loss is sharp. At weight two the primitive anti class \(U_2\) from the [signed presentation](../MixedDihedralETNC/audit.md) gives an absolute regulator coordinate on this line. In particular none of its primitive multiples can be part of a simultaneous lift with even the zero class at a second weight. See [arithmetic examples](examples.md).

## Setting

Let \(k\) be a number field, \(r=r_2(k)>0\), \(p\) odd, \(S\) finite containing the \(p\)-adic and infinite places, and assume
\[
                  H^2(G_{k,S},\mathbf F_p)=0 .
\]
Let \(E/k\) be a finite abelian \(p\)-extension unramified outside \(S\), \(H=\operatorname{Gal}(E/k)\), and \(k_\infty\) the cyclotomic \(\mathbf Z_p\)-extension. Write
\[
 H_0=\operatorname{Gal}(E/(E\cap k_\infty))
       \simeq\prod_{j=1}^{t}C_{p^{h_j}},\qquad
 h=\sum_j h_j,\qquad [E\cap k_\infty:k]=p^b .
\]
The \(h_j\) are positive. They can form an empty list. No splitting of \(H\to H/H_0\) is assumed.

Let \(u\) be a topological generator of the image of \(\chi_{\rm cyc}^{p-1}\) over \(k\) and define \(\ell\) by \(\chi_{\rm cyc}^{p-1}=u^\ell\). Use
\[
 \Lambda=\mathbf Z_p[[X]],\quad R=\Lambda[H],\quad S_H=\mathbf Z_p[H],
 \qquad x_n=u^{n/(p-1)}-1,\quad d_n=v_p(x_n)
\]
for \(n\ge2,\ p-1\mid n\). Let \(W\) be the global degree-one cohomology over \(E\), with ramification allowed over \(S\), of the free rank-one \(\Lambda\)-coefficient with action \((1+X)^\ell\). Write \(W_n\) for its degree-one counterpart with coefficient \(\mathbf Z_p(n)\). The latter identifies with \(K_{2n-1}(\mathcal O_E)\otimes\mathbf Z_p\) by Quillen–Lichtenbaum and localization. For a module \(M\) over \(A\), write
\[
  \bigcap_A^r M=(\textstyle\bigwedge_A^r \operatorname{Hom}_A(M,A))^*,
                   \qquad * =\operatorname{Hom}_A(-,A).
\]
Use \(\mathcal B=\bigcap_R^r W,\ \mathcal B_n=\bigcap_{S_H}^r W_n\), with specialization in the common determinant coordinate of [the proof](lattices.md). This coordinate uses a single choice of bases of the cohomology complex, compatible at every weight. All lattices in the statement are inside the respective rational lines. Let \(N=\sum_{\sigma\in H}\sigma\),
\[
              s_i=\sum_{j=1}^t\min(d_i,h_j),\qquad D=\sum_i d_i
\]
where \(x_i,d_i\) abbreviate \(x_{n_i},d_{n_i}\) for a nonempty list of distinct weights \(n_1,\ldots,n_m\).

## Theorems

**I. Three integral lattices.** In the determinant coordinate,
\[
 \mathcal B^H=X\Lambda N,\qquad
 \mathcal B_{n_i}^H=p^{d_i-s_i}\mathbf Z_p N,\qquad
  (\operatorname{sp}_{n_i}\mathcal B)^H
                     =p^{(d_i-h)_+}\mathbf Z_p N.                    \tag{1}
\]
The last lattice is also the invariant part of the image of the ordinary exterior power. The specialization of the universal invariant lattice has exponent \(d_i\). In particular the last two operations in (1) need not commute. For noncyclic \(H_0\) the finite Rubin bidual can be larger than the ordinary exterior image even on invariants. The exponent \(d_i-s_i\) can be negative. We compute the full finite quotient in [the proof](lattices.md).

**II. Exact simultaneous criterion.** The tuples \(t_i N\) in the invariant lines of the finite biduals, with \(t_i\in\mathbf Q_p\), are specializations of one integral element of \(\mathcal B\) if and only if the polynomial \(g\in\mathbf Q_p[X]\) of degree less than \(m\) with \(g(x_i)=t_i\) satisfies
\[
              g\in\mathbf Z_p[X],\qquad
              g(0)\in p^{(D-h)_+}\mathbf Z_p.                       \tag{2}
\]
It follows that the logarithm to base \(p\) of the index in \(\prod_i\mathcal B_{n_i}^H\) is
\[
        \sum_{i<j}v_p(x_i-x_j)+(D-h)_+-\sum_i(d_i-s_i).             \tag{3}
\]
Even if the other values are completely free within their invariant lines, the **exact** loss at component \(i\), in powers of \(p\), is
\[
             \min\{d_i,(D-h)_+\}-d_i+s_i .                         \tag{4}
\]
For infinitely many distinct invariant specializations every component loses \(s_i\). The uniform bound is sharp simultaneously. There is no assumption that the family was invariant to start with.

For example if \(m\ge2\) and each \(d_i\ge h>0\), then each individual invariant lattice is filled by specialization at that weight alone. But a simultaneous invariant tuple necessarily loses \(h\) powers at **every** component. The full loss at every component can be realized in a single family. For \(r=1\) the finite bidual is the ordinary torsion-free lattice. This already gives unbounded losses in actual higher \(K\)-groups.

[Identification of lattices](lattices.md) · [Interpolation proof](interpolation.md) · [Applications](examples.md) · [Effect of one auxiliary prime](auxiliary.md) · [Prior work and limits](scope.md) · [Closed specifications](Statement.lean)

The theorems concern the unmodified invariant regulator directions. Euler systems carry additional relations, and a normalized determinant element need not specialize to such directions or belong to their primitive lattices. The obstruction does not by itself obstruct a correctly modified Euler system or a zeta isomorphism.
