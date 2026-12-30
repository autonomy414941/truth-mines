# The common kernel and exact translation cost

Use the setup of [the statements](README.md). All coefficients are continuous. We distinguish the absolute group \(G_K\) from \(G=G_{K,S}\) but use inflation implicitly for actions and cocycles unramified outside \(S\). Put
\[
 H=(\rho,\chi)(G_K),\qquad N=\ker(G_K\to H).
\]
Thus every \(T(n)\) is trivial on \(N\). Write \(Z_n^1\) for the module of integral cocycles on \(G\) with coefficients \(T(n)\), and \(B_n\) for the integral coboundaries. Use all \(n\ge n_0\). For each \(a\) define the joint restriction map and its image
\[
 \Phi_a:N\longrightarrow\prod_n
       \operatorname{Hom}_{\mathbf Z_p}(Z_n^1,T(n)/p^a),\qquad
       w\mapsto(c\mapsto c(w)),\qquad W_a=\Phi_a(N).
\]
Using all cocycles avoids any splitting of torsion. On \(N\), coboundaries and torsion classes restrict to zero. The image is a compact additive subgroup, hence a \(\mathbf Z_p\)-submodule.

## The translation cost lemma

Every \(W_a\) is finite, and
\[
 \log_p|W_a|\ \le\ v_p([E:K])\quad\text{for every field satisfying (1)},\qquad
                 \log_p h(a)=\log_p|W_a|+O(a).                        \tag{5}
\]
In particular there is a single finite extension satisfying all the infinitely many conditions. Finiteness of \(W_a\) is proved below.

For the lower bound, on \(G_E\cap N\) a class divisible by \(p^a\) after removal of torsion has values divisible by \(p^a\). Indeed restriction lands in the torsion-free group of continuous homomorphisms to \(T(n)\). Hence \(G_E\cap N\subseteq\ker\Phi_a\). The factor \([N:N\cap G_E]\) divides \([E:K]\), proving the assertion.

For the upper bound the same evaluation on \(G_K\) gives a continuous cocycle \(c_a\) in the displayed product, with action on the values via \(H\) and trivial action on the argument \(c\). The cocycle identity shows \(W_a\) is \(H\)-stable. Modulo \(W_a\) the cocycle factors through \(H\). Take a fixed open uniform pro-\(p\) subgroup \(H_0\subseteq H\) acting trivially on \(T/p\) and on \(\mu_p\). Its existence follows from the compact \(p\)-adic Lie group theorem, and \([H_0:H_0^{p^a}]=p^{a\dim H}\). Equivalently one can take a sufficiently deep analytic exponential chart and use scaling by \(p^a\).

For \(u\in H_0\), on every component the norm \(1+u+\cdots+u^{p^a-1}\) is zero modulo \(p^a\). In the binomial expansion with \(u=1+pD\), the coefficient of \(D^j\) is \(p^j\binom{p^a}{j+1}\), divisible by \(p^a\) since \(j\ge v_p(j+1)\). Thus the quotient cocycle vanishes on \(H_0^{p^a}\). On its inverse image the full cocycle takes values in \(W_a\). The zero set is a subgroup of index at most \(|W_a|\) there, since two equal cocycle values give the same coset. It is closed of finite index and hence open. The fixed field of this subgroup satisfies (1) by dividing the cocycles pointwise. The division preserves unramifiedness outside \(S_E\), since inertias there had zero values. This proves (5).

## Finite matrices for all cocycles

We will also need this construction over a finite coefficient extension \(D/\mathbf Q_p\) with ring \(\mathcal O\), uniformizer \(\pi\) and residue field \(k\). The cyclotomic image is the direct product \(\Delta\times(1+p^b\mathbf Z_p)\) by the decomposition of \(\mathbf Z_p^\times\), since its prime-to-\(p\) part splits from its pro-\(p\) part. Put \(u=1+p^b\), write \(\chi=\tau(\chi)u^{\ell(\chi)}\) with \(\tau(\chi)\in\Delta\). Use
\[
 A=\mathcal O[[X]],\qquad
           T_{\epsilon,X}=T_{\mathcal O}\otimes A,\qquad
 g\mapsto \rho(g)\tau(\chi(g))^\epsilon(1+X)^{\ell(\chi(g))}.
\]
Here \(T_{\mathcal O}\) may be any \(\mathcal O\)-lattice as above, and \(\rho\) denotes its action. Specialization at \(x_n=u^n-1\) in the branch \(n\equiv\epsilon\bmod\delta\) gives \(T_{\mathcal O}(n)\). More generally all \(x\in\pi\mathcal O\) are allowed.

There are finite free \(A\)-modules \(P,Q\), a matrix \(A_1:P\to Q\), and \(A\)-linear families of continuous one-cochains \(c_v\) indexed by \(v\in P\), with the property
\[
 \ker A_1(x)\ \xrightarrow[\ v\mapsto c_v(x)\ ]{\ \sim\ }\
             Z^1(G,T_{\epsilon,x})\quad(x\in\pi\mathcal O).           \tag{6}
\]
There is also this equality before specialization. In (6) the cochains are cocycles for the stated kernel, and no quotient by coboundaries is taken.

For a direct proof truncate the continuous cochain complex by discarding **only degree zero**. Its first residual cohomology is the space of actual residual cocycles, finite-dimensional since both usual \(H^1\) and coboundaries are finite. Its second cohomology is the usual \(H^2\), finite, and higher cohomology vanishes by the global \(p\)-cohomological dimension theorem. Lift a basis of residual \(H^2\) to two-cocycles over \(A\) by successive lifting modulo powers of \((\pi,X)\), using \(H^3=0\). Lift a basis of residual cocycles to one-cochains with differential a matrix of combinations of those two-cocycles. At a step, correct the residual degree-two class of the error by the next digits of the matrix and the remaining coboundary by changing the one-cochain. This constructs a map of two-term free complexes into the truncated cochains, with differential \(A_1\). It induces isomorphisms on residual cohomology. By finite-length dévissage it does so after any finite coefficient change, since finite coefficient sequences give exact cochain sequences. Passing to inverse limits of the finite complexes gives (6) and the assertion over \(A\), using finiteness of the finite-stage cohomology to kill the inverse-limit error. The construction also applies over every finite intermediate ground field with the induced set of allowed places.

Now specialize to \(D=\mathbf Q_p\). Each row of the cochain evaluation at any \(w\in N\) is a power series vector of length \(\operatorname{rank}P\). Modulo \(p^a\) on \(p^b\mathbf Z_p\) one may truncate at \(X^a\). There are finitely many possible such row functions, including after restriction to the varying kernels (6). Thus \(W_a\) is finite with \(\log_p |W_a|=O(a^2)\). This proves the finiteness used in (5).

## Specialization bounds and coefficients

The kernel of any matrix between finite free \(A\)-modules is free. It is \(\pi\)-saturated, hence modulo \(\pi\) embeds in a free module over \(k[[X]]\) and is free there. Lift a basis and use Nakayama and successive division by \(\pi\). Its inclusion in the source stays injective under every specialization \(X=x\), since the cokernel is torsion-free over \(A\). The specialization has full rational rank in the pointwise kernel except at finitely many \(x\) on \(\pi\mathcal O\), by a maximal minor and power-series preparation. The index of the specialized kernel in its saturation is uniformly bounded, even at exceptional points. Indeed its basis matrix has full column rank at every \(x\), so the smallest valuation of its maximal minors is finite and bounded on the compact disk. This argument applies equally to the matrix after adding auxiliary rows.

For length comparisons over \(D\), normalize valuations by \(v_p(p)=1\). Use \(\lambda(L)=\ell_{\mathcal O}(L)/e_D\) on finite \(\mathcal O\)-modules, where \(e_D=v_\pi(p)\). Extending scalars from \(\mathbf Z_p\) changes \(\log_p|W_a|\) to exactly \(\lambda\) of the \(\mathcal O\)-span of the joint evaluations. Indeed tensoring with the finite free algebra \(\mathcal O\) commutes with the product, continuous cocycles and images here. In particular the residue degree does not multiply the answer. Replacing a lattice by a commensurable one shifts the tested precision by at most a constant in either direction. To see this, if \(p^c T'\subset T\subset T'\), the cocycle lattices satisfy the same inclusions, as do their value lattices. The kernels of all evaluation congruences at \(a\) for one lie between those at \(a-c\) and \(a+c\) for the other. Equivalently compare the maps on the common free module of generators labeled by \(w\in N\) with these target conditions. This bounds the normalized lengths in the same order. All asymptotic formulas below have scalar counts changing by \(O(a)\) under bounded shifts.
