# The quadratic obstruction needs no semisimplicity

We prove Part I of [the statements](README.md). The upper bound was proved in [the common kernel argument](common-kernel.md). The lower bound uses just one nonzero family of cocycles.

## A vanishing fact on compact Lie groups

Let \(P\) be a compact \(p\)-adic Lie group with a character \(\chi:P\to\mathbf Z_p^\times\) of open image. Let \(V\) be any finite-dimensional continuous representation over a finite extension of \(\mathbf Q_p\). For a branch define \(V_x\) by the multiplier \(\tau(\chi)^\epsilon(1+x)^{\ell(\chi)}\) as in (6), using \(x\) in the maximal ideal of the coefficient ring. Then
\[
                              H^1(P,V_x)=0                            \tag{10}
\]
apart from finitely many \(x\) in the disk. No reductivity assumption on \(P\) is needed.

Indeed a continuous cocycle defines a continuous homomorphism into a semidirect product of \(p\)-adic Lie groups. Such homomorphisms are analytic. Differentiation gives an injection from group \(H^1\) into Lie algebra \(H^1\). To see injectivity, subtract a coboundary if necessary so the derivative of the cocycle is zero. The graph and the representation with zero translation then agree on an open subgroup, by the local exponential. Take an open normal subgroup there. The cocycle factors through a finite quotient with values in the fixed space of that subgroup, hence is a coboundary by averaging.

In \(\mathfrak p=\operatorname{Lie}P\), let \(\mathfrak a=\ker d\ell(\chi)\) and choose \(D\) mapping to 1 under this nonzero functional. The restriction to \(\mathfrak a\) is independent of \(x\). Inflation-restriction for this ideal bounds Lie algebra \(H^1\) by the cokernel on \(V^{\mathfrak a}\) and the kernel on \(H^1(\mathfrak a,V)\) of the respective \(D\)-actions shifted by \(\log(1+x)\) times the identity. These spaces are finite-dimensional, so only finitely many logarithms are possible. The logarithm has finite fibers in the fixed local field, since its kernel consists of the finitely many principal roots of unity. This proves (10).

The standard Lie inputs here are the closed subgroup and quotient theorems, analyticity of continuous homomorphisms, and the local exponential for \(p\)-adic Lie groups. Alternatively (10) on integer weights follows by considering the same two finite-dimensional endomorphisms with the shift \(n\log(1+p^b)\).

## Finding a nonzero family

For any integer \(n\), the global Euler characteristic gives
\[
 \dim H^1(G_{K,S},V(n))\ \ge\
       r_2(K)d+\sum_{v\ {\rm real}}\dim V(n)^{c_v=-1} ,
\]
where \(c_v\) denotes complex conjugation. If \(K\) has a complex place the right side is positive. Otherwise the sum for two consecutive weights is \([K:\mathbf Q]d\). Thus for at least one branch there are infinitely many integer weights of positive rank. Apply (10) with \(P=H\) and discard its finite exceptional set. Also discard the finitely many points where the integral family of cocycles in (6) fails to span the rational cocycle space. At a remaining weight a nonzero class has nonzero restriction to \(N\), by inflation-restriction. Consequently some integral family \(c\) from the free kernel in (6) has \(c(w)\ne0\) as a vector of power series for some \(w\in N\).

## Separating the successive points

Choose \(g\in G_K\) with \(\chi(g)=u=1+p^b\). Over a finite extension \(D/\mathbf Q_p\), put \(\rho(g)\) in triangular form on an integral basis of the extended lattice. This is possible by intersecting a stable full flag with the lattice and taking successive primitive bases. Its diagonal entries are units. Take the last coordinate in an upper triangular basis that is nonzero on \(c(N)\) as a family of power series. Denote one such nonzero value by \(f(X)\) and the corresponding diagonal unit by \(\beta\).

For \(w\in N\), \(c(gwg^{-1})=\rho(g)(1+X)c(w)\). All later coordinates vanish identically. Thus in the selected coordinate, conjugating by powers of \(g\) multiplies values by powers of \(\beta(1+X)\). In the \(\mathcal O_D\)-span of the simultaneous evaluations we obtain
\[
                       f(X)P(X)\qquad(P\in\mathcal O_D[X])
\]
in this coordinate, since \(\beta\) is a fixed unit. All of these evaluation vectors are projections of the scalar extension of \(W_a\). The family is evaluated on a dense set of \(p^b\mathbf Z_p\) and continuous modulo \(p^a\).

At the successive Newton points of [the disk calculation](disks.md) for this one piece, the same triangular lower bound applies to \(fP_j\), with valuation increased by \(v(f(x_j))\). Formula (9) bounds the total truncated increase by \(O(a+1)\). Hence \(\log_p|W_a|\ge C_b(a)-O(a+1)\) by the normalized length comparison. Combining with (5) proves the quadratic bound. In particular a fixed bound on the number of possible residual characters does not give merely linear growth in the required extension-degree exponent.
