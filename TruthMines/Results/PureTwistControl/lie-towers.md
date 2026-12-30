# Sharp Lie dimensions from variation at a twist

Keep the notation of [the specialization theorem](profiles.md). Let \(\mathcal E/K\) be Galois with compact \(p\)-adic Lie group \(\mathcal G\). Suppose \(V\) is absolutely irreducible of dimension \(d>1\) over \(\mathbf Q_p\). Its restriction to \(\ker\chi\) may be reducible. We assume nothing about its reduction modulo \(p\).

A point \(x\) includes a choice of branch. Let \(U_x\subset H^1(G_{K,S},V_x)\) be the unbounded directions, the kernel of rational restriction to \(D=G_{\mathcal E}\). Write \(u_x=\dim U_x\). Say that a class **extends in the weight variable** if it belongs to the subspace \(F_x\) spanned by specializations of integral cocycle families in (6), taken modulo rational coboundaries. At the finitely many possible rank jumps \(F_x\) may be smaller than the full space. Let \(b_{x,1},\ldots,b_{x,l_x}\) list just the **positive** slopes at \(x\) in (24), with repetitions.

For \(s\ge1\), let \(V_x^{[s]}\) be the representation on \(V\otimes_{\mathbf Q_p}\mathbf Q_p[t]/t^s\) using the action at \(X=x+t\), taken modulo \(t^s\). This is the representation on \(s\) successive Taylor coefficients, with successive quotients \(V_x\).

## Theorem

At every point
\[
                    l_x=\dim(U_x\cap F_x).                            \tag{25}
\]
In particular all positive slopes occur at unbounded points, of which there are only finitely many. Choose a set \(\mathcal X\) of such points with pairwise nonisomorphic \(G_K\)-modules \(V_x\), and put
\[
 J=\bigoplus_{x\in\mathcal X}\left(
     V_x^{\,u_x-l_x}\ \oplus\
     \bigoplus_{i=1}^{l_x} V_x^{[b_{x,i}]}\right),\qquad
                           H_J=\operatorname{im}(G_K\to\operatorname{GL}(J)).
\]
Then \(\mathcal G\) has a compact quotient in the affine group \(J\rtimes H_J\) surjecting onto \(H_J\), whose translations contain a full lattice in \(J\). In particular
\[
 \boxed{\quad \dim\mathcal G\ \ge\ \dim H_J+
      d\sum_{x\in\mathcal X}\left(u_x+\sum_{i=1}^{l_x}(b_{x,i}-1)\right).\quad} \tag{26}
\]
Distinct integer twists are always inequivalent by taking determinants. Thus one may use all the integer weights in (26), proving (4). Analytic points in different branches can be equivalent by a finite self-twist, in which case they should only be counted once.

The bound is sharp. At finitely many pairwise inequivalent points prescribe independent classes in \(F_x\) with any positive integral lengths, and additional classes independent modulo \(F_x\) with length one. There is a Galois Lie extension, unramified outside \(S\), attaining equality for these data with exactly these unbounded spaces and positive slopes, and no additional unbounded points at inequivalent twists. The space prescribed at a point is the span of all of its chosen classes.

If \(\operatorname{Lie}\mathcal G\) is reductive, unbounded directions are possible only at finite-image \(V_x\), and the only possible positive slope there is one. In particular **infinite projective image of \(V\) gives a uniform bound on every defect exponent over every finite subfield of this tower at all twists**. The bound may depend on the tower. If \(\operatorname{Lie}\mathcal G\) is semisimple there is such a uniform bound even without the projective hypothesis.

## Vanishing on the linear image at every point

Write \(H=(\rho,\chi)(G_K)\), \(N=\ker(G_K\to H)\). We first prove
\[
                              H^1(H,V_x)=0                             \tag{27}
\]
for every point. The Zariski closure of \(H\) on \(V\oplus\mathbf Q_p(1)\) has reductive identity component. Indeed over an algebraic closure its connected unipotent radical is normal in the whole group and has nonzero fixed space on each simple constituent, hence acts trivially on the faithful module. The Lie algebra \(\mathfrak h\) of \(H\) is an ideal in the Lie algebra of the Zariski closure since it is normalized by \(H\), hence by that closure. In particular it is reductive. Its center acts semisimply on \(V\), since it is contained in the Lie algebra of a torus after scalar extension. In the action on \(V_x\) this center is still semisimple, as the derivative of the twist adds only scalars.

If \(V_x\) has infinite image it has no \(\mathfrak h\)-invariants. Such a vector would be fixed by an open normal subgroup and its fixed space would be the whole simple module. The first Whitehead lemma for the semisimple ideal and inflation-restriction now give \(H^1(\mathfrak h,V_x)=0\). In detail the remaining group is the first cohomology of the center on the invariants of the semisimple ideal. All central weights there are nonzero, so a central element can be chosen invertible after scalar extension, making this cohomology zero. Differentiation is injective as in [(10)](quadratic.md). If \(V_x\) has finite image, the kernel of \(H\to\operatorname{GL}(V_x)\) is central in \(H\) since its \(\rho\)-coordinate is scalar. An equivariant homomorphism from that kernel to \(V_x\) has invariant image, hence is zero. Averaging for the finite quotient proves (27) in this case as well. Thus restriction to \(N\) detects every nonzero rational class at every point.

## Taylor coefficients and normality

Two facts about \(V_x^{[s]}\) will be useful. First, every simple quotient factors through reduction modulo \(t\). Indeed the only possible simple factor is \(V_x\). The extension on any two consecutive layers is nonsplit. A splitting would give, for a fixed matrix \(A\) and every \(g\), up to sign,
\[
                A-\rho_x(g)A\rho_x(g)^{-1}
                         =\frac{\ell(\chi(g))}{1+x}\,I_d .
\]
The traces for an element with nonzero \(\ell(\chi(g))\) disagree. If a map to a simple module were nonzero on a deepest layer \(t^j V_x^{[s]}\) with \(j\ge1\), it would split precisely such a two-layer extension by restriction and passage modulo \(t^{j+1}\). This proves the fact. Consequently a stable subspace surjecting modulo \(t\) is the full module, since any proper quotient admits a simple quotient.

Second, let \(c\) be a cocycle in \(V_x^{[s]}\) whose constant class is nonzero. Suppose
\[
                            c(N\cap D)=0 .                            \tag{28}
\]
Then \(D\) acts trivially on this entire representation and \(c(D)=0\). To prove this, the span of \(c(N)\) is stable under \(G_K\) since \(N\) acts trivially. Its projection modulo \(t\) is nonzero by (27), hence surjective by simplicity. The fact just proved gives full span. For \(d'\in D,\ w\in N\), their commutator is in \(N\cap D\). Comparing the two products by the cocycle identity proves that \(d'\) acts trivially on \(c(N)\), hence on all of \(V_x^{[s]}\). Now the projection of \(d'\) to \(H\) is central since \(\rho(d')\) is scalar. Its commutator with **every** \(g\in G_K\) therefore lies in \(N\cap D\). The same computation shows \(c(d')\) is invariant under \(G_K\). Every composition factor is nontrivial simple, so \(c(d')=0\). This proves the assertion. It applies in particular to a nonzero ordinary class with \(s=1\), for which vanishing on \(N\cap D\) is equivalent to membership in \(U_x\).

## Identifying the slopes

Fix \(x_0\), put \(t=X-x_0\) and let \(r\) be the generic degree-one rank in the branch. The free kernel in (6) has rank \(r+d\). The \(d\) independent global coboundary families remain independent at every \(x\), since \(V_x^{G_K}=0\). They belong to the kernel under (6), including as families. The kernel stays injective on specialization as shown after (6). Choose \(r\) integral families \(c_i\) whose values at \(x_0\) complement those coboundaries rationally in the specialized family kernel. Thus their classes give a basis of \(F_{x_0}\). Near \(x_0\), off the point itself, they are a basis over \(\mathbf Q_p\) of the actual global cohomology and span a sublattice of bounded index in \(R_x(K)\). Indeed the minor selecting the complement stays of constant valuation on a neighborhood, and the specialized kernel has bounded index in its saturation by the argument after (6). Shrink the neighborhood to omit any other rank jump.

Form two matrices of rows of values of the \(c_i\), first on \(N\cap D\) and then on \(D\), denoted \(L_N,L_D\). As in (20) take finite row generators over \(\Lambda\), without quotienting by coboundaries here. Both have generic rank \(r\) by (27), the ordinary case of (28), and the finiteness of unbounded points. Over the discrete valuation ring \(\mathbf Q_p[[t]]\) the matrices have **exactly the same kernel modulo \(t^s\)** for every \(s\ge1\). Indeed for a nonzero coefficient vector in that kernel for \(L_N\), take out its common \(t^j\) and use the combination of the \(c_i\) modulo \(t^{s-j}\). Its constant class is nonzero by the choice of basis. Apply (28) to get zero pointwise on \(D\). The reverse implication is immediate. Here substitution of \(x_0+t\) into integral power series is legitimate since \(v_p(x_0)>0\).

It follows that the ordered Smith exponents in \(t\) coincide for the two matrices. For example the dimension of the kernel modulo \(t^s\) is the sum of the exponents truncated at \(s\). These exponents are also the ordered slopes of the corresponding pointwise evaluation exponents at nearby parameters. This follows by applying the minimum valuation argument of (24) to the ordinary minors. The least order of vanishing gives the slope of each sum of the smallest exponents.

To compare with (20), on the chosen domain the three maps occur in the order
\[
  \text{values on } D
      \ \longrightarrow\ \text{values on }D\text{ modulo saturated coboundaries}
      \ \longrightarrow\ \text{values on }N\cap D .
\]
The intervening maps are integral. For the last one express the generators on \(N\cap D\) in the paired rows of (20), with zero coboundary part. This kills also the saturation. For the first one the cochain parts of (20) on the chosen domain are integral combinations of the value rows on \(D\). Hence every minimum valuation of \(j\)-minors for the middle map is between the corresponding two minima by Cauchy–Binet. Passing to the full domain \(R_x(K)\) changes these valuations by a bounded amount, since the domain index is bounded. All three maps have the same slopes. In particular the slopes in (24) are exactly the formal Smith exponents of \(L_N\). Their positive count is the dimension of its kernel at \(t=0\), which is \(\dim(U_{x_0}\cap F_{x_0})\) by (28). This proves (25).

## Joint affine quotient

At each point use a formal Smith basis on the source of \(L_N\). For each positive exponent \(s\), take the corresponding combination of the \(c_i\) truncated modulo \(t^s\). It is a continuous cocycle in \(V_x^{[s]}\) satisfying (28). Its constant class and the others obtained at that point are independent and span \(U_x\cap F_x\). Add ordinary cocycles representing a complement in \(U_x\). By (28) all these representations and cocycles are trivial on \(D\), where triviality of a cocycle means zero.

Take their joint affine map into \(J\rtimes H_J\). It factors through \(\mathcal G\). The rational span of the image of \(N\) in \(J\) is everything. If it were proper, some simple quotient would kill it. Every such quotient factors through the constant layers, and is a scalar-row combination at one point by the pairwise inequivalence assumption and absolute simplicity. By (27) and the independence of the constant classes this is impossible. The compact additive image contains a full lattice since it is closed under \(\mathbf Z_p\) and spans. Dimension additivity for Lie groups gives (26).

Conversely, for any prescription in the theorem choose an integral-family lift up to a constant denominator for each extendable class. Form its Taylor cocycle of the prescribed length. Add ordinary cocycles for the remaining classes. Use the field cut out by this joint affine homomorphism. Its compact image has dimension **exactly** the right side of (26) for the prescribed lengths by the same full-span argument. It is unramified outside \(S\). At each point the chosen classes are unbounded, and for every \(s\) the number of slopes at least \(s\) is at least the number of chosen extendable lengths at least \(s\). Indeed each chosen Taylor cocycle of length at least \(s\) is zero modulo \(t^s\) on \(D\). In the local basis above it gives a kernel vector of \(L_N\bmod t^s\), with the indicated independent constant term. This uses the decomposition in that basis plus coboundaries over \(\mathbf Q_p[[t]]\), whose determinant at zero is nonzero. In Smith form the dimension of the space of such constant terms is precisely the number of exponents at least \(s\).

Any additional unbounded direction or additional length would therefore strictly increase the translation term of (26), while the dimension of the linear term cannot decrease. Indeed all the prescribed representations are still quotients of the actual Taylor representations after matching lengths in decreasing order. Including any extra inequivalent point gives the same contradiction. This proves the sharpness assertion.

For equivalent twists, determinants force the ratio of the two characters on the pro-\(p\) factor to be torsion in \(1+p\mathbf Z_p\), hence trivial. The analytic parameter is then the same. A fixed intertwiner also intertwines the two Taylor families since the remaining difference is a branch character. It identifies the rational unbounded and extendable spaces. Changing the lattice by this intertwiner has bounded cost in the exponents, so positive slopes are unchanged.

## Reductive towers

The affine quotient above has abelian translation ideal \(J\) in its Lie algebra, with the derivative of the given linear action as the bracket with it. In a reductive Lie algebra any abelian ideal is central. Quotients of reductive Lie algebras are reductive in characteristic zero. Thus if \(\operatorname{Lie}\mathcal G\) is reductive, \(H_J\) has zero derivative on \(J\), and is finite by compactness and the closed subgroup theorem. Any nonempty contribution then has finite-image \(V_x\) and length one, since the first derivative layer of length two already has infinite image by the logarithmic exponent. In a semisimple Lie algebra quotient even a central abelian ideal must vanish. These arguments prove the asserted exclusions. If all unbounded spaces vanish, (25) excludes all positive slopes. Compactness together with (22)–(24) gives a uniform bound, including the finitely many central values themselves.

For a visible equality example take the first quintic at three. In one parity and one of its two directions use the submodule generated by \((X-x_0)^s\) in [the tower classification](../QuinticRegulatorDescent/towers.md), with the whole module in all unused directions. Use the coordinate there, \(x_n=4^{n-\epsilon}-1\), and choose \(x_0=x_{n_0}\), \(n_0\ge2\) of the indicated parity. The smallest Galois tower has dimension \(1+4s\). It has one unbounded direction at \(n_0\) and loss \(s(1+v_3(n-n_0))\) in that direction at all the other integer weights of this parity. In particular many nearby large losses can have a single source of prescribed multiplicity.
