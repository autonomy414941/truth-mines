# Finite Iwasawa submodules in the simultaneous saturation degree

We study an integral step in higher-twist Bloch–Kato descent. Given a lattice \(T\) over a number field, how small can one extension be that makes **all** the original integral degree-one classes divisible by \(p^a\) in the torsion-free target, simultaneously at every higher Tate twist? This measures the loss from descending by invariants after discarding torsion. We obtain a degree formula, identify a term invisible in characteristic ideals, and exhibit it arithmetically. A second application treats a two-variable family of non-Artin pure motives.

## A comparison with identical arithmetic characteristic ideals

Let \(L=\mathbf Q(\theta)\) for either of the following polynomials and take the trace-zero summand of \(h^0(L)\) at 3. These are irreducible, nonmonomial \(S_5\) representations of dimension four at a prime dividing the group order. The torsion-free étale regulator lattices of the trace-zero \(K_{2n-1}\) have rank two for every \(n\ge2\). Put
\[
 d_j=j+v_3(j!),\qquad C(a)=\sum_{j\ge0}(a-d_j)_+,\qquad J(a)=\#\{j:d_j\le a\}.
\]
Let \(h(a)\) be the least degree of a number field making restriction of both basis elements divisible by \(3^a\) for **all** \(n\ge2\). Each minimum divides every admissible degree.

| Quintic | Discriminant | \(\log_3 h(a)\), every \(a\ge1\) | \(h(1)\) |
|---|---:|---:|---:|
| \(X^5-X-1\) | 2869 | \(16C(a)\) | \(3^{16}\) |
| \(X^5+X^4+4X^3+2X^2-2X+1\) | 317029 | \(16C(a)+4(J(a)-1)\) | \(3^{20}\) |

Over each quintic, unramified outside 3, the two cyclotomic \(H^2\) modules have **unit characteristic ideal** in both examples. In the second field the odd branch has an actual finite submodule \(\mathbf F_3\). Its effect on the minimum degree grows without bound, although no fixed higher twist has a rational \(H^2\) jump. In the second field alone, the minima for the odd and even higher twists differ by the factor \(3^{4(J(a)-1)}\). The example includes exact ideal relations in degrees 5 and 15 and a proof of stabilization using the first cyclotomic layer.

[Proof of the second example](finite-term.md) · [Arithmetic certificate](checks/finite_term.py) · [First quintic and explicit radicals](../QuinticRegulatorDescent/README.md)

## General theorem

Let \(K\) be a number field, \(p\) odd, \(S\) finite containing the primes over \(p\), the archimedean places and the ramification of a free rank-\(d\) lattice \(T\) with continuous action \(\rho\). Write \(\chi\) for the cyclotomic character, \(G=G_{K,S}\), \(H=(\rho,\chi)(G)\). Assume

1. \(\chi(G)=\mathbf Z_p^\times\).
2. \(\bar T=T/pT\) is absolutely irreducible and nontrivial on \(\ker\chi\).
3. \(H^1(H,\bar T(\epsilon))=0\) for each branch used, \(0\le\epsilon<p-1\).

Take any nonempty set of branches. In each, use every integer \(n\ge n_0\) congruent to \(\epsilon\) modulo \(p-1\). The minimum degree \(h(a)\) is for the simultaneous conditions
\[
 \operatorname{res}_{E/K} R_n(K)\subseteq p^a R_n(E),\qquad
 R_n(E)=H^1(G_{E,S_E},T(n))/\mathrm{tors}.
\]
Here \(S_E\) consists of the places above \(S\). The extensions \(E/K\) need not be Galois or unramified outside \(S\). At sufficiently high twists of a pure de Rham representation these are exactly the integral Bloch–Kato lattices modulo torsion.

Let \(\Lambda=\mathbf Z_p[[X]]\), \(x_n=(1+p)^{n-\epsilon}-1\), and
\[
 T_{\Lambda,\epsilon}=T\otimes\Lambda,\qquad
 g\cdot v=\rho(g)\chi(g)^\epsilon(1+X)^{\ell(\chi(g))}v,\qquad
 \ell(u)=\frac{\log\langle u\rangle}{\log(1+p)}.
\]
In each branch write \(r_\epsilon=\operatorname{rank}_\Lambda H^1(G,T_{\Lambda,\epsilon})\),
\(M_\epsilon=H^2(G,T_{\Lambda,\epsilon})\) and let \(F_\epsilon\) be its maximal finite submodule. Define
\[
 t_\epsilon=\sum_{n}\operatorname{rank}_{\mathbf Z_p} M_\epsilon[X-x_n],
 \qquad
 s_\epsilon=\int_{\mathbf Z_p}
       \log_p|F_\epsilon[X-py]|\,dy .
\]
The sum uses the tested weights in the branch and has finite support. Brackets denote annihilators. Haar measure has mass one. Use \(d_{p,j}=j+v_p(j!)\), \(C_p(a)=\sum_j(a-d_{p,j})_+\) and \(J_p(a)=\#\{j:d_{p,j}\le a\}\).

**Theorem A.** There is an exact finite quotient formula for \(h(a)\) at every precision, also for arbitrary bounded divisibility requirements in prescribed directions. Every admissible degree is divisible by the minimum, and fields of minimum degree are conjugate. In the uniform case
\[
 \boxed{\displaystyle
 \frac{\log_p h(a)}d
 =\sum_\epsilon\big(r_\epsilon C_p(a)+t_\epsilon a+s_\epsilon J_p(a)\big)+O(1).}
                                                                    \tag{1}
\]
The error is bounded independently of \(a\). Always \(\log_p h(a)\ge d\sum_\epsilon r_\epsilon C_p(a)\). Equality at **every** \(a\ge1\) is equivalent to the vanishing of all \(F_\epsilon\) and \(t_\epsilon\). Already a bounded difference as \(a\) grows forces that vanishing.

If \(t_\epsilon=0\) and \((p,X)F_\epsilon=0\) in every branch, the exact formula is
\[
 \frac{\log_p h(a)}d=
 \sum_\epsilon\big(r_\epsilon C_p(a)+
                \dim_{\mathbf F_p} F_\epsilon\,(J_p(a)-1)\big)
 \qquad(a\ge1).                                                      \tag{2}
\]
The nonzero finite term in the quintic table is an instance of (2). The proof uses the dual of a two-term cohomology complex. Its failure to fill a free module is measured by \(\operatorname{Ext}^2_\Lambda(M_\epsilon,\Lambda)\). No main conjecture, weak Leopoldt assumption, or special-value input is used.

[Exact degree and the cohomology complex](degree.md) · [Proof of (1) and (2)](asymptotic.md) · [Modular and Bloch–Kato applications](higher-twists.md)

## Two independent weight variables

**Theorem B.** Over \(K=\mathbf Q(\sqrt{-2})\), take the first quintic motive and tensor it by the \(m\)-th power of the conductor-one algebraic Hecke character of infinity type \((2,0)\) defined by \((\alpha)\mapsto\alpha^2\). Use one 3-adic embedding and the cohomological convention. For **all** \(m\ge1,\ n\ge2m+2\) simultaneously, the least degree for the above divisibility in the torsion-free Bloch–Kato lattices is
\[
                   3^{32\sum_{i,j\ge0}(a-d_i-d_j)_+}.
\]
These pure rank-four motives have infinite image and nonmonomial projective action. The exponent grows cubically. The proof gives all the arithmetic checks for the degree-ten compositum.

[Two-variable proof](two-variables.md) · [Class and unit certificate](checks/compositum.py)

## Universal norms and the full determinant

**Theorem C.** At any twist with the generic degree-one rank, the quotient by universal cyclotomic norms is precisely \(F_\epsilon[X-x_n]\). Under the torsion and specialization hypotheses in [the determinant formula](specialization.md), the very same finite index occurs in the Fitting ideal of the full specialized \(H^2\). It is absent from the characteristic ideal alone.

**Theorem D.** For the second quintic and every odd \(n\ge3\), the first cyclotomic layer already gives corestriction of index three on the trace-zero étale regulator lattice. From every positive layer the rank-two Rubin exterior bidual maps onto **exactly three times** the base exterior line. This rules out obtaining a primitive bare regulator wedge by an unmodified integral norm relation. The factor is accounted for in the determinant of the arithmetic complex. The 3-primary \(K_{2n-2}\) of the 3-integers of the quintic and of each real cyclotomic layer over it is cyclic of order three for odd \(n\ge3\) and zero for even \(n\ge2\).

[Proof of the exterior and \(K\)-group assertions](norms.md) · [Integral kernel checks](checks/norms.py)

## Detection at finite layers

**Theorem E.** In a two-term cyclotomic complex with torsion \(H^2\) and finite \(H^2\) at every layer, the quotient of the top exterior bidual by the image of the inverse limit is dual to the quotient by \(\operatorname{Fitt}(H^2_{\rm fin})\) and the layer equation. The norm reaches its limiting image exactly when the relative group norm belongs to that Fitting ideal. [Effective control theorem](bidual-control.md)

**Theorem F.** For any \(h\ge1\), twist the second quintic augmentation by the cyclotomic character of order \(3^h\). Every earlier exterior norm transition is surjective. The first failure, from layer \(h\) to \(h-1\), has index \(3^{3^{h-1}}\) at every odd \(n\ge3\). The rank stays four over the varying coefficient ring \(\mathbf Z_3[\zeta_{3^h}]\). [Arithmetic construction](delayed.md) · [Two independent projection checks](checks/delayed.py)

## A test on an absolutely normalized leading term

**Theorem G.** For the real cyclotomic tower over the mixed-signature quintic of discriminant 317029, one Rubin–Stark integrality inclusion implies the determinant basis property at all strictly lower layers. At the same layer a single residue congruence remains after that inclusion. The argument uses the analytic class number formula. The inclusion for the normalized leading element is still open. [Leading-term reduction](leading-term.md)

## Interpretation

The obstruction applies to reconstructing saturated restriction from rational ranks and height-one Iwasawa data alone. It also quantifies what goes wrong with a primitive regulator descent that uses torsion-free invariants without the connecting term. The formulas concern integral \(H^1\). They do not give the normalized leading coefficient, a noncommutative zeta element, or a counterexample to the Tamagawa number conjecture. The full determinant complex retains more information.

[Prior art and scope](prior-art.md) · [Closed proposition targets](Statement.lean) · [Interpolation and degree checks](checks/precision.py)
