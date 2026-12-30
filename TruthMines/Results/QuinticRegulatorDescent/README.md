# Sharp simultaneous loss of integral regulator saturation for a quintic Artin motive

Let \(L=\mathbf Q(\theta)\) with \(\theta^5-\theta-1=0\). Let \(F\) be its normal closure. Use the trace-zero summand \(M\) of \(h^0(L)\) at \(p=3\), with its natural lattice
\[
 T=\ker(\mathbf Z_3^5\xrightarrow{\sum}\mathbf Z_3).
\]
This is a rank-four absolutely irreducible nonmonomial Artin motive with group \(S_5\). The prime divides the group order. We use every twist \(n\ge2\).

For a number field \(E\subset\overline{\mathbf Q}\) write
\[
 H_n(E)=H^1(G_E,T(n)),\qquad R_n(E)=H_n(E)/H_n(E)_{\rm tors}.
\]
Here and below cohomology is continuous. By the integral Quillen–Lichtenbaum comparison, \(R_n(E)\) is the trace-zero torsion-free étale regulator lattice of \(K_{2n-1}\) for \(L\otimes E\). The comparison, projection and ranks are explained in [the arithmetic input](arithmetic.md). In particular \(H_n(\mathbf Q)=R_n(\mathbf Q)\) is free of rank two for every \(n\ge2\).

The issue is whether these full integral lattices stay primitive under **base change**, or can be recovered by taking invariants after killing torsion. We give the exact price in field degree of forcing arbitrary simultaneous losses.

## Theorem 1. Sharp uniform degree

For \(a\ge1\) define
\[
 d_j=j+v_3(j!),\qquad C(a)=\sum_{j\ge0}\max(0,a-d_j),\qquad m_a=3^{16C(a)}.
\]
The least degree of a number field \(E\) with
\[
    \operatorname{res}_{E/\mathbf Q} R_n(\mathbf Q)\ \subseteq\ 3^a R_n(E)
    \quad\text{for every } n\ge2                                      \tag{1}
\]
is \(m_a\). It divides the degree of every such field. The minimum is unique up to conjugacy. Representatives \(B_a\) can be nested and chosen linearly disjoint from \(F(\mu_{3^\infty})\). For **every** \(n\ge2\), the two elementary divisors of restriction into its saturation at \(B_a\) are exactly \(3^a,3^a\).

There is a smallest Galois field satisfying (1). It is the normal closure
\[
 D_a=B_a F(\mu_{3^a}),\qquad [D_a:\mathbf Q]=240\cdot 3^{a-1}m_a.
\]
It is contained in every Galois solution. At each \(n\) there is a canonical injection with the indicated abstract cokernel
\[
 0\longrightarrow R_n(\mathbf Q)\xrightarrow{\operatorname{res}}
 R_n(D_a)^{\operatorname{Gal}(D_a/\mathbf Q)}
 \longrightarrow (\mathbf Z/3^a)^2\longrightarrow0.                   \tag{2}
\]
Before quotienting by torsion, restriction on \(H_n\) is an isomorphism onto invariants. Thus even in this single pure motive the order of operations changes the determinant by index \(3^{2a}\), uniformly in all higher twists.

The first \(m_a\) are \(3^{16},3^{48},3^{96},3^{144}\) for \(a=1,2,3,4\). In general \(C(a)=a^2/3+O(a\log(a+1))\). The sharp minimum for (1) at just **one** twist is \(3^{8a}\).

## Theorem 2. Interactions among prescribed twists

Allow a bounded family \(a_n\ge0\) for \(n\ge2\), with zero denoting no requirement. Write \(\epsilon(n)=n\bmod 2\), \(x_n=4^{n-\epsilon(n)}-1\), \(\Lambda=\mathbf Z_3[[X]]\), and
\[
 I_\epsilon=\bigcap_{\epsilon(n)=\epsilon}(3^{a_n},X-x_n),\qquad
 3^{b_n}\mathbf Z_3=\{f(x_n): f\in I_{\epsilon(n)}\}.
\]
The sharp minimum degree for (1) with \(a_n\) at \(n\) is
\[
                 \prod_{\epsilon=0,1}|\Lambda/I_\epsilon|^8.           \tag{3}
\]
It divides every admissible degree. At a minimum field the two elementary divisors at **any** \(n\) are \(3^{b_n},3^{b_n}\). The minimum field is again unique up to conjugacy. In particular a single requirement \(a\) at \(n\) gives \(b_s=\min(a,1+v_3(s-n))\) at every \(s\) of that parity and zero on the other parity, with \(v_3(0)=+\infty\).

[The simultaneous descent proof](descent.md) proves a more general result for specified directions in each rank-two lattice. It also describes the norm maps in the minimal tower and the obstruction to a primitive compatible system in the rational span of the descended classes.

## Theorem 3. Explicit radicals and elementary divisors

Fix \(a_1,a_2\ge0\), \(m=\max(a_1,a_2)\ge1\). For the five conjugates \(\theta_i\), take radicals satisfying
\[
 r_{1i}^{3^{a_1}}=\theta_i,\qquad r_{2i}^{3^{a_2}}=\theta_i-1,\qquad
 \prod_i r_{ki}=1 \quad(k=1,2).
\]
Set \(E=\mathbf Q(\sum_i r_{1i},\sum_i r_{2i})\) and \(D=F(\mu_{3^m},r_{ki}:k,i)\). Then
\[
 [E:\mathbf Q]=3^{4(a_1+a_2)},\qquad [D:E]=240\cdot3^{m-1}.
\]
The elementary divisors at **both** fields, for every \(n\ge2\), are the unordered pair
\[
 \left(3^{\min(a_1,v_3(2^{n-1}-1))},\quad
       3^{\min(a_2,v_3(2^{n-1}-1))}\right).                              \tag{4}
\]
At \(n=1+2\cdot3^{m-1}\) this attains the sharp lower bound on degree for these two elementary divisors, even if their directions are unspecified.

For \(a_1=1,a_2=0\), the normal field is the splitting field of \(X^{15}-X^3-1\) of degree \(19440\). The degree-81 subfield already gives index three for \(K_5\) at \(n=3\), and index one for \(K_3\) at \(n=2\). [Explicit proof and resolvent](radicals.md).

## Theorems 4–6. Classification and obstruction in Lie towers

For every Galois extension, even infinite, the defects at every weight are duals of specializations of two quotients of \(\Lambda^2\), one per parity. Every such pair is realized by the indicated affine Galois construction. All prosolvable Galois extensions give saturated restriction at every finite subfield.

Let \(r_n\) count independent directions of unbounded divisibility in an extension with compact 3-adic Lie group of dimension \(d\). If some \(r_n>0\), then
\[
                         1+4\sum_{n\ge2}r_n\le d.
\]
Equality is attained for every nonempty finite prescription. In a tower with reductive Lie algebra there is no unbounded direction at any fixed twist. The losses in elementary-divisor exponents are bounded above by \(c+v_3(n)\) for a tower-dependent constant \(c\), and the slope is sharp even for virtually abelian towers. [Classification and proofs](towers.md).

## Scope and reproduction

These are unconditional assertions about actual integral cohomology and the image of the integral étale regulator. The obstruction concerns descent via torsion-free invariants and saturated restriction. It makes no assertion of a defect in the same-field Quillen–Lichtenbaum isomorphism, of failure of the Tamagawa number conjecture, or of a failure of arbitrary Euler systems. Full complexes retain the terms lost by this operation. The rational normalization of an \(L\)-value and the integral determinant of the full comparison remain separate problems.

- [Arithmetic input and interpolation](arithmetic.md)
- [Sharp degree, simultaneous constraints and tower](descent.md)
- [Radical fields and the degree-81 example](radicals.md)
- [Exact quintic and resolvent checks](checks/quintic.py) and [interpolation checks](checks/weights.py)
- [Closed proposition specifications](Statement.lean). These specify formal targets. The proofs here are mathematical proofs in prose.
