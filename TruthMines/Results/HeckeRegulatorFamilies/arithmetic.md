# An infinite-image family at a prime dividing the permutation degree

We construct the two families used in [the specialization theorem](README.md). We give the residual calculation because even a single residual obstruction in degree two could change the entire answer.

## Motives

Put \(K=\mathbf Q(i)\), \(p=5\). The ideal character \((\alpha)\mapsto\alpha^4\) over \(K\) is well-defined since the Gaussian ring is Euclidean with unit group of order four. Take its cohomological 5-adic realization \(\psi\) for one fixed embedding. It has arithmetic Frobenius eigenvalue \(\alpha^{-4}\) at \((\alpha)\nmid5\), is crystalline above five and unramified elsewhere. Use \(\chi\) for the 5-adic cyclotomic character. On the two local unit factors above five the pair in arithmetic reciprocity is
\[
          (\chi,\psi)=((uv)^{-1},u^4)
\]
after ordering the embeddings. The cyclotomic component is inverse norm and the local correction for the inverse fourth power on principal ideals is the fourth power at the selected place. The image is \(\mathbf Z_5^\times\times(1+5\mathbf Z_5)\). Surjectivity follows by first choosing \(u\) and then \(v\). The upper bound on the second component also follows on Frobenius elements and by density. Set \(\psi=6^\ell\), so \(\ell\) is a continuous surjection to \(\mathbf Z_5\). Write \(K_h\) for the field cut out by \(\ell\bmod 5^h\).

Take
\[
 f(X)=X^5-2X^3-X^2+1,\qquad F=\mathbf Q(a),\quad f(a)=0,\qquad B=FK.
\]
The prime 5 is inert in \(F\). The discriminant is \(-4511=-13\cdot347\), squarefree. The degree is prime and there is a transposition in the splitting group, for instance by tame inertia at 13. The graph of its conjugates is transitive on vertices and has components of equal size, hence is connected. This proves that the group is \(S_5\). The quadratic subfield is distinct from \(K\), so the same group acts over \(K\). Its only possible nontrivial abelian quotient has order two with ramification over 13 and 347. It is disjoint from the joint character field, giving the full image
\[
                 S_5\times\mathbf Z_5^\times\times(1+5\mathbf Z_5).
                                                                    \tag{A}
\]
See also the [quintic regulator calculation](../QuinticBlochVolume/README.md). No value of a regulator or L-function is used here.

Let \(T\) denote either
\[
 T_1=\mathbf Z_5,\qquad
 T_4=\ker\left(\mathbf Z_5[\operatorname{Hom}_K(B,\overline K)]
                       \xrightarrow{\sum}\mathbf Z_5\right).
\]
Write \(r\) for the rank. The rational motives with realizations \(T_r\otimes\psi^m\), \(m\ge1\), are pure of weight \(4m\) and have infinite image. For \(r=4\) the rational representation is absolutely irreducible. A nonconstant vector yields a nonzero coordinate difference on subtracting a transposition, and all differences follow by permutation. It is nonmonomial even after the twist. Untwisting an induction from a character would induce the augmentation representation. Its kernel acts trivially on the four cosets, so the coset action would give a transitive homomorphism \(S_5\to S_4\), impossible by simplicity of \(A_5\) and the orders.

We use \(4\mid n,\ n\ge 4m+2\) and the realizations \(T_r\otimes\psi^m\chi^n\). For the starting system \(m=0\) take \(4\mid n,\ n\ge 2\). The set \(S\) is over \(5,13,347,\infty\). The integral Bloch–Kato group, defined by the inverse images of the rational finite local conditions in \(H^1(G_{K_h,S},-)\), is the whole group at each weight. At five the representation is crystalline over \(K\) and remains so on restriction, and its Hodge–Tate weights are at most \(-2\) in the convention \(\chi\) has weight \(-1\). Both rational invariants and twisted dual invariants vanish there. The Bloch–Kato dimension formula and the local Euler characteristic give the assertion. At the other finite places the eigenvalues of Frobenius on the twisted dual have complex absolute value \((Nv)^{2m+1-n}<1\) up to finite order, including after restriction to inertia invariants. Thus \(H^2\) vanishes rationally, and local \(H^1\) is unramified by the dimension formula. This use of the integral lattice retains all degree-one torsion.

## The residual transfer

Write \(G_{J,S}\) for the Galois group unramified off the places over \(S\) in a field \(J\). We prove
\[
        h^0(G_{K,S},\overline T_r)=1,\qquad
        h^1(G_{K,S},\overline T_r)=r+1,\qquad
        h^2(G_{K,S},\overline T_r)=0,\quad \overline T_r=T_r/5.
                                                                    \tag{B}
\]
All coefficients in the twists above reduce to these. For the trivial residual coefficient over \(K\) or \(B\), allowing the extra places at 13 and 347 has no effect on \(H^1\). All residue degrees there are one or two by the following factorizations of \(f\) and the quadratic extension.
\[
\begin{array}{c|l}
 13 &(X+5)(X-2)^2(X^2-X+2)\\
 347&(X+132)(X-38)^2(X^2-56X-76).
\end{array}
\]
Both primes have order four modulo five. The residue unit groups have order prime to five.

The rings of integers of \(K,B\) have class number one, with the certificate for \(B\) below. Ray class theory gives the elementary abelian quotient of the 5-ramified group by taking the local principal units modulo fifth powers and the images of global units. In \(K\) this has dimension two. In \(B\), the two places above five are unramified of degree five. The principal units give dimension ten. Four independent global-unit rows modulo fifth powers give the full possible rank, since the unit rank is four and there are no fifth roots of unity of order five. Hence \(h^1\) for the trivial coefficient over \(B\) is six. The global Euler characteristics \(-1,-5\) give \(h^2=0\) in both cases.

In addition the two base rows \(1+5,1+5i\) are independent modulo the four global rows. Thus the transfer from the elementary abelian quotient over \(K\) to that over \(B\) is injective. Here class field theory identifies transfer with the diagonal extension of idèles. Dually, corestriction on \(H^1(-,\mathbf F_5)\) is surjective. Apply Shapiro to the exact sequence
\[
             0\to\overline T_4\to \mathbf F_5[5]\to\mathbf F_5\to0
\]
with the middle term the five-letter permutation module. In degree one the last arrow is precisely corestriction. In degree zero it is zero, since a constant vector sums to five times its entry. The long exact sequence now gives (B). In particular the choice of the augmentation **lattice** at five matters.

## Integer certificate

Coprime discriminants give the product integral basis of \(B\), ordered as \(1,a,\ldots,a^4,i,ia,\ldots,ia^4\). Its Minkowski bound is
\[
          (4/\pi)^5\frac{10!}{10^{10}}\,4511\cdot32<176.
\]
The [certificate](checks/gaussian.py) verifies all 42 degree-one primes under this bound, using one representative for each pair interchanged by \(i\mapsto-i\). It enumerates all pairs of roots, evaluates each generator at the indicated pair and checks its norm by an integral multiplication matrix. The primes of higher degree could occur only above \(2,3,5,7,11,13\). The first four are inert in \(F\), and give just the single prime of norm \(32\) over two under the bound, generated by \(1+i\). Over 11 the factor degrees in \(F\) are two and three. The quadratic factor \(X^2-4X+2\) gives two degree-two primes distinguished by \(i=3+4a,8+7a\) in the residue field. Over 13 the quadratic factor similarly gives two primes, with \(i=5,8\). The script checks generators by vanishing and norms \(121,169\).

For local units it computes
\[
                         u\longmapsto (u^{3124}-1)/5\bmod5
\]
in this basis by multiplication modulo \(25\). This identifies principal units modulo fifth powers with the additive residue algebra up to an invertible scalar. All four displayed global units have norm one, and the augmented six-row matrix has rank six by elimination over \(\mathbf F_5\). The checks use only integer arithmetic.
