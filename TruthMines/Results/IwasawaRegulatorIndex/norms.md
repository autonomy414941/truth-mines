# An actual first-layer obstruction on the rank-two exterior bidual

Let \(L=\mathbf Q(\theta)\) be the quintic of discriminant \(317029\) in [the arithmetic example](finite-term.md). Write \(\mathbf Q_j=\mathbf Q(\mu_{3^{j+1}})^+\), \(L_j=L\mathbf Q_j\), \(C_j=\operatorname{Gal}(\mathbf Q_j/\mathbf Q)\) and \(S_j=\mathbf Z_3[C_j]\). This notation \(S_j\) in this note denotes the group ring. Take \(T\) to be the natural rank-four trace-zero lattice over \(\mathbf Q\). Throughout \(n\ge3\) is odd. Define
\[
 A_j=H^1(G_{L_j,3},\mathbf Z_3(n)),\quad
 B_j=H^1(G_{\mathbf Q_j,3},\mathbf Z_3(n)),\quad
 U_j=\ker(A_j\xrightarrow{\operatorname{cor}}B_j).
\]
Subscript 3 on a Galois group allows ramification at three and infinity. All three lattices are torsion-free, since complex conjugation acts by \(-1\) on the scalar residual coefficients and these fields have real places. For \(n\ge2\) every scalar degree-one class is unramified away from three by tame inertia, so projection in Shapiro gives \(U_j=H^1(G_{\mathbf Q_j},T(n))\) and \(A_j=U_j\oplus B_j\) via the splitting by five. In this normalization the degree-one lattices are full étale regulator images.

For a module \(P\) over a commutative ring \(S\) put
\[
                 \bigcap\nolimits_S^b P
            =\operatorname{Hom}_S\!\left(
                \bigwedge\nolimits_S^b\operatorname{Hom}_S(P,S),S\right).
\]
Use the natural rational identification with the top exterior power over \(\mathbf Q_3[C_j]\). The map to level zero on this line is obtained by applying augmentation to the coefficient algebra and using corestriction on the rational module. In particular on a pure wedge it takes the wedge of the corestrictions. This convention fixes the map including any potential group-order factors.

## Theorem D

For each \(j\ge1\), corestriction \(U_j\to U_0\) has image of index three, independent of \(j\). The image is the intersection of all the norm images. Both the ordinary top exterior power and the rank-two exterior bidual have precisely the following image in the base line:
\[
              \operatorname{im}\!\left(
                 \bigcap\nolimits_{S_j}^{2} U_j
                   \longrightarrow \bigwedge\nolimits_{\mathbf Z_3}^2 U_0
                \right)
                      =3\,\bigwedge\nolimits_{\mathbf Z_3}^2 U_0.     \tag{14}
\]
In particular a primitive element of the base line cannot be the unmodified norm of an integral element even from the first cyclotomic layer, in any of these higher twists. This gives an explicit obstruction to using a primitive rank-two Euler-system norm relation on the bare degree-one line. A full determinant relation can have precisely the missing factor.

## A finite-level normal form

For \(L\) in odd parity the coefficient at the closed point is \(\mu_3\), with no invariants. Kummer theory gives \(h^1=4\), from three independent 3-units and the one-dimensional 3-class group, and \(h^2=1\). The cochain construction of [(3)](degree.md) uses just absence of residual invariants and cohomological dimension two, so applies to this scalar coefficient as well. The odd Iwasawa \(H^2\) is \(\mathbf F_3\) by [the first-layer arithmetic proof](finite-term.md). Thus the minimal matrix \(\Lambda^4\to\Lambda\) is a row generating the ideal \((3,X)\).

Use the coordinate \(Z\) of [the specialization argument](specialization.md) for the given \(n\). The ideal becomes \((3,Z)\). By invertible column operations over \(\Lambda\) the row becomes
\[
                                  (3,Z,0,0).
\]
Indeed lift two coefficient combinations giving \(3,Z\). Their reductions in the free source are independent since their images in \(\mathfrak m/\mathfrak m^2\) are. Extend them to a basis and subtract multiples of them to zero the remaining entries. The changes can depend on \(n\) and are fixed throughout the tower.

Modulo \(\omega_j=(1+Z)^{3^j}-1\), put \(\sigma=1+Z\) and \(N_j=1+\sigma+\cdots+\sigma^{3^j-1}\). This is the group ring \(S_j\). The choice of a left or inverse action on the regular permutation module may replace \(\sigma\) by its inverse, preserving the ideal, norm and augmentation. Shapiro with the regular representation and the quotient maps give identifications compatible with corestriction:
\[
     A_j\simeq I_j\oplus S_j^2,\qquad
     I_j=(3,N_j)\subset S_j,\qquad
     H^2(G_{L_j,3},\mathbf Z_3(n))\simeq\mathbf F_3 .                   \tag{15}
\]
Indeed in \(3x+(\sigma-1)y=0\) the second coordinate determines the first. The allowed \(y\)'s are exactly \(I_j\), since modulo three the kernel of multiplication by \(\sigma-1\) consists of constant coefficient vectors, i.e. the span of \(N_j\). The case \(j=0\) has \(N_0=1\). For \(j\ge1\), augmentation maps \(I_j\) onto \(3\mathbf Z_3\), since \(N_j\) maps to \(3^j\).

For \(\mathbf Q\) the corresponding residual dimensions are \(h^1=1,h^2=0\). Thus \(B_j\simeq S_j\) compatibly with augmentation. The splittings \(A_j=U_j\oplus B_j\) commute with vertical corestriction by the tower formula and the double coset formula, since \(L\) and \(\mathbf Q_j\) are linearly disjoint. It follows that \([U_0:\operatorname{cor}U_j]=3\). These subgroups are nested with the same index, proving the norm assertion.

Equivalently at the base the class of a cocycle is a norm if and only if its restriction to the first layer is a sum of the three conjugates of a class there. The forward implication is restriction-corestriction, and the converse uses injectivity of restriction since \(T(n)^{G_{\mathbf Q_1}}=0\). This is the criterion in [the closed first-layer target](Statement.lean).

## The bidual calculation

The group ring \(S_j\) is self-dual over \(\mathbf Z_3\) via the coefficient of the identity in a product. For a finitely generated \(S_j\)-module \(P\) free as a \(\mathbf Z_3\)-module, composition with that coefficient identifies \(\operatorname{Hom}_{S_j}(P,S_j)\) with the \(\mathbf Z_3\)-linear dual of \(P\). The inverse sends a functional \(u\) to \(v\mapsto\sum_{g\in C_j}u(g^{-1}v)g\). In particular \(I_j\) is reflexive.

In the direct sum (15), \(I_j\) has rational rank one in each simple factor of \(\mathbf Q_3[C_j]\). The summands involving at least two factors of \(I_j^*\) in \(\bigwedge^3 A_j^*\) are therefore \(\mathbf Z_3\)-torsion and vanish after dualizing into \(S_j\). The remaining summand gives
\[
                        \bigcap\nolimits_{S_j}^3 A_j
                          \simeq I_j^{**}=I_j
\]
in the rational exterior coordinate given by (15). It is already generated by ordinary exterior products using one element of \(I_j\) and the two free coordinate vectors. Its image at level zero is \(3\mathbf Z_3\) in that coordinate.

Now use \(A_j=U_j\oplus B_j\). Since \(B_j\) is free of rank one and \(U_j\) has rational rank two in every component, the same exterior decomposition identifies the top bidual of \(A_j\) with the rank-two bidual of \(U_j\) tensored with \(B_j\). These identifications agree with the corresponding rational exterior maps. A compatible generator of \(B_j\) corestricts to a generator of \(B_0\). This proves (14). For the ordinary exterior power, the image is exactly the determinant of the image sublattice of \(U_0\), also of index three.

## Arithmetic meaning

For all odd \(n\ge3\), the inverse determinant of the scalar complex over \(L\) in (15) at level zero maps onto \(3\det A_0\), by (13) or by its displayed row. The scalar summand over \(\mathbf Q\) has unit correction. On removing it, the remaining inverse determinant thus gives \(3\det U_0\) in this comparison. In particular (14) is compatible with the full determinant lattice. No contradiction to ETNC follows.

As a separate consequence, the integral Quillen–Lichtenbaum comparison gives for each \(n\ge2\)
\[
  \mathbf Z_3\otimes K_{2n-2}(\mathcal O_L[1/3])
     \ \simeq\
   \begin{cases}
      \mathbf Z/3 & n\ \text{odd},\\
      0           & n\ \text{even}.
   \end{cases}
\]
The even branch uses \(M_{L,0}=0\) and specialization in top degree. The same formula holds at every \(L_j\) by (15) and its even counterpart, using \(H^2\) as the top cohomology under quotient of coefficients. For the comparison use [Johnston–Nickel (1.2)](https://arxiv.org/abs/2010.03186) with \(i=0\), \(r=1-n\).
