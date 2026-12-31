# The dyadic comparison for the quintic of discriminant −4511

The [absolute calculation](volume.md) and [odd-prime tests](regulator.md) leave a denominator at two. We prove that the same class \(B_F\) lies in the **integral** free \(K_3\) lattice, is primitive at two and gives
\[
 v_2(\zeta'_F(-1)/R_2(F))=1,\quad
 K_2(\mathcal O_F)\{2\}\simeq(\mathbf Z/2)^3,\quad
 v_2(\#K_3(\mathcal O_F)_{\rm tors})=6 .                            \tag{13}
\]
Here braces denote the primary subgroup. These give the 2-part of the Bloch–Kato equality in the normalization of [Burns–de Jeu–Gangl–Rahm–Yasaki](https://arxiv.org/abs/1909.09091v3), abbreviated BDJGRY. Together with the odd-prime results this covers **each prime dividing the order of \(S_5\)** for the standard rational summand with the stated lattices. We make no assertion of the full group-ring ETNC.

## An order-sixteen test that keeps the boundary

Use the modified pre-Bloch group with the five-term relation and \([x]+[1-x]=[x]+[x^{-1}]=0\). Its modified Bloch subgroup is the kernel of the boundary \(x\otimes(1-x)\) in the tensor square modulo \(u\otimes(-u)\). Changing the overall sign does not affect the kernel. By BDJGRY Theorems 3.23 and 3.28 and Suslin's exact sequence, its free quotient identifies integrally with \(K_3(\mathcal O_J)_{\rm tf}\) for a number field \(J\). For \(J=F\) and \(J=\mathbf Q(\sqrt{-3})\) the modified Bloch group has no 2-torsion since neither contains \(\sqrt2\).

Use the prime \(t=15\bmod31\) of \(F\) and the following table \(l\) on residues \(0,\ldots,30\), with \(l(\infty)=0\), values modulo 16.
\[
 (0,0,8,15,2,6,1,6,14,10,2,15,0,0,0,15,
          8,1,0,0,0,1,14,6,2,10,15,10,14,1,8).
\]
The [integer check](checks/dyadic.py) verifies alternation and every nondegenerate five-term relation. Projective reduction gives a homomorphism \(l\) on modified symbols by the [collision argument](regulator.md#3-exact-specializations-including-degeneracies), which uses only addition and signs. It also verifies
\[
       l(x)\bmod2 = \epsilon(x)\epsilon(1-x)
         \quad(x\in\mathbf F_{31}\setminus\{0,1\}),
\]
where \(\epsilon\) takes value one on nonsquares and zero on squares. Extend \(\epsilon\) to the local multiplicative group by using the residue of the unit part. For any field symbol whose reduction is \(0,1\) or infinity, the same product is zero. At infinity the two unit parts have opposite signs and \(-1\) is nonsquare. Thus modulo two the map factors through the boundary, since \(\epsilon(u)\epsilon(-u)=0\). It follows that the entire modified Bloch subgroup maps into \(2\mathbf Z/16\). Its torsion maps to zero by the absence of 2-torsion.

Here this upper bound on the image is exact. Put
\[
  w=1+t-t^3,\qquad
  x=1+2t-t^3=t^{-2},\qquad
  y=-1-2t-2t^2+t^3+t^4=-w/t^2 .
\]
One has \(1-x=-1/(tw)\) and \(1-y=w^2/t^2\). The two boundaries of \(A=[x]+[y]\) cancel, already modulo antisymmetry. Indeed they are respectively \(2t\wedge w\) and \(-2t\wedge w\) in multiplicative notation, since diagonal and sign tensors are killed by two. The residues \(4,13\) give \(l(A)=2\). Hence **every generator** of the rank-one free Bloch group of \(F\) has image twice a unit modulo 16.

## The exact index

Let \(X\) be the [explicit transfer](transfer.md). Its boundary vanishes rationally. Since \(F^\times\) is the product of its order-two roots of unity and a free abelian group, the torsion in the antisymmetric tensor square is killed by two. Thus \(2X\) is an integral Bloch element. The transfer calculation gives
\[
                    D(2X)=4D(\beta).
\]
By (5)–(7) of [the regulator comparison](regulator.md) and injectivity on the rational free part, \(2X\) corresponds to \(4B_F\). All 1,490 terms reduce without an indeterminate pair of numerator and denominator at this prime. Their weighted sum gives \(l(X)=4\) and thus \(l(2X)=8\bmod16\). Since a generator has image twice a unit, the coefficient of \(2X\) has 2-adic valuation **exactly two**. This proves that \(B_F\) is integral at two and primitive. It was already integral away from two by (7), so it belongs to the integral free lattice.

There is a useful additional check of the signs. In the modified tensor square over \(F(i)\), expand the initial 49 boundaries with 28 formal variables for the distinct minors up to sign, as in [the transfer calculation](transfer.md). Off-diagonal coefficients vanish as integers, and replacing the diagonal \(a\wedge a\) by \((-1)\wedge a\) makes all sign coefficients even. Also \((-1)\wedge(-1)=0\) in this field. The script verifies this stronger cancellation directly. The transfer test above does not require descent of fixed classes through a quotient by torsion.

## Calibrating the Betti generator

We retain the universal proportionality (6) proved in [the regulator comparison](regulator.md) and determine \(v_2(c)\) independently of any general integral comparison conjecture on Bloch maps. Work over \(J=\mathbf Q(\sqrt{-3})\), let \(\xi=\exp(\pi i/3)\). Since \(1-\xi=\xi^{-1}\), the class \(2[\xi]\) has zero boundary modulo antisymmetry. Reduction at \(\xi=6\bmod31\) gives \(l(2[\xi])=2\), proving primitivity at two by the same parity test. The functional equation gives
\[
                   \zeta'_J(-1)=-D(\xi)/(12\pi).
\]
Indeed \(L(2,\chi_{-3})=2D(\xi^2)/\sqrt3\) and \(D(\xi^2)=2D(\xi)/3\) by the sine series. The dyadic tame kernel of \(J\) is trivial by the argument below. BDJGRY Corollary 2.6 and Example 2.7 for this abelian field give \(\zeta'_J(-1)=-\#K_2(\mathcal O_J)R_2(J)/12\). Comparing with the primitive real coordinate \(2|c|D(\xi)/\pi\) gives \(v_2(c)=-1\). Since the coefficient \(93\) in \(\zeta'_F(-1)=-D(\beta)/(93\pi)\) is odd and \(B_F\) is primitive at two, the first equality of (13) follows.

## The two finite groups and the determinant

Both fields have class number one and one dyadic prime, by the [quintic calculation](arithmetic.md) and the Euclidean Eisenstein ring. For either field the tame kernel modulo two injects into field \(K_2\) modulo two. In fact if a kernel element is twice a field element, the latter has only order-two or trivial tame symbols. At any odd prime with generator \(\pi\), the symbol \(\{\pi,-1\}\) of order dividing two lifts the sign at this prime and has trivial tame symbols elsewhere. Subtracting the necessary finitely many such symbols gives divisibility inside the kernel. We use localization and the vanishing of \(K_2\) of finite fields here.

By the degree-two norm residue isomorphism with \(\operatorname{Br}(J)[2]\) or \(\operatorname{Br}(F)[2]\), the tame classes are unramified at odd finite places. Local residues agree with the tame symbol modulo squares. The unramified Brauer group there is zero, and global reciprocity determines the unique dyadic invariant from the real ones. Thus the dimension is at most \(r_1\). This proves the assertion over \(J\). For \(F\), take the symbols \(\{-1,u\}\) for \(u=-1,t,w\). Their entries are units, they are killed by two, and their real invariants are the signs of the second entry. In increasing order of the three real roots, the rows of negative signs are \(111,100,001\) by the rational isolating intervals in [the script](checks/dyadic.py). They are independent. Since the tame kernel is finite, these three order-two elements giving a basis modulo two generate its whole 2-primary part.

In degree three use BDJGRY (2.12) for \(m=2,j=1\). The map from \(K_3(\mathcal O_F)\otimes\mathbf Z_2\) to \(H^1(\mathcal O_F[1/2],\mathbf Z_2(2))\) is onto with kernel of order \(2^3\). The target torsion is the invariant subgroup of \(\mathbf Q_2/\mathbf Z_2(2)\) of order eight, since the full cyclotomic image occurs by nonnormality and prime degree, and \(\min_{u\in\mathbf Z_2^\times}v_2(u^2-1)=3\). With finite kernel, the preimage of torsion consists of torsion, giving the last equality of (13).

Finally the factor in BDJGRY (2.4), Theorem 2.3 and Remark 2.5(ii), has exponent \(r_2+r_1=4\) at this weight, so the predicted valuation is \(4+3-6=1\) as obtained above. The sign is positive, also as required. At two the trace projector onto constants is integral because five is a unit. The integral permutation motive splits as the rational Tate summand and the augmentation lattice, including at infinity. Multiplicativity and the known rational Tate equality therefore give the 2-part for the standard summand. At five the projector is unavailable and [the trace sequence](arithmetic.md#3-integral-leading-term-and-the-trace-lattice) is required.
