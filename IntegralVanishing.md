# A level-independent annihilator at a split non-banal prime

This paper note uses [A] A'Campo–Hevesi–Thorne–Whitmore, [arXiv:2607.11763v1](https://arxiv.org/pdf/2607.11763v1), especially §§2 and 5.4, and [C] Caraiani–Scholze, [arXiv:1909.01898v2](https://arxiv.org/pdf/1909.01898v2). We give precise changes to [A, Theorem 2.5.7]. The integer there is divisible by the coefficient prime in our application. Ordinary vanishing after localization at a residual system of distinct roots would not suffice either. We need an integral relation of bounded exponent on the whole cohomology, including at residual systems with repeated roots.

## 1. The assertion

Use the PEL unitary similitude group of [A, §2.1] for a CM field F with totally real subfield F^+, in signature (r,r) at every place, r>=2. Write d=r^2[F^+:Q] and h=2r. We denote the coefficient prime by p, assumed odd, and the auxiliary rational prime by l. Thus the two prime names are interchanged relative to [A, §2]. Suppose l splits completely in F and l=1 mod p. Use hyperspecial level K_l at l and good level elsewhere. Write O for a sufficiently large coefficient DVR and Lambda=O/varpi^a. We may adjoin square roots of l for Satake. For all such l one can in fact take a square root in Z_p. Let P be a p-power >=h, fixed independently of l. At each GL(h) factor at l put

    D_l(X) = product_{i!=j} (X_i/X_j - l) ((X_i/X_j)^P - 1).

Denote by D the spherical operator with normalized Satake transform the product of these polynomials over the places of F^+ above l, with trivial dependence on the similitude coordinate. A simultaneous scalar in a block leaves the polynomial unchanged.

**Proposition.** Some power D^B, B depending only on r and F, annihilates H^i for i<d and H_c^i for i>d, integrally and modulo every varpi^a. The same holds for the unitary group U(r,r) over F^+ with the corresponding spherical operator, and for finite free local systems carried at places away from l, with an exponent still depending only on r and F. For a family of ranks up to r we may use the same P and B throughout. On the characteristic-p fiber the nonvanishing condition of D at l is just pairwise distinct Satake roots in each block.

The operator is invariant under the Hecke involution. Under unnormalized Satake for a parabolic with residual unitary factor of rank parameter r' the product on that factor with the same P divides the transform of D. Indeed within each Levi block all the parameters are multiplied by the same power of the norm. Removing the ordered pairs internal to the indicated factor leaves a polynomial invariant under its block Weyl group and the other block Weyl groups. This verifies the divisibility in the integral spherical Hecke algebra. These features will be used with the split prime varying.

## 2. An integral spectral function

As in [A, §§2.3.3 and 2.5], use the spectral Bernstein centre and the component of tame parameters, with Frobenius phi and tame generator tau satisfying phi tau phi^(-1)=tau^l. On all other components set our function equal to zero. Write

    N = product_{j=1}^h (l^j-1) = p^a0 M,         p does not divide M,
    e(Z) = (1/M) sum_{b=0}^{M-1} Z^(b p^a0).

The tame-coordinate part of the function is the product of det e(tau_v) over the GL(h)'s and e(tau_0) on the similitude factor. Its Frobenius part is the product of D_l evaluated on the eigenvalues of phi_v. This is a regular invariant function over O, since symmetric Laurent polynomials are polynomials in the characteristic coefficients and the inverse determinant. In particular we use the product over **off-diagonal** pairs directly, with no diagonal factors (1-l). Call the resulting function z. At unramified parameters the tame-coordinate part equals 1, so the image of z on the hyperspecial spherical algebra is exactly D by the Satake calculation of [A, Lemmas 2.5.3 and 2.5.5].

We verify that z vanishes on the semisimple parameters in characteristic zero coming from every nonordinary inner form G_b, in the notation of [A, Example 2.3.1]. The eigenvalues of tau in each tame parameter have order dividing N, by the permutation induced by the l-power map. At a point where z is nonzero they all have p-power order. In a semisimple parameter the inertia action is finite and diagonalizable in the tame case. Conjugation by Frobenius on its characters has p-power order since l=1 mod p. If an orbit has length e0>1, that length is a p-power <=h. On the corresponding sum of character spaces the spectrum of Frobenius contains a full coset of the e0-th roots of unity. Take an eigenvector of phi^e0 on one space and its iterates. This contradicts the factor with exponent P in D_l. Thus each inertia character is fixed by Frobenius, and the semisimple parameter is a direct sum of characters. Within a single GL factor no two characters have ratio the norm or its inverse, by the other factors of D_l. These statements include possibly ramified characters.

By [A, Theorem 2.3.5] and its proof, this support cannot come from a non-quasisplit inner form of a Levi. For completeness, decompose the supercuspidal support of the inner form and transfer its blocks by Jacquet–Langlands. Each block gives an essentially discrete series. Its semisimplified parameter consists of consecutive norm twists of one irreducible Weil representation. Being a sum of characters forces Weil degree one. Absence of a norm pair forces length one. All the transferred blocks must therefore have dimension one. A factor GL_a over a division algebra of degree >1 cannot have such support. For b different from the ordinary class at least one such factor is present by the minuscule slope calculation of [A, Example 2.3.1]. The argument is unaffected by a simultaneous twist on any GL factor.

Consequently the image of z in the integral Bernstein centre of G_b is zero by [A, Lemma 2.5.3]. We have used here the same integral centre morphism and the same characteristic-zero separation of its target as [A], and only changed the function fed into it. In particular we have not divided an annihilating relation on torsion by l-1 or by a group order.

## 3. The ordinary term at finite level

Use [A, Theorems 2.4.1, 2.4.2 and Proposition 2.4.7], with Lambda coefficients. In the derived category of smooth representations at l, the compactly supported cohomology of the tower has the Mantovan filtration with b-piece

    j_1^* T_mu,C j_{b,!} (V_b[-d]),        V_b = R Gamma(Ig_b^*, j_! Lambda).

Here j is the inclusion of the open Igusa variety in the partial minimal compactification. For the ordinary b the shifts cancel, giving induction from the parabolic attached to mu of V_b. The object whose finite-level cohomology we want is obtained by **derived** K_l-invariants. This follows also from the covering spectral sequence used in [A, proof of Theorem 2.5.7], first taking exact invariants under the pro-l congruence kernel and then derived invariants under the finite quotient. All the maps are compatible with the Hecke actions.

For the ordinary term this gives

    R Gamma(K_l, Ind_{P_mu}^G V_b) = R Gamma(K_M, V_b),                 (1)

where K_M is the integral maximal compact of the ordinary Levi. Use Iwasawa decomposition, Shapiro for the closed subgroup K_l intersect P_mu, and exact invariants under the unipotent integral pro-l radical. For example, compact induction from a closed subgroup of the compact group here is continuous coinduction in smooth modules. It is exact by locally constant lifting on a sufficiently fine finite partition, and takes injectives to injectives by adjunction. A normalization by an unramified character does not change (1).

We explain why (1) is concentrated in degrees <=d, **including when p divides the order of the finite reductive quotient**. In this calculation one may start at any sufficiently deep principal prime-to-l level. The ordinary group in [C] is a split ordinary l-divisible group with the given endomorphisms and polarization up to scalar. Its automorphism group on geometric points is K_M. Indeed at each split pair one has the automorphisms of the rank-r étale and multiplicative summands on one side and the common integral similitude scalar. The maps on the other side are determined by the pairing. Thus the group is

    product_{v|l in F^+} (GL_r(Z_l) x GL_r(Z_l)) x Z_l^* .

This is the compact acting on the Igusa torsor. Use [C, §§2.2–2.3, Theorem 3.2.8, Proposition 3.3.4, Definition 3.3.7 and Lemma 3.3.8]. Write U for the central leaf and Y for its affine partial minimal compactification, taking perfections as needed. At finite l-power level j we have an open torsor U_j -> U with finite group H_j, the corresponding quotient of K_M, and its normalization f_j:Y_j -> Y. This is finite, with U_j=f_j^(-1)(U). Work before perfection for finite covers, or use invariance of the étale topos under universal homeomorphisms. The transition maps are finite and the infinite object is their limit. At the level of étale sheaves on Y set

    W_j = f_{j,*} j_{j,!} Lambda,         j_j : U_j -> Y_j.

This is extension by zero of the direct image on U. There are no higher direct images, by proper base change on finite fibers. The stalks at geometric points of U are the regular permutation modules of H_j and those outside U are zero. This last fact removes any issue about stabilizers on the boundary.

For precision one can run the calculation with the direct limit W of these sheaves as a sheaf of smooth K_M-modules. Its derived global sections are V_b, by continuity for finite transition maps with extension by zero from the compatible quasi-compact opens. This comparison is equivariant in the derived category. Indeed pullback and adjunction give the natural map to the cohomology of the limit, and forgetting the smooth action is conservative. For a deep pro-l normal subgroup K(j) with quotient H_j, taking invariants is exact by averaging and carries W to W_j on stalks. It commutes with derived global sections: the invariants projector on smooth sheaves is a natural direct summand and its underlying sheaf projector is the averaging operator. Equivalently compute at finite layers j' >= j and average over K(j)/K(j') before taking the filtered colimit. The finite levels carry their natural equivariant sheaf cohomology complexes, and the pullback maps are maps in the derived category with the inflated actions. Filtered colimits are exact and continuity of étale cohomology identifies their underlying cohomology groups with the desired ones.

Now R Gamma(H_j,W_j) = j_{U,!} Lambda as sheaves on Y, where j_U:U -> Y. This follows on stalks by the finite-group cochain resolution and the regular permutation calculation, including the zero stalks. The same resolution gives

    R Gamma(K_M,V_b) = R Gamma(H_j, R Gamma(Y,W_j))
                     = R Gamma(Y, j_{U,!} Lambda).

In the second equality use the first-quadrant double complex of finite-group cochains and étale cohomology, or the derived functors of the two commuting section functors. The right hand side vanishes above d by Artin vanishing on the affine Y of dimension d, as in [C, Proposition 2.8.2]. This proves the ordinary bound. In particular no estimate by a multiple of the order of H_j was used.

## 4. Passage to all levels

On every nonordinary term of the filtration the action of z is zero by §2 and the argument of [A, Proposition 2.4.5 and Corollary 2.5.6]. One can also allow a power bounded by 2d+2 here. Indeed restriction of the central transformation to the b-stratum acts by zero on smooth representations. A bounded complex of them is built out of its cohomology objects by truncation, so a power bounded by the length of the amplitude acts by zero on V_b. This follows by the triangle argument: an endomorphism from a central transformation which kills the quotient factors through the first term, where a further specified power is zero. Use [A, Theorem 2.4.1] to bound the length. Apply j_{b,!}, the Hecke functor and j_1^* using the commutation in Proposition 2.4.5.

After derived K_l-invariants, the action on cohomology is the spherical operator D. In detail, cohomology of derived invariants in degree i is Hom out of compact induction of the trivial K_l-module into the complex shifted by i. By centrality one can act on the source, whose degree-zero endomorphism algebra is the ordinary spherical Hecke algebra. This is exactly the image computed in §2. This identification needs no projectivity of compact induction from the hyperspecial. Now the long exact sequences of the filtration and §3 show that D to the power given by the product of (2d+2) and the number of Kottwitz elements suffices in compact degrees >d. This number is bounded in terms of the ranks and the number of factors by the slope list in [A, Example 2.3.1]. By inversion of the ordered pairs D is self-adjoint under the Hecke involution, so Poincaré duality over the self-injective ring Lambda gives the other half in degrees <d.

Finally pass to the unitary group by [C, Lemma 2.1.1], taking the principal levels away from l small enough. For good levels and finite locally constant free Lambda-systems carried away from l, take a normal level away from l trivializing the system, contained in a principal level as above. More explicitly one can use principal congruence levels inside integral compact subgroups, normal in the larger integral group. A fixed sufficiently divisible principal modulus outside l and its multiples can be used in the PEL construction. The Hochschild–Serre spectral sequence in ordinary degrees i<d has at most d terms in the filtration, each a subquotient of finite sums of cohomology in degrees <=i upstairs, tensored with the coefficient module. The chosen prime is outside the level change and the Hecke maps commute with the spectral sequence. Thus multiplying the exponent by d is enough independently of indices, weights and coefficient exponents. Use duality once more for compact supports. Integral free lattices follow by reduction to all a and finite generation of cohomology at fixed level. This proves the proposition.

## 5. Scope

The extra factor with exponent P can vanish in characteristic zero at a repeated-root generic parameter. This theorem is designed for the locus with distinct P-th powers, which is open and detects precisely the usual distinct-root locus in characteristic p. It supplies an annihilating operator on torsion with a bound uniform in the auxiliary prime and tame level. It gives no concentration assertion for every maximal ideal. The two changes relative to [A] are separate. The spectral calculation removes the scalar factors needed to single out unramified parameters. The finite-level calculation on the ordinary stratum avoids the index introduced by taking invariants one cohomology group at a time.
