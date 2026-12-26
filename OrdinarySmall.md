# Ordinary lifting at odd primes, including primes dividing the rank

Paper proof for independent verification. We use the explicit changes of level of *OrdinaryTorsion.md* (OT), the annihilator theorem of *IntegralVanishing.md* (IV) and the moving inertia argument of *MovingPrimes.md* (MP, §§7–9). We do not use MP's crystalline lifting theorem or its argument with the Emerton–Gee stack. The result below allows change of weight as well as arbitrary changes of tame monodromy.

## 1. Statement

Use [ACC] = Allen et al., [arXiv:1812.09999v2](https://arxiv.org/pdf/1812.09999v2) throughout for notation and locators. The other main references are [M] = Miagkov–Thorne, [Forum Math. Sigma 11 (2023), e8](https://doi.org/10.1017/fms.2023.3), and [T] = Thorne, [Automorphy lifting for residually reducible l-adic Galois representations](https://www.dpmms.cam.ac.uk/~jat58/reducible_lifting.pdf), §§3.3.2–3.3.3. Use p for the coefficient prime, epsilon for its cyclotomic character and HT(epsilon)=-1. Work over a sufficiently large coefficient DVR O with uniformizer varpi and residue field k.

**Theorem 1.** Let p be an odd prime, n>=2, and F an imaginary CM or totally real field. Suppose:

1. r is a continuous n-dimensional p-adic representation of G_F, unramified almost everywhere and potentially semistable at each p-adic place, ordinary of regular labelled weights in the sense of [ACC, Theorem 6.1.2(2)]. That is, at each w above p it has an upper triangular basis in which the i-th diagonal character on an open subgroup of inertia agrees under local reciprocity with

       u -> product_{tau inducing w} tau(u)^(-lambda_{tau,n-i+1}-i+1),

   for integral dominant lambda. We allow a different lambda at different labels.
2. There is a regular algebraic cuspidal pi over F, iota-ordinary for the fixed coefficient identification iota, with bar r_iota(pi) isomorphic to bar r. Its weight can differ from iota lambda.
3. The group H=bar r(G_{F(zeta_p)}) is absolutely irreducible. Either of the following is sufficient.
   * (a) p>n and H is adequate in the sense of [M, Definition 1.1].
   * (b) H has no quotient of order p, H^1(H,End(k^n))=0, and the rank-one spectral projectors of all elements of H with n distinct eigenvalues span End(k^n). Here k contains the eigenvalues. There is **no size inequality** between p and n in (b).

Then r is attached to an iota-ordinary regular algebraic cusp of weight iota lambda over F. The cusp is unramified away from p wherever both r and pi are unramified.

In particular no hypothesis is imposed on the existence of a rational prime simultaneously generic at all embeddings. There is no scalar assumption. In (b) the hypotheses concern the full adjoint, including its scalar line. They are possible for p dividing n, when enormity in [ACC, Definition 6.2.28] is impossible. We give a rank-six example in characteristic three and a fifth symmetric power transfer below. The theorem needs an actual ordinary comparison, as in [ACC].

### Strategy

The local equations of [ACC, Theorem 5.5.1] at p are needed on large components of a patched algebra. We replace their residual genericity assumption by working *before* imposing these equations, retaining a multiplier on their error ideal. The key point is to transfer trace identities instead of a map of localized integral Hecke rings. Two finite twists separate the two ordered lists of characters at p. No inversion of the multiplier takes place until we use the moving inertia argument on a prime of the patched algebra.

The use of p>n in the usual proof raises separate issues. The topological statements for the away-from-p type change are covered by [T, Proposition 3.15, with the correction recalled in §7] if the residue fields contain sufficiently many p-power roots. For the change of level at auxiliary primes with distinct Frobenius roots we use the trace on **one ordering**. Dividing by the index of the full flag subgroup would not work. To treat stabilizers we select one extra tame level where the p-part of the residue group has exactly the order of the global p-power roots.

## 2. Preparation

Adjoin p-power roots of unity up to an order strictly greater than 2n. The first step to F(zeta_p) gives the group H and the further steps preserve it since H has no p-group quotient. Use soluble preparation as in OT, §G and [ACC, §6.6.10]. In particular preserve H by splitting places detecting the conjugacy classes of the residual extension at the starting field. There is no designated generic prime to preserve. Use the letter F for the resulting CM field and write f=[F^+:Q]>1. As there, arrange the splitting in imaginary quadratic subfields of rational primes ramified in F or below the relevant bad places, and of p.

At R, the set of remaining non-p places of ramification of either input, the local reductions are trivial, the comparison has Iwahori invariants and the target has unipotent inertia. At p the reductions are trivial and the local degrees are larger than n(n+1)/2+1. Kill the finite parts of the weight characters of r and of the ordinary refinement of pi, including the tame parts after comparison with the algebraic weights. Require the two algebraic weight characters kappa_mu, kappa_lambda of OT, §A to vanish multiplicatively on all principal-unit torsion (i.e. to have value 1). Recall that this can be achieved by local norm pullback. First extend until the cyclotomic Z_p-tower is totally ramified. Then take an unramified extension of degree the order of the local p-primary roots. It acquires no new such roots and its norm kills them. The requirement persists in any further extension. Soluble preparation and descent are legitimate by absolute irreducibility on the top field, [ACC, Proposition 6.5.13] and ordinary base change as in [ACC, §6.6.10].

Let Z be the global p-power roots of the prepared F, of order p^s. Add a set A_0 of two good degree-one places of distinct odd residue characteristics away from all exceptions. Require trivial residual Frobenius and

    ord_p(q_x-1) = s                 (x in A_0).                       (2.1)

Indeed H has no p-group quotient, so we can specify Frobenius trivial in the residual extension and nontrivial on F(zeta_{p^(s+1)}). Degree-one places suffice by Chebotarev. Avoid rational ramification of F, and hence these primes split in the fixed imaginary quadratic subfield. Independently choose A_1 consisting of two complete conjugate pairs over distinct fresh odd rational primes split completely in the normal closure of the residual extension. All four have trivial local reduction. Take A=A_0 union A_1, B=R union A and S=B union S_p. Neatness on the larger unitary groups uses A_1 as in MP, §6.1. Both outside blocks have unipotent reduction there, including the block from the partner, and the two residue characteristics are distinct. Condition (2.1) is used only at A_0 for the stabilizer argument. We make no splitting prescription in the normal closure for A_0 and impose no upper bound on the p-part of the residue group at A_1. At every member of B allow the two tame tuples, all trivial or pairwise distinct of product 1. Such nontrivial tuples exist by the p^s-th roots, taking opposite pairs of distinct exponents and adding zero if necessary. We always choose the characters of p-power order.

At p let U be the product over w|p of n copies of the principal units of F_w, U_tor its torsion and U_c the product of n copies of 1+m_w^c. Put Lambda=O[[U/U_tor]]. In these raw variables the universal inertial characters are

    u -> Norm(u)^(1-i) [u]_i

on principal units, with the tame residual value fixed (trivial in the preparation). The coordinate change and arithmetic maps are those of OT, §E1. The **big** local problem at p uses unrestricted framed lifts with these weight variables, with no relation yet between them. The **ordinary** quotient imposes [ACC, §6.2.6], on the indicated component, i.e. the image ring of the following equations after adjoining the unramified parts of the n ordered characters chi_i:

    charpol(r(g)) = product_i (X-chi_i(g)),
    product_{i=1}^n (r(g_i)-chi_i(g_i)) = 0                           (2.2)

for all g and all lists of local elements g_i, in that order. Scalars stand for scalar matrices. Write J_w for the kernel of passage to this quotient in the big local ring. These are ideals independent of tame level.


## 3. Integral relations at the ordinary boundary

The following argument replaces the use of [ACC, Theorem 5.5.1] in OT, §E3. It works before specializing any of the tame diamonds. Fix an ordinary level K(c,c) as in [ACC, §5], with c>=1, and a good integral product level away from p with the paired restrictions at A_1 of §2 and §6.2 (or refinements). We will use it for varying auxiliary levels but with fixed residual system. Let r_0 denote the representation in an operator quotient with its unramified Frobenius polynomials, initially with **no** assertion at p. Its existence modulo bounded nilpotents follows from [ACC, Theorem 2.3.7]. The argument applies also if such a lift in a further quotient with more operators has already been given. Use the notation chi_{w,i} for the ordinary local characters in the larger algebra of operators, as in [ACC, Theorem 5.5.1], at weight zero. In particular these use the invertible normalized U operators and integral diamonds. Write e>=1 for the coefficient exponent when working modulo varpi^e.

### 3.1. Two finite twists

Fix a half of the p-adic places. Choose two finite characters theta_1,theta_2 of order prime to p. They are unramified at p and for each w in that half their values at local Frobenius are a_1,a_2, with reductions distinct and different from 1, and their values on the other half are 1. Use the Kummer and ray class construction of MP, §8.1, twice, for a fixed odd prime exponent prime to p and the class number, with two distinct nonidentity values. Prescribe the given values simultaneously at all p-places and 1 at the remaining fixed bad places and their partners. Use fresh degree-one modulus primes over distinct unramified rational primes. These rational primes split in the fixed imaginary quadratic field and no other ramification is needed. Fix them before choosing the varying auxiliary levels, whose rational residue characteristics avoid the ramification of the twists.

Put, for h=1,2,

    V_h = r_0 theta_h,
    V'_h = (r_0 theta_h)^{c,dual} epsilon^{1-2n},
    P_h = V_h + V'_h.                                                   (3.1)

A plus between representations denotes direct sum. At every w use the two lists

    b_{h,j} = chi_{w,j} theta_h,
    b'_{h,j} = (chi^c_{w^c,n+1-j} theta_h^c)^(-1) epsilon^{1-2n}.

They are each ordered as written. At a split rational prime l outside the exceptional set, use IV for U(n,n), P any fixed p-power at least 2n, with spherical operator D_l. Recall l=1 mod p automatically. Let L_h(l) be the value of its polynomial on the global pair (3.1) over l, taking the product over all places of F above l so that using both halves merely squares the operator. Put L(l)=L_1(l)L_2(l).

We prove the following interpretation of the ordinary equations. In the cohomological operator quotient with r_0, at finite coefficients and after including the character operators, a fixed power of L(l) annihilates a **bounded power of the ideal I of common consequences** of the following two sets of trace identities, for all the shuffles used. Namely

    L(l)^C I^C = 0,                                                      (3.2)

for C independent of c,e,l and the varying tame levels. We can omit a further finite set of l depending on c,e and level. For each w one uses the lists above, interleaved by a shuffle that preserves the order within each list. At a given cohomological degree the shuffle can be fixed on the test summand. The two identities for a given h and shuffle, with list of length 2n denoted by z_1,...,z_{2n}, are

    det(X-P_h(Y)) = product_i (X-z_i(Y)),
    tr(P_h(g) product_{i=1}^{2n}(P_h(Y_i)-z_i(Y_i))) = 0.               (3.3)

Here Y,Y_i run over the local group algebra at w, g over the global group, and all polynomial coefficients in linear combinations in Y may be used. We shall apply a common ideal of consequences of (3.3) independent of the shuffle, as specified in §4. In (3.2) at several summands it is this common ideal, contained in the intersection of the applicable test ideals, that is meant. See (3.4) for the product form before taking common consequences. We give the transfer on each summand first.

### 3.2. CTG weights and a central level change

Follow [ACC, Lemma 5.4.8, Proposition 5.4.13 and pp. 125–129]. Use its weight eta (there called lambda) for the exponent e, with O(eta) trivial modulo varpi^e. For each i=0,...,n^2-1 we have the CTG weight tilde eta_i on U(n,n), the integer a_i^{tw} giving the scalar weight shift and the shuffle w_i realizing degree if. In fact we can and do have

    epsilon^{a_i^{tw}} = 1 modulo varpi^e.

In that proof the integer M is divisible by 8(p-1) times the order of (O/varpi^e)^*, and the shifts are M/8 mod M/2. The choice immediately after (5.4.12) in [ACC] imposes precisely this congruence on the shift itself. The rho terms affect the dominance inequalities only. The shift therefore disappears on reduction. Enlarge M by a multiple if necessary so that it is also divisible by twice the number of roots of unity in F.

[ACC, Corollary 5.2.18] takes lower-triangular depth c' >= max(1,c) at diagonal depth c, assuming the congruence of lowest-weight characters on the diagonal congruence subgroup. Here we have it even on the whole integral torus. To also allow direct reduction of the coefficient action to triangular matrices, throughout §§3.2–3.4 first replace K(c,c) by K(c,c') with c' >= max(c,e max_{w|p} e(F_w/Q_p)). Keep c fixed. This induces an ordinary isomorphism, equivariant for the diagonal quotient, by [ACC, Corollary 5.2.16], for any of our coefficients modulo varpi^e. Work at this level in the integral argument, change weights after reducing modulo varpi^e, and return by the same level isomorphism. The deeper lower entries vanish on reduction at every label.

For the moment refine the level away from p by taking product kernels on the determinants for the fixed twists. The scalar action of **every** global unit on V_eta is already trivial. Indeed eta/M is integral and has constant paired weight sums by the formulas in [ACC, Lemma 5.4.8]. Its central character on a real unit is an integral power of the absolute-field norm to Q, hence a sign. For a CM unit u, u/u^c is a root of unity by Kronecker's theorem, so raising u to the number of roots of unity gives a real unit. Our extra divisibility of M proves the claim. Scalar shifts do not affect this, since the norm of a CM unit to Q is 1. Thus no arbitrary tame primes are needed for this scalar condition.

It is useful to make the following small change to [ACC, Lemmas 5.4.14–16]: the central subgroup written in Lemma 5.4.15 can couple different places, whereas the definition of good subgroup on p. 14 requires a product. Here is a product construction, including when p divides n.

Write E_0=O_F^*, and for a level K write U(K) for its global scalar units and M(K)=E_0 intersect det K. It suffices to have

    [M(K):U(K)^n] prime to p.                                            (3.2a)

Start with the above level K_0. The pro-p completion of E_0 is Z times Z_p^{f-1} with Z the p-power roots of order p^s. Choose free generators u_1,...,u_{f-1} modulo roots of unity, and N>=s so large that the closure of U(K_0) contains p^N Z_p^{f-1} in the free part with trivial Z coordinate. Set b=N+ord_p(n).

Take f-1 new primes v_i at which ord_p(q_{v_i}-1)>=b+s and such that the matrix of discrete logarithms of the images of the u_j in the p-parts of their residue groups is invertible mod p. Indeed the classes of the u_j are independent in F^*/F^{*p} even together with a generator of Z. The p-th-root extension for the u_j is disjoint from F(zeta_{p^{b+s}}) over F, since the latter is cyclic with unique degree-p subfield given by adjoining a p-th root of a generator of Z. Prescribe a dual basis of Frobenii by Kummer theory and Chebotarev. The p-th power residue symbol at each place is exactly the indicated mod-p discrete logarithm up to a unit. Also take a new v_0 with ord_p(q_{v_0}-1)=s. All these places can be chosen of degree one over pairwise distinct fresh unramified rational primes by Chebotarev over F, since places of higher degree have Dirichlet density zero. This supplies the rational splitting required for every new tame level.

At v_i for i>=1 require reduction to a scalar whose p-part is a p^N-th power. At v_0 require reduction to a scalar of order prime to p. These are normal product refinements. At the first places the Z coordinate has discrete log divisible by p^b. Thus the new scalar unit conditions there impose exactly p^N-divisibility on the free exponents, and the determinant conditions impose p^b-divisibility. The condition at v_0 then kills exactly Z for both groups. More exactly the scalar tests are p-primary. For determinants there is also the requirement that the prime-to-p part of each reduction be an n-th power in the prime-to-p part of the residue group. Its additional index divides a product of prime-to-p orders. It cannot affect the pro-p closure (and for the upper bound on M(K) we may drop it). Taking a p-primary kernel commutes with pro-p closure here, since it is the inverse image of an open subgroup in the completion. Hence the closure of U(K) is exactly the free lattice p^N Z_p^{f-1} with trivial Z coordinate, and that of M(K) is contained in p^b Z_p^{f-1} with trivial Z coordinate. The latter is the closure of U(K)^n. This proves (3.2a).

Here is why this suffices. By strong approximation as in Lemma 5.4.14, the determinant group of each Gamma_g is M(K). Pass on each component to the normal cover with group of deck transformations M(K)/U(K)^n, using Gamma_g^1 times U(K), where Gamma_g^1 is the kernel of the determinant. This is a direct product since U(K) is torsion free by neatness and the intersection has exponent dividing n. The cover is the product of the space for Gamma_g^1 with the real torus coming from the absolute values of U(K), of dimension f-1. The coefficient is pulled back from the first factor. The deck group operates by translation on the torus and hence trivially on its cohomology. Taking invariants is exact by (3.2a), and the torus has free integral cohomology. We therefore have the graded decomposition of Lemma 5.4.16 with the invariants on the first factor and the exterior algebra on the torus factor. This is equivariant for the spherical and ordinary operators used below: the intermediate levels of the correspondences have the same U(K) and M(K), since at full or p-Iwahori level the diagonal intersection already has full determinant in the respective unit subgroup. This includes the deeper upper triangular levels K(c,c') with diagonal congruences. On product covers the projections induce translations on the torus, and are coverings on the other factor. Pullback and transfer thus have the indicated action after invariants (equivalently divide the transfer from the product cover by its unit degree). This also proves the assertion for diamonds and for inverses on the ordinary summand.

The exterior powers in degrees 0 through f-1 meet a multiple of f starting at every degree of the first factor. Thus the image of the operator algebra on the direct sum of the degrees if equals its image on all cohomology with coefficients V_eta, **over O**. The refined level remains a good normal product refinement of the given level. Enlarge the exceptional sets in [ACC, §5] by all places over the added rational primes. A decomposed good level of the unitary group inducing the specified Levi level can be chosen as in [ACC, p. 127], taking inverse images modulo sufficiently deep tame levels. At the two pairs of A_1 take the upper block triangular inverse images with both diagonal reductions unipotent as in MP, §6.1.


### 3.3. A uniform polynomial transfer

For degree if, twist on GL(n) by theta_h and by the scalar twist specified above, with coefficient weight eta(a_i^{tw}). The finite twists are defined by the determinant on the refined level. The scalar change of coefficients and effect on the ordinary characters are exactly the isomorphism f on p. 127 of [ACC]. Use the identity Siegel-Levi summand and the surjective map of ordinary operator algebras of [ACC, Theorem 5.4.3] in degree d=n^2 f. The residual GL system remains non-Eisenstein. The theorem for the **boundary** does not require decomposed genericity. Under this map the spherical polynomials give the direct sum of the twisted GL system and the conjugate-dual shifted system. The local U(n,n) characters give the displayed lists up to the shuffle w_i, as on p. 128 there. In the other half of the p-places one reverses and dualizes the lists, which preserves the internal order in our conventions. These statements include the scalar twists until reduction.

At the middle degree of ordinary U(n,n) cohomology with the CTG coefficient, use [ACC, Theorem 2.4.11 and pp. 127–128, equations (5.4.19)–(5.4.21)]. After inverting p the ordinary operator algebra is semisimple, and every summand has a Galois representation upper triangular at w with *the indicated ordered characters*. Hence it satisfies (3.3) with P_h replaced by the unitary Galois representation and z_i by those characters. The product identity holds since the i-th operator sends step i into step i-1, and one applies the rightmost first. It is a matrix identity before taking the trace against g. No irreducibility of this characteristic-zero representation is needed.

We record the size hypotheses being used. [ACC, Theorem 5.4.3] uses the decomposed good level, Iwahori at the p-places before the (c,c') refinement, a shuffle, and a non-Eisenstein Levi system. The ordinary calculation there uses the abelian Siegel radical and the ordinary projection of §§5.2–5.4. There is no assumption p>n. [ACC, Theorem 2.4.11] uses the characteristic-zero exclusion for all the shuffled Levi weights (the CTG property) and a residual sum of absolutely irreducible constituents of dimension n. These are precisely the two summands in (3.1) residually, since twisting and conjugate duality preserve absolute irreducibility. Its ordinary character calculation in the proof of Proposition 5.4.18 takes place over characteristic zero. We do not invoke §4 decomposed-generic vanishing or the §6 lifting theorem for this argument.

Here are precise details of how to use these identities on the boundary without a surjection from the middle Hecke algebra. Approximate each identity by polynomials in the spherical and ordinary operators. Traces of words are limits of traces of unramified Frobenii by Chebotarev. Characteristic coefficients for a linear combination use the integral determinant-of-a-sum formula (characteristic coefficients of words, as in [Che14] in [ACC]); alternately for Y=g_1+t g_2 use the same formula with a formal variable t. The coefficients of this polynomial in t are included. This procedure involves no division by factorials. The p-adic characters are obtained on units and a uniformizer by the formulas for diamonds and invertible U operators in [ACC, pp. 127–128]. The same approximations work at the finitely many characteristic-zero eigensystems and, by continuity, at any given finite operator quotient with (3.1). At the latter we use the Satake image of the polynomial and the specified Frobenius relations. On reduction the auxiliary scalar twists disappear.

Take a convergent subsequence in the simultaneous integral operator images at the fixed levels. These are compact, being finite modules over O. Since the limit vanishes on characteristic-zero unitary cohomology, its image on integral H^d is torsion. IV kills that torsion by a uniformly bounded power of D_l, by the coefficient sequences in degree d-1 for all exponents. The cokernel of

    H^d(U(n,n)) -> H^d(boundary)

is killed by a uniformly bounded power of D_l too, since it embeds in H_c^{d+1}. These conclusions persist on ordinary parts and under the residual projector. Consequently the limiting identity times a bounded power of D_l kills the integral boundary group. By Theorem 5.4.3 the corresponding assertion holds on the indicated integral GL group. This is the replacement for the two uses of [ACC, Theorem 4.3.3] in the proof of Proposition 5.4.18. Both exponents are independent even of the CTG weights and of the unit refinement.


### 3.4. Products of ideals and descent

More precisely let I_i be the ideal in the final finite-coefficient operator quotient generated by (3.3) for the shuffle for i and **both** twists (and all w). We have

    L(l)^C (product_{i=0}^{n^2-1} I_i)^C = 0.                          (3.4)

For each i take a generator, possibly with a different choice of twist, word and place. Its polynomial representatives from §3.3 after untwisting have a limit times the bounded power of the corresponding multiplier killing degree if over O. Multiply these representatives for all i. Complete the multiplier to the same power of L(l) by inserting the unused factors. At integral level the multipliers can be taken separately with the corresponding scalar twists and then multiplied. Their reductions are the stated L(l)'s. By §3.2 the product kills every degree of integral GL cohomology at the refinement. This reasoning only involves the operator images at those levels. We need no simultaneous choice of Galois lifts on the different degrees there.

For finite coefficients use the two-step reduction filtration by the quotient of integral cohomology and torsion in the next degree. Two such products kill it. Apply independence of weight, then descend from the normal tame refinement using the ordinary Hochschild–Serre spectral sequence, as in the reduction preceding [ACC, Proposition 5.4.18]. All the operators used are supported outside the tame change. At p the normalization and character twist are compatible by [ACC, Corollary 5.2.18]; the additional lowest weight characters are trivial modulo varpi^e. The operators act on the spectral sequence and on its filtrations. In a fixed degree at most d+1 products of the annihilators on the second page suffice, regardless of the order of the finite covering group. Indeed each product lowers the filtration by one. We use the ordinary idempotent on the whole sequence, which is exact on the finite modules. In the limit-polynomial argument it suffices to approximate on finitely many operators and the finite second-page groups in the bounded degrees, taking a common subsequence. Thus the product statement descends with a fixed exponent. This proves (3.4), and is the precise meaning of (3.2) when the shuffles differ.

An explicit accounting is useful. Let D_l^B annihilate the groups in IV, enlarging B for all ranks once. The torsion step costs B and the boundary cokernel B, hence an integral test generator costs at most 2B. For a product with one such generator for each i, use 2B n^2 powers of L(l), since L(l) includes each h. The other factors are commuting operators, and it is harmless to use this larger common exponent on every degree. Two products suffice after coefficient reduction and 2(d+1) after tame descent, since GL cohomology occurs in [0,d] and the spectral sequence is first quadrant. Thus C=4(B+1)n^2(d+1) suffices in (3.4). Passage to an ideal contained in each I_i costs at most the further factor n^2 on the ideal exponent. These bounds also cover the level c' above, including the return by the ordinary isomorphism. The integer B is uniform because the comparison of IV, §3 takes invariants in the derived category with the full finite quotient action.

## 4. Separating the ordered blocks without inverting a multiplier

For every i the image of J_w is contained in I_i. It suffices to prove the assertion modulo I_i separately on each Artinian local factor. We can discard the factor if this quotient is zero. Let B_0 be a remaining local quotient.

At w geometric Frobenius phi has residual matrices 1 in the two untwisted blocks (the reduction of epsilon is trivial). Write c_h,c'_h for the two scalar residual multipliers of the twists at phi, so the ratios c_h/c'_h are different from 1 and different for the two h. The first relation of (3.3) for Y=phi forces every residual untwisted character in the first list to have value in {1,c'_h/c_h}, for **both** h. Hence its value is 1. Similarly the second list has untwisted value 1. On inertia the characteristic polynomial gives triviality immediately. This proves that all the untwisted characters lift the desired residual ones, also on the other half of the places.

Fix either h. The two blocks at phi now have coprime residual characteristic polynomials. For any g in G_{F_w}, apply the first identity of (3.3) to phi+t g over B_0[[t]]. The two monic factors of degrees n,n on the two sides agree separately, by uniqueness of Hensel factorization modulo the maximal ideal (including t). Comparing highest t-coefficients in each characteristic coefficient gives the first equation of (2.2) for V_h with its twisted first list and hence for r_0 on untwisting.

The second identity of (3.3), for every global g, gives the two separate **matrix** product identities, by the trace pairing. Indeed the global residual representations in (3.1) are absolutely irreducible and inequivalent, as can already be seen at phi for inequivalence. Their joint group algebra over B_0 maps onto the product of matrix algebras by residual density and Nakayama. The identities are multilinear in the Y_i, so we may use B_0[G_{F_w}]. In the first block, at each index j coming from the other list, choose Y_j to be a polynomial in phi which acts as 1 on V_h and as 0 on the j-th character. Such a polynomial exists by coprimality, using the characteristic polynomial on V_h and the linear polynomial at z_j(phi). The factor at this index is then exactly the identity. At the remaining indices choose arbitrary group elements in the given order. This gives the second relation (2.2) after cancelling scalar units. For completeness the order left after the deletion is 1 through n because w_i is a minimal shuffle, as in [ACC, Lemma 5.4.8 and p. 128]. Reversing the conjugate-dual system on the other half also reverses the shuffle and the order inside its dual list, giving the stated order for that half.

Thus the lift in B_0 with these characters satisfies the enlarged ordinary equations, and the ordered unramified parts are defined in B_0 with trivial reductions. By the definition in [ACC, §6.2.6] the map from the big local framed ring kills J_w there. This proves the inclusion for each i. Substituting in (3.4) and increasing the constant gives

    L(l)^C (sum_{w|p} J_w)^C = 0.                                      (4.1)

This holds in the original finite-coefficient quotient after contraction to any subring carrying the Galois matrices and weight variables. All variables in the J_w's are now fixed independently of e,c, auxiliary places and l. In particular the Frobenius values of the ordinary characters are no longer needed in that subring.

## 5. Comparison at a Taylor–Wiles place when p divides n!

We give the local change of level needed in case (b). Let v be away from p with q_v=1 mod p, K_v=GL_n(O_{F_v}), I the Iwahori. Suppose the localized unramified Frobenius polynomial has n distinct residual roots. At I take the localization selecting a single ordering of the Bernstein roots, and localize away from v at the same non-Eisenstein system. Then trace from this summand to the original spherical level is an isomorphism of cohomology complexes. No normalized trace from the entire flag cover is meant.

It suffices to work with k coefficients, by derived Nakayama. Work in the category of double cosets for K_v and I, with composition by counting lifts. Denote pullback by j and trace by t. Write A=k[X_1^{+/-1},...,X_n^{+/-1}] and W=S_n. In the Iwahori algebra we have

    H_I = A semidirect W,          jt = sum_{w in W} T_w,
    T_w j = j.                                                            (5.1)

The first equality is Bernstein–Iwahori–Matsumoto at q_v=1, e.g. [KT17, Lemma 5.1] in [ACC]. It is the specialization of the integral presentation: the extra commutator terms have factor q_v-1 and the simple generators square to 1. The second equality is the finite Bruhat decomposition. The third uses q_v^{length(w)}=1 in k. We choose the square root convention reducing to 1. Equivalently work with normalized U operators of [ACC, §2.2.4], for which all norm factors are also 1 modulo p.

The spherical algebra H_K identifies with A^W, and for z in this center we have z j = j Sat^{-1}(z). This compatibility can be verified integrally before reduction by the action on unramified principal series and the Satake isomorphism. More explicitly the mixed space of I-left, K-right functions is generated by j over H_I, and the map from H_K into it by left composition with j is injection of the bi-K functions as I-left functions. Over characteristic zero the equality follows on the K-lines of unramified principal series, or by the Bernstein central action and the fact that the image of a central element applied to j is left K-invariant (average over K). The resulting equality of double-coset functions is integral since the mixed space is free on double cosets. Injection remains true modulo p by the same inclusion of functions. Therefore for b in A

    Sat(t b j) = sum_{w in W} w(b).                                       (5.2)

Indeed apply j on the left and use (5.1). This uses no cancellation of the element [K_v:I] in k.

At the maximal ideal of A^W with the given unordered distinct roots the completed A is a product over free W-translates of one ordering, by coprime factorization. Let e_0 denote its idempotent at the chosen ordering. Thus sum_w w(e_0)=1 even if p divides the order of W. The identities above give

    t e_0 j = 1,                     e_0 j t e_0 = e_0.                   (5.3)

For the second one only the identity term in (5.1) survives. All completions act on the finite localized cohomology, so (5.3) proves the comparison. The indicated center localization is legitimate: on the spherical side the Frobenius polynomial at v is fixed by the residual representation determined away from v. On the Iwahori side the chosen ordering already fixes its central polynomial. More explicitly j intertwines the two center actions by the displayed identity, and t intertwines them by the same argument or by inversion of double cosets. The auxiliary ordering is the one of [ACC, before Lemma 6.5.8]. This proof gives the isomorphism without first constructing a surjection by the normalized trace in [ACC, (6.5.6)].


## 6. Levels, rings and global control

We spell out the changes to OT, §§B–F. Write m_0 for the number of diamond variables per Taylor–Wiles place: 1 in case (a) and n in case (b). Use the notation q for the number of places per Taylor–Wiles set. We will take q sufficiently large and fixed.

### 6.1. Selection and generators

Use the S-framed tangent calculation for the big local problems. The full-adjoint trace pairing is perfect even when p divides n, and framing removes one scalar coordinate by fixing one diagonal entry as in [ACC, Lemma 6.2.4]. In particular no division by the trace of an identity matrix is used. To see the relative count directly from [ACC, (6.2.22)–(6.2.24)], use the full endomorphism space with the conjugation action, Euler characteristics at an odd prime and Poitou–Tate duality. These steps in that proof have no trace-zero decomposition. For the relative tangent space the homomorphism to local data is fixed at S, so the dual classes have no further restrictions there. The term at infinity is -n^2 f. The right side of the generator bound is

    h^1_dual - h^0(F,ad(1)) - n^2 f + sum_{v in Q} (dim L_v-h^0(F_v,ad)).

At v use the condition of MP, §7 in case (a) and all n characters on the distinct Frobenius lines in case (b). In (b) lifts decompose into these lines by [ACC, Lemma 6.2.19] or the successive-order argument of OT, §E3(2), using q_v=1 mod p. Thus the local difference in the sum is m_0. In particular the unramified dual test is the trace against a specified projector in (a), respectively the traces against all the rank-one projectors in (b). The full matrix trace pairing suffices.

In either case H^1(H,ad)=0, in (a) by the splitting and adequacy and in (b) by assumption. H has no p-group quotient. Thus over the common residual and p^(t+s)-cyclotomic splitting field, for t>=1, the inflation kernel has dimension at most one by the direct product calculation of MP, §7. This uses invariants in ad, which are exactly the scalars. All other classes can be detected by varying a lift of a residual element as there: use the projector span lemma of MP in (a) and the assumed span in (b). The cyclotomic congruence is q_v=1 mod p^(t+s). Take degree-one primes over distinct rational primes away from the fixed exceptions and all fixed twists. Reduce dual dimension to at most one, then pad. Since h^0(F,ad(1))=1, the resulting relative generator bound is

    g = m_0 q - n^2 f.

No use has been made of vanishing of H^0(H,ad^0) when p divides n.

For the padding take a basis of the matrix space from the stipulated projectors, each with its chosen element and with the chosen ordering in case (b). Include l_0+2 places for **each** of these n^2 choices, where l_0=nf-1. All selected matrices can be realized in fixed residual bases, as in MP, §7.

Write Delta_Q for the product of the m_0 local diamonds at these places, and Delta'_Q for the quotient by the image of Z, via z^{d_v} on a selected block in (a) and via (z,...,z) at each v in (b). Impose this quotient also on the global ring as in MP, §7, before imposing any ordinary conditions. This preserves the presentation bound, leaves augmentation unchanged, and the kernel of Z_p^{m_0 q} -> Delta'_Q is contained in p^t Z_p^{m_0 q}. Write R_Q for the unframed global big problem with this quotient, using either of the two tame tuples. Use empty Q at t=0.

### 6.2. The group acting on cochains

At B use the genuine pro-residue-characteristic Iwahori Iw(1,1). Retain the p-parts D_B of all diagonal diamonds. Take perfectness and free covering descent at this geometric level, then project to the exact direct summand for the trivial prime-to-p diagonal action by averaging the commuting prime-to-p group. In particular no level enlarged by adjoining -1 is used for the neatness assertions. At w|p use K(c,c) as in OT, §D1, with constant coefficients. At Q use the levels of [M, §§6–7] in case (a), with the block convention of MP, §8.1, and the full-flag levels of [ACC, §6.5] in case (b). Localize at the chosen block or ordering, at the non-Eisenstein spherical system, and at the ordinary part at p. The joint group is

    G_{c,Q} = (D_B x (U/U_c) x Delta_Q)/Z,

where Z acts by the indicated diagonal embeddings and its reduction at B is injective. Work with all these variables together.

The resulting complex is perfect over O[G_{c,Q}] by the argument of OT, §B with one modification. There the condition n<p is used to make the simultaneous finite abelian p-group of rational stabilizer matrices diagonalizable over F. Here for each such matrix gamma, conjugating by the finite frame at x in A_0 puts it in the Iwahori, since the level and all diamond representatives lie in it. Thus its eigenvalues, which are p-power roots, reduce at x into k(x). Reduction is injective on the group of p-power roots (x is away from p). By (2.1) they have order dividing p^s and therefore all belong to F. This proves the same simultaneous diagonalizability. The remainder of OT, §B uses Brauer fixed cochains and reducibility of the systems on the fixed spaces. The integral projectors onto characters of this finite abelian p-group are used only away from p. At good spherical places q_v is 1 mod p and the formula on a direct sum is the product of the lower-rank polynomials, in every rank. There is no division by a Weyl group order.

All the level and operator maps needed before specializing can now be taken exactly as in OT, §D. At Q in (a) use [M, Theorem 7.6] as in MP, §8.2. Its operators are equivariant for the other places and for the local diamonds, which have local central representatives. In (b) the dominant translations and diagonal diamonds commute as in OT, §D, and use §5 above for the trace from the ordered Iwahori summand. In both cases the first step to the level with the Q-diamonds forgotten is a free cover since the two complete pairs in B are still retained. The Delta_Q subgroup embeds into G_{c,Q}. The same applies to U_c/U_{c'} in the p-level control c'>=c. Thus the descent by derived invariants, then the comparison at fixed levels, is equivariant for all remaining group variables. The p-control uses [ACC, Corollary 5.2.16] as in OT, §D2. All these arguments occur before any change of coefficients at B.

Take shifted group-ring duals and specialize, for j,c>=1, to

    (O/varpi^j)[(U/(U_c U_tor)) x Delta'_Q]

using the desired tame tuple on D_B and value 1 on U_tor. The product conditions at B ensure the relation on Z. OT, §E1 gives perfect inverse limits over Lambda[Delta'_Q], with uniform ranks by the common residual complex, canonically compatible reductions and augmentations. Use §E2 there for the arithmetic fibers at the trivial tame tuple and weights mu, lambda. The only change is that at all of B we now take Iwahori invariants after inverting p, with no chosen ordering there. The algebraic-coefficient argument uses a filtration by trivial factors modulo varpi at the p-level K(c,c), valid for every odd p, and (2.1) as above. In particular the characteristic-zero comparison fiber contains pi and is concentrated in the interval of length l_0 of [ACC, Theorem 2.4.10].

### 6.3. Operator quotients

We detail the relation of (4.1) to the preceding constructions. Work first at fixed j,c,Q with the full commuting operator image, including all ordinary operators and diamonds. In case (a) use [ACC, Theorem 3.1.1] at B with the initial set S union S^c union Q union Q^c, and [M, §7.2, Theorem 7.7] at Q with the initial S union S^c. Use the simultaneous direct and shifted-reciprocal separation of MP, §8.1 and its last determinant convention. As in MP, §8.3 the output exceptional sets are respectively S union Q union Q^c and S union S^c union Q. Their intersection is S union Q. In (b) use [ACC, Theorem 3.1.1] at B union Q with the same initial stable set, so its output set already is S union Q. These statements include unramifiedness and spherical polynomials at the omitted partners. The preliminary lift from [ACC, Theorem 2.3.7] alone uses the full stable set. At a full-flag Q place the diagonal values of inertia on the ordered lines follow from the traces of inertia times powers 0 through n-1 of Frobenius by Vandermonde invertibility, as in OT, §E3(2). This uses only the distinct roots. Hence the Galois matrices of the local inertia generators have the form (8.1) of MP in (a), and in (b) the form

    r_Q(tau_v) = 1 + sum_{j'=1}^n ([delta_{v,j'}]-1) E_{v,j'},            (6.1)

with the ordered rank-one idempotents lifting the residual ones. A simultaneous inversion convention is harmless if made consistently.

Here [ACC, §3.1, Theorem 3.1.1] takes an arbitrary coefficient prime for the prime-to-p comparison, a stable initial exceptional set, a non-Eisenstein system and, on the specified comparison subset R' of tame places, levels between Iw_1 and Iw with full level at (R')^c minus R'. The residue characteristics on R' split in imaginary quadratic subfields. These conditions hold for R'=B and R'=B union Q in the respective cases. The other exceptional-prime condition of §3.1 is precisely why we made the splitting preparations of §§2 and 3. No bound on n in terms of p enters that theorem.

The results just invoked give actions over integral operator images modulo ideals of bounded nilpotence. Pass to the finite-coefficient images and combine them by the procedure of MP, §8.3 and OT, §E3: use the common commutative image, quotient by the sum of the extended errors and use uniqueness by absolute irreducibility. One may use underlying cohomology first. In fact integral derived operators map naturally to those after derived reduction, and then to their underlying cohomology images. Passing from cohomology back to the equivariant derived image uses the kernel of bounded nilpotence from the cohomological amplitude. Restricting to commuting summands can be done before combining the images.

Apply (3.4) in the resulting underlying finite-coefficient quotient, taking e=j. If using the full equivariant image, pulling back the relation through the cohomology-zero kernel at worst multiplies its exponent by the amplitude bound. Equivalently pull back the **error ideal** of the cohomology action first, in which case the remaining quotient is unchanged. Now dualize and specialize by §6.2, quotienting the new full image by the image of that error ideal. This is a quotient map and preserves (3.4). The specialization imposes the required tame inertia polynomials at B and makes the character maps on U factor through the torsion-free quotient. It is **here** that we apply §4 to deduce (4.1) for the J_w of §2. Before specializing U_tor the conclusion of §4 uses the corresponding unrestricted weight group, or one may simply retain (3.4). This order avoids any commutation assertion for taking the image ring of ordinary equations and specializing a component.

More explicitly, denote the full equivariant operator image upstairs at j,c by E, and the image on underlying cohomology by H. Let I_H be the sum of the extended comparison errors there. If I_H^a=0 and the complex has cohomology in an interval of u degrees, then I_E (the inverse image in E) satisfies I_E^{au}=0 by the truncation filtration in the equivariant derived category. For a fixed tame tuple and U_tor specialization let E' denote the image of the same operators on the specialized dual. The diagram is

    E  --->  H  --->  H/I_H = E/I_E
    |                         |
    v                         v
    E' -------------> E'/image(I_E).

All arrows are onto by generation, using closed images at an integral stage. On the left the dual reverses products, which is immaterial on the commuting image. An equality of morphisms upstairs stays an equality under the derived functors. The bottom quotient carries the specialized identities. Only now impose the consequences of §4 in that quotient. When restricting to a smaller image below take the preimage of the remaining kernel inside that subring. In particular we have used no lift of a cohomology endomorphism chosen independently of the given operators.

Contract to the small image of the spherical coefficients and coefficient variables, including Delta'_Q. The representation descends by the trace-basis argument of MP, §8.3 and the contracted errors still have uniformly bounded exponent. At fixed finite stage all relations now hold in this quotient. For each such stage (4.1) extends from the good split primes to all h in G_{F^nor}, using the full conjugate tuple as in MP, §9.1. The extra finite exceptions used for the unit refinement or twists disappear by this step, before passing to any limit.


For clarity, one can take compatible error ideals on the inverse limit as follows. Use the cofinal ray c=j max_{w|p} e(F_w/Q_p), which also suffices for the elementary coefficient reduction in §3.2. The small images T_{Q,j} at those stages are finite rings with surjective transition maps by compatibility on the common generators. For any final stage push its error ideal down to all earlier stages. This still gives the Frobenius and diamond presentation and all the relations (including (4.1) for every element of G_{F^nor}), since the equations descend by ring maps. A diagonal subsequence yields compatible image ideals with the same fixed exponent. The inverse limit T_Q is the image on the inverse limit complex, using closed generation; indeed the endomorphisms have the inverse-limit description of OT, §E1. Write I_Q for the limiting ideal. The surjections

    R_Q -> T_Q/I_Q

are compatible on finite quotients by their Frobenius polynomials and coefficient variables, since these generate the deformation ring as a complete algebra. This follows from absolute irreducibility and Chebotarev, as in OT, §E3. For a representative of the Galois action use the image of the fixed universal representative. The local equations are independent of the conjugating bases. They pass to the inverse limit with their fixed exponents. The same argument on common reductions and the augmentation proves compatibility modulo sums of the corresponding nilpotent errors. As in [ACC, §6.4.1], compatible *choices* of error ideals between the two tame tuples or for different Taylor–Wiles sets are not required.

## 7. Large patched components and automorphy

Let R_big be the completed tensor of the framed big rings at S with g variables adjoined; R_ord is its quotient by the ordinary ideals. Use primed versions for the distinct tame tuple. As in MP, §§8.4–9, now with Lambda as the base, patch using [ACC, §6.4]. The hypotheses have been checked in §§6.1–6.3. Compatible presenting variables are chosen by the relative cotangent argument of MP, §8.4. Thus

    S_infty = Lambda[[Y_1,...,Y_{n^2|S|-1},T_1,...,T_{m_0 q}]],
    D0      = dim S_infty - l_0
            = 1+n^2|S|+n(n+1)f+g.

The Y variables are frames and the T variables give the diamonds by 1+T_i. Write T* for the quotient of the patched operator algebra by its nilpotent error, a finite S_infty-algebra and quotient of R_big. Let y be any prime of T* of dimension at least D0-1, measured by dim T*/y. We claim that all the J_w vanish at y. The proof works simultaneously for both tame choices.

Use (4.1) for sequences in the ultraproduct of G_{F^nor}, exactly as in MP, §9.1. It applies since it already holds for all these elements at each level Q. In case (a), MP, §§9.2–9.3 gives independent Zariski dense GL(n) in the different embeddings on the subgroup generated by the moving inertias, fixing the two twists and the cyclotomic character. We give the change needed in case (b).

For a padded projector, among its l_0+2 places there is a place index whose n entries 1+T_{v,j} are multiplicatively independent modulo y. Otherwise for each of the l_0+2 places we have, in its own set of n variables, a relation

    product_j (1+T_{v,j})^{a_j} - 1 = 0

with a nonzero vector of integers. After a change of basis over Z_p in that group of n variables this is a one-variable relation with exponent a power of p (absorb the primitive vector in Z_p^n into a coordinate system). Each cuts one dimension by Weierstrass preparation. The sets of variables are disjoint, so the dimension of the contraction is at most dim S_infty-l_0-2, impossible by finiteness. Thus the powers of the one inertia matrix (6.1) are Zariski dense in the full torus of these idempotents. Indeed if a Laurent polynomial vanished on all the powers, evaluate at consecutive powers of the distinct monomial values and use the Vandermonde determinant. This argument includes fraction fields of positive characteristic.

As in MP the other coordinates are trivial because the place has degree one and the other places above its rational prime are unramified. The lifted padded projectors stay linearly independent by the residual determinant of their entries. Their one-dimensional subtori have tangent vectors forming a basis, hence their product is dominant on GL(n). Conjugating moves the construction to every coordinate separately. We obtain the same full product as in case (a).

There is no fixed auxiliary unitary cusp in (3.1). On these inertias the fixed parameters are all trivial and q(h)=1. In each paired block the variables from an embedding and the dual of its distinct conjugate embedding can be chosen independently. On diagonal matrices the forbidden factors of IV are nonzero Laurent polynomials. Hence the product L is nonzero somewhere on the closure, so on an actual sequence. Equation (4.1) gives the claim.

**Dimensions.** The ordinary local geometry needed in arbitrary rank is [T, Lemmas 3.11–3.13 and Proposition 3.14(3)], valid at odd p, on the chosen component of weight space, together with the determinant version in [ACC, Proposition 6.2.12]. To check the latter use the proof there: adjoining the unramified character values is finite by (2.2) at Frobenius. Where the inertial characters are pairwise distinct the ordered product gives the prescribed flag by [ACC, Lemma 6.2.11]. At coincidence points the semisimplification is the sum of the characters by characteristic polynomials (not by traces), so one gets a flag in some order. The same estimate for the inverse image of the coincidence locus uses the flag charts and the number of local pro-p generators. Explicitly in degree a=[F_w:Q_p] the dimension bound is

    1+n^2+n(n+1)/2+n(n+1)a/2-a <= n^2-1+n(n+1)a/2.

It uses only a>n(n+1)/2+1. Thus there is a unique dominating component of dimension 1+n^2+n(n+1)a/2, and all others are at least two dimensions smaller. At B use [T, Proposition 3.15] **with the correction of [Allen–Newton–Thorne, §3.1](https://arxiv.org/pdf/1912.11269)**. On the trivial side each generic special point has a unique horizontal generalization, each component of the full space has dimension n^2+1 and the components can be taken geometrically irreducible. On the distinct side the space is geometrically irreducible of dimension n^2+1 with horizontal generic point. Enlarge coefficients as in that proposition. We use only these assertions about points and dimensions. In the tame equations on the common special fiber the relation (Sigma-1)^n=0 implies Sigma^{p^s}=1 since p^s>2n, so Phi Sigma Phi^{-1}=Sigma^{q_v} becomes commutation, even if p divides n. This uses q_v=1 mod p^s throughout B.

The uncorrected assertion of generic reducedness of the trivial ring modulo varpi is false. The correction first passes to the nilreduction of the **whole** ring and then reduces modulo varpi. Passing to that nilreduction is harmless for the preceding topological assertions only. For the common reduction in patching we retain the actual rings and modules modulo varpi. The positive multiplicities in MP, (10.2) are lengths and are never set equal to one.

The completed product argument of [ACC, Lemma 6.2.26] therefore gives dim R_ord=D0 and dim R_ord/varpi=D0-1. Every large support prime considered above factors through R_ord, including in characteristic p. Thus the support has dimension <=D0, its reduction has dimension <=D0-1 and every D0-dimensional support component is an entire component of R_ord. The primed ordinary ring has a unique component of dimension D0. On the unprimed side every D0-1 dimensional generic special point of the top components has a unique horizontal generalization. Indeed on each ordinary p-factor there is only one possible top component and at B use [T, Proposition 3.15]. Lower components do not enter. These facts also follow from the product proof in [ACC, §6.6].

**Conclusion.** At the comparison point use the fiber of §6.2, putting all Y and T variables zero and using the arithmetic weight map for mu on Lambda. Its closure has dimension one. Apply the depth argument and the alternating-length computation of MP, §§10.2–10.3 with R_ord in place of R_good. They require just the bounds and generalization statements in the preceding paragraph. The regular local ring of S_infty at this arithmetic prime has dimension dim S_infty-1, as required. We obtain a D0-dimensional component through the comparison with nonzero generic alternating length. Via the common reduction this gives nonzero generic alternating length on the unique primed top component, and then support on **every** unprimed top component. A top component through the target exists because its ordered inertial weights are pairwise distinct on open subgroups at p. This excludes the lower ordinary components. Use the Tor argument at its arithmetic prime as in MP, §11. By §6.2, [ACC, Theorem 2.4.10] and the base compatibility of [ACC, Lemma 6.4.16], the representation is attached to an ordinary cusp of the prescribed weight, unramified away from B and p. Vary A and descend as in OT, §G. This proves Theorem 1.


## 8. A full-adjoint calculation in defining characteristic

**Lemma 2.** Let p be odd and n=m p^a>=2, with 1<=m<p. Put d=n-1, q=p^f and N=(q-1)/2. Suppose

    N > 2d,   q > d + 1 + sum_{j=1}^d phi(j).                         (8.1)

On W=Sym^d of the natural module for SL(2,q), over a splitting field k of characteristic p, the image is absolutely irreducible and has all the properties in Theorem 1(b). This remains true in any overgroup normalizing this image with index prime to p. In particular d=5, p=3 works for every f>=3.

**Proof.** With x,y the standard basis and Frob acting on coefficients of group elements, multiplication using the p^j-th powers of x,y gives the equivariant isomorphism

    (tensor_{j=0}^{a-1} (Sym^{p-1})^{Frob^j}) tensor (Sym^{m-1})^{Frob^a}
                       -> Sym^d.                                      (8.2)

This follows by writing each monomial exponent in base p. Omit a final trivial factor. Write e_j=p-1 for j<a and e_a=m-1. The diagonal torus has distinct weights 2i-d, 0<=i<=d, on x^i y^{d-i}. For u(t) sending y to y+tx and fixing x, the coefficient of t^{p^j} increases digit j of i by one, with coefficient e_j-i_j unless i_j=e_j, when it gives zero. The opposite unipotent decreases it with coefficient i_j. These operators belong to the group algebra image by interpolation, since d<q. This proves absolute irreducibility by the torus and connectivity of the array of digits. SL(2,q) is perfect.

To check H^1 it suffices to restrict to the upper Borel of SL(2,q), by inflation from the image and restriction of index q+1. Interpret a cocycle on this Borel with values in End(W) as a lift of the given representation to the dual numbers k[delta]/delta^2, up to conjugacy by a matrix congruent to 1. We may make the torus constant by averaging. Interpolate the matrices of the upper unipotents over all t in F_q as

    sum_{i=0}^{q-1} t^i A_i,       A_0=1.

Comparing coefficients in the two *separate* variables t,s for u(t)u(s)=u(t+s) gives A_i A_l=binom(i+l,i) A_{i+l} for i+l<q and zero otherwise. Thus all the A_i are generated by the commuting X_j=A_{p^j} for j<f, subject to X_j^p=0. In fact A_i is the product of X_j^{i_j}/i_j! by the digit formula for binomial coefficients. Conjugation by diag(z,1/z) gives the weight z^{2p^j} on X_j. For e_j>0 this means an **exact** increase p^j in the index i, by (8.1), also over the dual numbers. In particular X_a^m=0 if m>1, since m p^a=d+1.

The vectors (product X_j^{i_j}) y^d over the digit array form a basis by reduction, and belong to their original torus lines. A conjugation congruent to 1 matching these vectors to the corresponding residual basis makes every X_j with e_j>0 constant, by commutation and the just proved power relations. The other X_j have to commute with this family. Its centralizer consists of polynomials in it: a commuting matrix is determined by the image of y^d, and every such image is realized. The only possible torus shifts in this centralizer are therefore 0,...,d mod N. For each unused j one has d<p^j<=q/p<N. Thus those X_j vanish. This proves rigidity on the Borel and the required full-adjoint vanishing.

Finally for an element with eigenvalues z,1/z the spectrum on W is simple if ord(z^2)>d. The bad traces number at most 1+sum_{j<=d} phi(j): there are at most twice the sum many z, and inversion fixes only 1 and -1. This includes both traces of nonsemisimple elements. If a linear form vanishes on all the stipulated projectors, its matrix coefficient function on Sym^d(g) vanishes at every good trace. On g u(t) it is a polynomial of degree at most d. If the lower left entry of g is nonzero the traces run bijectively through the field, so the polynomial is zero by (8.1). For the other g now multiply on the right by the lower unipotents, getting zero for all nonzero parameters, hence also at 0. Absolute irreducibility and the matrix algebra theorem imply the linear form was zero. The overgroup assertion follows by restriction of prime-to-p index for both H^1 statements and by inclusion for the span. This proves the lemma.

In particular the six-dimensional twisted tensor in characteristic three with residual projective image PSL(2,q) or PGL(2,q) has the required properties. To see this without choosing a determinant, first conjugate the projective image into PGL(2,q). Its inverse image in GL(2,k) lies in k^* GL(2,q). Products of commutators of lifts above PSL(2,q) give SL(2,q), since scalar factors cancel and SL(2,q) is perfect. The remaining index divides 2|k^*|. The same argument works in the generality of the lemma.

For comparison, [Guralnick–Herzig–Tiep, Proposition 9.1 and proof of Corollary 9.4](https://arxiv.org/pdf/1405.0043) already supply weak adequacy and the self-extension vanishing in the characteristic-three example. The extra feature here is the span using **only simple-spectrum** elements, which allows §5 to be used unchanged. The weaker span admitting repeated eigenvalues suffices with the block argument in *BlockTransfer.md*.

## 9. A fifth power criterion requiring only rank-two comparisons

Use the arithmetic parameter rec(pi_v |det|^{-1/2}) for a GL(2) input and rec(Pi_v |det|^{-5/2}) for a GL(6) output. As usual, one can unitarize for the local arguments with real exponents, restoring the common twists afterwards.

**Corollary 3.** Let F be imaginary CM and let pi be a regular algebraic GL(2) cusp with 3-adic representation r for the fixed iota. Suppose

* r is ordinary of regular weights as in Theorem 1, and the projective residual image over F contains PSL(2,q) and is contained in PGL(2,q) in suitable coordinates, q=3^f with f>=3.
* There are two regular algebraic GL(2) cusps b,c over F with residual representations bar r, (bar r)^{Frob}, respectively, where Frob cubes entries. Finite character factors in these identifications are allowed.
* For each label tau let h_tau,k_tau be the positive differences of the two Hodge–Tate numbers for b,c. At each place w above 3, the ratios k_tau/h_tau over **all** labels inducing w lie in **one** of (0,1), (1,2), (2,infinity). The choice may depend on w. Both b,c are unramified ordinary at these places, before correcting finite character factors.

Then there is a regular algebraic ordinary GL(6) cusp Pi with r_iota(Pi)=Sym^5 r. This gives the fifth symmetric power transfer of pi **at every place**, including the monodromy operators.

One can take b=pi when appropriate. Finite character factors need not be unramified at 3. A useful variant of the third input hypothesis only requires no collisions at each label and ordinarity of the GL(6) comparison described below, allowing ramified inputs.

**Proof of automorphy.** The commutators giving SL(2,q) remain on restriction to the cyclotomic kernel. Thus the two GL(2) cusps cannot be dihedral, since a representation induced from a character remains residually solvable after semisimplification. The isobaric representation

    D = (Sym^2 b box-times c) |det|                                     (9.1)

is cuspidal by Gelbart–Jacquet, Kim–Shahidi and [Ramakrishnan–Wang, Theorem A](https://arxiv.org/pdf/math/0310163). Indeed Sym^2 b cannot be a twist of Ad c by the archimedean weight gaps. Its parameter at infinity is the indicated product with twist, and it is regular algebraic since the six sums, up to translation,

    i h_tau + j k_tau              (0<=i<=2, 0<=j<=1),

are distinct. The extra norm power in (9.1) makes the arithmetic twist -3/2=-1-1/2. Equivalently use the standard algebraicity calculation with these six sums and the conjugate labels paired by purity. Chebotarev gives r_iota(D) equal after semisimplification to Sym^2 r_iota(b) tensor r_iota(c) by the unramified polynomials. The latter is already irreducible by (8.2) and Lemma 2 after reduction. Correct the finite factors in the residual identification by twisting D by the inverse of their product (the first squared), using the Teichmueller lift and class field theory.

For clarity, at the unramified ordinary places use the usual slope criterion of [Ger19, §5 of the reference in ACC]. With ord(3)=1, the valuations of the two arithmetic roots are, in order, the sums of the lower and upper labelled Hodge–Tate numbers divided by the absolute ramification index. This is just the normalized U criterion on the successive products of roots. The local parameters of (9.1) at these places are spherical products. One may also see this directly as follows. The equality of the Galois semisimplifications for every auxiliary coefficient prime follows at good places, and [Varma, Theorem (1ss)](https://arxiv.org/pdf/1411.2520) then gives the expected semisimple Weil parameters at the given place by using an auxiliary prime away from it. After unitarizing, the inputs satisfy the 7/64 bound of [Blomer–Brumley, Theorem 1](https://arxiv.org/pdf/1003.0559). For the unramified product all real exponents have absolute value <=21/64<1/2. There cannot be nonzero monodromy. The same reasoning works wherever the two inputs have zero monodromy, permitting ramified Weil action. In particular at 3 the common ordering condition means the sum of the labelled weights of any fixed ordered root of the product is exactly the sum of the corresponding labelled weights in increasing order for D. Thus its normalized U eigenvalues are units. A finite twist preserves ordinarity.

Apply Theorem 1(b) to Sym^5 r with this comparison. The local ordinary flag is the symmetric power flag, with increasing weights, and Lemma 2 applies by (8.2). This proves automorphy. The weights determine the parameter at each complex place, since the conjugate weights match in reverse order by purity. At each finite place repeat the argument with an auxiliary coefficient prime and Varma. Here and in that argument semisimplifying a global representation does not change semisimple local Weil support, by exactness in the construction away from the coefficient prime. The twist -5/2 is five times -1/2.

**Monodromy.** Use [Matsumoto, arXiv:2312.01551, Theorem 6.11](https://arxiv.org/pdf/2312.01551) for the cohomological GL(2) cusp over the CM field. After unitary normalization pi is tempered at every finite place. Its fifth symmetric power remains tempered, using the Weil times SL(2) form of the parameter, so the candidate is generic. The actual local component is generic by cuspidality. The semisimple Weil support determines the supercuspidal support, which admits a unique generic irreducible with this support by parabolic induction and Whittaker multiplicity one (Bernstein–Zelevinsky and Rodier). This identifies the full parameters. Restore the common norm twists.

**Scope.** These are rank-two congruence hypotheses. In particular the construction does not posit an ordinary GL(6) lift with the desired residual representation. It does not supply the two rank-two forms in general. Taking a coefficient conjugate of an ordinary form of parallel gap supplies the Frobenius congruence but causes a collision, and the ordering condition cannot be omitted from the slope argument. A fifth power of a general Maass form is outside this method.

[Newton–Thorne, Theorem 6.5(2)](https://arxiv.org/pdf/2212.03595) already gives all the powers on the original CM field for non-induced essentially conjugate self-dual regular algebraic inputs. [Goel, Theorem A](https://hexagonmath.org/pdf/2612.04112v2) is a potential automorphy statement, with an enlargement of the field. The assertion here stays over F and has no polarization assumption, at the price of the residual image and rank-two congruence and ordering tests. We make no assertion that every input outside the first theorem has such comparisons.
