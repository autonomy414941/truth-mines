# A partial flag transfer in arbitrary rank and ordinary lifting with adequate image

Proof for mathematical scrutiny. Write OS for *OrdinarySmall.md*, MP for *MovingPrimes.md* and OT for *OrdinaryTorsion.md*. Keep their references to [ACC] (Allen et al., [arXiv:1812.09999v2](https://arxiv.org/pdf/1812.09999v2)) and [M] (Miagkov–Thorne, [Forum Math. Sigma 11 (2023), e8](https://doi.org/10.1017/fms.2023.3), published version). We use [Wh] Whitmore, [arXiv:2205.05062v4](https://arxiv.org/pdf/2205.05062v4), and [GHT] Guralnick–Herzig–Tiep, [arXiv:1405.0043](https://arxiv.org/pdf/1405.0043).

## 1. The assertions

**Theorem A.** In OS, Theorem 1, keep hypotheses 1 and 2 and replace 3 by the following. For H=bar r(G_{F(zeta_p)}) on V=k^n, assume

    H^1(H,End(V))=0,             span_k {h in H semisimple} = End(V).     (1.1)

Then the same conclusion holds. In particular the ordinary change-of-weight theorem holds for every odd p for images adequate in the extended sense of [GHT, p. 2]. There is no lower bound on p relative to n and no requirement of simple residual Frobenius spectrum anywhere. As in OS this concerns a continuous almost everywhere unramified n-dimensional p-adic representation ordinary of regular integral weights, with regular algebraic cuspidal ordinary residual comparison, over a CM or totally real field. It concludes ordinary cuspidal automorphy over that field, preserving unramifiedness off p away from the ramification of both inputs.

**Corollary B.** For the explicit non-CM families D_b of *KleinSeventh.md* (K7) over any prescribed imaginary CM field F, the cuspidal symmetric powers of degrees **five and six** exist with the prescribed parameters at every place, simultaneously over **every** finite CM extension M/F including M=F. The curves are geometrically independent as in K7, §6. No condition (H) is imposed. For the sixth power, the residual representation used here at seven is the seven-dimensional Steinberg representation in defining characteristic. Neither the rank inequality of [M] nor the simple-spectrum alternative of OS can hold.

The proof of this corollary uses the ordinary theorem only. In particular it is independent of the crystalline local-global argument of MP and of the arc estimate. In OS, Corollary 3, one can also allow f=2 (projective image over the field of nine elements).

The new ingredients for Theorem A are a partial-flag transfer at a distinguished Frobenius factor, even when both the order of the Weyl group and the parabolic index are nonunits, and a verification that the corresponding tame identities survive integrally. The modular representation category argument of [M, §2] uses p>n in an essential way. We bypass it via identities of correspondences. We include details for the tame identities since even the unitary group for the case p>n can have 2n>=p, and [Wh, §5.2] puts an order restriction on the ambient Weyl group.

## 2. Integral operators without a Weyl group condition

Work locally at v of residue characteristic different from p, with residue cardinality q=1 mod p. Choose the square root of q reducing to 1. For this section only write G=GL_m(F_v), K=GL_m(O_v), I the upper Iwahori, J the inverse image of a standard parabolic of block sizes mu, with Levi L. Let J_1 be the kernel in J of the determinant of the last residue block followed by projection onto the maximal p-power quotient Delta of the residue units. The argument also allows a quotient of the product of all the block determinants, or Delta trivial. Write L_i=L intersect J_i with J_0=J. Use Hecke functions with value 1 on the indicated double coset and convolution normalized by giving the intermediate compact open subgroup measure one. The mixed spaces are included. All coefficients are in the integer ring O of a sufficiently large finite extension of Q_p.

### 2.1. Levi algebra

One has

    H(L,L_1) = O[Delta] tensor O[X_1^{+/-1},...,X_m^{+/-1}]^{W_L},       (2.1)

where W_L is the product of the within-block symmetric groups. Indeed let nu:L -> Delta extend the given map by using the unit part of each determinant for a chosen uniformizer. In each L_0 double coset, the fiber of nu over any delta is one L_1 double coset. To see this write the Cartan representative as a diagonal power of the uniformizer. Diagonal units commute with it and represent all elements of Delta on both sides, so they can be moved to the same side. A compactly supported L_0-biinvariant function f lifted to the fiber delta is f times the indicator of nu=delta. The convolution of two such lifts is the lift of the original convolution to the product of the deltas. Indeed in the L_1 coset sum there is one representative in the specified fiber over each L_0 coset in the original sum. This proves (2.1) by ordinary Satake. The argument works when p divides any block size. No central representative of a diamond is required.

### 2.2. Parahoric algebra

Use the map from H(L,L_i) to H(G,J_i) of [M, Proposition 3.1], normalized on positive support by the square root of the modulus. We justify the extension to all of L integrally. Let a be diagonal with each block a single power of the uniformizer, the powers strictly decreasing. In the Hecke algebra for I^u, the inverse image of the upper unipotent subgroup over the residue field, let T_a be the translation double coset and C_i the indicator of J_i. Then

    T_a is invertible,       T_a C_i = C_i T_a = 1_{J_i a J_i}.            (2.2)

Here only the residue characteristic is inverted, which is a unit in O. For the first assertion use the pro-unipotent Iwahori–Matsumoto presentation ([Wh, proof of Proposition 5.7], Vignéras [Vig05, Theorem 1 and Corollary 1] there). For the second, C_i is the sum of the finite Bruhat terms indexed by W_L and the diagonal units modulo the maximal ideal in the kernel of the specified quotient. Use determinant-one representatives in each block. This is the finite Bruhat decomposition since the two unipotent groups contribute no determinant. These terms commute with T_a and have lengths additive in either product, by constancy of the exponent in every block. The union of the resulting disjoint cells is J_i a J_i, equivalently by the Iwahori decomposition of J_i and positivity of a. These are exactly the steps of [Wh, pp. 47–48], none using coprimality.

In particular C_i T_a^{-1}=T_a^{-1} C_i is left and right J_i-invariant and integral. Its product with 1_{J_i a J_i} in the I^u algebra is [J_i:I^u] C_i. In the J_i algebra the product is therefore C_i: this can be checked over the fraction field and then is an equality of integral functions. This reasoning does **not** invert [J_i:I^u] in the integral algebra. Now apply the positive support calculation of [M, Proposition 3.1], or multiply any Levi coset by a sufficiently high power of a and use (2.2). This gives the claimed operators. We denote the image of a polynomial b from (2.1) by b_{J_i}. In particular the operators at J_1 commute with the diamonds. Their action on invariants for the diamond group is the corresponding action at J. This last assertion follows on positive cosets by (2.1) and the unipotent coset representatives for the positive map, and extends by the inverse of a.

Here is another description of the compatibility used below. Let A=O[X_1^{+/-1},...,X_m^{+/-1}] be the Bernstein algebra at I, with the same orientation, normalized so dominant translations are normalized positive double cosets. Write j_{I,J} for pullback from J to I. In the mixed space we have

    j_{I,J} b_J = b j_{I,J}              (b in A^{W_L}).                  (2.3)

For the Levi this is spherical compatibility of the Bernstein centre with Satake. It follows over characteristic zero by testing on the spherical vectors of unramified principal series, since b is central there and the spherical Satake map is injective. Indeed the central action on the inclusion is bi-spherical by the finite averaging idempotent over the fraction field. This is an equality of integral mixed functions because those spaces are free on double cosets. In G the same equality follows by applying the positive support map to this Levi equality. To spell out the mixed version, at levels with common upper and lower radicals and Levi level I intersect L or L_0, lift a positive mixed Levi double coset to the corresponding mixed coset in G with the same modulus normalization. In a composition the additional upper radical cosets are exactly the successive cosets for the two conjugations. The lower radical is absorbed on the right by positivity. Thus convolution on positive support, with the middle level normalized to volume one, respects the lift, also with different source and target. The inclusion for the identity coset lifts to j_{I,J}. Multiply by a large power of a to arrange positive support for all terms. At I the Levi Bernstein element then gives the ambient Bernstein element, by writing a cocharacter as a difference of dominant cocharacters, making the between-block gaps dominant with a. Cancel a using (2.2). This proves (2.3). For L=G use just the spherical calculation.


## 3. The partial flag comparison

For a chosen factor of a residual Satake polynomial with coprime complement, use block sizes m-d,d, where d is its full degree. More generally one may use any list of pairwise coprime monic factors of fixed positive degrees summing to m. Select the corresponding maximal ideal of A^{W_L} at J and the unordered system at K. **Both** trace from this summand and pullback projected to this summand are isomorphisms on cohomology with any fixed level away from v, with coefficients carried at the other places. We require that the indicated unordered polynomial is fixed on the spherical localization, as it is from the global residual representation in the application. The maps commute with the level groups and correspondences at the other places.

Here is a proof. It suffices by derived reduction and Nakayama to use k coefficients. In this paragraph A denotes its reduction. Let W=S_m. Then H(G,I)=A semidirect W by the Bernstein presentation at q=1, and W acts by the permutation of variables. Use j for pullback from K to J, t for trace from J to K, and h=j_{I,J}. If R consists of the shortest representatives of the right cosets w W_L, the mixed double coset identities are

    h j t = sum_{w in R} T_w h,         T_w h j = h j.                   (3.1)

Indeed in the first equation both sides enumerate exactly the K/J cosets, partitioned into finite Bruhat cells of size q^{length(w)}. The second equation uses q^{length(w)}=1 in k. Composition on the left with h, or with h j on functions of spherical target, is injective on mixed Hecke functions: it simply regards the function as left I-invariant. This is **not** an assertion that pullback is injective on mod p cohomology.

Applying (2.3) and (3.1) gives

    Sat(t b_J j) = sum_{w in R} w(b)               (b in A^{W_L}).         (3.2)

In fact after applying h j on the left the expression becomes the right side acting on h j, and one uses (2.3) for K. The central symmetric functions act compatibly on all the mixed spaces. For h and j this follows from (2.3) and injectivity on functions, and for t it also follows directly by (3.1). Complete at the maximal ideal of A^W corresponding to the unordered polynomial. There is no ambiguity in completing these identities: the modules in (3.1)–(3.2) embed as above in Iwahori mixed functions, and the latter embed by precomposition with trace from I into the Iwahori algebra (right inclusion of functions). They are finite over A^W and completion preserves injections. Alternatively approximate each power series modulo a high power of the central ideal before acting on finite cohomology. This is a completion only for the calculation with J and K, after forgetting Delta.

Take e in the completed A^{W_L} which selects the stipulated assignment of factors to blocks. Its existence follows by the decomposition of the finite algebra into its complete local factors. On passing to the completed A it selects exactly the ordered lists with the given submultisets. Even for repeated roots,

    sum_{w in R} w(e)=1,             e w(e)=0   for w W_L != W_L.         (3.3)

Indeed each ordering gives exactly one specification of the positions for the mutually disjoint sets of roots. The subgroup preserving the ordered sets of positions is W_L. The identities are identities of idempotents in the product of the local rings, including their nilpotents. In particular (3.2), (3.1) and (2.3) imply

    t e_J j=1,                         e_J j t e_J=e_J.                  (3.4)

For the latter identity apply h on the left: the sum becomes sum_w e w(e) T_w h, which is e h. This proves the comparison. The proof never takes invariants of an abstract modular representation of a finite reductive group. In particular it covers m=p, and also m>=2p when a block itself has size divisible by p.

## 4. A tame identity with no restriction on p relative to the rank

We give the details needed for [M, Theorem 7.7] in the situation used here, since the standing hypotheses of [M] do not suffice to cite it directly. For the moment work in rank m on a split local group. In the algebra (2.1), let P_i(X) be the monic degree-m_i polynomial for the i-th block, with roots the Satake variables times q^{(m-1)/2} in geometric arithmetic normalization, using a Frobenius lift phi corresponding to our uniformizer. Write

    P=product_i P_i,                  R=product_{i<j} Res(P_i,P_j).

There is a polynomial E(X) over the same ring equal to 0 modulo all but the last P_i and equal to R modulo the last. Use the adjugate for the Sylvester resultant of the last and the product of the others, and multiply by the remaining pairwise resultants, with the appropriate sign. Put D equal to the product over pairs in **different** blocks of the factors (x-y) and (x-q y), over both orientations, where the x,y are the roots. These are integral symmetric polynomials within the blocks. In characteristic p the nonzero locus of D is precisely that of pairwise coprimality.

Let sigma be an irreducible admissible local representation in characteristic zero with J_1-invariants, and write r for the Galois representation at this place with the prescribed normalized Weil–Deligne parameter up to Frobenius semisimplification, in the application [ACC, Theorem 2.3.3(c)]. On sigma^{J_1} with its block algebra action we have the following identities, with B=m! a sufficient exponent:

    D^B (charpol(r(phi))-P) = 0,
    D^B ( R (r(tau)-1) - (delta(tau)-1) E(r(phi)) ) = 0                (4.1)

for tau in inertia. Here delta is the last determinant diamond by local reciprocity, with consistent convention for right translations. The second identity is in matrices over the operator image. Both identities hold also in the dual presentation, with the involuted Hecke operators and the representation for the contragredient normalization, as in [ACC, proof of Corollary 3.2.3].

Here is a verification of (4.1) which also treats generalized eigenspaces. We recall the characteristic-zero Jacquet calculation of [M, Lemmas 3.3–3.6]. The quotient of J by J_1 is abelian, and one may work in one character of that quotient. The Jacquet map to L at this level is injective by positivity and invertibility in (2.2): a vector killed in the Jacquet quotient is killed by averaging over a sufficiently large compact subgroup of the upper unipotent radical, hence by a high positive translation on invariants. The normalized block Hecke action on the target is exactly (2.1), by the positive map. Write sigma as a quotient of an induction of essentially square-integrable representations, which are segments of characters in the present case. Indeed J_1 contains I^u. A nonzero I^u-invariant has a torus character component, hence nonzero Borel Jacquet module by the same positive argument at I^u. Thus the supercuspidal support consists of characters.

In the Jacquet filtration of this induction, the terms are indexed by the ways to distribute each segment among the blocks in the prescribed order. Two entries of one segment assigned to one block give a nonspherical Steinberg piece in its inducing data. They cannot survive the block L_1-invariants: twist the last block by the inverse of the determinant character, extended with value 1 at the uniformizer, and apply Iwasawa decomposition and exactness of compact invariants. Each surviving assignment gives at most one line, with the listed values at phi, and the inertia characters are trivial in the other blocks and the given diamond character on every entry in the last. There are at most m! assignments. This is the geometric lemma argument of [M] in characteristic zero.

On each generalized eigenspace where D vanishes at the eigencharacter, D^B acts by zero. On the other generalized eigenspaces a segment of length >1 is impossible: either two of its entries are in one block or two successive entries in different blocks have ratio q in one orientation. Thus N=0 and r(tau) agrees with the Weil representation on inertia. Furthermore the assignment of entries to blocks is unique, counting an entry by its position in the inducing list. In fact an equal root cannot occur in two blocks. Once the blocks of the entries are prescribed each length-one segment contributes a unique distribution. This gives a generalized eigenspace of dimension at most one there. The characteristic polynomial is P, and inertia acts as indicated on the separated primary subspaces, even if a Frobenius matrix before semisimplification has Jordan blocks. Cayley–Hamilton and the two congruences for E give (4.1). For the dual presentation, use the perfect pairing of the two spaces of invariants on sigma and its smooth dual: inversion of Hecke functions transposes the commutative action. Apply the same calculation to the contragredient and transpose the operator coefficients. The Galois representation on that side is the dual with cyclotomic twist 1-m. This proves the claims without any assumption on m!.


## 5. Transfer of the identity to GL(n) cohomology

Use the prepared CM field and notation of OS, §§2 and 6, with residual representation absolutely irreducible and trivial at p. For any set Q as in MP, §7, take at each v the parahoric with last block the full generalized eigenspace of the chosen root alpha_v of bar r(phi_v), degree d_v strictly between 0 and n, and the J_1 level of §2 above. At v^c take the full level. Take the prescribed two-factor summand at v and the known residual spherical polynomial at v^c. These localizations leave the desired comparison of §3 unchanged at J. Elsewhere use the product levels of OS with constant coefficients at p.

**Claim.** In the corresponding integral cohomological operator image, modulo an ideal of nilpotence exponent bounded only in terms of n and F, the lift r_0 supplied by [ACC, Theorem 2.3.7] has

    r_0(tau) = 1+(delta_v(tau)-1) e_v                   (tau in I_v),
    r_0(I_{v^c}) = 1                                    (v in Q),        (5.1)

where e_v is the primary projector of r_0(phi_v) lifting the indicated residual one. The Frobenius polynomial at v^c is the actual spherical one. This applies simultaneously at all v in Q. Include in the operator image the commutative block operators and the indicated spherical systems. As usual one may enlarge the fixed coefficient extension.

We give the proof to state precisely which parts of [M, §§5–7] are used.

**Separation.** For Q nonempty use a finite order prime-to-p character theta unramified at the designated places, such that at each v in Q the residual Frobenius spectra on

    V = r_0 theta,                 V' = (r_0 theta)^{c,dual} epsilon^{1-2n}

are disjoint. Choose an odd prime order >n^2+1 different from p, give theta value 1 at the conjugate places and choose the value at v to avoid at most n^2 ratios. Prescribe trivial local characters also at the other bad places. Grunwald–Wang gives this simultaneously. Refine the tame level on the determinant at the ramified places of theta and omit the additional spherical places. This refinement may be taken of order prime to p. In fact use just the local kernels of the characters on units. Thus restriction to this refinement is split injective by the trace, and twisting by theta is defined there with its usual effect on the Satake parameters, leaving the diamonds unchanged. We always start with the original [ACC] lift, which is unramified at the added places. The auxiliary twist will only prove identities on it and need not be varied.

**Unitary group.** At a designated v use the split realization with the GL(n) at v in the lower right, as in MP, §8.1. Use block sizes

    n, n-d_v, d_v

at rank 2n and the last determinant kernel. In particular the last block is the distinguished one also after restriction to the Siegel parabolic. The conjugate place is on the first block with the dual convention. At other places choose good decomposed levels with the required Levi, as in [ACC, proof of Lemma 3.2.1]. The two neatness places may be used to ensure neatness on the larger group as well, by taking inverse images of the specified Levi subgroups in the upper block triangular reductions there. The exceptional set for the argument can include all places over the omitted rational primes. The primes of Q have residue characteristics split in an imaginary quadratic subfield as required by [ACC, Theorem 2.3.3(c)].

Use the abelian algebra (2.1) via §2 at these split places, together with the away spherical operators. On the unitary boundary the following relations hold for a determinant of rank 2n with the stipulated away Frobenius polynomials, modulo a common ideal of bounded nilpotence. Use (4.1) for the determinant at phi_v, and use its trace on

    D^B g [R(tau-1) - (delta_v(tau)-1) E(phi_v)]                       (5.2)

for every global g. The latter trace is zero. These are integral polynomial relations in characteristic coefficients of group elements and the additional Hecke operators, including the full characteristic polynomial at phi_v in (4.1).

For precision, apply the proof of [ACC, Proposition 3.2.2 and Corollary 3.2.3, pp. 62–65], with the additional commutative algebra just specified, as in [M, Theorems 7.1–7.2]. The input at the classical level on p. 63 of [ACC] is the existence of the determinant with the away polynomials and the indicated identities in the endomorphism algebra of each classical cusp. This holds by [ACC, Theorem 2.3.3] and §4 above, including when the extra operators act nonsemisimply. Indeed (4.1) gives the identities even before applying the trace with g. The passage to the classical Hecke topology uses only finitely many continuous expressions for each relation, approximating characteristic coefficients and traces of words by those of good Frobenii. Thus the same relations specialize simultaneously to the discrete quotients there. The cohomology comparison of [Sch15, Theorem 4.3.1 and Corollaries 5.1.11, 5.2.6] used in that proof is equivariant for this algebra, since it is away from p at the given level. The nilpotence cost is the bounded cohomological filtration in that argument and is independent of the number of places or of the number of generators of the algebra. For noncompact-support cohomology use the dual presentation at the end of §4, exactly as on pp. 64–65 of [ACC]. The two determinants agree on the common away polynomials on passing to their joint image. For the boundary use the exact triangle as there: the kernel of passage to the two adjacent actions contributes a square-zero ideal. More explicitly take the algebra image on their direct sum, intersect the two bounded errors by preimages, then map to the boundary image modulo that square-zero ideal. Determinant values on words lie in the closed joint algebra by Chebotarev and the characteristic-coefficient formulas. The two relations therefore have the same common bound. This argument has no step involving division by (2n)!.

**Siegel restriction.** The positive monoid argument of [ACC, §2.1.9 and proof of Theorem 2.4.8] and [M, Propositions 5.2–5.4] carries these identities to GL(n) with the twisted system. For clarity, the restriction and integration calculation at a designated place is transitivity of the positive map in §2. On the three Levi blocks the positive cosets already give the full normalized Satake map after inverting one strongly positive translation. The extra radical cosets are those going from the first block to the last two, whose volumes give the Siegel modulus. With the normalization for P_i in §4 this sends the last two arithmetic polynomials to the two arithmetic polynomials of GL(n) at v. On the first block it sends a root x of the arithmetic polynomial at v^c to q^{2n-1}/x. Indeed the modulus shifts on normalized Satake roots are q^{n/2} on the dual block and q^{-n/2} on the other side, before the common arithmetic factor q^{(2n-1)/2}. The determinant diamond on the last block maps to the same diamond. This check fixes the order of blocks in using [M]. The underlying boundary calculation uses a split projection to the identity component of the Siegel stratum and a split injection from its Levi, intertwining the positive operators, so annihilators transfer. Clearing negative support by a high power of the positive translation is legitimate by (2.2) and its counterpart on the Levi. Localization on the boundary uses [ACC, Theorem 2.4.2] at a non-Eisenstein GL system. These steps only use integral coset identities and the cited splitting maps. In particular no restriction on [K:J] or [J:I] is involved.

**Recovery of matrices.** Pass to the common quotient with the error for the original lift from [ACC, Theorem 2.3.7]. By the spherical Satake formula and Chebotarev, the rank-2n determinant just obtained is the determinant of V plus V' (direct sum). Indeed the characteristic coefficients at good Frobenii suffice by continuity and the integral formula for the determinant of a sum of group elements. At v the new blocks have mutually coprime reductions by the choice of theta, the two-factor localization and the spherical localization at v^c. Thus both D and R are units. By the first identity (4.1) and uniqueness of coprime factorization, the three block polynomials are the polynomial of V'(phi_v), the complementary polynomial of V(phi_v), and the distinguished polynomial of V(phi_v). This also proves the spherical assertion at v^c after untwisting.

The global residual representations of V and V' are absolutely irreducible and inequivalent by the separation at even one v. Their joint group algebra is the full product of the two matrix rings by Nakayama and residual density. Testing (5.2) against every g therefore gives the separate matrix identities by the perfect trace pairing. By Cayley–Hamilton, E(phi_v)/R acts as zero on V' and as the distinguished projector on V. Untwisting yields (5.1), including trivial inertia at v^c. The argument applies to each local factor of the finite algebra and passes down to the original level by the split injection. If Q is empty there is no assertion to verify.

As in OS, §6.3, underlying cohomology images can be used and then lifted modulo the kernel of bounded nilpotence for the equivariant derived image. Derived coefficient reduction and specialization are taken **after** forming these operator relations. Concretely the integral equality of endomorphisms modulo a nilpotent ideal in the derived category passes by the base change functor to each reduced derived image. Alternatively with cohomological coefficients use the two-step filtration by quotient and torsion in adjacent degrees. This proves the claim in the form needed below.


## 6. Proof of Theorem A

We list the changes to OS, Theorem 1(a). Elsewhere its proof applies without change.

1. **Group theory.** Absolute irreducibility follows from (1.1). If there were a quotient of order p, its kernel would contain all semisimple elements and hence act absolutely irreducibly by the span condition. A nonzero additive character from this quotient times the identity cannot be a coboundary: on the kernel any matrix providing that coboundary would centralize the full matrix algebra. This contradicts the first condition in (1.1). Thus H has no p-group quotient. In particular the preparation of OS preserves H. The hypotheses in the extended definition of [GHT] imply (1.1) by the long exact sequence for scalars in End(V).

   Take the set of projections onto individual eigenspaces of **nonscalar semisimple** h in H. It spans End(V). Indeed each such h is a linear combination of its projectors, and their sum is the identity. At least one such h exists since n>=2. No assumption about the rank of any individual projector modulo p is used.

2. **Primes and rings.** Use MP, §7 and OS, §6.1 with one diamond variable per place. The trace pairing on the full matrix space is perfect. For clarity the local condition at v is the following quotient of the unrestricted framed deformation ring. Split the Frobenius matrix by Hensel lifting the two coprime factors, and require inertia to be the identity on the complement and scalar on the distinguished summand, given by a character of Delta_v. This is representable: impose zero on the off-diagonal entries of inertia in the splitting, equality of the distinguished diagonal entries, and the specified remaining entries in bases lifting fixed bases (equivalently use the projectors). On the distinguished block a scalar is unique in every coefficient ring since its free rank is positive. No determinant root is taken. Frobenius and the scalar inertia then satisfy the local relation, which says that the latter has order dividing q_v-1, with trivial residual value. The tangent condition is the unramified tangent space plus the single inertia direction e_v, and the annihilator of that direction on unramified dual classes tests the trace against e_v. This holds also if tr(e_v)=0 in k. Select the sets by the full span as in MP, §7. The only possible remaining inflation dimension is one, canceled by h^0(F,ad(1))=1, with no use of a splitting by trace-zero endomorphisms.

   Thus g=q_0-n^2[F^+:Q] relative variables suffice for q_0 auxiliary places including the repetitions in OS. Use the same quotient of the diamonds by z -> (z^{d_v}) and impose it on the big deformation problem. Its kernel in the free p-adic group is still contained in p^t multiples for Taylor–Wiles depth t, since the image of Z has order at most |Z|. The inclusion of Z into the simultaneous level group before quotienting is detected at the neatness places, independent of the d_v.

3. **Equivariance and control.** Use the levels above in place of the levels at Q for OS, §6.2(a). The perfectness proof in §6.2 uses the two neatness places with (2.1) of OS, and works for all these ranks. At Q the maps for the cover with group Delta_v use the commuting Levi operators of §2. To see equivariance even if p divides d_v, work with singular cochains and their pullback and sum-over-lifts maps. The Hecke algebra acts by actual chain maps: composing transfers enumerates successive lifts, the fiber-product decomposition gives the corresponding number of copies of each double coset, and projections compose on each simplex. This holds on the neat levels here, including the intermediate levels, with the single arithmetic center convention of OT, §B. Consequently an element commuting with the diamonds in the integral Hecke algebra commutes as a chain map. In particular one need not choose central representatives for these diamonds. The simultaneous global roots act trivially. The same action on the cochains invariant under Delta_v gives the J operators by the last assertion of §2.2, the pullback identifying cochains downstairs with invariant cochains via the free cover. Use bounded-below cochains, acyclic termwise for Delta_v-invariants since simplex lifts are free. This computes derived invariants. Thus the control map to level J, followed by (3.4), has all the required equivariances at the remaining primes. All localizations are by commuting summands. This replaces the use of [M, Theorem 7.6].

4. **Equations and large primes.** Use (5.1) in place of [M, Theorem 7.7] in OS, §6.3. The product of bounded errors and subsequent contractions are as there. The local twist of §5 was needed only to prove (5.1). No twist varying with Q enters the multiplier argument at p. The moving inertia matrix at a selected place is 1+([delta_v]-1)e_v. For each padded projector some repeated variable is not a root of unity at any given large support prime, by the same disjoint-variable count as OS, §7. Thus we obtain the torus z -> 1+(z-1)e_v in the given coordinate, trivial in all others. Its tangent is e_v irrespective of its rank in the residue field. The chosen n^2 lifted tangent matrices are independent by their reductions, so multiplication gives dominance. This is the entire group-theoretic input to the proof of nonvanishing of the multiplier in OS, §7.

   The ordinary boundary equations of OS, §§3–4, the dimension bounds of §7 and its use of MP, §§10.2–11 are unaffected. In particular nothing here invokes crystalline lifting or smoothness of a weight-zero crystalline special fiber. This proves Theorem A.

## 7. Symmetric powers

**Proof of Corollary B.** Use K7, §§5–6 over the chosen F. These constructions, including the two residual image tests and the isolation of a single nonintegral j-invariant among the conjugates at a split prime, do not need (H). Write A=A_b for the auxiliary curve, and let M/F be any finite CM extension. Over the compositum of all CM fields the images of A[3] and A[7] are SL(2) of the prime fields, by the commutators of K7, §2. In particular over M(zeta_7) the image on A[7] is SL(2,7). The same holds for D_b[7] by the tangent computation.

Over M^+ the curve A is modular by Freitas–Le Hung–Siksek, Theorem 3, using the irreducibility on restriction to M^+(zeta_3). It is non-CM. Thus Newton–Thorne (K7, §2) gives its cuspidal symmetric powers there and quadratic base change gives the cusps over M. They stay cuspidal by irreducibility on open subgroups of the geometric system, or the exclusion of a quadratic self-twist by that irreducibility. Their Galois representations are the symmetric powers of the dual Tate module by the good Frobenius comparison. At the places over 7 the forms are unramified and ordinary since A has good ordinary reduction and the symmetric power local parameters there are the actual symmetric powers. Explicitly their arithmetic slopes in ord(7)=1 are i times the residue degree for 0<=i<=m, the normalized ordinary criterion for weight zero. The dual Tate module of D_b and all its symmetric powers are ordinary with regular weights since the curve has potentially good ordinary reduction and the ordinary line descends. Indeed over a finite Galois extension of good ordinary reduction the two inertial characters have distinct weights 0 and 1. The weight-zero subline is unique (a second one would map nontrivially into the quotient of weight one), so is fixed under the local Galois group. Its symmetric flags have the required ordering on an open subgroup of inertia.

For m=1,5,6 apply Theorem A at 7 to rank m+1. On SL(2,7) each of the symmetric powers is absolutely irreducible by the elementary unipotent calculation of K7, §3 (the same argument works at m=6 as 6! is nonzero modulo 7 and the seven torus Lie weights are distinct mod 7). The semisimple span is [GHT, Proposition 9.1], and (1.1) follows also from [GHT, Corollary 9.4] by the long exact sequence as above. Passage to the image is allowed by inflation. Directly in rank seven the restriction to a Sylow group of order seven is free of rank one by the sixth finite difference. Thus End is free there for the diagonal action and restriction proves the H^1 vanishing. Theorem A gives the requisite cusps over M for all three powers.

At every place the resulting forms have the required parameters by K7, §2: at each finite place use an auxiliary coefficient prime, semisimple Weil compatibility and uniqueness of the generic constituent for the known tempered parameter of the elliptic curve and its symmetric powers. At infinity use the regular weights 0 through m and purity, giving (z/|z|)^{m-2i} for 0<=i<=m. Distinct geometric projective systems of the elliptic curves remain distinct also after the sixth power by the PGL(2) argument of K7, §6. This finishes the proof. The old simple-spectrum criterion cannot prove this rank-seven assertion: the ratio of the two eigenvalues of any element of SL(2,7) has order dividing three or four, so the seven eigenvalues cannot be distinct.

**Characteristic three.** In OS, Corollary 3 replace f>=3 by f>=2. Indeed on SL(2,9) the module Sym^5 is the absolutely irreducible tensor of (8.2) of OS by the Steinberg tensor product theorem. It is weakly adequate by [GHT, Proposition 9.1]. In the proof of [GHT, Corollary 9.4] one has Ext^1(V,V)=0 for r>1, in particular for this module in the exceptional case p^r=9. The exception concerns H^1(End(V)/k), which Theorem A does not need. The prime-to-three extension of the image and the comparison using the Kim–Shahidi product are exactly as in OS. This proves the extension. In the all-place test in OS one can in particular use [Boxer–Calegari–Gee–Newton–Thorne, arXiv:2309.15880v3, Theorem 7.1.1](https://arxiv.org/pdf/2309.15880v3) for any parallel-gap input.

### A small independent check of the span in degree six

The following is a direct finite certificate of the part of [GHT, Proposition 9.1] needed for the new power. Interpret each four-digit string as a,b,c,d in row order for a matrix in SL(2,7):

    0160 0161 0163 0164 0166 0230 0231 0233 0234 0236
    0320 0321 0323 0324 0326 1112 1123 1145 1156 1160
    1213 1225 1230 1242 1266 1320 1333 1346 1352 1365
    1415 1422 1436 1443 1450 1516 1532 1540 1555 1563
    1610 1626 1635 2014 2024 2034 2044 2054 2064

Each has ad-bc=1 and (a+d)^2 different from 4 in F_7. For the corresponding row concatenate, in order i=0,...,6, the coefficients in ascending powers of Y (including zeros through degree 6) of

    (a+cY)^(6-i) (b+dY)^i.

The resulting 49 by 49 matrix has determinant **4 modulo 7**. For reproducibility the finite calculation is given by this pseudocode, with all entries in F_7 and indices starting at zero:

    M = matrix of the stated rows in the displayed order
    D = 1
    for i = 0,...,48:
        j = least index >= i with M[j,i] nonzero
        if j != i:
            swap rows j and i
            D = -D
        D = D M[i,i]
        for h = i+1,...,48:
            M[h,:] = M[h,:] - (M[h,i]/M[i,i]) M[i,:]
    return D

This witnesses the full span even without including the identity. Together with the Sylow calculation it checks the residual input. It is not a verification of the automorphy theorem.
