# Strong tensor transfer in dimensions two and four of symplectic type

26 December 2026

## 1. Result and comparison

**Theorem A.** Let F be any number field, P a unitary cuspidal representation of GL(2) and S a unitary cuspidal representation of GL(4) over F. Suppose that S is of symplectic type with similitude mu. Thus the partial exterior square twisted by mu^(-1) has a pole at one. There is a unique unitary isobaric representation T of GL(8) over F with

    rec(T_v) = rec(P_v) tensor rec(S_v)                                  (1)

for **every** place v of F. At a finite place this means Frobenius-semisimple Weil–Deligne parameters with monodromy, including places over two. In particular the assertion applies with arbitrary central characters satisfying the indicated sign condition on S. No Ramanujan, algebraicity, auxiliary prime, unramifiedness, self-twist or local genericity hypothesis on a classical group is required.

If P is non-dihedral, T is multiplicity free. Every constituent is essentially self-dual of orthogonal type with the same similitude

    d = omega_P mu.

At every place, including the ramified ones, if a and b are the largest real exponents in the respective tempered Langlands data of P_v and S_v, then

    a + b <= 1/2 - 1/65.                                                  (2)

Here and below the local correspondence is in unitary normalization. In particular a Steinberg parameter with unitary twist has exponent zero. A representation with (1) has the predicted local factors against every GL twist, including the exact tensor conductor and root number.

The comparison is Chenevier–Gan, *Triality and functoriality* [CG], Theorems 5.3 and 6.9. Their weak lift gives almost all Satake parameters. We use precisely their dual group factorization. The issue is to transport the **specified** local input through twisted endoscopy of similitudes and a nonstandard isogeny, at arbitrary places. Knowing a weak transfer exists, or knowing the transfer on the isometry groups up to local central twists, does not suffice to identify (1).

We prove a local identity in the course of the proof. Fix a finite extension D of a p-adic field, the standard additive character via trace to the prime field and compatible split pinnings. For bounded parameters x and y into GL(2,C) and GSp(4,C), use the usual GL(2) and Gan–Takeda packets. Form the common-similitude packet, take its specified twisted endoscopic transfer to GSO(8), and take the generic constituent after pullback to GSpin(8) by the half-spin isogeny, as detailed in §§2–3. Denote it by B(x,y). Write y_4 for the defining representation of y.

**Local identity.** For every supercuspidal representation C of every GL(r,D),

    gamma_LS(s,C x B(x,y),psi)
       = gamma_Art(s,rec(C) tensor x tensor y_4,psi).                     (3)

The same identity holds for the positive real deformations in §4. We do not use a conjectural identification of the GSO(8) packet with one constructed from local parameters by triality. We first prove (3) at a dense collection of global specializations with regular *tensor* infinitesimal character. Twisted endoscopic induction holds in whole families, so the rational identity persists at points where induction reduces. A separate estimate ensures genericity on GL(8) before passing from gamma factors to monodromy.

## 2. The global packet used in the proof

Write H for GSp(2) times GSp(4) with common multiplier, G for split GSO(8), and J for split GSpin(8). Here GSp(2) is GL(2). In complex dual groups we have

    GL(2) x GSp(4) --> H^ --> GSpin(8) --> GSO(8) --> GL(8).             (4)

The first arrow quotients by the antidiagonal scalars. The next is j, the product in the Clifford algebra for the orthogonal sum in dimensions 3 and 5. Modulo the connected center it is the orthogonal direct sum SO(3) x SO(5) --> SO(8). The third is dual to the half-spin central isogeny h from J to G. The last is standard. By [CG, §§2, 6.1–6.2, especially Lemma 6.6 and the proof of Theorem 6.9], the composite is the ordinary tensor product. Both half-spin choices give this composite up to linear equivalence. The similitude is the product of determinant and multiplier, as is seen also from the two alternating forms.

This is twisted endoscopy for the pinned involution theta of G exchanging the two spin nodes. On the orthogonal sum use minus the identity on the three-space and plus the identity on the five-space. Its lift to the extended Clifford group acts by conjugation by a volume element of the three-space. This commutes with both even Clifford subgroups, so the twisting character in the datum of similitudes is **one**. One can identify the conjugation on the extended group using a reflection normal to a fixed vector for the pinned outer automorphism. This gives the split embedding with trivial Weil part.

Use [XL] for Xu, *L-packets of quasisplit GSp(2n) and GO(2n)*, and [XG] for his *Global L-packets of quasisplit GSp(2n) and GO(2n)*. We spell out the applicable range of his results.

Suppose first P is non-dihedral. The adjoint U of P is a cuspidal orthogonal representation of GL(3) with trivial determinant by Gelbart–Jacquet. By Gee–Taïbi [GT, Proposition 7.3.1 and Theorem 7.4.1] the pair (S,mu) supplies a general type GSp(4) packet and in particular a local symplectic lift with specified multiplier everywhere. Write V for its Sp(4) parameter in the five-dimensional representation. Then

    1 boxplus V = exterior-square(S) tensor mu^(-1)                      (5)

in the isobaric sense. Here V is a discrete generic Arthur parameter. Indeed the restriction is discrete, and Kim's unitary isobaric exterior square and uniqueness of isobaric decomposition exclude every nontrivial Arthur SL(2). See [GT, §5 and proof of Proposition 6.1.3, final paragraph]. In particular V is a sum of distinct unitary orthogonal cusps, with total determinant one. The trivial character is absent from V by simplicity of the exterior-square pole. Its local parameters are obtained by projection to SO(5), by [GT], [XG, §4.1] or (5) with the local exterior square. Given the multiplier and the defining four-dimensional parameter, the symplectic conjugacy class is unambiguous. All nondegenerate alternating forms of the specified multiplier are conjugate by the commutant, by the decomposition into isotypic and dual pairs.

U cannot be a constituent of V. Otherwise the remaining orthogonal parameter of degree two would be discrete of determinant one. A cuspidal GL(2) with determinant one is symplectic, and two distinct quadratic or trivial characters cannot have product one. Consequently

    W = U boxplus V                                                      (6)

is a **discrete generic** parameter for split SO(8).

In applying [XG, Theorem 4.6] to W, the endoscopic element acts trivially on every summand of GL-type in the sense of [XG, Definition 4.4], because its minus block has degree three and is simple. Thus the hypothesis involving the GL-type part is satisfied even if V has a GL-type summand. There is no invocation of Conjecture 4.3 of that paper.

Take the tensor product of the specified GL(2) and GSp(4) packets restricted to H in the packet sense of Xu. Concretely one takes all constituents of the restrictions locally, up to equivalence. The global packet on the source is the one with these local packets. For clarity, the factor on GSp(4) is exactly the one of [GT], by [XG, §4.1], and that on GSp(2) is the GL correspondence. The construction for products with common similitude is [XG, (2.2) and the last paragraph of §9.1]. In particular this restricted product is global. Alternatively the restricted product of local packets lifts the prescribed product packet on Sp(2) times Sp(4), and contains an automorphic constituent by restricting the product of automorphic forms after translation to make restriction nonzero, as in [XL, §5]. These are the two characterizing conditions of [XG, Theorem 4.1(1)].

There is then a global packet on G whose local factors are the **transfers of these very local packets** as in [XG, (2.11)]. Indeed Theorem 4.6 gives the assertion with some source packet. By Theorem 4.1(1) that source differs from ours by an automorphic character of the common multiplier. Such a twist goes to the same twist of the target by the central scalar in (4), or directly by (2.11) since matching elements have equal multipliers. This argument uses a single global twist. Making independent choices of quadratic lifts at ramified places would break the argument. The scalar central character of the result is d, from restriction to the common scalar in the two factors.

## 3. Specifying a local representation and its standard factors

The global packet of §2 contains a globally generic cusp. To see this, take a globally generic cusp on SO(8) supplied by Ginzburg–Rallis–Soudry descent for (6). The hypotheses are precisely distinct orthogonal cusps of total degree eight and trivial product of central characters. The restriction of d to the center of SO(8) is the central character of this packet, since the packet of §2 lifts it. Extend the cusp to G with this central character as in [XL, Lemma 5.3]. The same assertion holds for cuspidal subspaces in that lemma since the unipotent radicals on the two sides coincide. One can retain a nonzero Whittaker coefficient, by evaluating the induced functions on the isometry group. More explicitly, extend a smooth vector on an open subgroup of the compact quotient in the proof of that lemma, with the unitary central character prescribed, and translate. The resulting restriction has the original nonzero coefficient. The cuspidal summands span the smooth cusp space and at least one summand has a nonzero coefficient. By [XG, Theorem 4.1 and (4.1)] the resulting generic cusp belongs up to a global multiplier twist to the packet of §2. Undo this twist. This argument is the even orthogonal version of [CG, Lemma 3.9]. There is no inference from mere abstract local genericity to a nonzero global Whittaker integral.

Here are the local checks.

* The transfer means the character identity [XL, Theorem 4.6(3)], [XG, (2.11)]. The resulting set of theta-orbits is fixed by linear independence of twisted characters. Here every member is itself theta-invariant by [XL, Corollary 4.2, Remark 4.3] since the twisting character is one. In particular the twisted traces remain independent on the theta-invariant Hecke algebra, as each trace is theta-invariant.
* At a finite place there is a unique generic member for the fixed Whittaker datum. On SO(8) use the tempered generic packet theorem and Atobe's uniqueness theorem, and [XL, Proposition 3.11] with Whittaker heredity for the positive extension. The refined packet maps bijectively to G-orbits of the SO packet by [XL, Proposition 4.4 and Theorem 4.6]. Restriction keeps the unipotent and Whittaker character unchanged. This proves existence and uniqueness on G, including for the bounded packets used locally without a globalization. The theta ambiguity just discussed is trivial. Compare Takanashi [Ta, proof of Lemma 18.6].
* At infinity the transfer is the Langlands packet of the composed parameter by the archimedean case in [XG, §8.4, proof of Proposition 8.7, opening paragraph] and [XL, Remark 4.7(3)]. At almost all finite places the same compatibility with spherical parameters follows from the next paragraph of that argument. Only this almost-everywhere statement uses the spherical fundamental lemma.

Take the pinned datum on J defined by the standard global additive character via trace, and use its transport under h. This is legitimate globally. The center of G is a split one-dimensional torus, so G(F) surjects onto its adjoint group's F-points by Hilbert 90. Thus the generic cusp on G just obtained is generic for the desired rational datum by translation. Write R for this representation. At a finite place R_v is determined by the two local input packets alone.

Pull back to J by h. The restriction is still cuspidal and has a nonzero Whittaker coefficient since h maps unipotent radicals isomorphically. Translation of the original vector ensures nonvanishing at the identity. Take a globally generic constituent B. At each finite place h(J) is normal of finite index in G on local points, by the connecting map to the cohomology of the central kernel. Restriction is semisimple of finite length and there is precisely one constituent generic for the fixed character, with multiplicity one, by Whittaker uniqueness for R_v. Hence B_v is the representation B(x,y) specified in the introduction with the local parameters of P and S. The same reasoning applies to any bounded x,y for the local construction. The isogeny and restriction arguments for automorphic forms can also be made using [CG, Proposition 3.2].

Apply the generic transfer of Asgari–Shahidi [AS06, AS] to B. We record exactly what will be needed.

1. Its transfer T is an isobaric sum of distinct unitary cusps, essentially self-dual of orthogonal type with similitude d. The character on the connected scalar center of J is d by (4). Use [AS, Theorems 5.11 and 5.16], with the inverse similitude in the pole test as in Theorem 5.11. No lower bound on constituent degrees is needed from that paper. In this particular application a character chi cannot occur either, since its occurrence would give a pole at one of the partial L-function of P times S twisted by the inverse of chi, by nonvanishing of the other factors there. This contradicts Rankin–Selberg for unequal cuspidal degrees.
2. At almost all places and all archimedean places (1) holds. Use (4), the preceding packet compatibilities, functoriality of the spherical and archimedean correspondences under central isogenies, and [AS06, Theorem 1.1]. For real groups the restriction of an L-packet along a central isogeny is contained in the packet with composed parameter, a standard part of the real Langlands correspondence. This statement does not require surjectivity on real points.
3. At **every** finite place, for supercuspidal C of arbitrary degree,

       gamma_LS(s,C x B_v,psi_v) = gamma_RS(s,C x T_v,psi_v).            (7)

   This is the first step of the proof of [AS, Proposition 6.1]. The exceptional set in the converse construction can be enlarged to include the specified place, since T is unique. One may use unitary C first and translate s. Also the positive exponents in the standard module of B_v are at most 1/2 - 1/65 by [AS, Proposition 6.6, Corollary 6.7] in rank four.

The point of (7) is that its left side is computed on a representation selected by the **local** pair. This would not follow just by taking an arbitrary cusp with the appropriate weak Satake family. In all applications below we use the same local split groups, pinnings, half-spin choice and trace character, independently of which number field realizes the local field.

## 4. Interpolation on the inducing Levi

We give the details needed at reducibility points. We use two versions of an inducing family over D.

* In the bounded problem choose a Levi of GL(2) times GSp(4) and a bounded discrete parameter there. Vary it by all unitary unramified characters z of the Levi. Every bounded pair is of this form, allowing the group itself as Levi.
* For a pair with unitary central characters such that the projections to SO(3) and SO(5) belong to Xu's class Phi^+_unit, take its real Langlands decomposition. This means that the projected standard representations have bounded part plus pairs of the form E nu^t and E^dual nu^(-t), with E bounded and 0<t<1/2, paired with the same bounded part in the positive and negative exponent. Here nu is the absolute value. Keep the bounded **tempered** Levi parameter, now possibly non-discrete. Allow unitary unramified deformations of the positive blocks and also the original positive real shift. This covers every pair used in §3 by [XL, Proposition 3.10 and Theorem 3.12] applied to U,V. The same assertion holds for the target W, since the two projected standard parameters are simply added.

In each version let Z be the complex torus of the deformations, using the full inducing torus in the first version. In the second we can keep the central similitudes fixed and use just the torus scaling the positive blocks. Finite covering tori may be used to write the characters as monomials. All the inductions below are normalized. Write x(z), y(z) for the parameters after inclusion in the two dual groups. For fixed C, both sides of (3) at the indicated points are specializations of rational functions of

    z, X = q^(-s),                                                       (8)

where q is the residue cardinality. The formulas specialize as elements of C(X) at **every** indicated point.

Here is a proof.

**The Levi transfer.** The source packet at a unitary z is induced, in the sense of taking all constituents, from the fixed Levi packet twisted by z. This follows from the GL correspondence and compatibility with tempered parabolic induction for GSp(4) (Gan–Takeda, Chan–Gan, see [GT, proof of Theorem 8.1.2]). The common-similitude restriction commutes with induction. Indeed the product of the two parabolics maps onto both multipliers, so the flag space is unchanged, and the root groups and modulus are unchanged. The positive version uses the Langlands realization, with irreducibility from [XL, Proposition 3.11 and Remark 4.7(4)] on projection. The GSp(4) packet here is the usual packet also in the positive case, by its construction by the Langlands classification.

The relevant identity is [XG, Remark 2.1, pp. 7–8 in the manuscript]

    Tran_j Ind_HM^H D_M = Ind_M^G Tran_jM D_M.                            (9)

The group HM is the common-similitude Levi of the source, M the corresponding theta-stable Levi of G. To see the choice of M, in the 3-space and 5-space mark the hyperbolic pairs for the two inducing Levis. Put their general linear blocks in a single list. Independent coordinates on these pairs, inverted on the opposite members and trivial on the residual spaces, give a torus with centralizer the required dual Levi in GSpin(8). One can equivalently take the centralizer of the connected image of the unramified twisting torus and include the central scalar. The remaining two spaces have odd dimensions, so a final plane remains for theta, even when the residual orthogonal group is SO(2). Conjugating to the usual flag gives a theta-stable parabolic. The datum on the Levi is the identity on the displayed general linear blocks up to the choice of coordinates and the same orthogonal-sum datum on the remaining part.

In (9) the transfer of the twisted inducing packet is the fixed transfer twisted by the image of z. Indeed the twisting characters are the central parameters of the dual Levis under (4). On each general linear block the twist is by the indicated determinant character, and on the residual similitude group the scalar twist is by the common multiplier. Equivalently these characters agree on matching elements by the norm on tori, so they pull through the character identity (2.11). This argument also works for a split residual torus. It uses one fixed Levi transfer and no choice of a labeling of simple parameters on G as z varies.

For the second version take the Levi centralizing the **actual** real shift. When equal positive exponents come from the two different spaces, combine their general linear blocks in M. The transfer to the combined block is ordinary normalized GL induction of the two tempered blocks, by the non-elliptic general linear endoscopic identity, or by (9) in stages. It is irreducible and tempered. Vary the unitary unramified character jointly on each combined block. Thus the bounded application of (9) and its positive application use exactly the same Levi. For the positive application use [XG, §2.2, (2.17) and the paragraph immediately following it] and [XL, Remark 4.7(4)]. The parameter on the isometry group is in Phi^+_unit and the real shift is in the indicated open chamber. In particular induction on G from each member of the positive inducing packet is irreducible. This is the only extension of (9) off the unitary locus needed here.

**Passage to the generic member.** On G, Whittaker heredity singles out the generic Levi member and the sole generic constituent of its induction, also when tempered induction splits. For a fixed datum there is exactly one, since the residual packet has the same uniqueness property as in §3 and general linear tempered packets are singletons. The corresponding assertion for the torus is immediate. Twisting the Levi member does not affect its Whittaker functional.

Pulling an induced representation back by h gives induction from the pulled-back Levi representation. In fact the image of J(D) acts transitively on the flag space of G(D) by the split Bruhat decomposition using root group representatives, and the two moduli agree. The preimage of the parabolic is the corresponding parabolic. Restriction on the Levi is semisimple as in §3. Only the Levi constituent generic for the transported datum contributes. It is fixed throughout, up to the pullback of the twist, since the unipotent groups map isomorphically. At unitary points the inductions are semisimple, so B(x(z),y(z)) embeds in this induction even at reducibility. At the positive point the induction on G was irreducible, so the pullback is semisimple again. More precisely each constituent of the pulled-back Levi induces irreducibly there. One way to see this is that the induced module from each is a standard module (the chamber is preserved under the central isogeny) with unique irreducible quotient and is semisimple as a direct summand of the restriction. This proves the assertion about its real Langlands vector as well.

**Rationality.** Langlands–Shahidi multiplicativity [HK, Theorem 3.4 and Example 3.5] now computes the left side on the fixed generic inducing data. A GL block A contributes the two factors for C against A and against its contragredient times the connected central character. There is the smaller standard factor from the residual group when present. A toral standard factor is just the product of the character factors. Each unramified twist translates the variable X by a Laurent monomial, by the unramified twist rule, with the same rule for a residual multiplier twist. Equivalently one can use Theorem 3.4 with the weights in the restriction of the standard representation of the dual group to the inducing Levi. Thus this is a product of fixed rational functions in X evaluated at nonzero monomial multiples of X, including the epsilon monomials. The right side has the very same rationality property by splitting the tensor representation into weight spaces of the twisting torus and using Artin multiplicativity. All denominators remain nonzero as polynomials in X on specialization. In particular we never take the limit of a local L-factor through a point of changing Jordan type.

We record one further consequence of the positive construction. The real Langlands vector on G projects to the two *combined* lists of exponents in U and V, and has unitary scalar character. Hence its vector on J is obtained by the third arrow of (4). Evaluation in the eight-dimensional standard representation gives exactly the multiset

    { a_i + b_j : 1 <= i <= 2, 1 <= j <= 4 },                            (10)

where the a_i and b_j are the tempered exponents in the two defining input representations, repeated by dimension. This computation needs only the real cocharacters of (4). In particular it is independent of a possible finite-order twist in a tempered packet. On J, the standard weights on a real dominant vector with unitary connected central character are the positive GL exponents, zeros and their negatives (with the usual signed last coordinate in type D, which merely exchanges two weights). This identifies their largest value with the largest absolute exponent used in the bound in §3.

## 5. A dense set of comparison pairs

Fix D and a bounded inducing family of §4. There is a totally real number field K with a place w such that K_w = D. Indeed approximate a primitive element's monic minimal polynomial over Q_p by a rational polynomial of the same degree, simultaneously close at infinity to one with distinct real roots, and use Krasner. We claim that a dense set of points of the compact unitary parameter torus can be realized as local pairs at w of global P,S as in §§2–3, P non-dihedral, with the following extra property. Before two independent unitary global twists the infinite parameters at **every** real place are tempered of weights

    P : ±3/2,                 S : ±15/2, ±5/2,                            (11)

and both similitudes have finite order, trivial at the real places. We write weights as exponents on the first complex coordinate of the restriction of the Weil parameter to C^times.

**First work on the derived groups.** Project the inducing data to the Levis of SL(2) and Sp(4), dually projecting to SO(3) and SO(5). Discrete bounded Levi parameters remain discrete bounded on projection. For instance a centralizing torus in the quotient lifts to elements commuting up to scalar, and the possible self-twists are finite by the determinant in the defining representation. Thus the connected centralizer modulo center cannot grow. Equivalently use restriction of discrete series modulo center. Fix one discrete-series member on each projected Levi, and vary by unitary unramified characters. Restriction of the two original unitary unramified character tori onto the projected ones is surjective and open, as is seen on the split central lattices up to finite index. Via the projection compatibility on Levi groups these are the projected inducing families. This compatibility is the usual restriction for GL(2) and [GT, Theorem 8.1.2] for GSp(4), with GL factors and the lower ranks on proper Levis.

In any small open cell of each projected unramified torus one can prescribe a member of the corresponding induced family at w in a globalization. Here are details of the density assertion. Take a smaller ball with measure-zero boundary in the regular locus, or the point for a zero-dimensional torus. Use the set of all irreducible constituents of unitary normalized induction in this cell. Its indicator is an allowed test function in [Shin, Definition 2.1]. Indeed the compactness condition on infinitesimal characters follows from the compact torus. By uniqueness of tempered cuspidal data up to associate discrete-series pairs, the function on any other discrete-series torus is zero unless associated. On an associated torus it is locally constant away from the finitely many translates of the boundary and the proper reducibility loci, which have measure zero. In dimension zero the test is automatically continuous on the orbit. The set has positive Plancherel measure by the Plancherel formula for discrete-series induction. This is the localized version of [Shin, Example 5.6]. In particular one can choose a representative in the original cell after passing through a Weyl quotient.

At another finite place u impose Steinberg on both derived groups. This is a discrete atom, with the same test-function property. Apply Shin's level-aspect Plancherel theorem [Shin, Theorem 4.4, as in Theorem 5.7] separately with the two sets of local conditions. For the tower one may increase level at a third place. Both groups have discrete series at infinity and the split-center condition is automatic on the derived groups. Use at every real place the regular highest weights 2 for SL(2), and (8,4) in the standard e-coordinates for Sp(4). By [Shin, Lemma 2.7 and Remark 5.2] one obtains cusps with cohomological discrete series at infinity. This only uses positive Plancherel sets, not the ability to prescribe an isolated point on a continuous family.

**Lift the center.** Each of these cusps lifts to the corresponding similitude group with a finite order central character. To check the choice, write C_K for the idele class group and C_K^0 for its connected component, the closure of the image of the positive infinite ideles. Then

    mu_2(A_K) / mu_2(K) --> C_K / C_K^0

is a closed embedding. In fact if an adelic sign is a limit of elements of K^times times positive infinite ideles, the finite parts of the approximants eventually come from global units. By Chevalley's congruence theorem for units their closure in the finite unit group is their full profinite completion. Its two-torsion is exactly the rational signs by the unit theorem. The real signature also extends continuously to that completion, so the adelic sign is diagonal. Compactness proves the assertion on topology. Extend the central character on the left to the profinite group on the right by character extension. Such a character has finite image and the prescribed real signs, here all +1 since the highest weights are trivial on the central involutions. Now apply [XL, Lemma 5.3] with this extension, or the automorphic restriction theorem of Hiraga–Saito with central character. Restriction and extension here preserve the cuspidal subspaces as in §3.

At infinity the two projected infinitesimal characters in dimensions three and five are

    3,0,-3                   and                  10,5,0,-5,-10.

Indeed one adds 1 and (2,1) to the respective highest weights. The two spin representations with finite scalar character yield (11), using the half sums (±10 ±5)/2 in dimension four. The lift to GL(2) is a cusp P and cannot be dihedral since at u it is a twist of Steinberg. For this last assertion, restriction of Steinberg contains Steinberg, and lifts of an irreducible restriction differ by characters of the quotient. A quadratic induction has zero local monodromy.

The lifted GSp(4) representation gives a symplectic GL(4) **cusp** S. Here one can use exactly the argument of [GT, proof of Theorem 8.1.2, discrete-series case]. The gaps of the degree-five infinitesimal character exclude any nontrivial Arthur SL(2), which would supply adjacent exponents. At u the principal Deligne SL(2) is irreducible in dimension five, forcing a single global cuspidal summand. Thus the degree-five parameter is simple. The corresponding GSp(4) parameter is of general type by [XG, §4.1], or by [GT, loc. cit.]. In particular it has (11) and the specified similitude. This argument applies whether the member chosen at w was generic or not.

**Return to the full torus.** At w we obtain the desired projected parameters, because tempered packet induction has the prescribed parameter and [GT, Theorem 8.1.2] identifies the restriction correspondence. Within any open subset of the original torus first take a product of small open subsets, then choose projected cells in their open images as above. Choose lifts in these open subsets. Two lifts of the same projected parameter differ up to conjugacy by a scalar character of D^times, necessarily unitary here. In detail lift a conjugating element in the dual quotient, take the pointwise ratio in the central kernel, and use that the Deligne SL(2) has no characters. Every such local unitary character extends to a global unitary character. Indeed D^times embeds as a closed subgroup of C_K by the w-coordinate, since the idele norm is proper on this subgroup, and Pontryagin character extension applies. Twisting the two global inputs therefore realizes the desired point. The construction proves density in the **original** compact torus, with (11) holding before the final twists. In particular it places no coprimality, tame inertia or square-class condition on the local inputs.

## 6. Recovering (1) at the comparison points

Before the final twists in §5 use §§2–3 over K. The output T need not be cuspidal. Its archimedean weights, obtained by addition in (11), are

    9, 6, 4, 1, -1, -4, -6, -9.                                         (12)

These are strictly distinct. Write T as the isobaric sum of T_i of degrees m_i. The two inputs are regular algebraic polarized cusps, and **each**

    T'_i = T_i |det|^((m_i-1)/2 - 2)

is a regular algebraic polarized cusp. Indeed shifting a subset of (12) this way gives the congruence class of the half sum of the positive roots for GL(m_i), and distinct entries in the same integer translate are regular with integral dominant highest weight after subtracting that half sum. The polarizing character is d times the norm to the power m_i-1-4. Its value at minus one is independent of the real place. We used the common essential self-duality in §3. No assertion of irreducibility of the associated Galois representations is required.

Choose a coefficient prime different from the residue characteristic of w and an identification of coefficient fields as usual. With the normalization of Barnet-Lamb–Gee–Geraghty–Taylor [BLGGT, Theorem 2.1.1(2)] we have

    direct sum_i r(T'_i)  =  r(P) tensor r(S).                            (13)

At almost all places this follows from (4) and the weak transfer. The norm shifts on the left are all -2 after adding (1-m_i)/2, exactly (-1/2)+(-3/2) on the right. Chebotarev and Brauer–Nesbitt give (13). The tensor on the right is semisimple since the joint Zariski closure on the direct sum is reductive in characteristic zero (its unipotent radical acts trivially on every irreducible summand of this faithful representation). Apply local-global compatibility with monodromy in the cited theorem to both sides at w. Frobenius semisimplification of Weil–Deligne representations commutes with direct sums and tensors by Jordan decomposition, and the monodromy on a tensor is the sum on the two factors. Removing the common shift gives (1) at w.

Now make the two final Hecke twists. The weak transfer for the twisted pair is T twisted by the product by isobaric strong multiplicity one, so (1) at w is preserved. This order is important since the final characters need not be algebraic. By (7) applied **to the final pair** and the compatibility of GL Rankin–Selberg gamma factors with the local correspondence, (3) holds at the chosen point of the inducing family.

## 7. End of the argument

Fix C. The dense set obtained in §5 is Zariski dense in the complex unramified torus. Indeed Laurent polynomials on a compact unitary torus are finite Fourier sums. By §4 the equality just proved is therefore a rational identity in (8), first for each discrete inducing datum. The specialization statement of §4 proves (3) at **every** bounded pair. Next apply the second version of §4. The equality holds on its entire unitary torus by the result already proved for bounded pairs, even if its fixed Levi parameter was not discrete. Hence it holds at its positive point. This proves the local identity.

Return to F, P, S with P non-dihedral. At a finite v, put Y = rec(P_v) tensor rec(S_v). By (10) and the estimate on B_v in §3, all real exponents of Y in bounded blocks lie in

    [ -1/2 + 1/65, 1/2 - 1/65 ].

In particular (2) holds. The GL representation with parameter Y is generic. For detail, split the bounded blocks into irreducible Weil representations times irreducible Deligne SL(2)'s. The corresponding essentially square-integrable segments have real centers in an interval of length less than one. Two linked segments on one cuspidal line with lengths differing by an even integer would need distinct centers at integral distance at least one. For lengths differing by an odd integer, centers at distance one half give containment, and a linked pair again requires distance at least one. Thus no pair is linked. Zelevinsky's irreducibility criterion now gives the generic full induction.

The representation T_v is generic by unitary isobaricity. Its central character is that of Y, since globally this is true almost everywhere and both characters come from Hecke characters (explicitly d^4). Equations (7) and (3) give equality of the Rankin–Selberg gamma factors against every supercuspidal twist, hence against every generic twist by multiplicativity. The local converse theorem for generic GL(8) (already the classical all-twists version suffices) identifies the two representations. This gives (1) with the full Deligne SL(2). Using a converse theorem without checking genericity of the proposed parameter here would leave a gap. At infinity the equality holds by §3, and then (2) follows from the Luo–Rudnick–Sarnak bound on the GL constituents, since the largest exponent in the tensor is the sum of the two largest exponents.

Finally if P is dihedral, write it as quadratic induction of a unitary character chi from E/F. Take

    T = AI_(E/F)(chi tensor BC_(E/F)(S)),

using the unitary isobaric extensions of cyclic base change and automorphic induction. These are compatible with restriction and induction of local parameters at all places by cyclic base change and local automorphic induction (Arthur–Clozel, Henniart–Herb, Henniart). The tensor identity for induction proves (1), also when the base change splits. Here a is zero and the all-places GL(4) exponent bound of Blomer–Brumley gives (2). Uniqueness in all cases follows from isobaric strong multiplicity one. This finishes the proof of Theorem A.

## 8. References and dependency checks

The application of the stabilized trace formula here uses the current literature. The twisted weighted fundamental lemma qualification in [CG, p. 5] is important historically. See Halleck-Dubé, [*The weighted fundamental lemma for non-split groups*](https://arxiv.org/abs/2611.26750), Theorems 16.6, 17.9 and §1.14, for the theorem and its transfer to characteristic zero and the twisted setting. Sufficiently large residue characteristic suffices there since the finitely many exceptions are included in the set of allowable test-function places. See also [Ta, p. 3]. No assertion of a weighted fundamental lemma at the chosen comparison place is used. The local packet theorems, induction and Plancherel density invoked at that place are characteristic-zero statements.

* [CG] Chenevier and Gan, [*Triality and functoriality*](https://arxiv.org/abs/2510.21169v2). The tensor product is their §6.2.
* [GT] Gee and Taïbi, [*Arthur's multiplicity formula for GSp4 and restriction to Sp4*](https://arxiv.org/abs/1807.03988). For the local and global generic transfer in rank two see also Gan and Takeda, *The local Langlands conjecture for GSp(4)*, Theorem 12.1 and the main local theorem. The global descent used in §3 is Ginzburg, Rallis and Soudry, *The descent map from automorphic representations of GL(n) to classical groups*, World Scientific, 2011, orthogonal descent.
* [XL] Xu, [*L-packets of quasisplit GSp(2n) and GO(2n)*](https://arxiv.org/abs/1503.04897v4). [XG] Xu, [*Global L-packets of quasisplit GSp(2n) and GO(2n)*](https://preprint.press.jhu.edu/ajm/sites/default/files/AJM-bin-xu-FINAL.pdf), American Journal of Mathematics 147 (2025), 401–464. We use the displayed local character identity and its compatibility with induction, not an identification of the choices on simple parameters in [XG, Theorem 8.12] with any independent normalization.
* [AS06] Asgari and Shahidi, [*Generic transfer for general spin groups*](https://arxiv.org/abs/math/0411035). [AS] Asgari and Shahidi, [*Functoriality for general spin groups*](https://arxiv.org/abs/1101.3467v1), numbering of this version. [HK] Heiermann and Kim, [*On the generic local Langlands correspondence for GSpin groups*](https://arxiv.org/abs/1312.6482v2), §3. In §4 we only use ordinary Langlands–Shahidi multiplicativity and unramified twists. In particular we never deduce compatibility of local correspondences under h at finite places from a putative uniqueness theorem for GSpin parameters.
* [Shin] Shin, [*Automorphic Plancherel density theorem*](https://math.berkeley.edu/~swshin/Plancherel.pdf), Israel Journal of Mathematics 192 (2012). For the density principle used there see also Takanashi, [*A note on the Sauvageot density principle*](https://doi.org/10.1007/s00229-025-01650-x) (2025). The congruence theorem used in §5 is Chevalley, *Deux théorèmes d'arithmétique*, J. Math. Soc. Japan 3 (1951), Théorème 1.
* [BLGGT] Barnet-Lamb, Gee, Geraghty and Taylor, [*Potential automorphy and change of weight*](https://arxiv.org/abs/1010.2561), §2.1. We use the polarized theorem over a totally real field, with coefficient prime away from the local place in question.
* [Ta] Takanashi, [*Twisted endoscopy for triality and adjoint lifting from GL3*](https://arxiv.org/abs/2612.41393v1), especially §5.4 and Lemmas 8.1 and 18.6. The discrete-series globalization there for PGSO(8) and the globalization in [GT, §8] are closely related precedents. Here one varies both inducing families on the source, including their central twists, and compares an entire local standard gamma factor after the half-spin pullback. The comparison only uses Galois representations of general linear groups.
