# Actual fifth symmetric powers over prescribed CM fields from a tangent on the Klein quartic

Paper proof. The aim is a cuspidal GL(6) lift over the specified field itself, including non-conjugate-self-dual examples over every imaginary quadratic field. The construction uses published arithmetic geometry and automorphy lifting. It does not use a conjectural generalization at the cyclotomic boundary.

## 1. The result

Put C_7^+ = Q(zeta_7 + zeta_7^(-1)), the real cubic field of conductor seven. Say that a number field satisfies (H) if its normal closure over Q does not contain C_7^+. This holds for every imaginary quadratic field, every quartic CM field (the normal group embeds in C_2 wr S_2), and any field unramified at seven.

**Theorem.** Fix any imaginary CM field F satisfying (H), with maximal totally real field K. There exist an element t of F with t^c=-t, t nonzero, and a nonempty congruence class b_0 + m in the integers of K, m a nonzero ideal, with the following properties for every b in the class. Put

    U = -16807 b^3 - 63798 b^2 t^3 + 168108 b t^6 + 37048 t^9,
    V = 823543 b^5 + 33647614 b^4 t^3 - 6473096 b^3 t^6
          -122088400 b^2 t^9 - 261479248 b t^12 + 489993056 t^15,
    D_b :  Y^2 = X^3 + 12 t U X - 4 V.                                      (1)

1. The [F:Q] conjugates of D_b are pairwise geometrically non-isogenous. Each curve is non-CM. One can select infinitely many b so that even conjugates from different selected b are pairwise geometrically non-isogenous.
2. Over **F itself**, the curve gives a weight-zero regular algebraic cuspidal representation pi_b of GL(2), and the fifth symmetric power of pi_b exists cuspidally on GL(6). At every place, including the ramified ones, the unitary local parameter of the lift is the fifth symmetric power of the unitary local parameter of pi_b. Both systems stay irreducible over finite extensions. In particular the inputs are nonmonomial, are not essentially conjugate self-dual, and do not come projectively from a smaller field, even geometrically.
3. The same local and global automorphy assertions hold simultaneously over every finite CM extension M of F satisfying (H), and thereafter up any tower of finite solvable Galois CM extensions. No further restriction on ramification, including at seven, is made. The assertion about distinct conjugates in (1) refers to the original field F.

For one explicit example one may take F=Q(i), t=i, b=3, giving

    Y^2 = X^3 + (-7334760 - 11497356 i) X + 1638172812 + 17256981560 i.        (2)

See §7. This family does not claim the lift of every Bianchi cusp or every elliptic curve over F. Its parameter b varies in the original real field. No non-solvable or degree-growing enlargement of the given field occurs in the conclusion.

## 2. A small-prime lifting criterion

We first give a criterion independent of (1). Suppose A/K is an elliptic curve such that for p=3 and 7 the image on A[p] over K contains SL(2,F_p), and A has good ordinary reduction at every place above 7. Suppose D/F has D[7] isomorphic to A[7] over F and has potentially good ordinary reduction at each place above 7. Assume D is non-CM. We prove assertion 2 over every M as in assertion 3.

We use the following inputs. References are to the indicated versions to fix the hypotheses.

* [Boxer–Calegari–Gee–Newton–Thorne, arXiv:2309.15880v3](https://arxiv.org/pdf/2309.15880v3), §3.1.1, Theorem 3.2.1 and Remark 3.2.2, abbreviated BCGNT. This is the weight-zero crystalline theorem over ramified bases with p>n and **adequate** image. We use n=2,6 with p=7. Its decomposed generic condition is that of [Allen et al., arXiv:1812.09999v2](https://arxiv.org/pdf/1812.09999v2), Definition 4.3.1 (ACC), pp. 76–77, which tests alpha_i/alpha_j != q for i!=j. The extra prohibition on equal roots in the *first* preprint of ACC is absent in the version used by BCGNT. We do not need to apply the ordinary lifting theorem of an earlier paper with ambiguous version conventions.
* For local deformation components and soluble field selection use [Barnet-Lamb–Gee–Geraghty–Taylor, arXiv:1010.2561v4](https://arxiv.org/pdf/1010.2561v4), §1.4, especially p. 26 on the geometrically irreducible ordinary crystalline component of a trivial residual representation, and Lemma A.2.1 (BLGGT). For solvable base change and descent we use ACC Proposition 6.5.13. For the small-image definition use Miagkov–Thorne, [Automorphy lifting with adequate image](https://doi.org/10.1017/fms.2023.3), Definition 1.1.
* The starting forms use Freitas–Le Hung–Siksek, [arXiv:1310.7088](https://arxiv.org/pdf/1310.7088), Theorem 3, and Newton–Thorne, [arXiv:2212.03595v2](https://arxiv.org/pdf/2212.03595v2), Theorem 6.5(1). The latter is the totally real symmetric power result. No symmetric power lifting for the desired nonpolarized input is assumed.

Write C for the compositum of all CM fields. It contains all roots of unity. Complex conjugation acts centrally on C, as is seen on every conjugate CM subfield. In particular the normal closure of each CM field lies in C. The image of G_C on A[p] is exactly SL(2,F_p), for both primes. Indeed any fixed complex conjugation c belongs to G_K and acts by diag(1,-1) in a suitable basis. For g in G_K, the commutator of c and g acts trivially on C. Its images as g ranges over preimages of upper and lower elementary unipotents give all such unipotents, since 2 is invertible. These generate SL(2); the determinant over C is trivial. This argument works for every conjugate of A. The hypothesis at seven ensures A is non-CM: a CM curve has image in a solvable group over characteristic zero, hence solvable image on torsion, whereas SL(2,F_7) is perfect and nontrivial.

Let M/F be a finite CM field satisfying (H). Choose a totally real finite soluble Galois extension L/Q as follows. At 7 prescribe one finite Galois extension of Q_7 containing the local fields for all embeddings of M, the fields trivializing A[7] and D[7] there, and fields of good ordinary reduction for D at all those embeddings. At the real place prescribe R. Take L disjoint from the compositum of the normal closure of M and Q(zeta_7). This is BLGGT Lemma A.2.1. Put T=ML. It is CM and T/M is soluble Galois. The normal closure N of T still satisfies (H) by disjointness and the Galois property of L.

We verify the residual conditions of BCGNT for the two dual Tate modules raised to powers m=1 and m=5 over T. Over G_{T(zeta_7)} the common residual two-dimensional representation has image SL(2,F_7) by the preceding commutator argument and the determinant. Absolute irreducibility and adequacy after taking the powers are proved in §3. The simultaneous decomposed generic prime and scalar outside the cyclotomic kernel are given in §4.

The curve A is modular over the maximal totally real subfield of T by Freitas–Le Hung–Siksek, since A[3] stays absolutely irreducible over the compositum of that real field and Q(zeta_3). Its form is non-CM. Its symmetric powers over the real field are cuspidal by Newton–Thorne. Quadratic base change to T stays cuspidal, since the symmetric powers of the dual Tate module stay absolutely irreducible on every open subgroup by Serre's open image theorem. The representation attached to the base change coincides with the geometric one by Frobenius comparison and Chebotarev. At places above 7 the comparison forms are unramified. This follows from good reduction of A and the local assertion of Newton–Thorne followed by local base change.

At each place of T above 7 both elliptic curves have good ordinary reduction. The representations on dual Tate modules are crystalline with labelled weights 0,1 and flags with an unramified subcharacter and an unramified character times inverse cyclotomic as quotient. Their symmetric powers thus have the same ordered ordinary weights 0,...,m at every embedding. Both are lifts of a locally **trivial** residual representation. They lie on the same irreducible component of the crystalline lifting ring over the actual local field of T by the ordinary component result of BLGGT §1.4 recalled above. In particular we only use the connection criterion on this field of good reduction and trivial residual action. This verifies BCGNT (5c). The global representations are unramified almost everywhere and have the required residual identification by D[7]=A[7]. The inequality 7>m+1 holds even for m=5. Apply BCGNT Theorem 3.2.1 to D, then descend the two resulting automorphies to M by ACC Proposition 6.5.13(2), using absolute irreducibility on restriction again. The same proposition, part (1), gives the subsequent soluble ascents.

For clarity, the passage to all local parameters proceeds as follows. Outside finitely many places the arithmetic Frobenius polynomials agree with those of the elliptic system and its symmetric power. The unitary central character is therefore trivial. For any fixed finite place choose a coefficient prime different from its residue characteristic. The attached Galois representation at this prime agrees with the geometric one by rationality of good polynomials, Chebotarev and semisimplicity. Varma, [arXiv:1411.2520v1](https://arxiv.org/pdf/1411.2520v1), Theorem (1ss), identifies the semisimple Weil representation, after the common normalization. The expected unitary parameter is tempered by the elliptic good-potentially-good or special cases and the Weil bounds, and the same holds after taking its symmetric power on Weil times SL(2). It therefore gives a generic local representation. The actual component is also generic by cuspidality. A fixed semisimple Weil representation fixes the supercuspidal support, and induction from that support has a unique generic constituent by Rodier and Bernstein–Zelevinsky. This recovers the monodromy. At complex places purity and regular algebraicity of weight zero with trivial unitary central character give the characters (z/|z|)^(m-2j), j=0,...,m. This proves the claimed all-place functoriality.

## 3. Why the six-dimensional representation is adequate

Let k be an algebraic closure of F_7, G=SL(2,F_7), W=Sym^5(k^2). The dual standard representation on G gives the same module. Both the standard and degree-five modules are absolutely irreducible. For instance one may interpolate the coefficients of the two elementary unipotent actions, whose degrees are <7. The two first derivatives give the usual raising and lowering operators. Their bracket has the distinct weights 5,3,1,-1,-3,-5 modulo 7 on W, and the neighboring operators have nonzero coefficients between successive lines. For dimension two adequacy follows from the large-characteristic criterion of Guralnick–Herzig–Taylor–Thorne, Theorem A.9 (7>2(2+1)).

Here is a direct proof in dimension six. The representation is faithful since a nontrivial unipotent acts nontrivially, the center acts faithfully, and a normal subgroup projecting onto the simple projective quotient would equal G by perfectness. The group is perfect, so H^1(G,k)=0. Scalar centralizers and 7 not dividing 6 give H^0(G,ad^0 W)=0.

On the Sylow group P of order 7, W is one Jordan block of length six. Indeed the fifth iterated difference of the fifth power under translation by 1 gives 5!, nonzero. Thus W and its dual restrict to the augmentation ideal J of k[P]. Tensor the exact sequence 0 -> J -> k[P] -> k -> 0 by W^*. The middle term is free of rank six for the diagonal action. The quotient is J, whose minimal free cover has kernel k. It follows by Schanuel's lemma and Krull–Schmidt that End(W) restricted to P is k plus five copies of k[P]. Since scalars split off by trace, ad^0 W is free on P. Hence H^1(G,ad^0 W)=0 by restriction and corestriction.

We show that the matrices of the semisimple elements span End(W). Suppose a linear functional on End(W) vanishes there. Its value f(g) on Sym^5(g) is given by a homogeneous polynomial of degree five in the matrix entries. In particular f(-g)=-f(g). It vanishes except possibly on noncentral elements of trace 2 or -2.

Take two noncentral unipotents U,U' with tr(U^(-1)U')=-2. The line

    g(s)=U (I+s(U^(-1)(-U')-I)),               s in F_7,

lies in G since the increment inside is square-zero. Its trace is 2-4s, running through F_7. Express f on this line as a polynomial of degree at most five in the trace z. Its five roots away from z=2,-2 force it to be a multiple of the odd polynomial

    product_{a in F_7, a != 2,-2} (z-a).

Consequently f(U)=f(U'). All noncentral trace-two unipotents are connected by these comparisons. Indeed write them as I plus or minus v v^t J_0, for v a nonzero column and J_0 the standard alternating 2-by-2 matrix. The square classes are represented by 1,-1. For opposite signs the trace in the comparison is 2-det(v,w)^2. Given independent v,v' on the plus side, choose w with det(v,w)=det(v',w)=2. Proportional columns may be linked via an independent one, and every minus vertex has a neighbor.

Thus f is a class function on G, using the oddness also at trace -2. Absolute irreducibility implies that the span of the matrices of *all* group elements is the full matrix algebra. Hence the original linear functional is invariant by conjugation and is a scalar multiple of trace by Schur's lemma and the trace pairing. But at a semisimple element of trace 3 the trace on W is 3^5-4·3^3+3·3 = 144, nonzero modulo 7. This proves the spanning assertion. Each semisimple matrix is a linear combination of its spectral projectors, so the required projector pairing with every nonzero submodule of ad^0 W follows. The proof works over any sufficiently large finite coefficient field by scalar extension. This verifies all four adequacy conditions. In particular we never assert that the cyclotomic residual image contains an element with six distinct eigenvalues.

## 4. A single rational prime good at all embeddings

Let N be the normal closure of T as above. On G_N consider simultaneously the mod-7 representations on the torsion of all conjugates of A, with common determinant the cyclotomic character. Each projection contains SL(2,F_7) by the commutator argument of §2. As C_7^+ is absent from N, the determinant image contains an element d of order three, hence a nonidentity square. Choose g in G_N with that determinant.

Write S=PSL(2,F_7). The projective joint image of the commutator subgroup is a subdirect product in S^r, where r counts the conjugates. Such a subgroup is a product of twisted diagonal copies of S. This follows by induction from Goursat's lemma, since a simple quotient of a product of copies of S comes from a single factor. Its normalizer **inside S^r** is the subgroup itself: on each diagonal block the conjugating coordinates must agree under the specified automorphisms since S has trivial center. The projective tuple of g lies in S^r since d is a square, and normalizes this subgroup. After multiplying g by an element of the commutator subgroup, all its matrices are therefore scalar and its determinant is still d.

Apply Chebotarev in the compositum of N, the conjugate torsion fields and Q(zeta_7). The resulting rational prime l splits completely in T, with l=d modulo 7 in the arithmetic Frobenius convention. At *every* place of T above l all the eigenvalue ratios on both dual symmetric powers equal 1, different from l modulo 7. This is decomposed genericity. The element just constructed is also the required scalar outside the cyclotomic kernel. The two tests are compatible precisely because the decomposed generic prime here is not 1 modulo 7.

**Sharp limitation of this test.** If the normal closure contains C_7^+, any rational prime l splitting completely has l=1 or -1 modulo 7. For a binary mod-7 matrix of determinant 1 the ratio of the two eigenvalues has order dividing 3 or 4, using the split and nonsplit tori (a repeated eigenvalue has ratio 1). Its fifth power representation has repeated roots, failing the test for l=1. For determinant -1 the ratio has even order dividing 6 or 8. Indeed a repeated eigenvalue is impossible, and in the nonsplit torus the image of F_49^* in the norm-one group by alpha -> alpha/alpha^7 has order eight, with odd generator exponent for nonsquare norm. In the split torus the ratio is a nonsquare. Some positive power of exponent at most four of the ratio is then -1, also failing the test. Dualization gives the same obstruction. Thus the use of (H) is an exact boundary for this decomposed-generic argument with elliptic determinant, not a prediction of nonautomorphy.

## 5. The tangent construction and its normalization

Write a=-3t^2 and A=A_b over K for Y^2=X^3+aX+b. We exclude zero t,b and b^2=4t^6. Use [T. Fisher, *On families of n-congruent elliptic curves*](https://www.dpmms.cam.ac.uk/~taf1000/papers/highercongr.pdf), Theorem 1.2, §§3.1, 6.4, Theorem 6.8 and pp. 42–43. The direct 7-congruence curve is the quartic f=0 with

    f = a x^4 + 7b x^3 z + 3x^2 y^2 - 3a^2 x^2 z^2 - 6b xyz^2
            - 5ab xz^3 + 2y^3 z + 3a y^2 z^2 + 2a^2 yz^3 - 4b^2 z^4.

The tangent at P_0=(0:1:0) is z=0. It cuts out P_0 twice and the pair (1:±t:0). This is the source of the **prescribed** quadratic extension rather than an auxiliary point field. A subtlety is that the first denominator in the universal family vanishes on the entire tangent. We compute the second denominator, keeping track of the actual quadratic twist.

Put J=a x^2+3b xz+3y^2+2a yz and write f=x^2 J+zR. Fisher gives d_11=-2Jz and d_12=2Jx, with d_11 d_22=d_12^2 on the quartic. Thus d_22=2R there (first on a dense open, then everywhere). We have d_22(P_0)=4 and d_22(P)=8(b+2t^3) at P=(1:t:0). Write B for the Hessian matrix of f, H=-det(B)/54, c4 the determinant of B bordered by the column and row of first derivatives of H with last diagonal entry zero, divided by 9, and c6=det(grad f,grad H,grad c4)/14. Substitution gives

    at P_0:     H=4,   c4=2304 t^2,   c6=-55296 b,
    at P:       H=-(226t^3-49b)(b+2t^3),
                c4=-144 t (b+2t^3)^2 U,   c6=432 (b+2t^3)^3 V.

Here U,V are exactly those of (1). An independent polynomial verification is included in KleinCheck.py, which also checks 64 split prime congruences for (2). Fisher's equation (32) has coefficients

    -27 c4 / d_22^2,           -54 c6 / d_22^3.

At P_0 those are 6^4 a and 6^6 b, hence this point gives A. At P multiply the two coefficients by (2/3)^4 and (2/3)^6, respectively, to obtain (1). This proves D_b[7] is isomorphic to A_b[7] over F, with no unidentified twist. The two points avoid the flex locus H=0 under our conditions, as t^3 is purely imaginary and b is real. The useful identities are

    V^2+16t^3 U^3 = (226t^3-49b)^7 (2t^3-b)(b+2t^3)^2,
    j(D_b) = 27648 t^3 U^3 / ((226t^3-49b)^7 (2t^3-b)(b+2t^3)^2).           (3)

The nonzero denominator and the first identity give nonsingularity.

## 6. All local choices and geometric independence

Choose t integral with v_7(t)>=2 at all places above seven, normalizing v_7(7)=1. Require b a unit there. Then A has good ordinary reduction (nonzero discriminant modulo 7 and Hasse invariant 3b). For D, v_7(U)=5, v_7(226t^3-49b)=2, and (3) shows that v_7(j(D))=3v_7(t)+1>0. It has potentially good reduction, ordinary because j=0 in characteristic 7 is ordinary, as is seen from the same Hasse invariant calculation. These choices work without any splitting or absolute ramification condition at 7.

Here is a convenient method to impose both residual image conditions on A. Let A_* over Q have equation Y^2=X^3-X+1. It has multiplicative reduction at 23 of discriminant valuation one (discriminant -368) and trace -2 at 5. The latter gives Frobenius discriminant -16, nonsquare modulo 3 and 7. At both primes p=3,7 the residual image is irreducible and contains a transvection from inertia at 23, by Tate uniformization. Conjugate the fixed line to a different line and take powers of the transvections to get the two elementary unipotent groups, hence SL(2,F_p). The argument of §2 now shows that over C its image is SL(2,F_p).

For each p=3,7 take a fresh rational prime r_p>7 split in the normal closure of F and in Q(sqrt(3)), with Frobenius of A_* modulo p having determinant one and trace zero. This is possible by Chebotarev, using the image over C. Avoid all bad primes of A_*. At a chosen place of K over r_p impose t^2=1/3 and b=1 in the residue field. This gives A the reduction of A_* there. Its mod-p Frobenius discriminant -4 is a nonsquare. At a different split prime l>7 impose t=1 modulo l^2 on one chosen side over a place of K, and b=2+l modulo l^2 there. Then the discriminant -432(b^2-4t^6) of A has valuation one, with c4 a unit. This gives the required transvection for each p. We have thus proved both large-image hypotheses of §2.

Use one more large rational prime r splitting completely in the normal closure of F. At a selected prime of F above r impose t=1 modulo r^2 and at the prime of K below it take b=226/49+r modulo r^2. At all other primes of K above r avoid zeros of the denominator of (3) on both sides. This is possible for large r. At the selected prime the first denominator factor has valuation one and the others are units. The numerator is a unit for all large r since

    U(1,226/49) = -107495424/49

in the notation U(t,b). At the conjugate prime t=-1 modulo r^2 and the denominator is a unit. Therefore j(D) has valuation -7 at exactly one prime above r and is integral at every other such prime. This also excludes complex multiplication.

All prescriptions on t are compatible: write t=t_* s for one nonzero anti-invariant t_* and s in K. At any split prime one may prescribe the component on a chosen side arbitrarily, and the other is its negative. Multiply t_* by a denominator-clearing integer first and avoid its prime divisors and the primes dividing its norm when choosing the auxiliary split primes. The conditions follow by the Chinese remainder theorem in K, also taking s divisible by 49. Now fix t. The conditions on b are a single nonempty congruence class in the integers of K.

Fix an extension of the r-adic valuation to Qbar. As sigma ranges over embeddings F -> Qbar, the places sigma induces above r run once through the primes above r. Thus exactly one conjugate has nonintegral j for this valuation. By transporting the valuation, any two distinct conjugates are distinguished. Potential good reduction is invariant under geometric isogeny by the inertia criterion. This proves pairwise geometric non-isogeny. To select an infinite sequence with the same distinction between different b, add at each stage one new split rational prime at which all preceding curves and their conjugates have integral j. Avoid t and the finitely many exceptional primes of the formula, and impose b=(226/49)t^3+r' modulo (r')^2 on the chosen side at this new prime r'. The same computation applies, as U(t,(226/49)t^3)=(-107495424/49)t^9. This extra condition leaves the original congruence class available for the induction.

Finally, if two of the geometric systems became projectively equivalent over a finite extension, even after taking fifth powers, their projective two-dimensional systems would become equivalent there. Indeed their projective Zariski closures are copies of PGL(2) by open image, and Sym^5 is faithful projectively. Any resulting automorphism of PGL(2) is inner. The linear systems then differ by a character of order at most two since their determinants agree. Faltings' theorem after a further quadratic extension contradicts geometric non-isogeny. This excludes projective descent to a proper subfield by comparing two embeddings over that subfield. It also excludes essential conjugate self-duality, since duality is trivial projectively on the binary system and its symmetric powers. The monodromy and irreducibility assertions follow from open image. This completes the proof.

## 7. An example over the Gaussian field

In (2), A has equation Y^2=X^3+3X+3. It has multiplicative reduction of discriminant valuation one at 13 and trace 4 at 29. Thus the Frobenius discriminant is -100, nonsquare modulo both 3 and 7. The same transvection argument applies. At 7 both curves have good ordinary reduction. Indeed the two factors b±2t^3 and 226t^3-49b are units, and V=5b t^12 modulo 7 is a unit, giving nonzero Hasse invariant. In (3) the norm of 226t^3-49b is 5·14537. At the prime above 5 where i=3 in the residue field the denominator has valuation seven and the numerator is a unit, whereas at i=2 the denominator is a unit. All hypotheses are therefore explicit. For fixed t=i, congruences on b modulo 7, 13^2, 29 and 5^2 preserving these checks already give infinitely many inputs.

## 8. Comparison

The totally real theorem of Newton–Thorne and its essentially conjugate-self-dual CM case do not supply the last transfer for D_b. The auxiliary A_b is in their scope after the real modularity step. BCGNT gives the weight-zero lifting tool, while their potential automorphy arguments allow enlargement of the original field. Fisher supplies the plane quartic and universal family. Our use of its tangent, the explicit check at the small residual prime and the simultaneous Frobenius and field choices give actual fifth powers of non-conjugate-self-dual systems over the preassigned base. The argument is independent of the proposed cyclotomic extension of ordinary patching in a separate notebook. It does not cover arbitrary GL(2) inputs with no residual congruence, general Maass forms, or all overfields in the obstructed cyclotomic case.
