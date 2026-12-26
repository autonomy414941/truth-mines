# Moving inertia and automorphy lifting without a decomposed generic prime

Paper proof for independent checking. The two supporting notes used below are *A level-independent annihilator at a split non-banal prime* (IntegralVanishing.md, denoted IV) and *RamificationArcs.md* (denoted RA). The equivariant topological input is §B of *OrdinaryTorsion.md* (denoted O, proof included in CentralPerfectness.md). We spell out changes to the published or posted arguments. In particular, we will **never** apply a torsion local-global compatibility theorem at p assuming a decomposed generic prime for the representation being lifted.

## 1. Statement

**Theorem.** Let F be CM or totally real, let n>=2 and let p>n be prime. Use the convention HT(epsilon)=-1 for the p-adic cyclotomic character. Suppose

* r is a continuous almost everywhere unramified n-dimensional p-adic representation of G_F, crystalline of weight zero at all places above p (labelled weights 0 through n-1).
* The semisimplified reduction bar r is absolutely irreducible and its image on G_{F(zeta_p)} is adequate.
* There is a regular algebraic cuspidal representation pi on GL(n)/F of weight zero such that for a fixed identification of algebraically closed coefficient fields bar r_iota(pi) is isomorphic to bar r. At each v above p, pi_v is unramified and r_iota(pi)_v and r_v connect, in the crystalline sense of [W, Remark 3.2.2].

Then r is r_iota(Pi) for a regular algebraic cusp Pi of weight zero. One can take Pi unramified at all v above p and wherever both r and pi are unramified.

This is [W, Theorem 3.2.1] with the decomposed generic clause of (3) and all of (4) removed. There is no polarization condition. In particular the field may contain zeta_p and the restriction to the normal closure may fail to have **any** element with distinct eigenvalues. We will also record a fixed-component version for general regular weights. Our argument does not give lifting for arbitrary reducible residual representations.

### References and division of labor

* [W] Boxer–Calegari–Gee–Newton–Thorne, [arXiv:2309.15880v3](https://arxiv.org/pdf/2309.15880v3), §§2.5, 3.2, for the component geometry at weight zero and the two tame types.
* [C] Caraiani–Newton, [arXiv:2301.10509v4](https://arxiv.org/pdf/2301.10509v4), §5.4, for patching with a characteristic-zero test point.
* [ACC] Allen et al., [arXiv:1812.09999v2](https://arxiv.org/pdf/1812.09999v2), §§2–3, 6, for cohomology, Galois actions away from p, patching and descent.
* [M] Miagkov–Thorne, [arXiv:2203.04520v2](https://arxiv.org/pdf/2203.04520v2), §§6–8, for adequate image Taylor–Wiles primes. We use a **single** moving eigenspace at each prime, possibly of dimension >1.
* [A] A'Campo–Hevesi–Thorne–Whitmore, [arXiv:2607.11763v1](https://arxiv.org/pdf/2607.11763v1), §§2–3, 5.
* [H] Hevesi–McDonald, [arXiv:2612.01671v1](https://arxiv.org/pdf/2612.01671v1), §§2–3, for partially completed cohomology and the auxiliary cuspidal block. We use the boundary construction and the determinant comparison, strengthening the bounds integrally at varying tame levels.

We use the published version [M], Forum Math. Sigma 11 (2023), [doi:10.1017/fms.2023.3](https://doi.org/10.1017/fms.2023.3) for §3. Further citations are [CG18] F. Calegari and D. Geraghty, *Modularity lifting beyond the Taylor–Wiles method*, Invent. Math. 211 (2018), 297–433, [KT17] C. Khare and J. A. Thorne, *Potential automorphy and the Leopoldt conjecture*, Amer. J. Math. 139 (2017), 1205–1273, [NT16] J. Newton and J. A. Thorne, *Torsion Galois representations over CM fields and Hecke algebras in the derived category*, Forum Math. Sigma 4 (2016), e21, and [Kis08] M. Kisin, *Potentially semi-stable deformation rings*, J. Amer. Math. Soc. 21 (2008), 513–546. O, §§D1, D2 and G are supplied with this paper in OrdinaryTorsion.md. We only use its elementary level, cochain and field arguments. None of its automorphy lifting conclusions are assumed.

Here is the main difficulty. Integral polynomial relations in Frobenius need not give **any** information by specializing the Frobenius to the residual representation. Working on a generic component of a global deformation ring also does not give independent control over the conjugate Frobenii. We apply the relations first at all finite patching levels. They concern a fixed list of equations at p with a multiplier depending on the entire tuple of conjugate Frobenii. In the ultraproduct the elements used to test the multiplier can vary. On components of the required dimension, inertia at the moving Taylor–Wiles primes generates Zariski dense groups, independently in every coordinate of this tuple. This uses both the **number** of prime variables and the span of their residual projectors. It works even in characteristic p.

This gives the crystalline condition on the large horizontal components. There is a second problem at vertical components. Bounded torsion crystalline representations of unbounded ambient rank could a priori give a larger special fiber. We use a ramification cut and the reduced Emerton–Gee stack to bound its dimension (RA, §5). Only then can we compare the two Euler characteristics. The order of these steps matters.

## 2. Preparation and notation

Use soluble preparation as in [W, proof of Theorem 3.2.1] and [ACC, §6.5.12]. Start by adjoining zeta_p, including in the totally real case. The image H of the resulting reduction is absolutely irreducible and adequate. We make further soluble CM extensions preserving H. Here are details of the choices.

* In the field cut out by the reduction over F(zeta_p) choose, for every conjugacy class of H, an unramified prime with that Frobenius. Avoid all rational primes at which local changes will be required. Impose splitting over these designated primes in the subsequent Galois extensions. Any quotient corresponding to a common subfield kills every conjugacy class, so the image is preserved.
* Away from p at the finitely many bad places, kill finite inertia for r and for the local parameters of pi and trivialize the whole local residual representation. Use local Galois closures and impose containments simultaneously over each rational prime. Thus pi has Iwahori vectors there after base change and both sets of inertial characteristic polynomials are unipotent. For the Galois representation of pi this uses compatibility up to semisimplification. At p crystallinity, the unramified local automorphic property and crystalline connectedness persist. For connectedness use restriction on the characteristic-zero crystalline spaces. The closure of the image of an irreducible component is irreducible and the points of prescribed crystalline type in characteristic zero lie on unique components.
* The local containments can be obtained by totally real soluble towers. Finite local Galois groups are soluble. Realize successive cyclic subextensions by weak Grunwald–Wang with trivial infinity and the designated splitting, allowing doubling of the global exponent, then take the compositum of conjugates over the preceding normal closure. Over a larger local field at the next step the next prescribed extension is still cyclic or trivial. This construction can be run over Q with simultaneous choices at all places above a rational prime, followed by compositum with the given CM field.
* Arrange [W, §3.2(1)], i.e. each rational prime ramified in the prepared field or occurring in our initial level splits in some imaginary quadratic subfield, including a field splitting p. This uses the elementary quadratic composita of [ACC, §6.6.10], with the designated splitting imposed throughout (see also O, §G). Then F/F^+ is everywhere unramified at finite places. By further totally real quadratic composita split at p and at all designated primes we may assume

      2 [F^+_u : Q_p] < [F^+ : Q]    for every u|p.

  One can take these before the last quadratic splitting construction, since the inequality persists under arbitrary further extension. We use F for the prepared CM field from now on. Extra rational primes introduced for the neat level below split completely. The requirement on the quadratic fields in this paragraph concerns the prepared automorphy problem. The auxiliary unitary cohomology will use its own enlarged exceptional set.

We thus have zeta_p in F. The semisimple representation r_iota(pi) and r remain absolutely irreducible throughout by the reduction. Use [ACC, Proposition 6.5.13] for cuspidal base change and descent. We return to the local conclusion in §11.

Write f=[F^+:Q], d_a=a^2 f, and l_0=nf-1 for the defect. Let R consist of the non-p places of remaining ramification of pi or r. Adjoin a set A of **two complete conjugate pairs** {x_i,x_i^c}, i=1,2, over different odd rational primes split completely in the normal closure of the residual field and away from all bad places. All four places have trivial local reduction. The pairs are needed to produce the exact Levi intersection at a neat unitary level. A single unrestricted conjugate factor at each of the two primes would allow nontrivial torsion there. Put B=R union A and S=B union S_p. Every x in B has norm 1 mod p. At **all** these places use the local rings of [W, §3.2] with either unipotent inertia or distinct tame characters of p-power order. Choose the latter with product 1 place by place. To do so, use distinct exponents in F_p summing to zero, taking pairs a,-a and adjoining zero for odd n. For n=p-1 take all nonzero elements. Enlarge the coefficient DVR O as necessary, with uniformizer varpi, residue field k and fraction field E. We also use O as the short reference to the paper note only when followed by a section number.

At p the **initial** framed deformation problem is unrestricted. Let R_big^loc denote this completed tensor product of framed rings at S (one for each tame choice), and R_good^loc its quotient by the desired crystalline rings. All residual local bases are fixed. We can and do take all relevant irreducible components geometrically irreducible by extension of coefficients. The two big local rings identify modulo varpi as do the two good local rings. The geometric assertions of [W, Lemma 3.2.4] hold for the latter with B in place of R and no extra formally smooth factors. This is immediate from the local factors used in its proof. No assertion on the dimension of the unrestricted p-adic factors is being made here.


## 3. Uniform local equations up to a multiplier

Write lambda for a fixed dominant algebraic weight for GL(n)/F, zero in the main theorem, and h_{tau,i}=lambda_{tau,i}+n-i. Work at neat levels K maximal above p, using the dual Weyl lattices of [ACC, §2.2.1]. Vary the tame level, always keeping the fixed residual system bar r. Use the ring of spherical operators acting on ordinary cohomology (all degrees), localized at this system. We may take a further summand by commuting operators. We may also pass to any quotient T of the resulting operator algebra, possibly including additional operators, for which a continuous lift r_T of bar r exists with the prescribed unramified Frobenius polynomials. It is enough to know the polynomials away from a finite set, which may vary with K. We use the same notation for finite reduction levels. A relation proved for the spherical image on cohomology holds on its image in T. If one uses the derived Hecke algebra with bounded nilpotent kernel over this image, the powers of ideals in the conclusions are increased by that bound.

Fix a place w above p and put u=w|F^+, a=[F^+_u:Q_p]. Fix a half of the p-adic places containing w. Take m>=n so large that for N=m+n

    d_m+d_n-1+(n^2+4mn)a <= d_N-2.                                  (3.1)

The linear growth needed here is exactly 2a<f. We may use a single m for all places. Write U_b for the group called tilde G_b in [H], of signature (b,b). Take a fixed p-power P>=2N.

Choose a fixed rational prime l_* split completely in F, outside the initial exceptional set, and keep it outside the varying levels. By [H, Remark 2.8, Lemma 2.11 and its proof] there is a cohomological cusp on U_m with base change Pi_0, and associated 2m-dimensional Galois representation s, such that

1. s has absolutely irreducible reduction, and at **each** place over l_* its residual Frobenius has distinct roots,
2. the cusp has hyperspecial vectors at all places over p, and at l_*.

Indeed the inducing CM extension in that lemma is completely split above p and l_*, the character is crystalline above p and unramified at l_*, and the local inductions are unramified principal series. At split places the descent has exactly the base change local components, by [ACC, Theorem 2.3.3(2)]. Here l_*=1 mod p. The auxiliary residual eigenvalue condition is imposed only on this freely chosen cusp. Fix its coefficient weight mu on the chosen half.

Choose a finite character psi of order prime to p, trivial at p and at l_*, so that bar r psi and its conjugate dual are distinct. For precision, apply the single-prime ray class construction of §8.1 with an odd prime exponent prime to p and the class number. Prescribe a nontrivial value at one further good Frobenius and 1 at all places above p and l_* and at the original bad places. Thus psi ramifies at the one new modulus prime x (otherwise it would factor through the class group). Its reduction is ramified there too, whereas its conjugate is unramified there. We take x of degree one over a fresh unramified rational prime. This guarantees the required split pair and rational splitting in the fixed imaginary quadratic subfield. Include all places over the new rational prime among the exceptions.

At the additional places used for psi take kernels on the GL level if necessary. The resulting level change has prime-to-p index so the pullback before twisting is split injective, by transfer. All auxiliary data in this paragraph and the preceding one are fixed before varying the Taylor–Wiles levels.

For each of **two** sufficiently large positive integers j use

    r_j = r_T psi epsilon^j,
    D_j = det(r_j) + det(s(-n)) + det(r_j^{c,dual}(1-2N)).            (3.2)

Here det throughout a sum means the full group determinant in the sense of Chenevier and addition denotes direct sum. Work over the finite-ramification Galois group with all exceptional places removed from the spherical set. Enlarge this set of exceptions on the unitary side to include all places over rational primes of ramification, level or coefficient ramification as in [H, Assumption 2.5]. We always leave out l_* from the exceptions. The three residual constituents are absolutely irreducible and pairwise distinct, with dimensions n,2m,n. We write tilde m for this residual system on U_N. The middle block is self-dual under conjugation followed by duality and twist by 1-2N, the two outer blocks are interchanged.

The twist of GL cohomology by psi epsilon^j has weight lambda-j (subtract j from every entry). This is the determinant twist of [ACC, §2.2], or directly multiplication by the p-adic idele class character on the determinant of the finite adelic coordinate, with the character or its inverse according to the right action convention. It gives an isomorphism of the cochain systems with the corresponding changed coefficient action. The spherical polynomials change by the character at geometric Frobenius. At places above p the character is the algebraic determinant twist on units, and away from p the finite character is trivial on the new level. The coefficient weight on U_N is

    nu_tau = (-lambda_{tau c,n}+j,...,-lambda_{tau c,1}+j,
               mu_{tau,1},...,mu_{tau,2m},
               lambda_{tau,1}-j,...,lambda_{tau,n}-j).

Choose j large enough for dominance. Thus [H, Definition 2.4, Lemma 2.6] give precisely (3.2) under unnormalized Satake, including the twist -n on s.

For any rational l split completely in F outside all exceptions, let L_j(l) be the value in T of the polynomial of IV, rank parameter N and exponent P, on the Frobenius roots of D_j over l. Use the product over **all** places of F over l if desired. The two halves give identical factors in paired coordinates, since simultaneous scalar twists and inversion do not change the product over ordered pairs. This last convention squares the usual operator, which does no harm.

Let J_w be the ideal of RA, §5 in the unrestricted framed local ring at w, for the torsion **crystalline** condition with a sufficiently large fixed interval [-b,b]. Let I_{j,w} be the pullback in the unrestricted pair of framed rings at w,w^c of the local determinant ideal of [A, Theorem 3.3.6], for (3.2) at w, crystalline with labelled weights nu_{tau,i}+2N-i for tau inducing w. In forming this ideal use the fixed local s, the universal matrices at w,w^c and the chosen identification by c. Both ideals are independent of the varying level. Inner changes of frames have no effect on the assertion.

**Local estimate.** With b and C fixed independently of the varying tame level and l,

    L_j(l)^C (J_w + I_{j,w})^C = 0 in T                             (3.3)

under the maps given by r_T. Both integers j satisfy this assertion. We can repeat the argument with the opposite choice of half at u. The phrase "fixed" permits dependence on F,n, the weights, the two twists and the fixed auxiliary data.

At a characteristic-zero point of the local rings on which these ideals vanish the actual representation at w is crystalline with weights h_{tau,i}. To see crystallinity, all Artin reductions of the universal module over the quotient by J_w are torsion crystalline in the interval, by the compactness argument of RA, §5. For an integral point in a coefficient DVR the same holds by finite base extension and quotient on every reduction. Apply the limit theorem for torsion crystalline representations of Liu, *Torsion p-adic Galois representations and a conjecture of Fontaine*, Ann. Sci. ENS 40 (2007), as in the proof of [A, Theorem 3.3.6], or [H, Theorem 2.18(i)] with the crystalline stable condition. One can enlarge the lattice of coefficients to the ring of integers of the point because the finite scalar extension on a finite quotient is a quotient of a finite sum. This argument uses the full matrices. Next I_{j,w} fixes the weights of the local **semisimplification of the sum**. The weights of r_T at tau must therefore lie in

    {h_{tau,i}} union {mu_{tau,k}+2m-k+n+j}
                union {2N-1+2j-h_{tau c,i}}.                        (3.4)

Here and below the middle set uses 1<=k<=2m. The Hodge–Tate functor is exact on crystalline objects. Choose the second j so much larger than the first that the two lists intersect just in the first set, for all labels. Each list has no repetitions. The n weights are then exactly the first set. This explains the use of two twists even though one suffices for the bounded torsion condition.

## 4. Boundary bounds with no p-power denominator

We prove (3.3) in §§4–6. Use the partial completion of [H, §2.4] on U_N at the set T_p of p-adic places of F^+ other than u (the subscript distinguishes it from the coefficient algebra). Put d=d_N. At u use hyperspecial level. Denote the operator of IV by D, at l. Whenever we say that a module is killed by a bounded power, the bound is independent of the residue exponent, l and all varying levels. For now we take the exceptional tame levels principal congruence inside the standard integral groups, sufficiently small for neatness, and hyperspecial outside the exceptions. We explain passage to arbitrary required levels below.

### 4.1. Only one parabolic and one auxiliary residual block

At tilde m all boundary strata except the maximal parabolic P_m with Levi GL(n)/F times U_m vanish. This is the support argument of [ACC, Theorem 2.4.2] and [H, proofs of Lemmas 2.14 and 3.4]. We give the details relevant to this simplification. A proper standard Levi has GL factors of total rank at most N, and a unitary factor. At any contributing maximal ideal each GL constituent occurs together with its conjugate-dual partner, with the total twist 1-2N after inserting the Satake shifts. This follows by applying [H, Lemma 2.6] successively and comparing semisimple determinants by Chebotarev. The Galois systems for Levi cohomology exist by [H, Remark 2.8], also for torsion: finite coefficients can first be filtered after reduction to simple modules or trivialized on deeper levels, using the ordinary covering spectral sequence, and likewise for compact supports by duality. A self-dual constituent in a GL block would occur twice. Thus the single middle block stays in the unitary factor. The two n-dimensional constituents must occur as a pair in the GL terms if there is any such term. There is exactly one GL factor and its rank is n. The unitary factor has residual determinant that of s after undoing its Satake shift. It is non-Eisenstein and decomposed generic at l_*.

For this argument at principal levels the Levi spaces are literally products. By Iwasawa the double-coset representatives in [H, Proposition 2.1] are integral, and conjugating a principal subgroup inside the integral compact does not change it. The image in the standard Levi is the product of the corresponding levels. This follows also by block diagonal lifting of the congruences (the unitary integral models are unramified). The modular coefficients from unipotent cohomology are finite at finite levels. After extending the residue field every simple factor for the product compact is an external tensor product: pass to a finite quotient and use the simple modules of a tensor product of finite-dimensional split algebras. Excision over the boundary filtration then proves the vanishing just asserted. The identical residual comparison for U_m shows that its boundary at the system of s is zero.

### 4.2. The high boundary actually vanishes

Use [H, Proposition 2.1 and pp. 13–15, proof of Lemma 2.14], with only P_m surviving. Passing to the filtered direct limit over levels at T_p removes the unipotent compact there. More explicitly use the displayed induced representation formula on p. 14 of [H] and its spectral sequence with coefficient

    H^i_cont(K_U^{T_p}, V/varpi^e),

where U is the unipotent radical and V is a coefficient lattice outside the completed places. Away from p the compact unipotents have exact invariants. The p-part remaining is at u and has p-cohomological dimension (n^2+4mn)a by Lazard–Serre, as in [H, p. 15]. These finite coefficient modules are zero above that degree. The Levi levels occurring here are again products for cofinal principal levels.

For the non-Eisenstein system of s, [H, Theorem 2.12] (also IV at l_* since its operator is a unit there) and boundary vanishing give cohomology **only in d_m**, with either support, for every finite coefficient module. We use the fixed prime l_* here even when testing (3.3) at other primes. The GL(n) factor has top degree at most d_n-1, the dimension of its locally symmetric space. Filter the coefficient module by simple external tensors as in §4.1 and apply Künneth over a field. All higher groups vanish on each successive quotient, hence on the whole module. There is no loss depending on the length of the filtration. The residual comparison of §4.1 applies to every successive quotient separately. We obtain zero above degree

    d_m+d_n-1+(n^2+4mn)a

in the partially completed boundary with finite coefficients. The possible distinction between the open stratum and its closure causes no change by §4.1 and excision. This proves vanishing in degrees >=d-1 by (3.1). It applies with any fixed coefficient at u, and also with algebraic coefficients at the completed places by the tensor identity on taking the direct limit there.

Here is where the losses in [H, proof of Lemma 2.14(i)] have gone. In their notation h=1, n_1=n, n_0=0 by §4.1. Before (2.6) they use a bounded-index subgroup to split the product at the Levi. At our principal levels (2.6) is already a product in each double coset. No comparison by restriction and trace is used there. On p. 15 the maps alpha and beta between the actual unipotent cohomology and Kostant's direct sum have composites p^{N_Q}. We take neither map. An exact vanishing interval, in contrast to an estimate up to torsion, is preserved by arbitrary finite extensions of coefficient modules, so the simple-factor argument just given is integral. Their induction on n_0 and the comparison to the boundary for the unitary factor cost powers of Delta at q. Here n_0=0 and the boundary on that factor is zero. At l_* each difference in IV is a unit since the roots are distinct and l_*=1 in the residue field. This gives the needed exact concentration at that factor independently of q. The final Lazard–Serre degree estimate is unchanged. We pass down from principal levels for **low ordinary degrees** by the first-quadrant spectral sequence in §5.2 and for high compact degrees by duality. We never descend a high-degree upper bound by dividing by an index.

### 4.3. Consequences of IV

Write a tilde for direct limit over the completed levels with finite coefficients and then inverse limit over e for integral coefficients. Use the standard exactness and admissibility properties of these limits in [H, §§2.4, 3], in particular the reduction sequence. For clarity the following assertions for finite coefficients are taken **after** the direct limit. IV gives annihilation by a bounded power of D below d on ordinary cohomology and above d on compactly supported cohomology. Excision and §4.2 give

* tilde H^i is killed by a bounded power of D for i different from d,
* tilde H_c^d to tilde H^d is an isomorphism.

They hold for integral partial completion too. One can take the limits using the category of smooth admissible torsion representations at T_p, or use the exact sequences for completed cohomology as in [H, proof of Theorem 2.16]. In particular the integral groups are separated for the inverse-limit topology. Passing to limits does not change the power of a single annihilator. The reduction and covering arguments below only require a bounded power on kernel and cokernel in the second assertion.


## 5. Integral middle degree and return to finite levels

We give some details about rings and exponents in this passage. Let R_D be the universal global pseudodeformation ring of the residual determinant in (3.2), with the chosen exceptional set. Let I be the intersection of the kernels of all its characteristic-zero integral points in rings of integers of finite extensions whose semisimple Galois representation is crystalline at w with the specified labelled weights nu_{tau,i}+2N-i. Take the unit ideal for an empty test set. This ring and I can vary with the exceptional set. The **output** of §6 will involve ideals only in the fixed framed local rings.

The ring acts via the big spherical algebra of [H, Theorem 2.10 and the start of §3]. To specify the meaning of this action in the arguments that follow, R_D is compact and topologically generated by coefficients of characteristic polynomials at unramified Frobenius elements, by continuity, Chebotarev and the generating property of determinant coefficients. Thus an element is a limit of polynomials in these coefficients. For the latter generating property one may also use the determinant of a sum formula in terms of characteristic coefficients of words, with the words again group elements. On cohomology with finite coefficients at fixed levels these approximations are eventually constant. On the smooth direct limit they stabilize on every finite subset. This follows from the big determinant and the natural actions on finite levels. For local systems one can take a cover trivializing the coefficients and use derived invariants, as in [H, §3]. Alternatively, whenever passing to cohomology of a covering group, one can work with approximating polynomials, as detailed below. No bound on the number of generators of I or on how many polynomial coefficients are used is needed.

### 5.1. Passage through classical cohomology

Keep the coefficient at u fixed. At T_p use [A, Lemma 5.4.11] to change one label there to make the weight cohomologically cuspidal. There is such a label since 2a<f. Taking the direct limit at T_p with these new coefficients just tensors the corresponding partial group by the finite free coefficient there. This is the tensor identity of [H, proof of Theorem 2.16(iv)], already true modulo each varpi^e by going to levels acting trivially. We can use external tensor lattices for this step.

At every finite classical level with these coefficients, I annihilates ordinary middle cohomology after inverting p. Indeed [H, Theorem 2.9 and its proof] gives semisimplicity and the determinant attached to each cusp. At u the hyperspecial version gives crystallinity: [ACC, Theorem 2.3.3(b),(c)] applies since p splits in an imaginary quadratic subfield. The Weil–Deligne representation is unramified with zero monodromy, by spherical level. The weights at w are unchanged. The action of I on integral ordinary H^d therefore has torsion image. All such torsion is killed by a bounded power of D: for every e the varpi^e-torsion is a quotient of H^{d-1} modulo varpi^e, so apply IV. In particular D^b1 I kills the image of integral compact H_c^d in ordinary H^d at every such level for a fixed b1.

Use the integral map from the varpi-adic completion of the direct limit of these classical H_c^d to the partially completed ordinary H^d. Its image contains D^b2 times the latter for a fixed b2. In fact the cokernel of the map to the partially completed compact group is the Tate module of the direct limit of H_c^{d+1} as in [H, proof of Theorem 2.16(iv)]. This follows by the reduction short exact sequences and the surjective transition maps on the quotients of the classical direct limit. IV kills the Tate module by a uniform power at once. Now use §4.3. By continuity D^b1 I annihilates the image also after completion, since the target is separated. By the tensor identity and freeness of the additional coefficient we conclude that

    D^(b1+b2) I tilde H^d = 0

with just the original lattice at u. This proof takes the closure before any inversion of D or p. In particular it has no level-dependent descending-chain step.

The reduction map from tilde H^d modulo varpi^e into tilde H^d with finite coefficients has cokernel in the varpi^e-torsion of tilde H^{d+1}, by the reduction sequence used in [H, Proposition 3.2]. One can obtain the sequence directly by taking inverse limits of the coefficient sequences with increasing exponents. The inverse systems after the direct limit over levels are Mittag–Leffler in the smooth admissible category: at each fixed exponent the descending images in an admissible representation stabilize, by finite generation of the dual over the Noetherian completed group algebra of a compact open subgroup. Thus §4.3 implies, after increasing the exponent, the same estimate on finite coefficients. Outside degree d it already follows from §4.3 without I.

### 5.2. Covering spectral sequences

Descend at T_p via the continuous cohomology spectral sequence of [H, proof of Proposition 3.2], with the desired coefficient lattice there reduced modulo varpi^e. On the second page we have group cohomology of the direct-limit groups just estimated tensored with this finite free coefficient module. The actions commute with the differentials. A fixed power of D times I therefore annihilates every entry, and passage to the abutment costs a bounded power of the **ideal**. Indeed for degree i only i+1 filtration steps are possible and i<=2d. A product of annihilators of the subquotients annihilates the filtered module. This works also with different elements of I at successive steps.

Here is an explicit form of that argument if using polynomial representatives. For each element of I take the corresponding polynomials converging in R_D. On a continuous group cochain with values in the smooth torsion module only finitely many values occur, by compactness. After multiplying by the stipulated power of D the polynomials therefore kill representatives of any fixed finite list of second-page classes for sufficiently accurate approximations. On the cohomology of the finite level under consideration use finitely many representatives of generators of the associated graded pieces, lifted to second-page subquotients. The polynomials then lower its finite filtration. This proves the assertion about products at this finite level, including for any prescribed finite list of elements of I, without interchanging a limit with a localization.

To change the tame principal levels to arbitrary required integral product levels use the same argument with the ordinary Hochschild–Serre spectral sequence for a normal principal refinement, retaining hyperspecial level at u and outside the exceptional set. It costs at most another 2d+1 in the exponent. These coverings are between good levels for the unitary groups. In particular the intersections with rational central norm-one units are trivial at sufficiently small level (the units form a finite group). The number of exponents is bounded independently of the index, even for Taylor–Wiles levels whose indices have unbounded p-part. There is no need for the higher group cohomology of the finite covering group to vanish. For a general lattice at the completed places the argument uses the tensor identity modulo varpi^e. We need only product lattices between u and the other p-places. Within each factor we may take either the dual Weyl module or its linear dual.

We have proved annihilation by D^b3 I^b3 on ordinary finite-level cohomology for a fixed b3, equivalently the polynomial-limit assertion for every product of b3 elements. The compact statement follows by Poincaré duality with finite coefficients, using the dual lattice and -longest-element times the weight. The duality involution on the Hecke polynomials transforms the determinant by contragredient and twist 1-2N, as in [H, proof of Proposition 3.2]. This identifies the two test ideals I exactly, by the definition using characteristic-zero points. The hypotheses on the three residual factors and the auxiliary decomposed generic block persist, with the dual shifts. The operator D is invariant under this involution. Thus the compact assertion has the same form. If desired one can pass to integral finite-level cohomology with the same bound by reduction and finite generation.

## 6. Satake transfer and actual matrices

### 6.1. Recovering the GL summand

Now choose a good level on U_N decomposed with respect to P_m in the sense of [H, p. 24], with Levi level the product of the twisted GL level and a level for the auxiliary cusp, full at p, containing the full integral unipotent at p. This uses the construction of [ACC, Lemma 3.2.1] as in [H, pp. 22, 27], or at the exceptional tame places take the inverse image modulo a sufficiently deep congruence of the desired product on the block diagonal. Use the whole integral group at p. The required decomposition means that for the intersection with P_m, projection to the Levi equals intersection with the Levi. It holds for a hyperspecial group here. Use the dual Weyl lattice of weight nu.

In detail at each place x_i|F^+ below a pair of A, the split group is GL(2N). At x_i and x_i^c the two GL(n) levels of §8.1 have upper unipotent reduction, possibly further refined on determinant. Shrink the auxiliary GL(2m) level inside its pro-residue-characteristic Iwahori, retaining the chosen vector. In the split GL(2N) take the inverse image of the corresponding block parabolic subgroup modulo a sufficiently high power, requiring the diagonal blocks to lie in the specified levels (one outside block is read by the conjugate-dual isomorphism). This means the subgroup of block upper triangular matrices with those diagonal blocks. The reductions of all its elements have only eigenvalue 1. Every torsion element of the group generated by their eigenvalues thus has order a power of the residue characteristic, since reduction on roots of unity of order prime to that characteristic is injective. The two different residue characteristics give trivial intersection of torsion groups in [ACC, §2.1.1]. This proves neatness simultaneously for U_N, the auxiliary U_m and the GL level, with the required product on the Levi. The same construction without the middle block gives the neat U_n level used in §8. It survives all further shrinkings. For the application of this section we require precisely these levels or their refinements.

By the same boundary support comparison as in §4.1, the boundary at tilde m is the single P_m term. For arbitrary tame levels this comparison can first be made at principal refinement on all strata and then descended by the covering spectral sequence. The Levi complex of (twisted GL level) times (auxiliary level), localized at the two residual systems, is a Hecke summand of that term via unnormalized Satake. This is exactly the direct summand (3.3) in the **proof** of [H, Lemma 3.4]. The splitting comes from the identity double coset, the degree-zero unipotent invariants splitting for the dual Weyl lattice ([NT16, Proposition 2.10] there), and projection to the two residual summands. None of these operations needs decomposed genericity for the big group. The unitary auxiliary residual factor has ordinary cohomology only in d_m by §4.2, so this summand has top degree <=d_n-1+d_m<=d-2. These arguments work integrally and by derived reduction on finite free cohomology complexes.

For i<=d-2 use

    H^i(U_N) -> H^i(boundary) -> H_c^{i+1}(U_N).

The first term is killed by a bounded power of D by IV. The third is killed by the relations of §5.2. Hence a bounded power of D times a bounded power of I kills the Levi summand via Satake, with the polynomial interpretation of §5.2. This passage uses only the low-degree part of the boundary. The auxiliary localized H^{d_m} over O is free since H^{d_m-1} with residue coefficients vanishes. It contains a primitive eigenvector for the actual characteristic-zero cusp, after increasing O: intersect an eigenline with the lattice. The inclusion of the line is split as a map of O-modules and stays injective over every reduction. Künneth and concentration at d_m therefore give the identical assertions on the GL cohomology, evaluating the auxiliary operators at this cusp. No integral idempotent separating characteristic-zero congruences is used.

In T the approximating polynomials act in the limit by the homomorphism

    xi : R_D -> T    given by (3.2).

This follows coefficient by coefficient from [H, Lemma 2.6] and the Frobenius condition on r_T. To see the passage to T explicitly, for each finite quotient use polynomials approximating the desired elements both in this quotient and on the finitely many cohomology classes needed above. In the integral case the Hecke image on integral cohomology is separated and finite over O. If a sequence of operators kills the reductions for every fixed e eventually, its action tends to zero in that image: integral cohomology modulo varpi^e injects into cohomology with finite coefficients and the finite image has the induced topology. In all cases one obtains, for a uniform b4,

    L_j(l)^b4 (xi(I)T)^b4 = 0.                                       (6.1)

If the ring includes extra commuting operators, extend the annihilation relation by multiplication. A bounded nilpotent kernel on the way from the derived to the cohomological image just multiplies b4 by its nilpotence exponent.

### 6.2. A finite test argument

Clearly I_{j,w} maps into xi(I)T. Indeed the pullback of the corresponding local determinant ideal to R_D vanishes at every defining point of I by [A, Theorem 3.3.6]. For J_w one must see **actual extensions**. The following direct argument avoids a multiplicity condition on the *local* residual representation.

Let A_0 be any finite local Artin quotient of T/xi(I)T, and write G for the relevant global Galois group. Finitely many defining points y_i of I suffice to have

    intersection_i ker(y_i)  subset  ker(R_D -> A_0).

Indeed the complement of the latter open ideal is compact and is covered by the open sets y_i(x) different from zero. Choose invariant lattices L_i realizing their semisimple representations. Take the image E_0 of O[G] in the product of the endomorphism rings of the L_i over their coefficient DVRs. It is a finite free O-module. As a left G_w-module it is a lattice in a crystalline representation of the given bounded interval: each ambient endomorphism ring under **left multiplication** is a sum of columns and the characteristic-zero subspace is stable.

If an element x of O[G] maps to zero in E_0, then for every z in O[G] the trace of xz for (3.2) over A_0 vanishes, by the inclusion of kernels. By A_0-linearity the same holds for z in A_0[G]. The map

    A_0[G] -> M_n(A_0) x M_{2m}(A_0) x M_n(A_0)

given by the three blocks in (3.2) is onto. It is onto modulo the maximal ideal by absolute irreducibility and pairwise inequivalence of the global residual blocks (density on the direct sum of the distinct simples), and Nakayama gives the assertion. The trace pairing on this product is perfect, as is seen with matrix units. Thus x maps to zero separately in all three matrices. In particular r_j on A_0^n is a quotient as an O[G]-module of a finite direct sum of copies of E_0: evaluate on finitely many O-generators of A_0^n.

It follows at w that r_j is torsion crystalline of bounded weights, and after untwisting so is r_T over A_0, since psi is trivial there and the Tate twist is fixed. The interval can be enlarged once for both j and all w. Hence J_w maps to zero in A_0, by its definition. Intersecting over the finite quotients of the complete local algebra proves the inclusion in xi(I)T. This argument is a direct version of the Cayley–Hamilton passage of [H, p. 27]. It uses global residual multiplicity one even if the local reduction has a single repeated character. Combining with (6.1) proves (3.3).


## 7. Taylor–Wiles data with enough repetitions

Use [M, Definition 1.1] with k containing all eigenvalues of H. Write Z=mu_{p^infinity}(F), of order p^s0. A projector below means the projection e(h,alpha) on the generalized alpha-eigenspace for h in H. We use only projectors of rank strictly between zero and n.

**Span lemma.** These projectors span M_n(k).

Indeed their perpendicular for the trace pairing is H-stable. Its intersection with ad^0 is zero, since otherwise a simple submodule in that intersection contradicts adequacy (the identity projector pairs trivially with ad^0). Hence trace embeds the perpendicular in the trivial one-dimensional module. A nonzero perpendicular would consist of scalars by absolute irreducibility. This is impossible since every such projector has nonzero rank in k and at least one exists by adequacy and n>=2. Fix n^2 projectors forming a basis.

For every integer t>=1 take q Taylor–Wiles places Q_t, each of degree one above a distinct rational prime, avoiding all fixed exceptions and auxiliary sets and all their conjugates, including l_*. Impose norm 1 mod p^(t+s0). We impose two further requirements.

* For **each** basis projector include l_0+2 places with the specified residual Frobenius and eigenvalue. We may choose a place in the algebraic closure above each of them so that the residual matrix is exactly the prescribed one.
* At the other places arrange that for both tame choices the S-framed universal deformation ring with [M, §6] auxiliary conditions is a quotient of

      R_big^loc[[X_1,...,X_g]],           g=q-n^2 f.                    (7.1)

Here q is fixed sufficiently large including the padding. The condition at a Taylor–Wiles place v allows arbitrary unramified Frobenius, inertia trivial on the complementary block and scalar on the selected block of dimension d_v. The decomposition is by the unique coprime lift of the two residual factors, and the local diamond group Delta_v is k(v)^*(p), the p-primary quotient. The local tangent dimension minus h^0 is 1. In detail the unramified tangent contribution has dimension h^0 by the cyclic calculation, and on tame inertia the extra tangent is exactly the line generated by e(h,alpha), since q_v=1 in k. The unramified classes in the local dual condition on the other side are therefore tested by

    c -> tr(e(h,alpha)c(Frob_v)).

This is the unramified versus tame pairing by local duality; the value is well defined because e commutes with h.

Here are the generator and prime choices, supplying the modification of [M, Proposition 6.7] when zeta_p belongs to F. The residual adjoint twist is just ad. Over F(zeta_{p^(t+s0)}) the image is still H since H has no quotient of order p. In the common splitting field of this cyclotomic extension and the residual representation the Galois group over F is the direct product of H and a cyclic p-group of order p^t. By inflation-restriction and H^1(H,ad)=0, the kernel of restriction on global classes has dimension at most one: the remaining classes come from this cyclic group with values in the scalar invariants. For a class outside that kernel, its restriction is a nonzero homomorphism on the splitting kernel. Choose an element with value X different from zero. By the span lemma some projector has nonzero pairing with X. Take a lift of its h trivial on the cyclotomic extension, and vary the lift by multiplying on the left by our kernel element. One of the two lifts has nonzero test value. Chebotarev in a finite extension now provides the required prime, since degree-one primes have full Dirichlet density among primes of F. Such a prime splits in the fixed imaginary quadratic subfield and is split over F^+. No condition of complete splitting in F over Q is put on the rational prime below this Taylor–Wiles place.

Successively cut down the full initial dual Selmer space to dimension at most one, then pad as stipulated, using Chebotarev in the direct product for the specified projectors. There are no new ramified dual classes at the auxiliary places since the unramified tangent condition is contained in the allowed condition, so the perpendicular is unramified. At S we use all frames for the relative tangent count. Thus [ACC, Proposition 6.2.24] bounds the number of relative generators by

    1 - dim H^0(F,ad(1)) + q - n^2 f = q-n^2 f.

The leading 1 here is the bound on the remaining dual Selmer dimension. This proves (7.1). The choices work simultaneously since the same full initial dual space suffices.

Write Delta_t for the product of the q diamond groups and put

    Delta'_t = Delta_t / image(Z),     z -> (z^{d_v})_{v in Q_t}.

Use the conventions Q_0 empty and Delta'_0 trivial. If necessary invert all diamond conventions together. In the global deformation ring **impose** triviality on this image as an additional quotient. It is not deduced from an unrestricted local determinant at p. Write R_t for this ring before framing. The presentation bound persists, the two reductions still identify, and augmentation gives R_0 since augmentation already kills the imposed relation. A choice of generators gives a map Z_p^q onto Delta'_t with kernel contained in p^t Z_p^q: in the product of cyclic groups of orders divisible by p^(t+s0), every element killed by p^s0 belongs to the p^t multiples. The choices of generators are in the order of our places, in particular the padded indices are fixed as t varies.

There are two checks on this quotient. First, on the Hecke side (z_B,z_Q)=1 in G_t of §8.1. Specializing D_B by either tuple sends z_B to 1 by the product condition at **each** place. Thus z_Q acts as 1, including on the derived specialization. Second, the points used in §10 are points with all the Taylor–Wiles variables augmented. The map to the base deformation ring is unchanged by this quotient, and the local source R_good^loc with added variables is unchanged. No assertion that all unrestricted global lifts obey the relation is needed. At weight zero one can also check it directly for every global point with crystalline restrictions: the determinant on p-adic units is the cyclotomic power of exponent -n(n-1)/2, its value over all p-places at z is 1 since Norm_{F/Q}(z)=1, and at B the tame determinants are trivial. The product formula for the determinant then gives the product of the distinguished inertia characters evaluated at z^{d_v} equal to 1. The same computation for the regular variant uses the algebraic central character check of §8.1.

## 8. Perfect complexes, specialization and patching

### 8.1. The joint quotient

Use the pro-residue-characteristic Iwahori at **every** member of B (including all four places of A), and project onto invariants of the prime-to-p part of the diagonal quotient there. Retain the full p-parts D_B=product_{x in B}(k(x)^*(p))^n. The two different odd characteristics in A ensure neatness by [ACC, Lemma 6.5.2]. At p use the full group. At Q_t use the levels K_1(Q_t) inside K_0(Q_t) of [M, §7.2], with localization at the chosen factor of Frobenius. Elsewhere use hyperspecial level. The joint diamond group for cochains upstairs is

    G_t = (D_B x Delta_t)/Z,

with Z diagonal on the first factor and as in §7 on the second. This is exactly the quotient by rational central torsion in O, §B: a torsion unit in the indicated p-group of level transformations has p-power order since the upstairs level is neat, and all p-power roots are represented. The reduction of Z in any B-coordinate is injective. All four coordinates corresponding to the two pairs are kept separately in D_B. The only identification of global roots is simultaneous at every place. In particular there is no quotient by independent copies of Z at the two members of a pair. Each member contributes its own framed tame ring to §2 and is counted once in |S|. All the counts below use this S.

In particular the projection just mentioned is linear, by the commuting idempotent averaging the prime-to-p subgroup. For all assertions of neatness, free descent for Delta_t, and perfectness in the presence of rational stabilizers, use the genuine pro-residue-characteristic Iwahori level before taking this direct summand. The comparison maps commute with the idempotent, so the same conclusions hold on its image. No neatness of a level enlarged by prime-to-p scalars is required.

**The block order.** We give the details of our use of [M, Theorems 7.6, 7.7]. Use the last determinant convention of [M, §3] and the following ordered partitions at v, respectively for GL(n) and the split group U_n:

    (n-d_v,d_v),               (n,n-d_v,d_v).

Use GL(n) at v on the bottom right as in [H, §2.2]. The determinant on the last block supplies the extra units. The printed lists in parts of [M, §§5,7] put d_v first. The conventions here can be verified directly as follows. At the smaller rank the proof of [M, Theorem 7.6] uses the two-block comparison of [M, §2], which selects the last block of size equal to the multiplicity. The hypothesis p>n holds at that rank. At rank 2n use the arbitrary ordered partition of [M, §3], in particular its published Lemma 3.2. Only the characteristic-zero parahoric relations and the integral operator formulas are used there. The factorials in the latter are exponents. The scalar z acts by z^{d_v} on the local quotient. All units of its p-primary quotient can be represented by local central scalars since p>d_v.

**Twist for separation.** Suppose Q_t is nonempty. With the conventions of geometric arithmetic Frobenius, write A_v and A_c for the residual multisets at v and v^c. We require a finite-order theta unramified at all these places with theta(phi_{v^c})=1. Choose an odd prime a_0>2n^2+1 prime to p and the class number of F, and enlarge O to contain its roots of unity, once for all t. At each v choose theta(phi_v) in mu_{a_0} so its reduction b_v satisfies

    b_v A_v disjoint from A_c union q_v^{2n-1} A_c^{-1}.

There are at most 2n^2 forbidden values. Separating just the two direct polynomials in the twisting reduction of [M, p. 27] would not imply this condition. It is the second separation that is needed below.

We recall how to allow a single additional prime of ramification with the requisite splitting. Prescribe value 1 also at the remaining fixed bad places and their partners. For each place y with a prescription take a generator c_y of y^{h_F}, h_F the class number. Their classes are independent modulo a_0-th powers and units, by valuations. They stay so over F(mu_{a_0}) since the degree is prime to a_0, by taking norms. Choose a degree-one prime x of F splitting there at which the a_0-power residue character kills all global units and takes the prescribed values, raised to h_F, on the c_y. This is Kummer theory and Chebotarev applied also to a finite set of unit generators, with a choice of prime above x to identify the roots of unity. Avoid all the existing exceptions and the ramified rational primes. The character descends on the principal ray classes modulo x and extends uniquely as a character of a_0-power order to the ray class group since the class number is prime to a_0. It has order dividing a_0 and the desired Frobenius values, using the inverse residue character if required by reciprocity. The rational prime below x splits in the fixed imaginary quadratic subfield. On determinant refine at x by the local kernel of theta. Pullback is split by transfer since the index divides a_0. Twisting is defined on that refinement as in [ACC, Proposition 2.2.22] and acts trivially on the diamonds at Q_t.

**Three factors and the inertia identity.** Start with the original lift of [ACC, Theorem 2.3.7] for the stable set S union S^c union Q_t union Q_t^c, before introducing x. Work in the common image with the extra operators, modulo its bounded error ideal. Pull it to the twisted summand via the split comparison, in the following precise sense. Identify the untwisted old cohomology with a summand of the refined cohomology by pullback and the normalized trace. Twist that summand and its operators, omitting spherical operators at the newly bad rational prime if necessary. All the operators used in the determinant identity preserve this summand. Hence the identity below maps to the old operator image, enlarged by its original generators. There is no need to descend unramifiedness by varying the twist.

Let V be the original lift times theta and V'=V^{c,dual} epsilon^{1-2n}. The boundary determinant of [M, Theorems 7.1, 7.2 and proof of Theorem 7.5] is det(V direct sum V') by agreement of the good spherical polynomials and Chebotarev, in the joint quotient by the two bounded errors. The rank 2n characteristic polynomial at phi_v has three Levi factors. If C(X) is the monic degree n spherical polynomial at v^c with roots y_i and B(X),A(X) the two twisted parahoric polynomials at v with the alpha-factor A last, the ordered Satake map is

    (P_1,P_2,P_3) -> (product_i (X-q_v^{2n-1}/y_i), B(X), A(X)),
    [delta] -> [delta] on the last determinant.

In fact the intersection at the partner is hyperspecial. Integration over the Siegel radical in [M, Propositions 5.2–5.4] multiplies the normalized roots by q_v^{n/2} on the inverted block and q_v^{-n/2} on the other two blocks. Including the common factor q_v^{(2n-1)/2} gives the displayed arithmetic map since the rank n factor is q_v^{(n-1)/2}. The determinant kernel on the last block meets the Levi in that same kernel. This verifies the change of order without using a last-block diamond on the conjugate GL(n). The initial spherical localization at v^c is at the residual polynomial of bar r there, as in [M, §7.2]. At the units of the level group theta is trivial at both places.

Write R for the product of pairwise resultants of the three monic polynomials, and E_i for the polynomials in [M, §3] congruent to R on P_i and 0 on the other factors. They can equivalently be made with the Sylvester adjugate. The twisted resultant R_q from that section (between different blocks) is a unit along with R since q_v=1 modulo p. By the characteristic polynomial identity in [M, proof of Theorem 7.5] the three factors therefore give the unique coprime splitting for V' and the two summands of V at phi_v. In the trace identity there, put rho=V direct sum V', u=[Art_v^{-1}(tau)] for tau in inertia. After removing the unit powers of R_q and R it reads

    tr rho(g) [E_1(rho(phi_v))+E_2(rho(phi_v))+u E_3(rho(phi_v))
                 - R rho(tau)] = 0                                  (*)

where the trace applies to the whole product, for all global g. Equivalently use the trace of (4.1) in BlockTransfer.md, §§4–5, whose proof gives the integral identity directly. The residual summands are inequivalent since their spectra are disjoint at v. Absolute irreducibility and Nakayama give the full product of their two matrix algebras from global group elements. The trace pairing in each is perfect, so the bracket vanishes on both. By Cayley–Hamilton the E_i/R are the three idempotents, also with repeated roots inside a block. This gives trivial inertia on V' and exactly 1+(u-1)E_3/R on V. The equality for P_1 recovers the spherical polynomial at v^c. Untwist and use the split injection above. This is (8.1) and the required assertion at its partner. The weight and level changes in [M, p. 28] use bounded cohomological filtrations as in [ACC, §3.2]. Alternatively the integral proof in BlockTransfer.md, §§4–5 applies with a lattice at p by trivializing its reductions and using the same bounded first-quadrant spectral sequences. In either proof the exponent is independent of Q_t and of the extra place. These local arguments do not use the ordinary lifting theorem in that paper.

First localize at the fixed non-Eisenstein spherical system, omitting S union S^c and Q_t (retaining the specified spherical localization at Q_t^c). By O, §B the resulting complex is perfect over O[G_t]. The further localizations by the parahoric operators of [M] and the prime-to-p projections at B are direct summands. At Q_t their equivariance follows from the local central representatives just noted and the operators in [M, §7.2], and at different places from disjointness of the correspondences. At B the operators t_{x,i} of [ACC, §2.2.4] act equivariantly as in O, §D1: positive diagonal correspondences commute with the lifted diagonal units, with simultaneous rational central elements trivial on the intermediate spaces, and one can then take products and inverses. We only need the integral diamonds at B in the final specialization.

For the regular weight variant the following verification gives the same perfectness. The scalar action of Z on the algebraic coefficient lattice is trivial. Indeed at the prepared comparison point the cusp has vectors at Iwahori level at B and full level elsewhere, so every z in Z acts trivially on its finite part. The archimedean central character at z must then be trivial, and cohomologicality forces the same on the algebraic coefficient, by the action of this central element of the maximal compact on relative Lie algebra cohomology. Equivalently it acts by the scalar given by the product of the algebraic central characters over the labels. At p first restrict to the inverse image of the upper unipotent subgroup over the residue fields. Its index in the full group is prime to p, by the finite GL order formula. It still contains all z in Z. On this level the coefficient modulo varpi has a filtration with trivial factors since the acting quotient is a p-group (the dual Weyl lattices are algebraic over the integer rings). The filtration is stable for the other-place diamonds and spherical operators. Use O, §B and exact triangles, then the residue-field perfection test. Transfer splits the pullback from the original full level because the index is a unit. This proves the assertion without a condition on the sizes of the algebraic weights.


### 8.2. Specializing the B variables

Let C^up_t be the resulting cochain complex. Use its shifted dual over O[G_t] with values in O[G_t], shifted by minus the real dimension d_n-1 as in [M, §8]. The coefficient-of-identity pairing identifies this with the shifted O-dual with **transpose** diamond operators, since the group is abelian. Specialize by the ring map

    O[G_t] -> O[Delta'_t],          (b,delta) -> chi(b) [delta],

using the trivial tuple and the distinct tuple of §2. These maps are well defined by the product-one condition. Use derived tensor product, giving perfect complexes C_t,C'_t. Modulo varpi they and all the spherical and diamond actions identify. In characteristic zero the base fiber for the trivial tuple is the actual Iwahori invariant part at B, by averaging. In particular it contains the comparison cusp pi.

For precision about augmentation in the Taylor–Wiles variables, Delta_t embeds into G_t since Z injects into D_B. Its action is free at K_1(Q_t) before any specialization because the level at K_0(Q_t) is neat. On cochains, passing to K_0 is derived invariants by the covering, equivariantly for D_B/Z. This follows on singular cochains since every simplex downstairs has lifts forming a free orbit, giving coinduced cochain terms, as in O, §D2. On the shifted perfect dual it is extension of scalars to O[D_B/Z]. The comparison of [M, Theorem 7.6] with the original level forgetting Q_t is equivariant for this residual action: the map is pullback followed by the chosen projector at Q_t, both commuting with all B transformations. It is an isomorphism since it is so on forgetting equivariance. In particular the idempotents match, by the parahoric comparison of that theorem. Now specialize D_B/Z at either character. The result is exactly the augmentation from the respective C_t to C_0 and C'_t to C'_0, by associativity of derived tensor. This argument avoids treating the Iwahori quotient at B as a free cover. The maps on reduction are the same.

### 8.3. One Galois representation with all the relations

Use the algebra of operators upstairs before specializing at B. First consider the image on underlying cohomology. By [M, §7.2] with its initial stable set S union S^c and the verification in §8.1 we have, modulo a nilpotent ideal of bounded exponent, a lift of bar r with the prescribed Frobenius polynomials off S union S^c union Q_t, unramified at the partners of the auxiliary places, with inertia on the selected block given by the diamond character. In particular at each Taylor–Wiles place, with suitable choice of a tame generator tau_v and Frobenius phi_v,

    r_t(tau_v) = 1 + ([delta_v]-1) E_v,                               (8.1)

where delta_v is a chosen generator of the local diamond group and E_v is the spectral projector of r_t(phi_v) lifting our chosen one. It is the idempotent from the coprime factorization and need not be rank one. For Q_0 use [ACC, Theorem 2.3.7] for S union S^c. Omitting any extra finite set in the determination of the residual spherical system is harmless by Chebotarev. The hypotheses on the level and field for [M, §7.2] hold by §2, the choices of §7 and the two complete pairs in A.

Apply [ACC, Theorem 3.1.1] with its S equal to S union S^c union Q_t union Q_t^c, and its R equal to B. The level is between the pro-residue-characteristic Iwahori and Iwahori at B and full at B^c minus B. Its output exceptional set T is **S union Q_t union Q_t^c**, removing precisely B^c minus B from the enlarged set. Thus in addition to the inertia polynomials at B the second lift gives unramifiedness and the actual spherical polynomials at B^c minus B. The first lift gives them at Q_t^c. The two exceptional sets intersect in S union Q_t. Combine the two actions as follows. Map their operator images to the common commutative image on underlying cohomology, adjoining the indicated auxiliary and B operators and taking the summands already specified. Extend the two error ideals and take their sum. The exponent is bounded by the sum of the two bounds. The lifts agree there up to conjugation in each local factor by the Frobenius polynomials and absolute residual irreducibility, so both sets of local assertions hold. Apply §§3–6 to this very quotient, using the level **before** specialization. In particular (3.3) holds with constants independent of t. In this step use the extended unitary exceptional sets only for the proof of the local equations. The lift itself is defined away from S union Q_t as above.

The map from the commutative image in the equivariant derived category to the underlying cohomology image has kernel of uniformly bounded nilpotence. A composite of more cohomology-zero maps than the length of the cohomological amplitude is zero by truncation, also equivariantly ([KT17, Lemma 2.5] in [ACC]). Pull back the preceding ideal. Its quotient is unchanged and the exponent increases by at most this fixed factor. Dualize and specialize in §8.2. Take the image of the operator algebra and quotient it by the **image** of the pulled-back ideal. Thus we have a homomorphic image of the upstairs quotient. In particular the representations and (3.3) pass to it. At B the inertia polynomials become exactly the prescribed ones by [ACC, (2.2.7)] and our specialization, and the image of Z in Delta_t acts trivially. This procedure requires no flatness of specialization of a subalgebra of operators.

Take T_t to be the image on C_t of just the spherical Frobenius polynomials off S union Q_t and O[Delta'_t]. Intersect the error ideal with this image and call it I_t. Likewise use the primed notation. The representations descend to T_t/I_t by Carayol's lemma as in [ACC, §6.5], since the residual representation is absolutely irreducible and traces lie there by Chebotarev. Concretely, choose residual matrices of group elements giving a basis of M_n(k). The invertible trace pairing expresses the other matrices in this basis over the small trace ring. The resulting matrix algebra splits by lifting matrix units over that complete local ring. This works in a product of the larger local factors as well, with the same residual bases after conjugation. All required relations, including (3.3), descend by injection and invariance under change of framing. We have surjections R_t -> T_t/I_t by the generators. No crystalline condition at p has been imposed on R_t.

### 8.4. The patching input and output

Use [ACC, §6.4.1] with q diamond variables in place of nq, as in [M, §8]. The quotient bound and perfect complexes were verified above. The unframed R_t and the S-framed rings on both sides agree modulo varpi and augment to their base rings. Use n^2|S|-1 framing variables. We recall why compatible choices of the presentations (7.1) exist. Choose representatives of the universal deformations compatible modulo varpi and under augmentation. The two correcting conjugations agree on the overlap up to scalars, by absolute irreducibility. After adjusting the scalar, lift the matrices using the surjection to the fiber product over this overlap. For the generators take a minimal relative list at t=0, padded by zeros to length g. At t lift the list, using the zero positions for generators of the kernel on relative cotangent spaces. Each such kernel vector can be represented by an element of the ring kernel, by surjectivity on the defining ideals of the cotangent quotients. Choose these lists first modulo varpi and lift with the desired augmentation, again by the fiber-product surjection. Complete Nakayama gives (7.1). The relative generator bound at t=0 also follows by augmentation. These arguments are unchanged by quotienting the central diamonds.

The spherical images on reduction are identical. Under augmentation the images lie in the base images and surject onto their quotients by the base error ideals, since the omitted finite set of Frobenius polynomials is unnecessary for generation of a residually absolutely irreducible deformation ring. The maps from the rings in [ACC, §6.4.1(5)] and on augmentation agree after quotient by the sums of the indicated errors: check on the dense set of Frobenius coefficients away from the combined exceptions and on the diamonds. This supplies precisely the compatibilities there.

Put

    S_infty = O[[Y_1,...,Y_{n^2|S|-1},T_1,...,T_q]],
    R_big   = R_big^loc[[X_1,...,X_g]],     R_good = R_good^loc[[X_1,...,X_g]],
    D0      = dim S_infty - l_0 = 1 + n^2|S| + q - nf.

The last q parameters are in the convention that the selected generator at index i is 1+T_i. There are primed analogues over the same S_infty. We have dim R_good=D0 by [W, Lemma 3.2.4]. Patch as in [ACC, §6.4.2, Propositions 6.4.12 and 6.4.17]. Thus C_infty is perfect over S_infty and T_infty is a finite S_infty-algebra acting faithfully in its derived endomorphisms, with a quotient by a nilpotent ideal I_infty admitting a surjection from R_big. Its spectrum identifies with the support of cohomology, by the same ghost bound. The two reduced complexes modulo varpi are identified with the same operator image, and the two R_big/varpi actions agree modulo the sums of nilpotent errors as in Proposition 6.4.17. At augmentation the complex and the support maps return to the base ones, including the compatible maps from the presentation rings. Use the maps from S_infty into the patched source given by lifting the framing and diamond images at finite stages, as in [ACC, Remark 6.4.14 and Lemma 6.4.15]. In particular every point lifted from the base global ring by the base presentation, with frames augmented, has all the Y and T variables zero.


## 9. Independent moving inertia

We prove the key statement on either patched algebra. Denote T_infty/I_infty by T*. For every prime y of T* with

    dim T*/y >= D0-1,                                                  (9.1)

all the local ideals J_w,I_{j,w} above vanish modulo y. Dimensions here are dimensions of closures in the complete local spectrum, including the valuation parameter where present.

### 9.1. Passing the multiplier identity through patching

Let F^nor be the normal closure over Q and let U be the nonprincipal ultrafilter used in [ACC, §6.4.2]. For each t use the universal matrices over R_t, mapped into T_t/I_t, with the residual basis fixed. We have a homomorphism

    product_U G_F  ->  GL_n(T*)

by taking entries in the patching quotients. More explicitly, for each open ideal J of S_infty, for U-almost all t use the maps to the finite endomorphism images after introducing the frames and reducing by J, modulo their error ideals. This is the construction of T(J,infty)/I(J,infty) in [ACC, Lemma 6.4.9 and Proposition 6.4.12(3)]. Their sizes for fixed J are bounded, since the minimal free complexes have ranks given by the fixed augmented mod-varpi fiber. Products and matrix inversion commute with these maps, and the images are compatible on passage to smaller quotients. The inverse limit is T*. No continuity for a topology on the abstract ultraproduct group is needed. On the fixed local deformation rings the maps are the ones in §8.4 with the corresponding framing conjugations. Equations invariant under change of basis can be tested with either choice of matrices.

For h in G_{F^nor} use the coordinates

    h_sigma = sigma^{-1} h sigma,     sigma in G_Q/G_F,

choosing representatives, the identity among them. Use the tuples of the matrices at h_sigma, the fixed s and psi at these elements, and epsilon(h). For fixed data in O take ultralimits by compactness. Write q(h)=epsilon(h)^{-1}, and form the product L_j(h) by the formula defining L_j(l), replacing the conjugate Frobenii by this tuple and the parameter l by q(h). Use all the embeddings in the product. In a conjugate-dual coordinate the conjugate element corresponds to the paired embedding up to inner conjugation in G_F. This holds also for sequences. Formula (3.3) gives

    L_j(h)^C (J_w+I_{j,w})^C = 0 in T*                                (9.2)

for **every sequence** h in product_U G_{F^nor}.

Indeed, at each fixed t before patching the product expression is continuous on G_{F^nor} and invariant under G_Q-conjugation by permutation of the coordinates. Geometric Frobenii at split rational primes outside the finite exceptions are dense there up to this conjugation. To check this use finite Galois extensions over Q containing F^nor: the required conjugacy classes map to the identity on F^nor. Every such Frobenius has the coordinate interpretation in (3.3), with norm l. Thus the relations hold for every h at this t. Now substitute h_t independently at each t and pass to the finite patching quotients. The exponent and the local ideals are fixed. In particular this argument does not require a Taylor–Wiles prime itself to be an unramified test prime.

### 9.2. The dimension cost of torsion

Work over an algebraic closure K_y of the fraction field of T*/y. For each basis projector of §7 at least one of its l_0+2 indices i has 1+T_i of infinite multiplicative order in K_y. Otherwise the contraction of y to S_infty contains l_0+2 relations

    (1+T_i)^{a_i}-1=0,             a_i positive integers,

in distinct parameters. The quotient by these relations has dimension at most dim S_infty-(l_0+2). Each polynomial is regular of positive finite order in its own variable modulo varpi (use Weierstrass preparation), so this assertion also covers orders divisible by p. By finiteness over S_infty this contradicts (9.1). This calculation works in both characteristics.

### 9.3. Generating the separate general linear groups

For an index i just obtained, take the sequence of tame generators tau_{v_t} in (8.1), for the i-th place of Q_t, with lifts at which the residual projector is our specified one. These elements belong to G_{F^nor} since the rational primes are unramified in F^nor. All coordinates for s, psi and epsilon are trivial on them, by avoidance. For the variable n-dimensional representation the identity embedding gives

    1 + T_i E_i

with E_i an idempotent reducing to the selected basis member. Indeed take the ultralimit of the spectral projectors in (8.1), or use polynomial idempotent lifting for the two coprime factors. All **other** embeddings give identity. To check this, fix the place above the rational prime defining tau_{v_t}. The embeddings inducing v_t at this place are counted by [F_{v_t}:Q_{l_t}]=1, where l_t is the prime below v_t. Every other embedding induces a different place over l_t. The Galois representation at finite level is unramified there since there is only one member of Q_t at that rational prime, and none in S. In particular this includes the partner v_t^c. The use of degree one, rather than just splitting over F^+, is essential to this count.

The Zariski closure of the powers in this coordinate contains the torus

    x -> 1+(x-1) E_i,               x in G_m,

by infinite order. As we run over the n^2 basis projectors their lifts are still a basis over K_y: the determinant of the matrix of entries is a unit already over T*, by reduction. The product map from these n^2 tori to GL(n) has surjective differential at the identity, since the tangent vectors are E_i. It is dominant, in either characteristic. Hence we obtain the full GL(n) in just this coordinate of the closure, with all other coordinates fixed at identity. Conjugate the sequences by each fixed sigma in G_Q to put this group in each other coordinate, choosing representatives equal to the conjugating elements there. We obtain the entire direct product of the GL(n)'s, leaving the fixed data trivial. Equivalently this is the closure of the subgroup generated by those inertia sequences and their indicated conjugates.

### 9.4. Making the multiplier nonzero

Multiply a fixed geometric Frobenius at l_* by this subgroup. In its closure all GL(n) coordinates are arbitrary, and the auxiliary data and q(h)=l_* stay fixed. The auxiliary Frobenius has distinct roots modulo varpi at every coordinate. Their P-th powers remain distinct modulo varpi, and ratios avoid l_* modulo varpi since l_*=1 mod p. These are unit conditions and persist over K_y. The other roots in (3.2) can be chosen on diagonal matrices as independent nonzero variables in each GL(n) coordinate. In a single block of (3.2) they come from different variables in two distinct paired coordinates, by scalar multiplication or scalar multiplication after inversion. Consequently none of the forbidden equalities of IV for pairs of different indices is an identity in these variables. The product of the finitely many factors is nonzero as a Laurent polynomial, even in characteristic p. Thus L_j is nonzero somewhere on the closure, hence on an actual sequence. We can do this for both j simultaneously if desired. Applying (9.2) at such a sequence proves the statement preceding §9.1.

Notice why the auxiliary monomial block was chosen split with distinct roots at just one fixed prime. In the absence of this choice, the moving inertias, on which the fixed auxiliary representation is trivial, would give no way to separate two of its roots.


## 10. Dimensions and Euler characteristics

Call the closed support in Spec R_big simply X, and use primes for the corresponding data with distinct characters. We make the arguments on X without any assertion that R_big has the desired dimension.

### 10.1. Large primes

Every prime of X of dimension at least D0-1 lies in the zero locus of the fixed local ideals by §9. In characteristic zero it belongs to Spec R_good. Indeed apply the characteristic-zero calculation following (3.3) at all integral characteristic-zero points of its closure. Such points are dense in this complete local domain after inverting p, by the Jacobson property for generic fibers of complete Noetherian local O-algebras with finite residue field (equivalently the characteristic-zero point criterion used for framed lifting rings). Thus the defining ideals of the crystalline factors vanish.

At a prime containing varpi apply RA, §5 to each J_w. The dimension of its closure is bounded by

    sum_{w|p} (n^2+[F_w:Q_p] n(n-1)/2) + |B| n^2 + g = D0-1.           (10.1)

Here we use the tame special fiber dimensions of [ACC, §6.2], the completed tensor product over k and the g power series variables of (7.1). This gives the bound even if the point is on a component of a torsion condition which has no crystalline lift. The same argument on the primed side gives

    dim X, dim X' <= D0,       dim X/varpi, dim X'/varpi <= D0-1.

In particular **every** component of the support of dimension D0 is an entire component of the corresponding good ring. We have not divided a torsion relation by a nonunit, nor claimed that all primes of X satisfy the exact crystalline condition.

### 10.2. The comparison component

Take the augmentation point x from r_iota(pi) with trivial tame characters. This is a characteristic-zero point with one-dimensional closure, in X by §8.4 and [ACC, Lemmas 6.4.15–16]. At the augmentation prime a of S_infty, the fiber of C_infty is nonzero and concentrated in an interval of length l_0 (difference of end degrees). This follows from [ACC, Theorem 2.4.10] exactly as for [W, Theorem 3.2.5], since our characteristic-zero base fiber is the non-Eisenstein summand at the indicated Iwahori level. The assertion concerns the entire localized fiber and uses absolute irreducibility to exclude Eisenstein systems.

We recall the depth argument of [C, Proposition 5.4.2(1)]. The regular local ring (S_infty)_a has dimension dim S_infty-1. The localized cohomology is supported in dimension at most D0-1 by §10.1 and finiteness over S_infty (each chain ending at a can be extended one step to the closed point). Thus the perfect complex, of minimal length at most l_0 by its fiber, has cohomology in just the top degree, a Cohen–Macaulay module of dimension D0-1 by the perfect-complex lemma [CG18, Lemma 6.2] used there. Equivalently, dualize and use the Ext vanishing below codimension l_0, then use Auslander–Buchsbaum. A regular sequence of this length in a stays regular after localizing at x in the finite algebra, since the module there is nonzero. It follows that x lies on a component of X of dimension D0. Call it C_a. At its generic point the alternating length of the cohomology over the localized operator algebra is nonzero, since only that top degree remains. This component belongs to the good ring by §10.1.

### 10.3. Transferring an alternating length

We include the commutative algebra needed here, because X could have extra smaller components. Let z be a generic point of the special fiber of the good ring, of dimension D0-1. At z there is at most one strict generalization **in X**. In fact any such generalization has dimension >=D0, hence is the generic point of a good horizontal component by §10.1, and [W, Lemma 3.2.4(2)] gives uniqueness. This applies equally on the primed side. We identify prime sets via the nilpotent quotients and the surjections in §8.4.

Define e_z to be the alternating length of the cohomology of C_infty modulo varpi localized at z, with zero for empty support. These modules have finite length there, by (10.1). If eta is the indicated unique strict generalization in X, then

    e_z = length_{(T_infty)_z} ((T_infty/eta)_z / varpi)
                   * sum_i (-1)^i length_{(T_infty)_eta} H^i(C_infty)_eta.    (10.2)

If there is no such eta, e_z is zero. Indeed reduction gives the difference of lengths of M/varpi and M[varpi] for each localized cohomology module M, with alternating signs. The difference is additive by the snake lemma. In a prime filtration the closed residue field gives zero. Every remaining factor is the one-dimensional local domain from eta, giving the positive length displayed, and its multiplicity is the length at eta. This proves (10.2) even with nilpotents or a vertical component at z.

The values e_z are equal for the two sides at corresponding points. To see this, [ACC, Proposition 6.4.17] identifies the reduced complexes modulo varpi and the common operator image acting on them. Length on either side is the length over this common image at the corresponding prime, since the maps to the image are surjective. The identification of primes on the cohomological support via R_big/varpi is the same on both sides: the actions agree on cohomology modulo the sum of the two nilpotent ideals. Quotienting by this sum keeps the support by Nakayama. More explicitly, two operators arising from a common element of R_big/varpi differ on cohomology by a map into that nilpotent-ideal multiple. Commutativity shows their difference is nilpotent on cohomology. This argument identifies the primes without replacing the length of a module by that of its quotient by a nilpotent ideal.

Now let C_r be any component of Spec R_good through the augmentation point from r. By connectedness and [W, Lemma 3.2.4(4)] it has the same crystalline component as C_a. By parts (3),(5) of that lemma, generic points z_a,z_r of their respective special fibers generalize on the distinct-character side to the same generic point eta'. All these assertions persist on adjoining the g power series variables. Apply (10.2) at z_a. Its value is nonzero by §10.2. On the primed side this forces eta' to lie in X' with nonzero alternating length. Its entire closure then lies in X', in particular z_r. Apply (10.2) at z_r on that side and transfer back. This forces the generic point of C_r to be in X. Hence C_r lies in X, as required.

This proof only uses the uniqueness of a possible horizontal generalization at the indicated special points. It does not assert that the support is pure or that every component of the two unrestricted local rings has the expected dimension.

## 11. Conclusion and variants

The target point in §10.3 lies above the augmentation a by [ACC, Remark 6.4.14 and Lemma 6.4.15]. It belongs to the characteristic-zero augmented support by the Tor argument of [C, Corollary 5.4.3]. Explicitly the top cohomology module surviving at the point has nonzero tensor with the residue field downstairs by Nakayama and the top term survives in derived reduction. The support map on that fiber is the base map by [ACC, Lemma 6.4.16]. Thus [ACC, Theorem 2.4.10] gives a regular algebraic cusp realizing r, unramified at p and away from B, using the actual level description of §8.2. Repeat with A avoiding any given extra place, and use strong multiplicity one. This proves the prepared assertion.

Descend by [ACC, Proposition 6.5.13]. In a cyclic step the base-changed cusp is invariant by the Frobenius polynomials and strong multiplicity one, and the descended extension can be corrected by a character of the cyclic quotient since the Galois restriction is absolutely irreducible. At every place where the unramified conclusion is required, the descended automorphic monodromy is zero since it is zero on restriction. The semisimplified Weil representation is unramified by local-global compatibility away from p as in [ACC, §6.5.12], and at p by [A, Theorem 1.2.1] since r is crystalline. In the totally real case one can first make a CM quadratic extension split at the specified place and disjoint from the residual field, and apply the CM assertion to the base change of the descended cusp there. This also verifies the conclusion at primes ramified in the preparation. The theorem of §1 follows.

**Fixed-component version.** Use any fixed regular labelled Hodge type h_{tau,i}=lambda_{tau,i}+n-i, requiring pi of weight lambda, with the corresponding crystalline connectedness. Suppose that in the preparation of §2, at all the remaining non-p places of ramification the points r_iota(pi) and r are on a common component of the unipotent framed ring and the comparison point is on a unique component there. Then the same conclusion holds in weight lambda. In particular this applies if both the automorphic local parameters of pi and the local Galois representations of r have finite inertia and zero monodromy away from p, so that all these places can be removed by preparation.

Indeed use just the trivial tame choice. For fixed regular weight the characteristic-zero dimension and regularity of the crystalline factors are the same by Kisin [Kis08, Theorems 3.3.4, 3.3.8] as in [W, proof of Lemma 3.2.4]. The dimension argument through §10.2 is unchanged, including the vertical estimate. At A the unramified point of the comparison is on the unique unramified component locally. Indeed its unramified Satake parameter is generic by local genericity of a cusp, so no ratio equals the norm. The monodromy relation then forces N=0 in a neighborhood, and the unramified ring is formally smooth in the Frobenius matrix. The target also belongs to the unramified locus, which is irreducible. Thus the unique component through the comparison in the product contains the target by the hypotheses and the component product argument of [W, proof of Lemma 3.2.4]. No switching in §10.3 is needed. Descent is unchanged.

**Exact scope.** The arbitrary change of tame components in the main theorem uses generic reducedness of the weight-zero crystalline special fibers from [W]. The proof of the fixed-component version has no corresponding requirement in regular weights. Neither proof constructs a comparison cusp from a general residual representation, or removes the adequacy condition. In applications to a symmetric power one must still exhibit the comparison and check the local components and residual image for that power.
