# The fibres of the GL(2) by GL(3) transfer over a number field

## 1. Results and scope

Work over an arbitrary number field F. Use unitary cuspidal automorphic representations, writing P,Q for rank two and T,U for rank three. Products denoted by the boxed times symbol (here written *) are functorial tensor products, sums written + are isobaric sums, and juxtaposition with a character means twisting. Write d for central character and put

    A_P = Ad P,     S_P = (Sym^3 P)/dP,      C_P = (Sym^4 P)/(dP)^2.

Call P dihedral if it has a quadratic self-twist, tetrahedral if A_P is cuspidal with a cubic self-twist, and octahedral if S_P is cuspidal with a quadratic self-twist. Self-twists in these definitions are nontrivial. We call all other P non-solvable-polyhedral, using this expression to mean *outside* the three solvable polyhedral types. No Galois representation, algebraicity or Ramanujan hypothesis is imposed.

We classify the pairs giving the same Kim–Shahidi transfer

    P * T = Q * U.                                                     (1)

This is an inverse problem on the image of a known lift. We give a necessary and sufficient test, including the cases of noncuspidal outputs. An unavoidable equivalence replaces either input pair by (P chi, T/chi). In particular the result extends to essentially unitary inputs by first matching the total real norm exponent, then unitarizing the factors.

**Theorem A (different rank-two twist classes).** If just one of P,Q is dihedral, equality is impossible. Suppose neither is dihedral and Q is not a twist of P. Then (1) holds exactly in the following situation, up to the above equivalence.

* Both P,Q are outside the solvable polyhedral types, dP=dQ and Sym^3 P = Sym^3 Q.
* For the same Hecke character chi, T=chi A_Q and U=chi A_P.

The common output is cuspidal. For a deterministic test first check (dP)^3 (dT)^2 = (dQ)^3 (dU)^2, then replace (Q,U) by (Qrs,U/(rs)) with r=dQ/dP and s=dU/dT. This makes the respective central characters equal.

**Theorem B (cancellation and its exceptions).** For twist-equivalent rank-two inputs transfer the twist to the rank-three input, so Q=P. Suppose P is non-dihedral.

1. Outside the solvable polyhedral types, (1) holds exactly when T=U.
2. Every P * T has exactly the self-twists of T if P is outside the solvable polyhedral types. For every non-dihedral P it has no quadratic self-twist.
3. In the tetrahedral case take the tetrahedral field E/F of §5 with group A4, K=E^(V4). Unless both T and U are induced from K, (1) holds exactly when T=U. For T=AI_(K/F) chi and U=AI_(K/F) psi, (1) holds exactly when psi=chi^g lambda for g in Gal(K/F) and lambda any character of Gal(E/K).
4. In the octahedral case take the octahedral field E/F of §5 with group S4. Put K=E^(A4), M=E^(V4), H a Sylow 2-subgroup of S4, L=E^H and kappa the nontrivial character of H trivial on its cyclic subgroup of order four. Here V4 is the normal Klein four group. If one product is noncuspidal equality is equivalent to T=U. For cuspidal products the same holds unless both T_K and U_K are induced from M over K. In this last case write T=AI_(L/F) chi and U=AI_(L/F) psi, which is always possible. Equality holds exactly when at least one of the following tests succeeds.

       psi/chi = 1 or kappa,
       psi_M^g / chi_M factors through Gal(E/M),

   where g is any element of Gal(M/F) outside Gal(M/L). Superscripts on characters denote conjugation and subscripts denote base change. The second test is independent of the representative of the nontrivial double coset.

**Theorem C (dihedral case).** Write P=AI_(K/F) xi and Q=AI_(L/F) zeta for quadratic K,L. Put V=xi T_K and W=zeta U_L. For K=L, (1) holds exactly when V,W are conjugate under Gal(K/F), allowing the identity. For K different from L, (1) holds exactly when both products are cuspidal and V_(KL)=W_(KL). Cuspidality here can be tested by non-invariance of V and W over F, respectively.

**Theorem D (further functoriality).** Let P,Q be as in the first bullet of Theorem A, not related by a twist. Set w=dP=dQ, R=(P * Q)/w, J=P * A_Q=Q * A_P, C=C_P=C_Q. Then the following are automorphic transfers, with matching parameters at **every** place, including monodromy.

    A_P * A_Q          = R + C,                                       (2)
    P * J              = w (R + A_Q + C),                             (3)
    Q * J              = w (R + A_P + C),
    exterior square J  = w (1 + R + 2 C).                             (4)

Both R and J are cuspidal. The formulae are conditional only on the stated relations between the inputs. They do not identify J with a fifth symmetric power up to twist.

**Prior work.** Kim–Shahidi and Ramakrishnan–Wang give the original transfer and its cuspidality criterion. Ramakrishnan, [Recovering cusp forms on GL(2) from symmetric cubes](https://arxiv.org/pdf/1503.08242v1), Lemmas 2.1 and 2.2, already proves the implication from equal cubes to the equality defining J and equality of the normalized fourth powers. We include that implication for completeness. His Theorem A gives a pole and Corollary B assumes fifth-power automorphy. The main questions here go in the other direction and include cancellation for arbitrary GL(3) inputs. The proof of Theorem A for two non-dihedral factors uses a crossed Rankin pairing and positivity for the trace of the symmetric cube. For Theorem B the trace of P can vanish on a substantial set, even in the non-solvable-polyhedral case. We combine a sharp second moment on that set with a determinant argument and a rigidity argument in the equality case. The adjoint lifting theorems for GL(3) used below are recent external preprint results. The cancellation proof uses just the weak unitary isobaric transfer, with no classification of its cuspidal support. The no-quadratic-self-twist assertion uses only cyclic base change and the older cuspidality criterion.

## 2. Inputs and a useful positive pairing

We recall precisely what is used.

* [Kim–Shahidi](https://arxiv.org/pdf/math/0409607), Theorems A and B, give the tensor product and the symmetric cube with all local parameters. For non-dihedral P, by [Ramakrishnan–Wang](https://arxiv.org/pdf/math/0310163), Theorem A and Lemma 7.5, P * T is cuspidal unless T=chi A_P. In that case it is chi(P+S_P), of type 2+4 except in the tetrahedral case, where S_P=P eta + P eta^2 with eta a cubic self-twist of A_P. Dihedral P gives a cusp or type 3+3. We use Gelbart–Jacquet for A_P and Ramakrishnan, *Modularity of the Rankin–Selberg L-series, and multiplicity one for SL(2)*, Theorem M and Theorems 4.1.1–2, for the GL(2) product and twist criterion. In particular A_P=A_Q implies twist equivalence, and P * Q is cuspidal for non-dihedral P,Q in distinct twist classes.
* We use the classical cyclic base change and automorphic induction theorems of Langlands and Arthur–Clozel, including their cuspidality and fibre statements, together with strong multiplicity one for isobaric sums. For non-Galois extensions we use only cubic induction of *characters*, in the sense of matching unramified parameters as in [Gan](https://arxiv.org/pdf/2512.08307v3), §8.2, citing Jacquet–Piatetski-Shapiro–Shalika §14. We only need cases in which the Weil induction restricts irreducibly to the quadratic discriminant field. The induced form is cuspidal since its cyclic base change is cuspidal. Equivalently, one can apply the GL(3) converse theorem with character twists to the irreducible monomial parameter, whose twists have entire Hecke L-functions. Indeed no twist makes the inducing character trivial, by irreducibility.
* We use Kim's fourth symmetric power with the Kim–Shahidi cuspidality criterion. Thus C_P is cuspidal for non-solvable-polyhedral P. In the cases needed here it is unitary isobaric and matches at **all** places by the following extra argument. Write B_T for the GL(8) adjoint transfer of T. [Gan–Shin–Takanashi](https://arxiv.org/pdf/2612.41383v1), Theorem 3.8, Proposition 3.9 and Corollary 3.11, give the unitary isobaric transfer, and [Takanashi](https://arxiv.org/pdf/2612.41393v1), Theorem B, gives local Langlands compatibility at all places. For non-dihedral P the unramified identity B_(A_P)=A_P + C_P and isobaric uniqueness give the global decomposition. Cancel A_P at every place in the local adjoint identity. This avoids any exception at bad places in applying the original fourth-power theorem.

For unitary isobaric sums V,W write [V,W] for the multiplicity pairing, counting exact isomorphisms. Outside a fixed finite bad set take **all** pairs (v,j) with v finite and j a positive integer. Write t_V for the trace at the j-th power of the Satake class. Use the positive means

    E_s f = sum_(v,j) f(v,j) q_v^(-js)/j / log(1/(s-1)),    s -> 1+,

where q_v is the residue size. Write E if the limit exists. The Rankin–Selberg pole theorem and nonvanishing at 1 give

    E (t_V conjugate(t_W)) = [V,W],       E 1 = 1.                     (5)

Indeed the numerator is the logarithm of the incomplete L-function of V times the dual of W. For the diagonal the nonnegative logarithm converges for real s>1 by the Euler product and Landau's lemma, and elsewhere use Cauchy–Schwarz. At omitted finite places the local factors are regular and nonzero at 1 by the strict bound below 1/2 for the real exponents of generic unitary local components. Identity (5) requires no prime power estimate. Unitarity gives t_(V dual)=conjugate(t_V) even when V is not tempered. All subsequent inequalities involving a limiting mean follow by applying ordinary inequalities first at s>1. All our tests on local conjugacy classes are valid on their powers too.

A first consequence, also clear by rearranging four unramified factors, is

    [P * T,Q * U] = [P * (dual U), Q * (dual T)].                     (6)

A second is E |t_T|^4=[1+B_T,1+B_T]<infinity, since |t_T|^2=1+t_(B_T).

## 3. The crossed products

Assume P,Q non-dihedral in distinct twist classes and (1). Both products are cuspidal. Otherwise their rank-two constituents would be twists of P and Q respectively. Perform the determinant normalization of Theorem A, valid since r^3 s^2=1 gives (rs)^2=r^(-1) and (rs)^3=s. Write w=dP=dQ. By (6) the crossed products have pairing one. Either both are cuspidal and equal or both are noncuspidal, by the ranks of the constituents.

Suppose first that both are cuspidal. At (v,j) normalize the two rank-two matrices to determinant one by the same square root, and the two rank-three matrices likewise by the same cube root. Denote the traces by p,q and a,b respectively. Then p,q are real by unitarity, and dual normalized traces on the rank-three factors are the complex conjugates. Both tensor equalities give

    pa=qb,    pb=qa.

The second equality uses conjugation. Taking second and third exterior powers in the original equality gives

    (p^2-2) conjugate(a) + a^2 = (q^2-2) conjugate(b) + b^2,
    p(p^2+|a|^2-3)             = q(q^2+|b|^2-3).

These are just the exterior Cauchy identities. For the cube the two summands have traces p^3-2p and p(|a|^2-1).

Put h(p)=p^3-2p and D=(p-q)(h(p)-h(q)). If a=b=0, the last equality gives D=(p-q)^2. This includes every place with p^2 different from q^2. If p=q then D=0. In the only remaining case p=-q is nonzero and b=-a is nonzero. The exterior square gives p^2=2, so D=0. Thus D is nonnegative. Moreover

    (p^2-q^2)^2 <= 4 D,                                                (7)

since when p^2 differs from q^2 we have p^2+pq+q^2=3 and hence (p+q)^2<=4.

Yet E D=0. Indeed p^2=1+t_(A_P), whence E p^2=1, E p^4=2, and the analogous statements hold for q. Also pq is the trace of the rank-four cusp (P * Q)/w, so E pq=E p^3 q=E p q^3=0 by (5) and unequal ranks. But E (p^2-q^2)^2=2 since A_P,A_Q are distinct cusps. This contradicts (7).

Both crossed products must therefore be noncuspidal. Write U=chi A_P and T=psi A_Q. Their equal determinants give chi^3=psi^3. The crossed pairing is

    [(P+S_P)/chi, (Q+S_Q)/psi]=1.

No rank-two constituents can match. Hence S_P and S_Q are cuspidal and S_P/chi=S_Q/psi. Taking determinants gives chi^4=psi^4 as dS_P=dS_Q=w^2, so chi=psi and Sym^3 P=Sym^3 Q. Conversely this equality and the common twist give a positive pairing in (6), and both original products are cuspidal since the two adjoints are not twist equivalent. Indeed twist-equivalent self-dual determinant-one cusps of rank three are equal. If A_Q=A_P mu, then mu^3=1 and A_P=A_P mu^2 by duality, hence A_P=A_P mu.

The normalized exterior square of the common symmetric cube gives 1+C_P=1+C_Q by Clebsch–Gordan and strong multiplicity one. Octahedral P is impossible. Otherwise Q is also octahedral by the common cube, and by §5 the unique rank-three block in C_P is a quadratic twist of A_P, and similarly for Q. This again contradicts distinct twist classes. This proves the non-dihedral part of Theorem A.

### Proof of Theorem D

At any place work with the local parameter, using the Weil group times the algebraic SL(2) at a finite place. For each group element take a common square root of its determinant for P and Q, and denote the normalized traces again by p,q. Here they need not be real. The equalities for J and for the symmetric cubes give

    p(q^2-1)=q(p^2-1),       p^3-2p=q^3-2q.

Thus p=q or pq=-1 and p^2+q^2=3. In either case

    (p^2-1)(q^2-1) = pq + (p^4-3p^2+1).

This gives equality of characters in (2). It suffices because Frobenius-semisimple parameters in the Weil times SL(2) convention and archimedean parameters are completely reducible, as are their tensor constructions. In particular this argument keeps the entire SL(2) factor. To obtain (3) write J=Q * A_P and combine P with A_P, giving Q tensored with P+S_P=P+S_Q. Clebsch–Gordan gives Q tensored with S_Q equal to w(A_Q+C). Interchange P,Q for the other formula. Finally use

    exterior square(P tensor A_Q) = w (A_P tensor A_Q + 1 + C_Q)

and (2). All input equalities here are equalities of parameters by §2.

## 4. Self-twists and cancellation

For non-dihedral P set

    X=|t_P|^2,    A=t_(A_P)=X-1,    C=t_(C_P)=X^2-3X+1,
    t=t_T,     u=t_U,     x=|t|^2,     y=|u|^2.

**No quadratic self-twist.** If P * T is not cuspidal, this follows at once from the rank-two blocks in §2 and absence of quadratic self-twists for P. Otherwise a quadratic self-twist would give base change to the corresponding quadratic field K of type 3+3. But A_P and T remain cuspidal over K by odd rank, so P_K is non-dihedral cuspidal. Thus P_K * T_K is cuspidal or has a rank-two constituent by §2. This contradicts 3+3 by unramified compatibility of the product with base change. A dihedral input gives a quadratic self-twist of the product, completing Theorem A.

Now suppose P is outside the three exceptional types and P * T = P * U. If the output is noncuspidal, comparison of the unique rank-two blocks gives T=U. Suppose the output cuspidal and assume for contradiction T and U distinct.

**Determinants.** The character eta=dU/dT has square 1. We first show it is trivial. At each (v,j), let z be the ratio of the two rank-two roots. Equality of the tensor products means that the signed difference m of the two multisets of rank-three roots satisfies

    m(a) + m(a/z)=0    for every a in C^x.

A nonzero difference entails a finite alternating cycle of even length at most six, since its positive part has mass at most three. In particular wherever t_eta=-1 the order of z is 2,4 or 6, and X=2+z+1/z is 0,2 or 3. Therefore

    (1-t_eta)(1-A-C+AC)=(1-t_eta) X(X-2)(X-3)=0.

If eta were nontrivial the mean on the left would be 1, since A_P and C_P are self-dual cusps of different ranks larger than one. This proves the determinant assertion.

**Concentration at trace zero.** Let Z denote X=0. From (5) and cuspidality,

    E x=E Xx=1,     E X^2 x=2+[C_P,B_T],

since X^2=2+3A+C and E Ax=0. If the bracket vanishes, then

    limsup E_s 1_Z x <= E (1-X/2)^2 x = 1/2.                           (8)

If the bracket is nonzero then B_T contains C_P. On Z the five roots of C_P are 1,1,1,-1,-1. Thus among the nine ratios of the three roots of T the root 1 occurs at least four times (including the extra trivial summand of 1+B_T), and -1 occurs at least twice. More than the three diagonal ones forces a repeated root, and the presence of -1 then forces the triple to be a scalar multiple of (1,1,-1). The scalar has modulus one by the determinant. Thus x=1 on Z, and

    limsup E_s 1_Z x <= E (1-A+C)^2 / 9 = 1/3,

using A=-1, C=1 there. The same two bounds apply to y.

Off Z equality of product traces gives t=u. Hence E 1_Z |t-u|^2=2 by distinctness. The parallelogram identity and (8) force

    E 1_Z |t+u|^2 = 0.                                                 (9)

Here no separate existence assertion for the limits in (8) is necessary.

**The equality case.** On Z the rank-two roots are opposites. Thus the two triples of rank-three roots have identical multisets of squares. Pair them with signs. The signs have product one by equality of determinants. At any discrepancy of traces there are exactly two minus signs. The unchanged root has modulus one. Indeed if the roots are not all unitary, each triple has exactly one large and one small root, which are reciprocal conjugates by unitarity. These two signs must agree. It follows that |t+u|=2 at every discrepancy. By (9) the mean of the indicator of the discrepancy set is zero. Cauchy–Schwarz and the finite fourth moments from §2 now give E |t-u|^2=0, contradicting (5). This proves cancellation. Applying it with U a twist of T proves the remaining self-twist assertion.

### A local corollary

For the determinant step only, the even-cycle test has the following useful generalization. If a multiset of size n is convolved with a two-element multiset of ratio z, then equality after convolution implies equality before convolution unless z has even order at most 2n. Moreover if z has order 2r the ratio of the two determinants is a power of z^r=-1. This follows by separating alternating cycles and cancelling common roots. Thus all local anomalies in this comparison are torsion phenomena.

## 5. The finite projective fields

We give details to avoid requiring a global lift of a projective parameter to a two-dimensional Artin representation.

For tetrahedral P choose a nontrivial cubic self-twist of A_P and let K/F be its field. Then A_P is cyclic induction of a character lambda of K with orbit of length three. Self-duality makes inversion a permutation of this orbit commuting with the 3-cycle, hence the identity. The three characters are distinct nontrivial quadratic characters with product 1 by the determinant over K. They cut out a biquadratic E/K stable over F. The group over F is A4 by the nontrivial cyclic permutation of the three lines. The unramified A_P is the ordinary faithful three-dimensional representation of A4 by induction. In particular E is intrinsic. Indeed any two such finite models have the same character on a common Galois compositum by Chebotarev and thus the same kernel.

The base change P_K is cuspidal (rank two and cubic extension). From

    P_K * (dual P_K)=1+lambda+lambda^g+lambda^(g^2)

for a generator g of Gal(K/F), it has every character of Gal(E/K) as a self-twist. After the tower of quadratic base changes to E, P_E is the sum of two copies of the same character. Indeed its tensor with its dual consists of four trivial characters, and the multiplicity pairing forces this claim. We also see that at good primes with nonidentity Frobenius in Gal(K/F), t_P at the first power is nonzero, since t_(A_P)=0 on elements of order three.

For octahedral P let K/F now be the quadratic field of a self-twist delta of S_P. The base change of A_P stays cuspidal by its odd rank, that of S_P becomes noncuspidal, and P_K is non-dihedral cuspidal. Thus P_K is tetrahedral, giving the intrinsic A4 field E/K just constructed. Since A_(P_K) is invariant under Gal(K/F), E is Galois over F. Conjugation on A4 shows that the group over F is S4 or A4 times a group of order two. Indeed Aut(A4)=S4 and the kernel is the centralizer of A4, intersecting A4 trivially. If the kernel has order two it gives a direct factor.

The direct product would extend a cubic self-twist over K to a cubic character over F. Twisting A_P by that extension preserves its base change, so gives A_P or A_P delta. Determinants rule out the latter, while the former contradicts cuspidality of S_P. Thus the group is S4 and delta is its sign character.

In S4 let rho be sign times the standard representation of dimension three. It has determinant one, restricts to the above representation of A4 and is Ind_H kappa for H,kappa of Theorem B. To check induction, its character at identity, a transposition, a double transposition, a 3-cycle and a 4-cycle is respectively

    3, -1, -1, 0, 1.

On H its inner product with kappa is one, proving the assertion by degree. Cubic induction as in §2 realizes rho automorphically. Its restriction to K is the irreducible cyclic induction just identified, so cyclic base change and the determinant force it to be A_P. The formula C=A^2-A-1 for traces now gives

    C_P = rho_2 + delta A_P,                                           (10)

where rho_2 is the irreducible two-dimensional representation of S4/V4=S3, automorphic by quadratic induction. Indeed the character on the five classes is 5,1,1,-1,-1. This proves the assertion used in §3. Here M=E^(V4) is the normal closure of L=E^H over F, and M/K is the cubic field for the tetrahedral calculation over K.

## 6. Tetrahedral and octahedral cancellation

### Tetrahedral case

Base change (1), with Q=P, to K. The two rank-three inputs over K must either both be cuspidal or both be noncuspidal. Indeed a noncuspidal one is the sum of three characters, giving three rank-two blocks, whereas a cuspidal one gives type 6 or 3+3 since P_K is dihedral.

In the cuspidal case T_E,U_E stay cuspidal since E/K is a tower of quadratic steps. From the repeated character description of P_E, we have T_E=U_E. Thus U_K=T_K lambda for a character lambda of Gal(E/K). For example the pairing over E is the sum of the four pairings over K with such twists, by factoring the incomplete Rankin product for abelian base change. This lambda is unique since T_K has no quadratic self-twists. The conjugation action of Gal(K/F) therefore fixes it, forcing lambda=1. By cyclic base change U=T eta for a character eta of Gal(K/F). At all good first powers off the split primes of K, t_P is nonzero, so t_T=t_U. At the split primes the same is automatic. To conclude without a prime-only estimate, this argument applies verbatim to j-th powers, distinguishing whether the j-th power of Frobenius in Gal(K/F) is trivial. Thus (5) gives T=U.

In the other case write T and U as in the theorem. On restricting to E their multisets of three characters agree because P_E is a repeated character. Hence psi equals a conjugate of chi times a character of Gal(E/K). The converse follows by the projection formula for cyclic induction and the self-twists of P_K. This proves Theorem B(3).

### Octahedral case

If an output is noncuspidal the unique rank-two block gives the assertion as before. Otherwise base change to K. Both T_K and U_K are cuspidal. By the tetrahedral case either T_K=U_K or both are induced from M over K. In the first alternative U=T or T delta and §4 excludes the second possibility in an equality.

Suppose both are induced from M over K. We check the stated descriptions over F. The three distinct inducing characters for T_K form an orbit under Gal(M/K) stable under Gal(M/F), because T_M comes from F. The involution in Gal(M/L) fixes one of the three. By cyclic character descent it has the form chi_M for a character chi of L. The induction of chi to F restricts over K to the induction of chi_M, by the single double coset and intersection M. This is cuspidal. Thus the non-Galois cubic induction of §2 gives T or T delta, and one absorbs delta by twisting chi over L if needed. Likewise for U.

Write I(chi)=Ind_(W_L)^(W_F) chi using global Weil groups. The required pairing is

    [P * T,P * U] = dim Hom_(W_F)(I(psi),(1+rho) tensor I(chi)).         (11)

To justify this with no Artin conjecture, the unramified Rankin parameters on the left are the parameters of (1+rho) tensor I(chi) tensor dual I(psi). All factors are sums of monomial representations and tensoring preserves this property by the orbit decomposition on a monomial basis. Thus the incomplete L-product is a product of unitary Hecke L-functions by induction, with pole order the invariant dimension by Frobenius reciprocity and nonvanishing. This also works for infinite-order characters.

There are two double cosets for W_L in W_F. The identity coset contributes the multiplicity of psi/chi in 1+rho restricted to W_L. Its one-dimensional constituents are exactly 1 and kappa, each once. Indeed the restriction of rho to H consists of kappa and the two-dimensional irreducible, as seen from the character table (the central double transposition acts with trace -1). The other coset has intersection W_M, and contributes the multiplicity of psi_M^g/chi_M in 1+rho restricted to W_M, by Mackey and reciprocity. This restriction is the regular representation of V4=Gal(E/M), giving the second test. Changing g on either side by Gal(M/L) preserves the test by invariance of both restricted characters and normality of V4. Since the products are cuspidal the pairing is 0 or 1, proving the criterion.

## 7. Dihedral inputs

By the projection formula and unramified uniqueness the products are AI_(K/F) V and AI_(L/F) W with the notation of Theorem C. The inducing forms are cuspidal since a quadratic base change preserves rank-three cuspidality. If the fields agree, the Rankin pairing is the sum of the two pairings of V with the conjugates of W, by cyclic base change. A positive pairing is exactly the claimed conjugacy, which also suffices.

For distinct fields the incomplete Rankin product equals the one over KL of V_(KL) times the dual of W_(KL). This follows directly on good Euler factors by base change and the projection formula for induction, since the two quadratic subgroups have one double coset. Both base changes are again cuspidal. The pairing is thus at most one, and equals one exactly in case of isomorphism there. Equality of the original products would force their common squared multiplicity norm to be one. Conversely if both are cuspidal this one pairing suffices. This proves Theorem C.

## 8. What remains for the fifth power

In the different-twist case of Theorem A let p,q at unramified powers be normalized as before. The candidate for Sym^5 P is w^2 J. Its normalized trace subtracted from the desired trace is

    p^5-4p^3+3p - p(q^2-1)
       = 0                         if p differs from q,
       = p(p^2-1)(p^2-4)           if p=q.                             (12)

The first line uses pq=-1, p^2+q^2=3. Thus the obstruction persists on the *agreement* set. Equality on the other set, or the rank-nine transfer (2), alone does not give an automorphy theorem for Sym^5. At every place a proof of vanishing for all elements in the corresponding local parameter group would identify the full desired parameters by the character argument of §3.
