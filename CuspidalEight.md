# A cuspidality criterion for the tensor product of GL(2) and symplectic GL(4)

26 December 2026

## 1. The result

Let F be a number field. Use unitary normalization and write P for a cuspidal automorphic representation of GL(2) and S for a cuspidal automorphic representation of GL(4), both unitary. Suppose S is of symplectic type with multiplier mu, so the partial L-function of its exterior square twisted by the inverse multiplier has a pole at one. Write * for a tensor transfer in the sense of almost all Satake parameters and + for isobaric sum. Put

    w = omega_P,     U_P = Ad P,     C_P = (Sym^4 P) / w^2,     T = P * S.

Chenevier–Gan [CG, Theorems 5.3 and 6.9] give the weak tensor lift. We determine when it is cuspidal, over **arbitrary** number fields, with no restrictions on the central characters beyond the indicated symplectic type. The statement for GL(2) by GL(3) is due to Ramakrishnan–Wang [RW, Theorem A]. The new obstacle in the next degree is that the rank-eight transfer could split into two cusps of rank four, neither accessible by a lower-degree test.

**Theorem 1.** There is a unique unitary isobaric T. If P is non-dihedral, T is cuspidal except precisely in the union of the following two cases.

1. S is a twist of the symmetric cube of P.
2. S = P * D for some dihedral GL(2) cusp D.

In case 1, if S = chi Sym^3 P, the answer is

    T = chi (Sym^4 P + w Sym^2 P).

In case 2 it is

    T = w (D + U_P * D).

The alternatives can overlap. In particular for non-dihedral P the partition 4+4 **never occurs**. If S has no nontrivial self-twist then only case 1 is possible, and the partition there is 3+5.

If P is induced from a character xi of a quadratic extension K/F with involution c, then T is cuspidal if and only if S_K is cuspidal and

    S_K tensor (xi / xi^c) is not isomorphic to S_K.

Here a subscript on a global representation denotes cyclic base change. In particular T is cuspidal for **all** dihedral P if S has no nontrivial self-twist.

We prove the theorem with weak lifting alone. We do not require a comparison between different constructions of the ramified local transfer.

**Theorem 2 (recognition of a fourth symmetric power by a pole).** Let U and V be self-dual cusps of GL(3) and GL(5) of determinant one. Let P be any GL(2) cusp with U_P = U. For the partial degree-thirty Euler product with unramified representation

    standard_3 tensor exterior-square_5,

the function L^bad(s,U x exterior-square(V)) has meromorphic continuation. At one it is holomorphic and nonzero unless V = C_P, in which case it has a **simple pole**. Here “bad” means omission of a sufficiently large finite set including the infinite places. Neither a GL(5) exterior-square transfer nor the general GL(3) by GL(5) transfer is assumed. There always exists such a P by adjoint descent, and its twist class is unique.

The key to the cuspidality assertion is to regard a rank-four summand as a relation on three rank-two inputs. It can then be read in three ways. Forcing the *other* rank-four summand in each reading, and repeating this a bounded number of times, restricts the allowed eigenvalues. There is an integer polynomial nonnegative on the resulting local configurations whose global Rankin mean would be -3. We give the entire short-relation calculation, including the exceptional configurations and a reproducible integer check. This test allows nontempered Satake parameters and uses powers of primes as well as primes.

## 2. Inputs and elementary reductions

Use the usual isobaric strong multiplicity one and the pole and nonvanishing theorems at one for partial Rankin–Selberg L-functions of unitary cusps. Use Ramakrishnan's GL(2) tensor product, cuspidality and adjoint twist criterion [R], the Kim–Shahidi GL(2) by GL(3) product and symmetric cube [KS], Kim's symmetric fourth and exterior square [K], and [RW]. We recall a few consequences to fix the exact conventions.

* A pair of non-dihedral rank-two cusps has cuspidal product unless the two are twist equivalent. The adjoint of a non-dihedral cusp is a self-dual cuspidal representation of degree three with trivial determinant. These adjoints agree exactly on twist classes. A dihedral adjoint is a quadratic character plus an isobaric representation of degree two.
* If P is non-dihedral and M is a GL(3) cusp, then P * M is cuspidal unless M = chi U_P, and in that case
  P * M = chi (P + (Sym^3 P)/w). This follows from [RW, Theorem A and Lemma 7.5] and Clebsch–Gordan. The possibly noncuspidal symmetric cube causes no exception to this formula.
* For the symplectic S there is a discrete generic orthogonal parameter V of degree five and determinant one with
  $$
  (\wedge^2 S)/\mu = 1 + V.                                             \tag{1}
  $$
  In particular V is a unitary isobaric sum of **distinct** orthogonal cusps and omits the trivial character. This is the Sp(4) restriction in [GT, §§5–7, especially the last paragraph of the proof of Proposition 6.1.3]. Kim's unitary isobaric exterior square rules out a nontrivial Arthur SL(2). Simplicity of the pole gives the last assertion.
* Conversely any self-dual cuspidal V of degree five and determinant one occurs in (1). Indeed it is a simple generic Sp(4) parameter. Use Arthur's multiplicity formula, lift a member to GSp(4) by Hiraga–Saito, and take its degree-four transfer. The general-type assertion and cuspidality are precisely the calculation in [GT, proof of Theorem 8.1.2, pp. 43–44 of the manuscript], or [Xu, §4.1]. No additional local assumptions are used once the degree-five parameter is simple.
* If a GL(4) cusp L has orthogonal type with multiplier d and determinant d^2, then
  $$
                        L=Q*R,\qquad \omega_Q\omega_R=d                 \tag{2}
  $$
  for GL(2) cusps Q,R. This is [GT, Proposition 6.1.3(1),(3)], including the specified multiplier. Choose the inputs unitary by opposite norm twists if needed.

We use cyclic base change and automorphic induction with the usual fibre and cuspidality theorems of Arthur–Clozel. In particular every odd-degree cusp stays cuspidal over any quadratic extension. A non-dihedral P stays non-dihedral cuspidal there, by its adjoint.

**Lemma 3.** V in (1) is cuspidal if and only if S has no nontrivial self-twist. In this case over every quadratic extension E/F, S_E remains cuspidal of symplectic type and has no nontrivial self-twist.

**Proof.** Any self-twist has order dividing four, so it suffices to consider quadratic self-twists. If S has one, its base change to the associated quadratic field splits into two rank-two cusps. Its exterior square has two character summands and a tensor of rank two by rank two, by unramified calculation. Thus V cannot be cuspidal, as otherwise V would remain cuspidal there.

If V contains a character eta, it is nontrivial quadratic. By (1), the exterior square of S twisted by (mu eta)^(-1) has a pole at one. Hence S has that similitude too and is invariant under eta. This also follows by multiplying by the symmetric square, which has no zero at one by Shahidi's nonvanishing theorem.

The only remaining composite shape of V is 2+3. Denote the orthogonal cusp of degree two by D and its determinant by kappa. This character is nontrivial quadratic, since a GL(2) cusp of determinant one is symplectic. By duality D has the self-twist kappa. Over the corresponding quadratic field E it splits into a character and its distinct inverse, since self-duality permutes the conjugate pair and the determinant becomes trivial. Neither character is quadratic. If S_E were cuspidal it would have symplectic type with multiplier mu_E by (1) over E and the pole test. The degree-three block stays cuspidal. Yet the two distinct inverse characters in V_E violate discreteness of its orthogonal parameter. Thus S_E is noncuspidal. Finally, when V is cuspidal, both S_E and V_E remain cuspidal, the symplectic pole persists by (1), and the first argument applies over E. This proves the lemma.

## 3. The generic nature of the weak lift

Here is a justification of the precise weak input. It is enough for the main obstruction to suppose that P is non-dihedral and V cuspidal. In this section assume both. By [CG, Theorem 6.9] and the general-type GSp(4) packet [GT], the weak parameter of T is automorphic. A member of that packet is cuspidal, for instance the generic one from Gan–Takeda. Take the isobaric representative of the automorphic support, allowing real twists for the moment.

We explain why T is unitary isobaric. This detail can alternatively be obtained by the globally generic construction and Asgari–Shahidi. Here is an argument using only isometry-group classification after an auxiliary base change.

Take a quadratic extension E in which w and mu become squares of unitary Hecke characters after base change. To see existence, require E to be nonsplit at every place where either local character is negative on -1, a finite set, adding one place if empty. Weak approximation does this. On E both pulled-back characters are then trivial on all adelic signs. The two-torsion of the idele class group is the image of the adelic signs, since an element of E that is a square everywhere locally is a square. The subgroup of squares of the idele class group is closed, with the quotient topology from squaring, by the decomposition as a compact group times the positive reals. Thus a character trivial on two-torsion defines a continuous character on the squares by taking the original value on any square root. Extend it by Pontryagin duality.

Twist P_E and S_E to have trivial similitudes, with product of twists denoted by eta. Both twists are unitary. The projected parameters U_(P_E) and V_E are still simple cuspidal by Lemma 3 and odd degree. For the normalized pair use the **first step** of [CG, Theorem 5.1 and Corollary 5.2]. It gives a discrete representation on PGSO(8) with standard parameter U_(P_E) + V_E and with either half-spin Satake family equal to that of the normalized tensor product. Indeed this is the twisted endoscopic packet in [Xu, Theorems 4.1 and 4.6]. The two odd summands are distinct, neither of GL-type, the parameter is discrete generic, and the source has trivial common scalar character. The transfer can be chosen for the prescribed source by the uniqueness up to global multiplier twist in [Xu, Theorem 4.1(1)], since the twist transfers to the same twist of the target. The target has trivial scalar character and descends to PGSO(8). The two half-spin restrictions to the product of the spin groups of dimensions three and five both give the same tensor. This also explains why a choice of outer conjugacy causes no issue.

Triality is an automorphism of PGSO(8) preserving the discrete spectrum. The new standard parameter is therefore a discrete Arthur parameter on SO(8), with Satake family that of the normalized tensor product. Here we use the usual restriction to SO(8), equivalently the standard parameter as in [Ta, §4]. It is generic. Otherwise each unramified standard class would have an eigenvalue of absolute value at least q^(1/2), by a nontrivial Arthur SL(2) and unitary central characters of the cuspidal summands. Yet the largest absolute value for the GL(4) input is at most q^(1/2-1/17) by Luo–Rudnick–Sarnak. At infinitely many places the GL(2) input has all absolute values less than q^(1/17). Otherwise its trace has modulus at least q^(1/17)-q^(-1/17) almost everywhere, contradicting absolute convergence of its diagonal Rankin logarithm to the right of one. This proves genericity. Thus the normalized lift is unitary isobaric. By isobaric uniqueness it equals T_E twisted by eta. Cyclic base change of a unitary cusp is unitary isobaric and it preserves any added real exponent. This proves that all the real shifts in T vanish.

Every constituent of T has **orthogonal** type with multiplier d = w mu, and all are distinct. Indeed T is essentially self-dual with that multiplier by the unramified tensor identity. For partial Euler products we have
$$
 L(s,\wedge^2 T/d)= L(s,U_P)L(s,U_P\times V)L(s,\mathrm{Sym}^2 S/\mu).    \tag{3}
$$
This is exterior Cauchy and (1). The right side is regular and nonzero at one, by the unequal ranks, the symplectic type and the pole and nonvanishing theorems. On the left the factors are the exterior squares of the cuspidal summands and the pairwise Rankin products, with twist by the inverse multiplier. None vanishes there. Consequently there is neither a symplectic constituent nor a pair dual under d, including two copies of a self-dual-under-d constituent. The assertion follows. This argument bypasses any need for a general statement excluding characters in even orthogonal group transfers.

## 4. Inductions and low-degree summands

For dihedral P the product is automorphic induction of xi S_K, by the projection formula on Satake classes. Its cuspidality test is exactly the one in Theorem 1. When S has no nontrivial self-twist, Lemma 3 makes both tests automatic since xi and its conjugate are distinct.

Next let P be non-dihedral and S have a quadratic self-twist. Write S as induction of a rank-two cusp D' from the associated quadratic field E. Then
$$
                  T = \mathrm{AI}_{E/F}(P_E * D').                       \tag{4}
$$
If the inner product is noncuspidal, D' is a twist of P_E by a character and S=P*D with D induced from that character. The induced character gives a cusp D since D' and its conjugate are distinct. Conversely this case gives the indicated noncuspidal formula by Clebsch–Gordan.

If the inner product in (4) is cuspidal, it cannot agree with its conjugate. Here is the cancellation argument. Write [X,Y] for the multiplicity pairing of two isobaric sums, equivalently the pole order at one of their partial Rankin product with the second dualized. For distinct A,B of degree two over E,
$$
 [P_E*A,P_E*B]=[A,B]+[U_{P_E},B*A^\vee].
$$
This is the tensor identity in the Rankin logarithm. For the second term to be nonzero, B and A must be twists of one another by the GL(2) tensor criterion (two dihedral forms cannot give a rank-three block, by quadratic induction). Then a twist of the adjoint of A equals U_(P_E), so A is non-dihedral and the twisting character on the adjoints has cube one by determinants. It is trivial, since by duality its square is a self-twist, and hence so is the character itself. Thus A is a twist of P_E by [R]. This contradicts cuspidality of P_E*A. Apply this with A=D' and B its conjugate. This completes the proof in the presence of a self-twist of S and proves that all remaining cases have V cuspidal.

Suppose now P is non-dihedral and V cuspidal. A character cannot occur in T, by the Rankin pole test between P and a twist of the contragredient of S. For a cusp L of degree two or three we have
$$
                          [T,L]=[S,P^\vee * L].                         \tag{5}
$$
If L has degree two then S=P^vee * L. The rank-two input L must be dihedral since otherwise the exterior square divided by the product of the determinants is the sum of two cuspidal adjoints and has no character summand. A dihedral L would give S a quadratic self-twist. Thus this is impossible. If L has degree three, [RW] gives L a twist of U_P and S a twist of Sym^3 P. Conversely for such an S the tensor formula in Theorem 1 holds. Its two terms are cuspidal here, because the normalized fourth power is V. Indeed the symmetric cube has the alternating pairing of multiplier w^3, up to the square of its extra twist. This is the only possible similitude since S has no self-twist. Its normalized exterior square is 1+C_P. In particular (5) has the useful additional implication

> For any non-dihedral X, every degree-three constituent of X*S is a twist of U_X.

All the cases so far prove unitary isobaricity, and they leave just the shape 4+4 to exclude.

## 5. What a pair of degree-four summands would imply

Assume T=L+M with two cusps of degree four. By §3 both are orthogonal with multiplier d. Their determinants are d^2 times the same character kappa of order at most two, since the determinant of T is d^4.

**The discriminant is trivial.** Otherwise, at every good place with kappa equal to -1 divide the local matrices of P and S by square roots of their respective similitudes. Write p,p^(-1) for the normalized GL(2) eigenvalues, and write the normalized GL(4) multiset as two reciprocal pairs. Each normalized degree-four summand of T is orthogonal of determinant -1 and has eigenvalues 1 and -1. This uses local orthogonal type at good places, which also follows immediately from reciprocal pairing and determinant -1.

If p is not a square root of -1, the two pairs in S must therefore be the pair of p and its negative. This includes p=1 or -1, where a symplectic scalar eigenvalue has even multiplicity. For U_P + V the normalized eigenvalues in this case are
$$
        (1,p^2,p^{-2})\quad\text{and}\quad(1,-1,-1,-p^2,-p^{-2}).
$$
Their union is stable under negation. If p^2=-1, just one reciprocal pair in S is forced, namely the pair of p. Write the other pair as r and its inverse. Then U_P contributes 1,-1,-1 and V contributes 1 together with the two opposite pairs ±pr and ±p/r. The same negation invariance holds. Strong multiplicity one would give a self-twist by kappa of U_P + V, impossible by the two unequal odd ranks. This proves the assertion.

Thus both summands have factorizations (2). Write one of them as Q*R. We will use **both** factorizations. At every stage we may replace a rank-two input by a twist. For the following argument only its projective Satake classes matter.

**Permutation of the factors.** By the Rankin pairing
$$
       1=[P*S,Q*R]=[Q^\vee*S,P^\vee*R]=[R^\vee*S,P^\vee*Q].             \tag{6}
$$
For clarity, these identities use the same four traces in the partial Rankin logarithms, with contragredients in the indicated positions. All transfers used have already been shown to be unitary isobaric. Neither Q nor R is dihedral by (6) and the dihedral case already proved. They are distinct up to twist since Q*R is cuspidal. P cannot be a twist of R. Otherwise P^vee*R is a character and a twist of U_P. In the middle pairing of (6) the character cannot contribute. By the last assertion in §4 a twist of U_Q equals a twist of U_P. As in the cancellation argument these adjoints agree, so Q and R would be twists of one another. Interchange Q and R to prove the same for P and Q.

Now both right-hand degree-four factors of (6) are cuspidal. Therefore both Q^vee*S and R^vee*S have a degree-four constituent and must themselves have shape 4+4 by the exclusions of degrees one and two. Moreover, the exhibited factorizations use the correct multipliers since, for example,
$$
                  \omega_R/\omega_P = \mu/\omega_Q.
$$
Their complementary degree-four summands are again split by the discriminant argument. This step can be iterated to any fixed **finite** depth. In particular no transfer of a triple tensor product of GL(2)'s has been invoked.

## 6. Three local choices

Fix a good place and a positive power of its Satake parameters. We give a calculation uniform in both. Write the multiplicative group of nonzero complex numbers **additively** in this section. Use [x] for the unordered pair of x and -x, allowing repetition, or its label modulo sign. Put
$$
                    c(x)=\mathrm{value}(x)+\mathrm{value}(-x)
$$
where value converts an additive symbol back to the corresponding nonzero complex number. Thus c(0)=2. Let e be the unique nonzero element of order two, with c(e)=-2.

Normalize each two-dimensional matrix by a square root of its determinant, so the pair is [p]. Its projective label is [x]=[2p]. This is independent of the square root and twisting. The adjoint trace is 1+c(x), and the absolute square of the original trace is 2+c(x) by unitarity. In particular 1+c(x) is real and at least -1, even without temperedness.

Normalize S by a square root of mu, giving [m],[n]. Put
$$
       A=m+n,\quad B=m-n,\qquad
       v=1+c(A)+c(B),\quad f=(2+c(A))(2+c(B)).
$$
Here v is the trace of V and f is the absolute square of the trace of S. Changes in normalization or ordering act by signs and permutation of A,B. They have no effect on the test below.

For the label [x] of a rank-two input which as in §5 has a product with two split degree-four summands, each summand supplies a pair of rank-two labels [y],[z]. Record the unordered triple [x],[y],[z] with multiplicities. **The two triples at [x] have exactly the following three possible descriptions**, with square brackets suppressed on every entry.
$$
\begin{array}{ll}
 (x,x,A+B), & (x,x,A-B),\\
 (x,B,x+A), & (x,B,x-A),\\
 (x,A,x+B), & (x,A,x-B).
\end{array}                                                              \tag{7}
$$
Indeed the normalized tensor consists of four reciprocal pairs labeled by p+m,p-m,p+n,p-n. Partition into two sets of two pairs. A summand with pair labels i,j is a tensor of two normalized rank-two matrices by (2). Its two projective labels are i+j,i-j up to sign and permutation. Simultaneous negation of both reciprocal pairs in multiplicative notation adds e to both i,j and changes neither projective label. Thus square roots are harmless. The three partitions give (7), even when eigenvalues coincide, since each normalized tensor summand itself splits into reciprocal pairs.

For each triple in either column of (7), (6) requires it also to be one of the two triples in a row at **each** of its other entries, with an accompanying second triple there. Repeated labels pose no problem. The choice of a row for two different occurrences of one label need not be the same. We use this necessary local condition only to finite depth.

For a triple of projective labels x,y,z put
$$
 X=1+c(x),\qquad Y=1+c(y),\qquad Z=1+c(z).
$$
Define the following polynomial
$$
\begin{split}
 H={}&3(8+17v+17v^2-7f)+(49-52f+88v)(X+Y+Z)\\
     &+33(X^2+Y^2+Z^2)+70(XY+YZ+ZX).                                   \tag{8}
\end{split}
$$

**Local lemma.** H is nonnegative on every triple from §5, at all powers of all places outside a single finite set.

We give an exact proof in the next section. First see why the inequality solves the problem.


For a function on (place, positive power j) let E denote the limit as real s decreases to one of the sum with weights
$$
                    \frac{q^{-js}}{j\log(1/(s-1))}
$$
outside that finite set whenever the limit exists. Rankin–Selberg gives E of a trace times a conjugate trace as the multiplicity pairing. Indeed this is the logarithm of the partial Rankin L-function with the indicated normalization. The diagonal logarithm has nonnegative coefficients and converges absolutely for s>1 by Landau's lemma and the Rankin pole theorem. Mixed logarithms converge there by Cauchy–Schwarz. Thus all averages used here, including those in (6), are justified without any estimate discarding higher prime powers.

Take one global triple (P,Q,R) as in (6). The traces X,Y,Z of the three adjoints have mean zero, individual squared mean one, and pairwise product mean zero by §5. Also
$$
 E1=1,\qquad Ev=0,\qquad Ev^2=1,\qquad Ef=1,
 \qquad E(vX)=E(vY)=E(vZ)=0.
$$
Finally E((X+1)f)=2 by the self-pairing of P*S. The corresponding means for Y and Z are also two by (6), so E(Xf)=E(Yf)=E(Zf)=1. Consequently
$$
           EH=3(8+17-7)-52\cdot3+33\cdot3=-3,
$$
contrary to the local lemma. This proves Theorem 1 subject to the lemma.

## 7. Proof of the local lemma

We include the full finite enumeration rule. A machine-independent description is given first, and the companion file CuspidalEightCheck.py carries it out using integers. Relations between complex eigenvalues will only be tested for equality, not ordered or approximated.

**A finite list of possible labels.** An unordered triple readable in (7) from each of its three entries has all its entries, modulo sign, in the list
$$
                      0,A,B,A+B,A-B,2A,2B.                              \tag{9}
$$
For three distinct labels, from each entry the other two must include A or B. Hence two entries are A and B and the third, read from A, is 0 or 2A. For exactly two identical labels, read from the different one. The repeated label must be A or B and the different one is ±A±B. For three identical entries x the first row gives (9) directly. The second requires x=B modulo sign and x±A equal to x modulo sign. This forces A=0 or A=±2x, and again x is one of A±B modulo sign. The third row is symmetric.

**Three simultaneous tests.** Identify labels in (9) up to sign. For each x start with the rows of (7) all of whose entries are in (9). In a single step, delete a row at x when some triple t of that row has some entry y for which no current row at y contains t. Do the deletions simultaneously, using the old sets in every test. Perform three steps. In symbols, with rows represented by pairs of unordered triples, the rule is
$$
 \mathcal R_{j+1}(x)=\{r\in\mathcal R_j(x):
      \text{ for every }t\in r,\ y\in t,\quad
      \text{some }r'\in\mathcal R_j(y)\text{ contains }t\}.              \tag{10}
$$
For the original triple every step is necessary by (6). To fix the good set once and for all, choose both factorizations, use (6) to move to every displayed input with its indicated summand, factor the remaining summand and continue for five levels from the initial row. At the first four lower levels the readability argument proves (9) for the triples used in the three tests. There are only finitely many representations, twists and identities involved. Exclude all bad places for these. Raising each matrix to the j-th power keeps every multiset and tensor identity valid. This explains the single finite set and also why allowing conflicting row choices at repeated labels only enlarges the set tested.

**Why the enumeration is exhaustive.** Treat A,B as the two standard basis vectors of the integer lattice. All tests in (9),(10) use only relations
$$
                iA+jB=0,\qquad |i|+|j|\le5.                             \tag{11}
$$
Indeed representatives in (9) have length at most two and the entries of (7) have length at most three. First reduce each such entry to (9) using comparisons up to sign. Then all tests are comparisons of labels already reduced. Let L be the lattice generated by the true relations (11). Testing membership in L in place of equality to zero gives exactly the same answers.

* For rank zero, test only literal zero. No row survives.
* For rank one, up to changing signs and exchanging A,B, take L generated by (a,b), with a positive, 0 <= b <= a and a+b <= 5. The generator meets this bound since some nonzero multiple does. The eleven cases are tested by a dividing i and j=b(i/a). Only (1,0) and (2,0) survive. The triples are in the families displayed below.
* For rank two, two independent vectors of length at most five give an index at most 25 by the determinant bound. Thus the actual group generated by the two eigenvalues is finite of order n at most 25 and cyclic as a finite subgroup of the multiplicative group of C. We need not assume that the formal quotient by L is cyclic. Use the **actual** group. In exponents of exp(2 pi i/n), test the 703 choices
  $$
     1\le n\le25,\quad 0\le a\le b\le\lfloor n/2\rfloor,\quad
     \gcd(n,a,b)=1
  $$
  by n dividing ia+jb. Here A,B have exponents a,b. Signs and permutation preserve the rows as sets and preserve the polynomial.

Here is the entire computation in pseudocode in addition to (9) and (10).

    for each of the indicated relation tests:
        take one representative per sign class in (9)
        for each representative x:
            for (fixed,p,q) in [(x,A,B),(B,x,A),(A,x,B)]:
                look up p+q and p-q in (9), up to sign
                if both found, retain the pair
                    (sort(x,fixed,p+q), sort(x,fixed,p-q))
                using the representatives in both triples
        apply (10) three times
        collect all triples of all remaining rows

**Results and signs.** The families, up to interchanging A and B, are as follows.

* A=0 with triple (B,B,B). Put t=1+c(B). Then H=6(37t+41), positive since t>=-1 by the rank-two input.
* A=e with triple (B,B,B+e) or (B+e,B+e,B+e). Put t=c(B), real since one of 1±t occurs as an adjoint trace. Then H is respectively
  $$
                      4(42t^2+95t+54),\qquad 24(2t-3)^2.
  $$
  The first quadratic has negative discriminant.

Apart from those families the enumeration gives just the following six rows. The triples in the table are strings of three exponents modulo n, using representatives between 0 and n/2. Values of H are in matching order.

| n | a,b | triples | H |
|---|---|---|---|
| 3 | 1,1 | 011, 111 | 27, 3 |
| 4 | 1,1 | 011, 112 | 540, 0 |
| 4 | 1,2 | 012, 111, 122 | 200, 216, 92 |
| 5 | 1,2 | 012, 111, 112, 122, 222 | $527,\ 462+150\sqrt5,\ 112+50\sqrt5,\ 112-50\sqrt5,\ 462-150\sqrt5$ |
| 6 | 1,2 | 012, 111, 113, 122, 223 | 817, 1185, 303, 157, 115 |
| 8 | 1,3 | 013, 112, 114, 123, 233, 334 | $1094,\ 764+478\sqrt2,\ 418+198\sqrt2,\ 484,\ 764-478\sqrt2,\ 418-198\sqrt2$ |

For example in order five, c(1),c(2) are $(\sqrt5-1)/2$ and $-(\sqrt5+1)/2$. Even the smaller of the two middle conjugate values is positive since $112^2-5\cdot50^2=44$. The file checks every sign by integer operations including equality. All computations apply to complex torus points, since only finite-order points required evaluation by roots of unity. This proves the local lemma and completes the exclusion.

## 8. The degree-thirty pole

Choose the S of (1) for the given simple V and choose P with U_P=U. In the representation ring of GSp(4) we have
$$
                        \wedge^2 V=\mathrm{Sym}^2 S/\mu .
$$
Both sides are the adjoint representation under the exceptional isomorphism in type B2=C2. Alternatively their ten weights are identical on the diagonal torus. Thus outside the fixed set of places,
$$
 L(s,T\times T^\vee)=
 \zeta_F(s)L(s,U)L(s,V)L(s,U\times V)
 L(s,\wedge^2 V)L(s,U\times\wedge^2 V).                                 \tag{12}
$$
All factors here are partial. This proves meromorphic continuation by division, using only general linear Rankin products and the exterior square of a GL(5) cusp as an L-function. At one the first factor on the right has a simple pole, and the next four factors are regular and nonzero by the unequal ranks, the orthogonal sign of V and the classical nonvanishing theorems. On the left the pole is simple except when S is a twist of the symmetric cube of P, when the pole has order two. Indeed V is cuspidal, so the self-twist case is excluded by Lemma 3. This proves necessity of V=C_P and the asserted simple order. For sufficiency if V=C_P, take S=Sym^3 P. This is cuspidal by the symmetric cube and fourth-power criteria, has the indicated symplectic sign and gives (1) by Clebsch–Gordan. This proves Theorem 2.

The pole detects the extra summand predicted in the exterior square of a normalized symmetric fourth power. In particular the argument does not first assume that the seventh-dimensional complement, the normalized sixth symmetric power, is automorphic.

## 9. Literature used

* [CG] Chenevier–Gan, [*Triality and functoriality*](https://arxiv.org/abs/2510.21169v2), §§5 and 6. Their Proposition 6.13 concerns the effect of triality on a specified product of two pairs of degree-two forms. It does not exclude 4+4 for the different input of Theorem 6.9. We use no general endoscopic lift for the two degree-four blocks.
* [GT] Gee–Taïbi, [*Arthur's multiplicity formula for GSp4 and restriction to Sp4*](https://arxiv.org/abs/1807.03988), Theorem 5.1.2, Proposition 6.1.3, Theorem 7.4.1 and proof of Theorem 8.1.2. [Xu] Bin Xu, [*Global L-packets of quasisplit GSp(2n) and GO(2n)*](https://preprint.press.jhu.edu/ajm/sites/default/files/AJM-bin-xu-FINAL.pdf), Amer. J. Math. 147 (2025). For the historical twisted weighted fundamental lemma dependency in [CG, p. 5], use Halleck-Dubé, [*The weighted fundamental lemma for non-split groups*](https://arxiv.org/abs/2611.26750), Theorems 16.6, 17.9 and §1.14. The global stabilization only requires sufficiently large residue characteristic.
* [Ta] Takanashi, [*Twisted endoscopy for triality and adjoint lifting from GL3*](https://arxiv.org/abs/2612.41393v1), §§4–5, deals with the triality-invariant adjoint problem. The two tensor eigenvalue lists in our discriminant argument need not be triality-invariant. In particular the 4+4 case of that paper behaves differently.
* [R] Ramakrishnan, *Modularity of the Rankin–Selberg L-series, and multiplicity one for SL(2)*, Theorem M and §4. For descent of a self-dual GL(3) cusp with trivial determinant see also Ramakrishnan, *An exercise concerning the selfdual cusp forms on GL(3)*, Theorem A. [KS] Kim–Shahidi, [*Functorial products for GL(2) x GL(3) and the symmetric cube for GL(2)*](https://arxiv.org/abs/math/0409607), Theorems A and B. [K] Kim, *Functoriality for the exterior square of GL(4) and the symmetric fourth of GL(2)*, JAMS 16 (2003), including Theorem 5.3.1, and Kim–Shahidi, *Cuspidality of symmetric powers with applications*, Duke Math. J. 112 (2002). [RW] Ramakrishnan–Wang, [*A cuspidality criterion for the functorial product on GL(2) x GL(3), with a cohomological application*](https://arxiv.org/abs/math/0310163).
* For the cyclic results see Arthur–Clozel, *Simple algebras, base change, and the advanced theory of the trace formula*, Chapter III. For the symmetric and exterior squares see Shahidi, [*On non-vanishing of twisted symmetric and exterior square L-functions*](https://msp.org/pjm/1997/181-3/pjm-v181-n3-p17-s.pdf), Theorem 2.4, and the pole and holomorphy theorems of Jacquet–Shalika, [Belt](https://arxiv.org/abs/1108.2200) and [Takeda](https://arxiv.org/abs/1506.04791). In (3), possible character summands have exterior square equal to the empty factor. One can first omit all doubtful ramified places. Additional unramified omissions do not change these orders by the strict bound below one half for the exponents of unitary cuspidal representations.

The only finite calculation in the proof is §7. In particular the method requires no finite-image hypothesis. The accompanying verifier enumerates the rows actually used in the proof and checks signs via discriminants.
