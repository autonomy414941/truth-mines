# An operator-norm sieve for Kloosterman sums at the critical length

Paper proof. We use e(x)=exp(2 pi i x) and
S(m,n;c)=sum_{a mod c}^* e((m a^{-1}+n a)/c).
Fix an integer m different from zero, 0<A<B and C>0. Write X=Q^2. Let D be a set of rational primes. Suppose for every unitary cuspidal GL(2) representation over Q and almost every unitary principal series in the global continuous spectrum,

    sum_{p in D, unramified} |lambda(p)|^2 / p = infinity,                 (1)

with unitary Satake traces. No uniformity in the representation is required.

**Theorem.** As Q tends to infinity,

    sum_{1<=n<=CX, v_p(n) != 1 for all p in D}
       | sum_{AQ<=c<=BQ} b_c S(m,n;c)/sqrt(c) |^2
         <= o(X) sum_c |b_c|^2.                                         (2)

The little-oh is uniform over arbitrary complex vectors b. Moduli need not be squarefree. One may replace n by a fixed positive integer times n inside S, by deleting finitely many primes from D, enlarging C and taking a subsum.

**Unconditional instance.** Take D to be the inert primes of any quintic field over Q whose Galois closure is non-totally-real of group A5. In particular (2) applies to all integral ideal norms of that field. We prove (1) for this D below. The unsifted additive large sieve gives an O(X) upper bound in place of o(X). It has no corresponding uniform positive main term, as one sees from phi(c)/c on a single highly composite modulus. A fixed-vector bound alone does not yield (2).

## 1. Periodic restrictions: only the zero frequency can escape finite rank

Take a nonnegative smooth compactly supported W on the real line majorizing 1 on [0,C]. For a finite subset R of D avoiding divisors of m, let a_R(n) be the indicator of v_p(n) != 1 at each p in R, with a_R(0)=1. Let G_R be the positive Gram matrix defined by summing over all integers n with weight X^{-1} W(n/X) a_R(n), in the quadratic form on the left of (2). The unsifted norm is bounded independently of Q by the additive large sieve since distinct reduced fractions a/c are separated by at least (BQ)^{-2} and the sum of squared Fourier weights is sum |b_c|^2 phi(c)/c.

Call a vector family a test if it is a fixed finite linear combination of

    Q^{-1/2} f(c/Q) eta(c),                                             (3)

where f is smooth with compact support in (A,B) and eta is periodic of fixed period. In this section we prove

    G_R = D_R + K_R,
    ||D_R|| <= (integral W) prod_{p in R} (1-1/p+1/p^2+p^{-3/2}),        (4)

and, for fixed R, K_R is approximable to arbitrary accuracy in limsup operator norm by finite sums of outer products of tests with fixed coefficients. Take all p>=5 in R.

### Zero frequency

Expand a_R in additive characters of period P=prod_{p in R} p^2 and apply Poisson summation in n. For a pair of moduli c,d and reduced fractions a/c,b/d, each Fourier term of the sieve contributes a sum over all integer translates of its shift, with argument of the Fourier transform of W equal up to sign to

    X (a/c - b/d + k/P) = X h/(P c d),    h=P(ad-bc)+kcd.

The terms h=0 are exactly integral W times the complete periodic mean of a_R(n) times S(m,n;c) conjugate(S(m,n;d))/sqrt(cd). Define this to be D_R.

By the Chinese remainder theorem this mean factors into local averages. The complementary modulus in each Kloosterman factor changes its two coefficients by units, possibly different for c and d. At an unsieved prime, orthogonality of primitive frequencies forces equal exponents, with absolute mean at most 1 by Cauchy. At a sieved prime, the exponent-zero diagonal has mean 1-1/p+1/p^2. Equal positive exponents have absolute mean <=1-1/p by Cauchy using the full local squared norm. For unequal exponents the full mean is zero. In the removed set v_p(n)=1, any Kloosterman sum of modulus p^j, j>=2, vanishes since p does not divide m (vary the unit by multiples of p^{j-1}). At exponent one its unnormalized value is -1 there. Thus the only possibly nonzero off-diagonal local entries are between exponents 0 and 1, of size <=p^{-3/2}. For each row the nonsieved part of d is forced and summing over its remaining exponents gives (4) by the Schur test. This also treats moduli divisible by arbitrarily many sieve primes.

### Nonzero frequencies

Here are details avoiding any twisted Weil estimate. Fix k mod P, use one representative k, and absorb the integer translate by lifting a,b from their residue classes, modulo simultaneous translations (a,b) -> (a+jc,b+jd). For fixed h each solution in residue classes with its translate corresponds to exactly one such orbit of lifts. Complete the two primitive columns (a,c),(b,d) to matrices U,V in SL(2,Z) with bottom rows (c,v),(d,z). Form

    M = [[P,-k],[0,P]],    T = U^{-1} M V = [[l,r],[h,j]].

Its determinant is P^2. Changing the completions independently adds multiples of h to l and j, so normalize both into [0,|h|). Then r=(lj-P^2)/h, and there are at most h^2 possibilities. The remaining phase is

    e(m(v/c-z/d)) = e(m P (d/c+c/d)/h) e(-m(l+j)/h),                     (5)

because c l + v h = P d and d j - z h = P c.

For each integral T the multiplicity is zero or one. Indeed set v=(Pd-cl)/h and require it integral and (c,v)=1. Complete this bottom row to U, uniquely up to left upper integral unipotents. Then V=M^{-1}UT must be integral, an invariant test under that ambiguity because M commutes with those unipotents. Its lower left entry is d and its determinant is one. Conversely this construction gives the required orbit.

These conditions are periodic in c,d up to coprimality away from Ph. Integrality of v and primitivity at primes dividing Ph use only fixed congruences. For a prime dividing h, take the numerator modulo p |h| before division, so the period P^2 h^2 suffices for all these tests including U below. Integrality of V uses U modulo P^2, and the top row modulo P^2 is determined up to addition of a multiple of the bottom row by the determinant condition for a primitive bottom row. At primes outside Ph the remaining test is exactly absence of a common prime factor of c,d. Truncating this test to primes <=Y changes at most sum_{p>Y,p<=BQ} floor(BQ/p)^2 << Q^2/Y pairs.

Each term now has entries Q^{-1} times fixed smooth functions of c/Q,d/Q from (5), the square roots and the Fourier transform, times periodic factors. The coprimality truncation costs O_{P,h}(Y^{-1/2}) in Hilbert–Schmidt norm. Approximate the smooth part in squared mean on the rectangle by finite sums of separated compactly supported smooth functions, using Riemann sums and a cutoff near the edges. Split the periodic factors into residue classes. These are exactly the required outer products. Finally the tail in |h| costs at most a constant depending on P,W,A,B times sum_{|h|>H} h^2(1+|h|)^{-6} by rapid decay and the Schur test. This proves the assertion for K_R without using any uniformity as R grows.

## 2. Tests are controlled by a fixed automorphic vector

Take one test (3) with eta of period L. Use G=SL(2,R), Gamma=Gamma_1(L), n(x) the upper unipotent and a(y)=diag(sqrt(y),1/sqrt(y)). Choose a smooth compactly supported psi of integral one with support so close to zero that its Fourier transform has modulus at least 1/2 on the support of W.

For g in G with bottom row (r,rt), r>0, put

    Phi(g)=e(m Re(g i)) e(m t/(r^2(1+t^2))) f(r) psi(t)/sqrt(r),

and extend by zero on the rest. This is smooth and compact modulo left n(Z), and its average over left n(R)/n(Z) is zero. In the following sum gamma ranges over n(Z) backslash SL(2,Z), with c_gamma its lower left entry:

    F(g)=sum_gamma eta(c_gamma) Phi(gamma g).

It is left Gamma invariant since the lower left entry is preserved modulo L under right multiplication by Gamma. It is compactly supported on the quotient, and has integral zero by unfolding. Indeed partition the sum into the finitely many double cosets for n(Z) and Gamma, on each of which the weight is constant, and integrate the left unipotent coordinate over a period of integral length. The choice r>0 counts each primitive bottom row with positive first entry once, even when -I belongs to Gamma.

At g=n(x)a(y), y=1/X, for bottom row (c,d) with c>0 the new bottom row is (c sqrt(y),(cx+d)/sqrt(y)). Thus r=c/Q, t=(x+d/c)/y and Re(gamma g i) equals the upper left entry of gamma divided by c minus t/(r^2(1+t^2)). The second phase cancels the latter term. Summing d in each primitive class modulo c, the nth Fourier coefficient on the unit x interval is exactly

    y hat(psi)(ny) sum_c eta(c) f(c/Q) S(m,n;c)/sqrt(c/Q)
      = Q^{-1} hat(psi)(n/X) sum_c b_c S(m,n;c)/sqrt(c).

The sign uses the Fourier convention e(-nx). Thus for any finite R avoiding L the test quadratic form for G_R is bounded by 4 ||W||_infty times the squared L^2 norm on this horocycle of F after applying the projections selecting the allowed n.

## 3. The sieve projections, including continuous spectrum

We detail the fixed-level limiting argument. Adelize F on GL(2,Q) backslash GL(2,A)^1 with right level K_1(L) (bottom row (0,1) mod L at finite places). The positive real determinant-one component at finite identity gives the Gamma quotient with Haar probability, by strong approximation for SL(2) and surjectivity of the level determinant onto the finite units. This normalization uses rational matrices to clear the finite determinant, with sign chosen to make the real determinant positive.

At p not dividing L write E_{p,j} for averaging right translation by n(p^{-j} Z_p), j=1,2, with probability measure. These are nested orthogonal projections. On the original vector, at finite identity, they are the averages of the real left shifts x -> x-a/p^j. In fact lift the finite translation to the rational unipotent with entry a/p^j, leaving integral unipotents at the other places in the level. Products over distinct p give the corresponding simultaneous averages. Thus

    F_R = prod_{p in R}(1-E_{p,1}+E_{p,2}) F

on that component selects precisely a_R(n). It is smooth compactly supported at a fixed deeper congruence level whose determinant still surjects onto the finite units: at each sieve prime use the compact open subgroup generated by diag(u,1) for u a unit, the integral upper unipotents and the principal subgroup of level p^4. The diagonal normalizes the averaging groups and the integral upper unipotents commute with them. Conjugating a matrix congruent to 1 modulo p^4 by n(x), x in p^{-2} Z_p, costs at most four powers in denominators, so this principal subgroup fixes every translate used. Consequently the unit x interval is a full closed horocycle and its squared integral tends, for each fixed R, to ||F_R||_2^2 as y decreases to zero by equidistribution of expanding closed horocycles (the lattice version on Gamma backslash SL(2,R), e.g. Sarnak, Asymptotic behavior of periodic orbits of the horocycle flow and Eisenstein series, or mixing and thickening). Explicitly, thicken the initial probability on the closed n(x) orbit on the right by a smooth compactly supported probability in lower triangular determinant-one matrices near identity. This gives an absolutely continuous compactly supported measure with bounded density by transversality. Mixing of the diagonal flow by Howe–Moore applies to its translates. Conjugation by a(y)^{-1} on the left and a(y) on the right contracts the lower unipotent parameter by y and leaves the diagonal fixed, so the error for a compactly supported smooth test is uniformly small as the thickening shrinks. This proves the stated limit also for tests with angular dependence. There is no growing-level equidistribution assertion here.

In the adelic GL(2) spectral decomposition the one-dimensional spectrum gives zero: a determinant character fixed by this level is constant on the component and F has zero integral. For each cuspidal or continuous constituent the unramified local line is spherical outside L. The compression of E_{p,j} to that line is a scalar e_j(p); for any fixed finite R the squared norm is therefore obtained by integrating the original squared spectral norm times

    prod_{p in R} (1-e_1(p)+e_2(p)).

This follows also by taking the inner product against F since the product is a projection. At a unit spherical vector let phi_{2j} denote the spherical coefficient of diag(p^j,p^{-j}). Cartan decomposition gives e_0=1 and

    e_j=p^{-1} e_{j-1}+(1-p^{-1}) phi_{2j}.

For clarity put T=p^{-1/2} times the adjacency operator on the p+1 regular tree, with the central character removed by an unramified unitary twist. The unnormalized adjacency eigenvalue is sqrt(p) times the now real Satake trace. Squaring and counting backtracks gives phi_2=(p |lambda(p)|^2-(p+1))/(p(p+1)). Hence

    e_1 = 1/p^2 + (p-1)|lambda(p)|^2/(p(p+1)),
    0 <= e_2 << (1+|lambda(p)|^4)/p^2.

For the second estimate, use the spherical recursion p phi_{r+1}=sqrt(p) lambda phi_r-phi_{r-1}, with phi_0=1 and phi_1=sqrt(p) lambda/(p+1), through r=3. The sum of e_2 over p is finite by the GL(2) bound 7/64, or by temperedness on the unitary continuous spectrum. Thus (1) forces this product to tend to zero for almost every constituent. Dominated convergence proves ||F_R||_2 -> 0 as R exhausts D away from any fixed finite set. In particular for each fixed test the limsup of its sieved quadratic form tends to zero. Primes dividing L can be discarded by monotonicity of the original nonnegative sums, and finite combinations follow by Cauchy.

## 4. Uniformization

If (2) fails, choose Q tending to infinity and unit vectors with normalized sifted mass bounded below by some positive number. After passage to a subsequence the vectors have a weak profile b in L^2([A,B] times the profinite integers, Lebesgue times Haar probability). Precisely, their pairings with each test converge to the corresponding pairing with b. This follows from the Riemann sum formula for the norms of tests, diagonal selection on a countable dense test family, Cauchy and the Riesz theorem. We have ||b||<=1. Choose tests t approaching b in that space with norms at most 2.

For fixed R, the finite-rank approximation in section 1 implies that the limiting quadratic form of K_R on the differences of the vectors and the sampled t is bounded in absolute value by

    (C_0 + ||D_R||) ||b-t||^2,

where C_0 bounds the unsifted norm. Indeed each finite outer-product sum acts in the profile space with norm equal to the limit of its sampled norms by convergence of its finite Gram matrices. Apply the approximation and let its operator error tend to zero while R is fixed. The coefficient C_0+||D_R|| is bounded by C_0+integral W for every R by (4), independently of Q. The D_R contribution is at most 9 ||D_R|| in limsup. The original sifted sum is dominated by the G_R form. By its positivity, splitting off t costs at most twice these bounds plus twice the G_R form on t. First exhaust D by finite R and then approximate b by t. The latter form disappears by sections 2–3 and (4) tends to zero when sum_{p in D} 1/p diverges. This divergence follows already from the continuous part of (1), since the unitary Eisenstein traces are bounded by 2. This contradicts the assumed lower bound and proves (2).

## 5. Why inert primes of odd icosahedral quintics suffice

Fix one finite linear lift r of the projective A5 representation by Tate lifting (see Serre, Modular forms of weight one and Galois representations, §6). For each g write r(g)=z h with h in the inverse image of A5 in SU(2). Define r'(g)=z h' where h' is the other two-dimensional binary icosahedral representation, Galois conjugate on sqrt(5). Both representations send the central sign to the same sign, so the rule is well-defined and multiplicative. This keeps the same scalar even when the scalar itself is only a cochain. As complex conjugation has nonidentity projective image, both lifts of that Galois element are involutions with eigenvalues 1,-1. By the odd two-dimensional Artin theorem over Q they yield cuspidal forms P,P'. Off D the binary traces agree (the values are among ±2, 0, ±1). On D, after removing the common scalar and a common central sign, the eigenvalue pairs are {zeta,zeta^{-1}} and {zeta^2,zeta^{-2}} for a primitive fifth root. Thus the Frobenius traces x,y satisfy |x-y|^2=5 times the indicator of D, and the second power traces also differ there. For any unitary GL(2) cusp V, take the virtual difference of the two automorphic tensors P box-times V and P' box-times V (Ramakrishnan, Modularity of the Rankin–Selberg L-series, and multiplicity one for SL(2)). For a unitary Eisenstein pair take instead the corresponding direct sums of character twists. These are unitary isobaric by the unitary form of Ramakrishnan's Theorem M and §2.2 (arXiv:math/0007203). One can also rule out nonzero real shifts as follows. Write one transfer as an isobaric sum of unitary cusps pi_i twisted by |det|^sigma_i with real sigma_i. Pair it with its **complex conjugate** (the same real shifts). The incomplete Rankin factors are L(s+sigma_i+sigma_j, pi_i x dual(pi_j)). The Euler logarithm converges absolutely for real s>1 by comparison with the positive logarithm for V times its dual, since the binary traces at all powers are bounded. If sigma_min<0 the product has a pole at 1-2 sigma_min>1 from a diagonal pair, and no factor can cancel it by nonvanishing on and to the right of 1. This contradicts that convergence. The unitary determinant then rules out positive shifts.

The virtual difference is nonzero: equality at a good order-five prime would force both first and second power traces of V to vanish by taking power traces of the tensors, impossible in dimension two. The diagonal Rankin pole order of the virtual difference against its dual is therefore the positive integer sum of the squared virtual cuspidal multiplicities. Prime powers k>=2 give bounded log contribution at 1 by 7/64. Rankin nonvanishing on the one-line gives

    5 sum_{p in D} |lambda_V(p)|^2 p^{-u}
        = (positive integer) log(1/(u-1)) + O_V(1).

This proves (1), including the continuous spectrum. Inert primes occur in ideal norms with exponent divisible by five, proving the application. This operator estimate has no assertion about holomorphy of a GL(5) twist or automorphy of the quintic induction.

## 6. A different sieve for arbitrary irreducible Artin coefficients and Hecke inductions

Here no assumption like (1) is necessary. Let a(n) be the standard L-coefficients over Q of an irreducible complex Artin representation of dimension d>=3, or of an irreducible Weil induction, also of degree d>=3, of a unitary Hecke character from an arbitrary number field to Q. For any fixed m,A,B,C as above,

    sup_{sum |b_c|^2 <= 1} sum_{1<=n<=CX} |a(n)| |sum_{AQ<=c<=BQ} b_c S(m,n;c)/sqrt(c)| = o(X).       (6)

There is no smoothness or arithmetic restriction on b, nor any requirement to preserve phases of a. Fixed finitely many Euler factors can also be deleted. In particular weights 1/c rather than 1/sqrt(c) and bounded arbitrary extra modulus factors fit by sum_{c in [AQ,BQ]} 1/c=O(1). The assertion persists with any fixed smooth weight in (c/Q,n/X) on the rectangle inside the inner sum, by extending smoothly to a larger periodic rectangle and using the absolutely summable double Fourier expansion. The unsifted large sieve and Cauchy bound the tail by O(X) times its coefficient l^1 norm, uniformly in b.

### Local statistics of the target

Put x_p=|a(p)|^2 and let L_z=sum_{p<=z} 1/p, ignoring any fixed finite exceptions including all bad primes. The harmonic means of x_p^j, for each fixed integer j>=0, are the corresponding Haar means of |tr|^{2j} on the compact closure of the image. To see this take the representation (rho tensor rho-dual)^{tensor j}. In the Artin case use Chebotarev. For the Hecke induction use tensor induction in the elementary sense of *tensoring induced representations*: the tensor basis is permuted up to unit scalars, and each orbit gives induction of its stabilizer character, a unitary Hecke character on an intermediate number field by class field theory. The multiplicity of the trivial representation is the number of trivial inducing characters. A nontrivial imaginary norm power contributes a shifted Dedekind zeta factor, holomorphic and nonvanishing at real s=1, hence only O(1) in the logarithm there. The logarithm near 1 of this product of Hecke L-functions gives the asserted main coefficient by nonvanishing and bounded higher powers. Passing from p^{-1-1/log z} to p^{-1} cut off at z costs O_j(1) by boundedness and the ordinary prime counting bound. This also proves convergence of means for continuous functions of x_p by polynomial approximation.

In particular the mean of x_p is 1, and the mean M of x_p^3 is >=6, since the six permutations of three tensor positions commute with the group and are linearly independent by evaluating on three distinct basis vectors. The Haar distribution gives positive mass above 4 since the identity has x=d^2. Set w_p=(x_p-4)_+ and let J be the mean of w_p(x_p-4). Thus J>0.

We have sum_{n<=Y} |a(n)|^2 asymptotic to c_a Y with c_a>0. Indeed its Dirichlet series differs multiplicatively from L(s,rho tensor rho-dual) by a product absolutely convergent on Re s>1/2 by the matching linear coefficients and polynomial prime-power bounds. At 1 all local ratios are strictly positive. The tensor contains one trivial constituent. For Artin representations use Brauer induction and nonvanishing of Hecke factors on the one-line. For the other case the diagonal tensor decomposes by double cosets. The identity orbit gives a trivial character; no other orbit can give even an imaginary norm power, since by Frobenius reciprocity that would give a self-twist of rho by such a power, impossible by determinants unless the power is zero. Thus Wiener–Ikehara applies. The same reasoning omitting any fixed finite set of primes shows that in the probability measure proportional to |a(n)|^2 for 1<=n<=CX the events v_p(n)=1 at finitely many fixed good p become independent, with limiting probabilities

    (x_p/p) / sum_{j>=0} |a(p^j)|^2 p^{-j} = x_p/p + O_d(p^{-2}).

For the omission argument use the ratio of the remaining good Euler factors to the incomplete Rankin product, so no inversion of the local series at its possible complex zeros is needed.

### Two tests

Let I_p(n) indicate exact valuation one. Retain the periodic set Omega_z defined by the two inequalities

    sum_{p<=z} w_p I_p(n) >= 4 sum_{p<=z} w_p/p + (J/2) L_z,
    sum_{p<=z} x_p^2 I_p(n) >= (M-eta) L_z,

where 0<eta<M-M^{2/3}5^{1/3}. Exclude primes dividing m as well as the previously omitted primes. In the target limiting measure the first expectation exceeds its threshold by (J/2+o(1)) L_z and the second by (eta+o(1)) L_z. The variances are O_d(L_z) by independence. Thus

    lim_{z to infinity} limsup_{Q to infinity} X^{-1} sum_{n<=CX, n outside Omega_z} |a(n)|^2 = 0.        (7)

For each fixed test (3), the limsup Gram mass of Omega_z tends instead to zero. Indeed the projection calculation of sections 2–3 works for *any Boolean condition* on the finitely many valuations I_p. Write B_p=E_{p,1}-E_{p,2}. Sum, over the disjoint allowed patterns, the products of B_p at the yes primes and 1-B_p at the no primes. This is an orthogonal projection. In each spectral component its compression is the probability of the condition for independent Bernoulli variables of parameters e_1-e_2, since projections at distinct primes commute and their finite products compress multiplicatively on spherical lines. Independence is asserted before spectral integration. Finitely many level primes may be allowed either outcome by lowering both thresholds by a bounded amount and omitting them. At all other primes these parameters are |lambda(p)|^2/p up to an absolutely summable error by section 3.

When |lambda(p)|<=2 at good primes, the first test fails with probability tending to one by the same variance bound. This covers unitary continuous constituents and dihedral and tetrahedral cusps (unitary inductions for the dihedral case, and cyclic cubic base change to a dihedral cusp for the tetrahedral case, by the solvable polyhedral classification of Kim–Shahidi. Temperedness of the restricted Satake class implies temperedness of the original class). For every other cusp Sym^2 and Sym^3 are cuspidal by Gelbart–Jacquet and Kim–Shahidi. The upper harmonic mean of |lambda(p)|^6 is at most 5. Indeed V^{tensor 3} at good primes is Sym^3 V plus two copies of V twisted by its determinant. The corresponding unitary isobaric sum has diagonal Rankin pole order 1+4=5. All terms at good prime powers in its Euler logarithm are nonnegative, so retain just the primes. For the upper harmonic mean, evaluate the positive prime sum at 1+1/(log z log log z), so the weights through z are at least (1-o(1))/p and the logarithmic main term is (5+o(1)) L_z. Hölder gives

    sum_{p<=z} x_p^2 |lambda(p)|^2/p <= (M^{2/3} 5^{1/3}+o(1)) L_z.

The second test now fails with probability tending to one since its variance is O_{V,d}(L_z) by bounded x_p and the ordinary second moment. Dominated convergence in the spectral integral proves the test assertion without any uniformity in V.

### Zero-frequency control for the two tests

For each fixed z section 1 still gives finite-rank approximation of all nonzero frequencies with the new periodic weight. Its zero-frequency matrix is a positive complete mean. In positive semidefinite order it is dominated by using the pointwise majorant for the first condition alone

    exp(-s(4 sum w_p/p + (J/2)L_z)) prod_{p<=z} (1 + (exp(s w_p)-1) I_p(n)),

for a fixed small s>0. Write u_p=exp(s w_p)-1. The full unweighted local means are diagonal, at most 1. The contribution from I_p vanishes unless both exponents are <=1, and the corresponding absolute entries for (0,0),(0,1),(1,1) are at most 1/p, p^{-3/2}, p^{-2}. Hence the local absolute row sums are at most 1+u_p(1/p+p^{-3/2}). Multiplying as in (4), the logarithm of the resulting norm bound, apart from the fixed integral of W, is at most

    -s(4 sum w_p/p + (J/2)L_z) + s sum w_p/p + O_d(s^2 L_z)+O_{s,d}(1).

Choose s sufficiently small depending on d,J to make this tend to minus infinity. Thus the zero-frequency norm tends to zero.

For clarity we use nested intersections. Choose z_j increasing with limiting complementary probability in the target measure at most 2^{-j} by (7). Let Omega(j_0,k) be the intersection of Omega_{z_j} for j_0<=j<=k. Then

    lim_{k to infinity} limsup_{Q to infinity} ||G_{Omega(j_0,k)}|| = 0.      (8)

Indeed for fixed j_0 these sets decrease with k. Their zero-frequency matrices are dominated in positive semidefinite order by the one for Omega_{z_k}. Each fixed test has vanishing limiting mass by domination by that same last condition. If (8) failed we could take k and Q going to infinity with a single weak profile after subselection, and majorize by any earlier fixed intersection. Section 4 applies verbatim. This avoids any exchange of the two limits or assumption of uniformity in a moving test vector.

For each finite intersection the complementary limiting target mass is at most sum_{j>=j_0} 2^{-j} times the total mass. On the intersection apply Cauchy and (8). Off it apply Cauchy and the unsifted bound. Take Q to infinity first, then k, then j_0. This proves (6).

## 7. Prime and almost-prime columns

For every fixed nonnegative integer r the same o(X) norm bound (2) holds with the set of n replaced by

    #{p prime : v_p(n)=1} <= r.

In particular the operator with n restricted to primes obeys it. To see this take all primes p>=5 outside the fixed exceptions. Condition (1) now follows by diagonal Rankin theory and the higher-power estimate for GL(2), and for unitary Eisenstein by the two character factors and Hecke nonvanishing (or apply diagonal Rankin theory to the character sum). Use the nested periodic conditions sum_{p in R} I_p(n)<=r. In each spectral component the Bernoulli count has mean tending to infinity and variance at most its mean. Hence each fixed test has vanishing mass, even after discarding its finitely many level primes. For the complete means majorize by

    2^r prod_{p in R} (1-I_p(n)/2).

The exponent-zero diagonal contributes 1-1/(2p)+1/(2p^2), other diagonal bounds are <=1-1/p, and the only possible unequal exponent row contribution is <=1/(2p^{3/2}) as in section 1. Thus the zero-frequency norm tends to zero and section 4 finishes. This application has no Artin hypothesis.

## 8. Scope and normalization

For a concrete correlation take the quintic Hecke induction in section 6, assumed irreducible, with coefficients a(n), and any |epsilon_c|<=1 and |z_n|<=1. On the critical rectangle the result is

    sum_{n<=CX} z_n a(n) sum_{c~Q} epsilon_c S(m,n;c) W_0(c/Q,n/X)/c = o(X)

for fixed smooth W_0, by choosing b_c=epsilon_c/sqrt(c). The next section includes central translates. The prime-column result by itself would yield only o(X sqrt(log X)) by Cauchy for log-weighted primes against a unit vector, hence does not by itself give o(X) for that different average. None of the assertions gives a quantitative power or logarithmic saving.

For comparison, the additive large sieve handles the unsifted problem at size O(X), and Blomer–Risager–Shparlinski, arXiv:2411.17823, Theorem 1.3 treats an unsifted second moment with prescribed cutoff. The feature here is a little-oh **uniform in the entire vector of modulus coefficients** on sifted columns, or against the indicated target absolute values. Priority remains to be checked.

## 9. Summation over central translates

Use a(n) there with fixed degree r>=3 and unramified parameters at the good primes. Ignore finitely many bad primes throughout by taking d,n coprime to them. With D_p the diagonal local Satake class of the induction or Artin input, define

    w(d;d^2 n) = d^{-1} prod_p s_{(v_p(n)+v_p(d),v_p(d))}(D_p).

For Y_d=X/d^2, Q_d=sqrt(Y_d), m nonzero fixed, and *independent* modulus vectors of norm <=1 for each d, one has

    sum_{d<=sqrt(X)} sum_{n<=C Y_d} |w(d;d^2 n)|
         |sum_{A Q_d<=c<=B Q_d} b_{d,c} S(m,n;c)/sqrt(c)| = o(X).

The same holds after inserting a fixed smooth factor in (c/Q_d,n/Y_d) inside the modulus sum, or summing over m with absolutely summable majorants for the vector norms, since the unsifted bound is independent of m. One may multiply by d^beta for any fixed beta<2. This settles the d summation for this normalization of compact critical rectangles. It makes no use of a trace identity and does not control any other archimedean edges or non-absolutely summable dual frequencies.

Proof. For fixed d use the identity

    d w(d;d^2 n)=sum_{e|n, e|rad(d)^{r-2}} h_d(e) a(n/e),
    h_d(e)=prod_{p|d} (-1)^j s_{(u,u,1^j)}(D_p), u=v_p(d), j=v_p(e).

One quick proof of the local polynomial identity uses Jacobi–Trudi. For u>0,
s_{(k+u,u)}=h_{k+u}h_u-h_{k+u+1}h_{u-1} with h_i the complete symmetric functions. After multiplying the generating series by prod_i(1-alpha_i X), the coefficient at j is the alternating sum against elementary symmetric functions. Equivalently expand sum_{i=0}^j (-1)^i s_{(u,u,1^i)} h_{j-i} by horizontal Pieri. Each term with a nonempty third row is paired by deleting or adding the last one-box row of the starting hook: interlacing forces the final second row to equal u, and if its third row is nonempty and its length is l, the two possible starting lengths are l and l-1. Only (u+j,u) survives. Terms of length >r vanish. Degree is **at most** r-2 (the top coefficient can vanish after specialization).

For each fixed e, (6) applies unchanged to |a(n/e)| 1_{e|n}. Indeed all local statistics in section 6 use primes outside e, and normalization of the second moment just divides its limiting mass by e after changing variables. This gives o_d(Y_d) for fixed d. Uniformly in d, the sum over e of |h_d(e)| is O_{r,epsilon}(d^epsilon) by the Weyl dimension formula at unit-modulus eigenvalues and the divisor bound. Consequently the l^2 norm of the w-vector up to C Y_d is O(d^{-1+epsilon} sqrt(Y_d)) by the second moment in section 6. The unsifted large sieve bounds the other l^2 norm by O(sqrt(Y_d)), uniformly even for bounded Y_d>=1. The resulting majorant X d^{-3+epsilon} is summable after division by X, also with d^beta by choosing epsilon<2-beta. Smooth factors are handled by the absolutely summable Fourier expansion as before.
