# Audit: the frozen ArthurStratificationInversion proposal

Status: incomplete, with an exact counterexample to Claim 4. Not a solution or a Ready submission.

The source is b34cc7c9c0e82b392dc8bc84c4c7ca8c197f7e0a, Statement blob eaec83d167aca932e97b5a8efd2faeb6bcf240d6. The original specification is unchanged.

## A counterexample to both Poisson identities (argument)

Write C_M(b) = intReducedIdealCoeff 4 b p M, D_p = diag(p^(1/4), p^(1/2), p^(3/4)), and g_M(y) = W(M/(p^(3/2) sqrt(Delta(y)))) Psi(y). Set f_M(x) = g_M(D_p^(-1)x). Assuming smooth compact support (as in the example below), the Fourier transform with negative exponent satisfies

    fhat_M(xi/M) = p^(3/2) anisotropicArchFourier4(Psi,W,p,M,xi).

Both transforms in the Statement use a negative exponent. Finite character orthogonality followed by ordinary Poisson summation gives

    M^(-3) sum_xi Chat_M(xi) fhat_M(xi/M)
      = sum_beta C_M(beta) sum_k f_M(M k - beta)
      = sum_b C_M(-b) f_M(b).

Here beta runs through representatives modulo M, while k and b run through Z^3. The two signs do not cancel to the advertised C_M(b). This is not just a convention: C_M is not even in all coefficient coordinates.

Take p=7, b*=(0,1,0), M=3. The polynomial X^4+X^2+7 has four distinct nonreal roots (the two values of X^2 are (-1 +/- i sqrt(27))/2); after scaling all roots by 7^(-1/4), its coefficient point y*=(0,1/sqrt(7),0) lies in totallyComplexQuarticChamber. The discriminant at y* is 16(1/7-4)^2, with positive square root 108/7. Reduction modulo 3 gives X^4+X^2+1, whose roots in F_3 are precisely 1 and 2. The reflected b is (0,-1,0), for which X^4-X^2+1 has no F_3 root. An ideal of index 3 in a monogenic order is precisely the kernel of the unique unital evaluation onto F_3 at such a root; index 1 has the single unit ideal. Therefore

    C_3(b*) = 2 - 1 = 1,
    C_3(-b*) = 0 - 1 = -1.

Choose a smooth bump Psi with Psi(y*)=1, supported in a sufficiently small compact neighborhood of y*. It lies inside the totally-complex regular chamber and contains no other point D_7^(-1)Z^3. The openness needed here can also be seen independently: the quartic remains strictly positive on the real line by uniform positivity on a bounded interval and dominance of its monic leading term outside that interval, and its discriminant remains positive by continuity. Shrink the support until the positive function h(y)=1/(7^(3/2)sqrt(Delta(y))) has ratio h(y)/h(y*) in (0.99,1.01). Choose W smooth with W(3h(y*))=1 and support in (0.9*3h(y*),1.1*3h(y*)). Here 3h(y*)=1/(36 sqrt(7)). All derivatives of W have compact support strictly inside (0,infty); the positive denominator of every prescribed derivative bound has a positive minimum on that support. Thus W satisfies the exact IsAdmissibleLavrikWeight predicate. For y in the support of Psi and any positive integer M other than 3, W(M h(y))=0 (the nearest possibilities are M=2,4). The integrands are smooth compactly supported, so both Poisson sums are absolutely summable by the usual Schwartz Fourier estimates.

Only M=3 and b=b* contribute to the lattice sums. Their values are +1/3 and +7^(-3/2), respectively. The defined Poisson sums instead have values -1/3 and -7^(-3/2) by the displayed identity. Thus the third and fourth conjunctions of Claim.gl4_arthur_stratum_sub_speh_decay fail for this admissible input, irrespective of epsilon or C. A proof of the frozen statement cannot exist. This argument is exact, not a numerical Fourier approximation. Correcting the sign of ONE transform, or negating the Fourier frequency in ONE factor of the full Poisson sum, would repair the identities; the decay clauses still need independent proof. No modification of the frozen file has been made.

## Independent arithmetic checks and repairs to the paper argument

For the prime-power Pontryagin sum write A=Z[X]/J of cardinality q^r and x=X mod J. For Claim 1(b) choose t in 1..a-1 where the moment m=ell(x^t) has minimal q-adic valuation v<r. The moments ell(x^a)=0 and ell(x^(a+t))=(-1)^a m follow from the repeated blocks. Do NOT divide ell globally by q^v: its values on A need not all be divisible. Instead map (Z/q^r)^2 into A via (u,w) -> u x^t + w x^a and evaluate ell and ell(x^t ·). The composite matrix has diagonal m, (-1)^a m and upper right entry zero. Its kernel has cardinality at most q^(2v): first u has at most q^v possibilities, then w at most q^v for each u. Hence |A| >= q^(2(r-v)), giving v>=ceil(r/2). At the reduced-coefficient subtraction r-1, the frequency divided by q has valuation v-1; its support implies the same bound for r. CRT with local unit-twisted frequencies preserves divisibility.

For Claim 1(c) at r=2k, the composite for t=1 is diagonal with entries m,m. Its image already has |A| elements, so x,x^2 form a free basis over Z/q^k, and the kernel in (Z/q^(2k))^2 is precisely the vectors divisible by q^k. In particular x is a unit (its principal ideal contains both basis elements), and 1,x is another basis. Now ell globally factors as q^k times a functional modulo q^k. Write x^2=sx+t. The moment ell(x^3)=ell(x) and ell(x^2)=0 force t=1. With u=eta/q^k, the signed moments give ell(1)/q^k=su; hence the residual phase is (c-1)su. Summing over s gives the stated q^(5k) or 0. This handles q|c as well; the r-1 subtraction vanishes by the strict bound just proved.

For Claim 2 restrict the sum over J to x units BEFORE expanding the indicator: q not dividing c means every quotient containing P has x a unit. In cardinal q^a, A/qA has dimension d<=a, and x,...,x^d span A by Nakayama since x is a unit. This makes every value of ell divisible by q^(a-1), so division to an F_q-valued functional on A/qA is legitimate. If d<a, its first d positive-power moments vanish, forcing the full functional zero. This contradicts some nonzero separator moment, so d=a and A=F_q[X]/Q_a. The same argument eliminates the r=a-1 subtraction. The first nonzero separator moment must be at power a. The zero moments at powers a+1,...,2a-1 successively force all intermediate coefficients of Q_a to vanish. Write x^a=t in A, t nonzero. The separator moments form a geometric progression with ratio t (with the alternating signs in the given definition). For b0=2 the residual phase is (-1)^a zeta(t+c/t), and replacing t by (-1)^a t gives the stated Kloosterman sum. For b0>=3 the ratio is fixed by adjacent nonzero separators, and the residual phase is zeta_first^2/zeta_second + c*zeta_last^2/zeta_penultimate. The prefactor q^(a(N-2)) agrees with the exponent in the Statement. The general separator classification and both single- and multiple-separator exact evaluations now compile in DynkinTwoKloosterman.lean, BinomialMoment.lean and DynkinFiberEvaluation.lean.

For the off-plane rank-four part of Claim 2(b), |A|=q^2 and eta_2 is nonzero. The cyclic quotients contribute identically to the r=1 subtraction: every root-coordinate in F_q^* has q lifts to Z/q^2, each functional determined by the residue. The noncyclic quotients have x^2=sx-t with t a unit, prescribed signed moments -eta_3, eta_2, -eta_1, and s=-(eta_1+t eta_3)/eta_2. Their residual phase is (eta_1^2+c eta_3^2)/eta_2 - Delta(t+c/t), Delta=eta_2-eta_1 eta_3/eta_2. Replacing t by -t gives the claimed Kloosterman formula. OffPlaneClassification.lean, OffPlaneQuadratic.lean, OffPlaneCyclic.lean and OffPlaneAssembly.lean now formalize this complete calculation, including both cyclic and noncyclic quotients and the exact cancellation, without changing any hypotheses.

## Fidelity to the original problem

Primary source: James Arthur, A stratification related to characteristic polynomials, Advances in Mathematics 327 (2018), 425-469, DOI 10.1016/j.aim.2017.06.020; author preprint https://www.math.toronto.edu/arthur/pdf/arthur-strat-char-polyns.pdf, Section 5 (preprint pp. 44-51), and Section 6. Construction 5.1 and expressions (5.1)-(5.5) do give the repeated-block frequency stratum. Question 5.2 asks for identities relating geometric and spectral components, not a specific bare equality valid without supplementary terms. Hypothesis 5.3 permits coordinate-specific monomials m_j(u) in its rescaling. Anisotropic lattice Poisson summation for these explicit model weights by itself neither excludes every such representation nor proves the actual orbital-integral/spectral comparison.

Claim 3's elementary quartic irreducibility and trigonometric identity are plausible, but the frozen definition spehNormalizedChar4 is an explicit numerical expression. Its identification with the actual residual Speh character and the required spectral averaging lower bound are separate mathematics, absent from the frozen proposition. Claim 4 gives a model AFE, not an established global spectral identity. Furthermore, the strict prime-power Fourier coefficient estimate needed for the proposed decay argument requires proof; an ideal count alone does not establish it. A corrected future formulation should distinguish the standalone arithmetic inversion and the model decay theorem from the full Arthur comparison, and prove the genuine spectral connection before claiming a negative resolution.

No completed Solution.lean; no Ready PR. The exact counterexample in this audit is the reason.

## Further analytic audit: the normalized coefficient bound and the decay estimate

The exact Poisson-sign counterexample above is independent of the decay clauses. A separate paper check indicates a route to the latter. The strict-prime-power factor in the blueprint must be interpreted as including the frequency-counting factor E/M; it is not a bound on the normalized Fourier coefficient alone.

For c=p prime, its valuation at each q is either 0 or 1. The adopted all-rank average result (PR #1813, HigherRankBeyondEndoscopy.Statement) gives the normalized reduced zero-mode series at q as

    A_q(t) = product_{j=2}^4 (1-q^(-1)t^(j-1))/(1-t^j) * G_e(t),

where G_0=1 and G_1=1+t+t^2+t^3. Dividing by 1-t recovers the raw nonnegative ideal-count averages. The coefficients of this raw series are uniformly O((r+1)^3), by counting nonnegative integer solutions for the three denominator exponents plus the unrestricted index from 1/(1-t). Taking absolute values before the finite Fourier sum bounds the normalized reduced Fourier coefficient at q^r by the sum of the consecutive raw averages. CRT then yields the familiar uniform O_epsilon(M^epsilon) estimate (for a fixed epsilon, absorb the polynomial factor at all sufficiently large primes and handle the finite small primes separately).

The normalized coefficient itself cannot satisfy a bound decaying like q^(-r/2). For q=2, c odd and xi=(2^(r-1),0,2^(r-1)), the normalized coefficient equals A_r minus twice the contribution from b_1 != b_3 modulo 2. These four mod-2 polynomials are two irreducible quartics and two squarefree split 1+3 polynomials; the corresponding local reduced counts have absolute value at most 1 by the unramified factorization, independently of r. But the reduced zero-mode generating function has a pole of order three at t=1, hence its coefficients are not bounded. This rules out such decay for the Fourier coefficient alone, not for the full sum.

For the actual decay estimate, smoothness on the compact discriminant-positive support gives, uniformly in p,M, Fourier bounds with factors (1+log p)(1+M/p^(3/2))^(-A)(1+|Omega|)^(-B): each chain-rule derivative of the logarithmic cutoff costs a power of the argument which cancels the corresponding inverse-power bound in the admissibility predicate. Let D=gcd(M,eta), E=M/D for a nonzero repeated frequency. Group by local capped valuations v; then eta=Dn and the n-sum may be enlarged to all nonzero n. For 0<alpha<1 and B>1+alpha,

    sum_{n != 0} (1+p^(3/4)|n|/E)^(-B)
       <= C (E/p^(3/4))^(1+alpha).

This follows by integral comparison for E>=p^(3/4), and by a convergent power series for E<p^(3/4). The resulting primary prefactor is p^(3(1-alpha)/4) times M^(-1) E^(1+alpha) times the normalized arithmetic coefficient. At primes with v=r the local factor is q^(-r+epsilon r); sum these M_0 using the rapid cutoff (the secondary expression multiplies by M/p^(3/2), absorbed by another cutoff power). At half-exponent primes the exact boundary formula contributes an additional E_half^(-1), leading to E_half^(-2+alpha), summable for alpha<1 even without restricting to divisors of p-1. At strict primes v>r/2, 1<=r-v and r>=3, the factor is q^(-v+alpha(r-v)+epsilon r). For sufficiently small epsilon relative to 1-alpha, the exponent is uniformly below -1 and linearly decreases with r; the Euler product converges with all allowed v. This proves the requisite summability of that majorant. One can take alpha=1/2 to target the original 3/8 exponent; treating the harmless log and M_0 cutoff losses with arbitrarily small slack is sufficient. This remains a paper argument for the two model decay clauses, not a verified Lean proof or a proof of Arthur's spectral comparison.

## Verified arithmetic checkpoint

The unchanged first full claim is now proved by all_composite_arthur_stratum_sqrt_divisibility_holds in BoundaryQuadratic.lean (periodicity, all-composite square-root divisibility, and the exact prime-power boundary formula). Statement, PontryaginHankel, MomentBasis, FiberEvaluation, and BoundaryQuadratic all compile and pass the strict compiled audit (five of five; standard three axioms only). The exact second claim is also now proved by all_composite_dynkin_two_kloosterman_inversion_holds in OffPlaneAssembly.lean. The full arithmetic section builds successfully (3,900 jobs, no warnings in the final build). This checkpoint does not assert Claim 3 or the false Claim 4, and is not a complete Solution or an upstream submission.
