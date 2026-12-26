# Non-self-dual GL(3) at the critical length

Paper argument using §§1–4 and 6 of KloostermanNorm.md, including the operator normalization and the profile lemma there. Throughout, pi is any unitary cuspidal automorphic representation of GL(3) over Q which is not essentially self-dual. In particular there is no algebraicity or temperedness hypothesis. Let a(n) be its standard L-series coefficients, omitting a fixed finite set of primes containing the ramified primes. Put X=Q^2, 0<A<B, C>0 and m a fixed nonzero integer. Define

    K_b(n) = sum_(AQ<=c<=BQ) b_c S(m,n;c)/sqrt(c).

**Theorem.** For every fixed finite sum of smooth periodic tests b_c=Q^(-1/2) f(c/Q) eta(c), as in (3) of the companion paper,

    sum_(1<=n<=CX) |a(n)| |K_b(n)| = o(X).                            (1)

The assertion remains true for all vectors approximable in l^2, to arbitrary fixed precision for all sufficiently large Q, by a member of a fixed finite set of such tests for each precision. In particular for every fixed smooth W on the closed rectangle and fixed periodic eta,

    sum_(1<=n<=CX) |a(n)| |sum_(AQ<=c<=BQ) eta(c) S(m,n;c) W(c/Q,n/X)/c| = o(X).   (2)

For **arbitrary** complex vectors of l^2 norm at most 1 the following are equivalent:

* (1) holds uniformly over those vectors.
* sum_(n<=Y) |a(n)| = o(Y).
* sum_p (|a(p)|-1)^2/p diverges.

When the last series converges, even a single modulus c prime in [AQ,BQ] gives a lower bound >> X for the left side of (1) for every sufficiently large Q. No assertion of divergence in full generality is made.

The central input is a mixed fourth moment. For each cuspidal GL(2) spectrum V, except for a monomial contingency handled separately, we have with x_p=|a(p)|^2, y_p=|lambda_V(p)|^2 and L_z=sum_(p<=z) 1/p,

    sum_(p<=z) x_p y_p / p  = L_z + O_(pi,V)(1),
    sum_(p<=z) y_p^2 / p  >= 2 L_z + O_V(1).                          (3)

These suffice to separate the prime valuation statistics even if x_p has no known higher moment. No estimate of the pure GL(3) fourth moment is tacitly assumed.

## 1. Prime and integer measures

All prime sums below can omit any fixed finite set. We use the following elementary cutoff. If c_p>=0 and F(s)=sum c_p p^(-1-s)=r log(1/s)+O(1) as real s decreases to 0, then

    sum_(p<=z) c_p/p = r log log z + O(1).

Indeed at s=1/log z the difference in the weights between the two sums is bounded in absolute value by a constant times p^(-1)(p^(-s)-p^(-2s)). Sum and use F(s)-F(2s)=O(1). The same argument bounds the error of replacing the smoothed prime sum by the sharp sum when a full positive prime-power logarithm including those primes has this asymptotic. In that case it gives the sharp **upper** bound from the full logarithm, regardless of the tail. Alternatively apply the bound to all terms indexed by prime powers.

At an unramified prime let R_p be the maximum modulus of a Satake root of pi. Unitarity gives a reciprocal-conjugate multiset. In degree three either R_p=1 or the roots are u R_p, u/R_p, v with u,v of modulus 1. Consequently R_p^2 << 1+x_p. By Luo–Rudnick–Sarnak, R_p<=p^(2/5). In particular

    sum_p R_p^4/p^2 << sum_p (1+x_p) p^(-6/5) < infinity,             (4)

using convergence of the positive diagonal Rankin logarithm. The k>=2 prime powers in that logarithm contribute O(1) at 1 by (4). The pole and the cutoff give

    sum_(p<=z) x_p/p = L_z+O(1).                                     (5)

Moreover sum_(n<=Y) |a(n)|^2 ~ c Y for a constant c>0. For details compare its Euler factors to L(s,pi x dual(pi)) outside the omitted primes. The linear coefficients agree, and |a(p^k)| <= binom(k+2,2) R_p^k. Multiplying by the inverse local Rankin polynomial leaves 1+O(R_p^4 p^(-2 Re s)) in a fixed neighborhood of Re s>=1, still absolutely summable by the same argument with Re s>9/10. Every factor at 1 is positive. The incomplete product has a single simple pole on the one-line by Rankin theory. Wiener–Ikehara gives the claim, also after omission of any further finite set. It follows by fixing exact valuations and rescaling that under |a(n)|^2 normalized to probability on n<=CX the variables I_p=1_(v_p(n)=1) tend jointly for each fixed finite set to independent Bernoulli variables with means

    q_p = (x_p/p) / sum_(j>=0) |a(p^j)|^2 p^(-j)
        = x_p/p + O(R_p^4/p^2).

Use independence for exact-one events and inclusion-exclusion to get all patterns. This is a finite-dimensional limiting assertion only.

## 2. Mixed moments and separation from the GL(2) spectral measure

If pi is a degree-three Weil induction of a unitary character, the stronger uniform conclusion already holds by §6 of the companion. This includes the exceptional case (b) of Ramakrishnan–Wang, arXiv:math/0310163, Theorem A. Indeed unitary central character forces the real part of the inducing norm exponent to vanish. If necessary, irreducibility of the induction also follows by comparison of the diagonal logarithm at unramified places. By the double-coset decomposition and Hecke nonvanishing its pole coefficient is the dimension of the intertwiner space, while that of the cusp is 1. In this case the last criterion in the theorem holds by the compact-group moment calculation of the companion, since the character has modulus >1 on an open set of positive Haar measure.

Otherwise for every unitary cuspidal V of GL(2), Kim–Shahidi and Ramakrishnan–Wang give a unitary cuspidal T=V box-times pi on GL(6). Exception (a) would make pi essentially self-dual. The diagonal logarithm of T has first terms x_p y_p and nonnegative higher terms. In fact its higher terms are summable at 1. Write U_p for the largest absolute Satake root of V, so U_p^2 << 1+y_p. The largest modulus for T is R_p U_p, at most p^(1/2-1/37) by Luo–Rudnick–Sarnak in degree 6. Consequently

    sum_p (R_p U_p)^4/p^2 << sum_p (1+x_p)(1+y_p) p^(-1-2/37) < infinity,

by diagonal Rankin convergence for pi, V and T. This proves the equality in (3) by the cutoff. It also gives sum_(p<=z) x_p y_p log p ~ z. Indeed the incomplete logarithmic derivative of the diagonal Rankin function of T has nonnegative coefficients, simple residue 1 at 1 and no other pole on Re s=1 by Rankin nonvanishing. The higher prime powers converge absolutely in a neighborhood of this line by the same bound with a slightly smaller exponent saving. Apply Wiener–Ikehara. Likewise sum_(k<=Y) |a(k) lambda_V(k)|^2 ~ c_(pi,V) Y with c_(pi,V)>0 after omitting the finitely many bad primes of both inputs. Compare the local series with the diagonal Rankin factors of T as in §1, using a polynomial in the exponent times (R_p U_p)^j as the bound for |a(p^j) lambda_V(p^j)|. For the second use the unitary isobaric sum Sym^2 V plus det(V), whose diagonal pole order is at least 2 by Gelbart–Jacquet, including the dihedral case. The higher powers are bounded at 1 by the 7/64 bound on the roots of V, since 2-8(7/64)>1. Also

    sum_(p<=z) y_p^3/p <<_V L_z

by the upper-bound version of the cutoff for the third tensor power, the unitary sum Sym^3 V plus twice V twisted by its determinant (Kim–Shahidi, with the usual decompositions for solvable polyhedral V). Thus for a sufficiently large **fixed** R=R(V) the bounded weights w_p=min(y_p,R) give

    sum w_p x_p/p <= L_z + O(1),     sum w_p y_p/p >= (3/2) L_z

for large z. For the last inequality use y_p^2 1_(y_p>R) <= y_p^3/R. This controls the upper tail only of the GL(2) variable.

Retain the test event

    sum_(p<=z) w_p I_p <= (5/4) L_z.                                  (6)

It has limiting target probability tending to 1 by §1 and Chebyshev. For the V component in the fixed-test horocycle norm it has probability tending to 0. Indeed by §§2–3 of the companion the latter variables are independent within that component with means y_p/p up to summable errors. Both variances are O_(pi,V)(L_z). Any fixed finite number of missing level primes has only bounded effect on the threshold.

For the continuous spectrum use the additional event

    sum_(p<=z) I_p <= (3/2) L_z.                                      (7)

The target mean is L_z+O(1). In a continuous constituent the two unitary inducing characters give mean 2 L_z+O(1), or 4 L_z+O(1) if they agree, by the Hecke logarithm for their ratio. The cutoff for bounded signed terms costs O(1) by comparison with the prime sum for zeta. Again variances are O(L_z).

There are countably many cuspidal constituents on the determinant-one adelic quotient, up to the norm twists that do not change y_p. There is no need for uniform estimates over this set. Enumerate the cusps. For each j impose (6) for the first j cusps and (7), choosing a common z=z_j large enough that the limiting target probability of failure of the conjunction is <2^(-j), with z_j increasing to infinity. Denote that periodic conjunction by B_j. For every fixed test of period L, omitting primes dividing L in each inequality only enlarges this event, with the same separation for each fixed constituent. Thus the limsup normalized Kloosterman Gram mass on B_j tends to zero by the fixed-level spectral calculation and dominated convergence. On B_j apply Cauchy with the second moment of a. On its complement use the unsifted additive large sieve and the target failure bound. Take Q to infinity first and j second. This proves (1).

The unsifted large sieve bounds the effect of an l^2 error epsilon by O(epsilon X). This proves the stated extension. To obtain (2), approximate the continuous function W(u,v)/sqrt(u) by finite separated sums in the sense of an absolutely summable smooth Fourier expansion on a larger periodic rectangle, using smooth extension and cutoff. Each modulus vector in that expansion is a fixed periodic test times a smooth function up to a boundary cutoff of arbitrarily small l^2 cost. The n-variable phases have modulus 1. The uniform unsifted estimate controls the absolutely summable tail.

## 3. From fixed to arbitrary vectors

Assume the series in the theorem diverges. With primes p>=5 away from the exceptions and m define

    v_p = (x_p-1)/(x_p+1),     D_z = sum_(p<=z) (x_p-1)^2 / ((x_p+1)p).

Here v_p is a weight, not a valuation. D_z tends to infinity since (sqrt(x)+1)^2/(x+1) lies in [1,2]. Add to B_j the single event

    sum_(p<=z_j) v_p (I_p - 1/p) >= D_(z_j)/2.                         (8)

Its target mean before threshold is D_z+O(1) and variance <=D_z+O(1), by (4) and |v_p|<=1. Enlarge each z_j in the preceding simultaneous choice to keep the same limiting target error <2^(-j) for the new conjunction B'_j. For tests B'_j is still dominated by B_j.

The complete-mean (zero-frequency) part of the Gram matrix for B'_j has operator norm tending to zero as j increases. To see this, majorize (8) by

    exp(-s D_z/2 - s sum_(p<=z) v_p/p) prod_(p<=z) (1+u_p I_p),
    u_p = exp(s v_p)-1,

where s is fixed small and positive. This dominates in positive semidefinite order on the complete means. In the local row-sum calculation of §1 of the companion, the zero-exponent diagonal is 1+u_p(1/p-1/p^2). Equal positive exponents have absolute mean <=1-1/p+max(u_p,0)/p^2, since the I_p term is zero for exponents >=2 and bounded by 1/p^2 for exponent one. The zero-exponent bound dominates both for |u_p|<=1/2. The only off-diagonal entries are those between exponents 0 and 1, bounded by |u_p| p^(-3/2). The logarithm of the global Schur bound, up to an additive bounded term, is at most

    -s D_z/2 + O(s^2 sum v_p^2/p) <= -s D_z/2 + O(s^2 D_z).

The implicit constant is absolute. This tends to minus infinity for sufficiently small s.

Use the nested intersections of B'_j, j_0<=j<=k, as in §6 of the companion. For each fixed k the nonzero-frequency part has a finite-rank approximation in limsup norm. Both the complete-mean part and the fixed-test mass are bounded by those of the last event. Therefore §4 of the companion gives vanishing limsup Gram norm on these intersections as k tends to infinity, for fixed j_0. The complement has limiting normalized target mass O(2^(-j_0)). Cauchy and the unsifted bound give (1) uniformly after sending Q, k, j_0 successively to infinity.

Divergence also implies the assertion about the unsmoothed first moment directly. The event (8) has natural density tending to 0 by Chebyshev, since the I_p under natural density are independent with means 1/p-1/p^2, and the centered statistic has expectation O(1) and variance <=D_z. Split the sum of |a| on and off (8) by Cauchy, using the density on the first piece and the target failure probability on the second.

## 4. Necessity, including a one-column lower bound

Suppose sum (|a(p)|-1)^2/p converges. Remove the bad primes and those with |a(p)| outside [1/2,3/2]. This removes a set J with

    sum_(p in J) (1+x_p)/p < infinity.

Indeed 1+x is controlled by a constant times (sqrt(x)-1)^2 outside that interval for sqrt(x). Set t_p=log |a(p)| at the retained primes and t_p=0 elsewhere. By (5) and Taylor expansion

    sum_(p<=Y) t_p/p = O(1),      sum_p t_p^2/p < infinity.

For the first equality use log s=(s^2-1)/2+O((s-1)^2) on the retained interval. The Turán–Kubilius inequality gives a uniform O(Y) bound for the second moment on n<=Y of the strongly additive function T(n)=sum_(p|n) t_p. In particular #{n<=Y : T(n)<-H} << Y/H^2 for large fixed H.

Let U consist of the squarefree positive integers having no prime factor in J. It has positive density

    delta=prod_(p in J) (1-1/p) prod_(p not in J) (1-1/p^2).

Its indicator can be approximated by finite congruence conditions from above, with upper density error controlled by the tails of these two convergent sums. On U, |a(n)|=exp(T(n)). This already gives sum_(n<=Y) |a(n)| >> Y by taking H sufficiently large.

For a prime c in [AQ,BQ] put Z_c(n)=S(m,n;c)/sqrt(c). For all sufficiently large Q, |Z_c|<=2 by Weil and the full mean of |Z_c|^2 over residues modulo c is 1-1/c. For each fixed finite approximation to U, the Chinese remainder theorem and summing complete periods give

    X^(-1) sum_(n<=CX, n in U) |Z_c(n)|^2 = C delta + o(1)

uniformly in these c. Indeed the period of the approximant times c is O_fixed(Q), and the tail error is bounded by 4 times the counting error. First send Q to infinity for the fixed approximant, then exhaust. Excluding T(n)<-H costs O_C(X/H^2) in the unnormalized sum. Choose H fixed so the remaining mass is at least C delta X/2 for all large Q. On it |a(n)|>=exp(-H) and |Z_c|>=|Z_c|^2/2. This gives the claimed lower bound for each prime column. Such primes exist by the prime number theorem. It proves both converses and completes the theorem.

## Interpretation

The preceding equivalence separates the fixed smooth-modulus problem from precisely what is necessary for arbitrary weights. It does not assert a rate, a pure fourth-moment upper bound, analytic continuation of a new twist, or functoriality of a symmetric square of GL(3). In (3) the second GL(2) moment is used to put a bounded weight on primes, and the only input on the mixed side is a known GL(6) transfer. The unproved divergence would rule out a specific possible degree-three phenomenon, namely harmonic square summability of |a(p)|-1.
