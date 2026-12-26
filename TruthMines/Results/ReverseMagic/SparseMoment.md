# Sparse commutators and a quantum exponential moment at product input

Paper result of 26 December 2026. This replaces both uses of the L^4 coloring in Exponential.md by h=200 L^3, where L=2^D. For every terminal model there and in Combined.md, CleanDepth.md and SimpleCSS.md it improves the probability bound to

    B exp[-c N/((1+D) 2^(5D))].

The mean-depth lower bound at arbitrary finite width has leading coefficient 1/5, with at most log-log losses and O(1) loss when the intermediate sequence is empty. This argument does not assume independent patch measurements or a quantum version of a classical read-k inequality.

## 1. A product-input estimate

Take a finite tensor product with a distinguished pure product vector |0>. Let A=sum_i A_i be a sum of Hermitian contractions on patches C_i of size at most k. Each tensor factor belongs to at most r patches. Each A_i fails to commute with at most d of the other A_j, even if it overlaps many more. Take k,r>=1. Write

    K=max(d,r sqrt(k)),     m=<0|A|0>,     mu=sum_i <0|A_i^2|0>.

For real |s|<=1/(50 K) we have

    log <0|exp(s A)|0> <= s m + 5 K s^2 mu.                                  (P1)

This estimate can also be used on centered terms after the corresponding norm rescaling. It is independent of the total number of tensor factors. The commutation degree is counted for the actual operators.

### Imaginary-time evolution of local operators

Write Q_j for the projector away from the distinguished vector of factor j. For any operator B let B(z)=exp(z A) B exp(-z A), for real z. The following exact equations hold:

    A_i'(z) = sum_{p in N_i} [A_p(z), A_i(z)],
    Q_j'(z) = sum_{i: j in C_i} [A_i(z), Q_j(z)],

where N_i consists only of the noncommuting neighbors. Conjugation preserves the zero commutators. For |z|<=1/(100 K) all these operators have norm at most 2. In fact the maximum of the first set of norms is bounded by the solution of M'=2d M^2, M(0)=1, hence by 1/(1-2d|z|). The second set is then bounded by exp(4r|z|). The integral inequalities apply along either real ray.

Fix real |t|<=1/(100 K) and put u=exp(t A)|0>/||exp(t A)|0>||. Hold u fixed when varying z between 0 and t. Define vectors with coordinates

    a_i(z)=||A_i(z)u||,        q_j(z)=||Q_j(z)u||,

and use Euclidean norms. The derivative of the underlying first vector of Hilbert-space vectors has norm at most 4d ||a(z)||. Indeed each component is bounded by 2 sum_{p in N_i} (a_i(z)+a_p(z)), and the adjacency matrix has norm at most d. In the same way the corresponding second derivative vector, meaning the first derivative of (Q_j(z)u)_j, has norm at most

    2r ||q(z)|| + 2 sqrt(r k) ||a(z)||.

Here the patch incidence matrix has norm at most sqrt(r k) by its row and column sums. These bounds imply integral inequalities even when some coordinates vanish. First ||a(z)||<=exp(4d |z|) ||a(0)||<=2||a(0)||. Crucially q(t)=0 because Q_j|0>=0. Integrate the second inequality backwards from t. Gronwall, or taking the supremum on the interval and absorbing 2r|t|, gives

    ||q(0)|| <= 8 |t| sqrt(r k) ||a(0)||.                                      (P2)

### Return to the local vacuum

For P_i the projection onto all distinguished inputs of C_i, set

    b^2=sum_i ||(I-P_i)u||^2 <= r ||q(0)||^2.

Since A_i acts only on C_i, ||A_i P_i u||=||A_i|0>|| ||P_i u||. Thus ||a(0)||<=sqrt(mu)+b. By (P2), b<=8 |t| K (sqrt(mu)+b), so b<=9 |t| K sqrt(mu). Split each expectation about P_i. The two cross terms are bounded in total by 2 sqrt(mu) b. The other errors, including the loss of local vacuum norm, are at most 2 b^2. Therefore

    |<u,A u>-m| <= 2 sqrt(mu) b + 2 b^2 <=20 |t| K mu.

The derivative of log <0|exp(s A)|0> is the expectation on the vector u with t=s/2. Integration from zero proves (P1).

## 2. A score for each twirled marginal

Use F_j, sigma_j(S), T_g and d_j of Exponential.md Section 1. Let sigma=sigma_j(S) and tau=T_g sigma T_g*. Both belong to the algebra commuting with every local restriction of T_s, s in S. There is a Hermitian contraction O in that algebra such that

    Tr((sigma-tau) O) = Tr((sigma+tau) O^2) >= 1-Tr(sqrt(sigma) sqrt(tau))=d_j.   (P3)

For invertible matrices take X=sigma^(-1/2) sqrt(sqrt(sigma) tau sqrt(sigma)) sigma^(-1/2). It satisfies X sigma X=tau. Its spectral projections P_l lie in the algebra. For p_l=Tr(sigma P_l) and q_l=Tr(tau P_l), we have q_l=x_l^2 p_l and

    sum_l sqrt(p_l q_l)=Tr(sigma X)=||sqrt(sigma) sqrt(tau)||_1.

Choose the eigenvalue of O on P_l to be (p_l-q_l)/(p_l+q_l), using zero if both vanish. The common value in (P3) is sum_l (p_l-q_l)^2/(p_l+q_l), at least sum_l (sqrt(p_l)-sqrt(q_l))^2. The latter equals 2(1-||sqrt(sigma) sqrt(tau)||_1) for densities. By Schatten Holder with exponents 4,2,4 as in Exponential.md the trace norm is at most sqrt(1-d_j), hence (P3). For singular states mix both with the same small multiple of the normalized identity and take a convergent subsequence of O. Continuity in finite dimension proves (P3) in general.

## 3. Bound the whole Fourier coset without simultaneous measurement

Put phi=V|0>, phi'=T_g* phi. Choose O_j from (P3) on every patch F_j, acting on the original wires, and let A=sum_j O_j. The restrictions of the two states to the local invariant algebra are represented by sigma and tau. Thus

    Delta=<phi,A phi>-<phi',A phi'>=sum_j (<phi,O_j^2 phi>+<phi',O_j^2 phi'>)
          >=d(g|S).

In (P1) the operators are the O_j pulled back to the input through V, or through T_g* V for the second state. The resulting patches have size and incidence at most L^2. Noncommutation requires the original F_j to intersect, even if the backward cones meet. There are at most L^2 such neighbors per j. Thus K<=L^3 in (P1). Noncommuting O_j are allowed.

The contraction W in Exponential.md Section 2 lies in the span of all T_s with s in S. Every O_j commutes with W. For s=1/(100 L^3), insert the two opposite exponentials of s A/2. Cauchy-Schwarz and (P1) yield

    log |<phi',W phi>| <= (1/2) log <phi'|exp(s A)|phi'>
                        + (1/2) log <phi|exp(-s A)|phi>
                       <= -(s/2)(1-5s L^3) Delta
                       <= -d(g|S)/(2h),        h=200 L^3.

The same coset projection duality proves ||rho_C||_1<=exp(-d(g|S)/(2h)). This uses a single sum of overlapping local scores and makes no joint measurability assumption.

## 4. Excitation moments and the exponent

The other use of h in Exponential.md concerns the number of ones measured after V* T_g V on zeros. Pull the individual output number projections back through this circuit. They commute, have support and incidence at most L^2, and their squared expectations in the sense of (P1) sum to their total mean. Fresh wires used for coherent projection contribute independent singleton terms. Hence (P1) gives E exp(y Z)<=exp(2y mu_total) for 0<=y<=1/h, with the same h=200 L^3. Averaging over the retained Pauli orbit gives the required twirled exponential moment. This reasoning also works for the added fresh wires after completing the Clifford on the discarded system.

For clarity, distinguish K in (P1) from the total orbit cutoff in the original proof. Now choose u=A0 h J for the subspace selection, J=1+log L. Orthogonal increments give the orbit mean cutoff K0 A0 n h J. The vacuum interval endpoint T in Exponential.md is O(A0 n L^3 J). Use the discrete parameter floor(c0 n/(A0 L^5 J)). The degree remains O(sqrt(c0) n/L) and is at most T/(2h). The two exponentially small error estimates, the Laplace bound and the choice of A0 are unchanged with L^5 J in place of L^6 J. For the empty-tail mean argument drop J as before. This proves the claimed improvement throughout, including the simple CSS graph where the four-frame argument has only a fixed cost.

## 5. Verified analytic scope

ProductMoment.lean proves Moment.sparse_moment, the nonnegative-s version of (P1) on a complete real Hilbert space. The left side is log ||exp((s/2) A) v||^2. For Hermitian probes this is the same exponential moment. The other sign follows by replacing each probe by its negative. The proof assumes exactly the commutation and local vacuum data in Moment.LocalData and Moment.Patch. It assumes no properties of tilted states. On an ordinary product input choose Q_j to be the projector away from the input ray on j and P_i to be the projection fixing the whole input on C_i. The first and second compression identities follow by the tensor factorization, since A_i acts only on C_i. The cover bound follows by summing I-P_i <= sum_{j in C_i} Q_j and using the incidence bound r. This last instantiation on qubit circuits and the passage to (P3) are paper arguments.

MomentFlow.lean proves the short-time norm bound by a first-hitting-time argument. MomentDefects.lean takes componentwise maxima over a compact real interval of the vector norms using one fixed vector u. MomentIncidence.lean gives the squared-sum estimates via the two incidences. Together these prove (P2) with squared constant 64. MomentPatch.lean uses a local expansion on a possibly unnormalized vector u and the bound

    sum_i ||A_i u||^2 <= (6/5) mu ||u||^2 + 6 b^2.

It obtains b^2<=81(t K)^2 mu ||u||^2 and the corresponding local mean bound. ProductMoment.lean uses these facts to compare the derivative of the actual log squared norm to the derivative of 2 m t + 20 K mu t^2 up to t=s/2.
