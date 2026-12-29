# A dimension-free spectral transfer at the interaction scale

The theorem `TruthMines.Results.StabilizerEnergy.concentration` removes the shift count from the spectral bound of [the pure-state transfer](README.md). It also allows mixed inputs of extensive classical entropy. No pairwise commutation of the effects is needed. Inequality (B1) for arbitrary densities and (B2) under operator domination are proved in Lean. Sections 5 and 6 give applications on paper.

The comparison is with mean-energy barriers in [Wei, Han, Li and Liu, Theorem 15 and Corollary 18](https://arxiv.org/pdf/2609.40220v1#page=29), local tests of Pauli-rotation cost in [Coble, Coudron, Nelson and Nezhadi, Theorems 1 and 3](https://arxiv.org/pdf/2310.01347#page=3), and geometric low-band overlap bounds for non-Abelian string nets in [Zhang, Kim, Bao and Vijay, Section 3.4](https://arxiv.org/pdf/2605.15150#page=29). [Anshu, Theorem 5.3](https://arxiv.org/pdf/1508.07873#page=14) proves a two-sided concentration inequality about the mean for product states. Entangled stabilizers can have macroscopic correlations. We use instead a one-sided deviation below the optimum over all stabilizers. The cost is controlled by a neighborhood count even when the expansions in local Pauli words have arbitrarily large support.

## 1. Finite theorem

Let H be the sum of m>0 qubit effects h_i. Use coordinates in any one stabilizer basis. Each term is in the span of the Pauli words of a binary linear block B_i. Let g bound the size of each neighborhood N_i, containing i and every block with a word anticommuting with some word of B_i.

Write C(rho)=S(diag rho)-S(rho) in nats for the entropy increase upon computational measurement. For any density matrix rho and s>0 some pure stabilizer u satisfies

    E(u) <= Tr(H rho) + 4ms + 2g C(rho)/s².                               (B1)

Suppose every pure stabilizer has energy >=(a+16s)m with a>=0, a+16s<=1. Take a density rho with rho <= R omega in operator order for a diagonal density omega and R>=1. For each nonnegative integer t,

    g log R <= s³ m,      4gt <= s² m
      imply     Pr_rho[H<=a m] <= (1-4s²)^t.                                 (B2)

By linearity a uniform pure-stabilizer probability bound also holds on diagonal mixtures. Applying operator domination directly to this statement would cost a factor R. Here there is **no** prefactor R in (B2), and the inequality retains a budget for log R of order s³ m/g even when the final negative exponent is of order s⁴ m/g.

The coherence hypothesis of (B1) alone cannot imply (B2). For example take m one-qubit tests (I-(X+Z)/sqrt(2))/2 on distinct qubits. Every pure stabilizer has average energy at least (1-1/sqrt(2))/2 because at most one of X,Z can have nonzero expectation on a site. Mix the all-zero state with weight d on the product ground state, 0<d<1. The measurement entropy is at most the binary entropy of d plus d m log 2, by including the mixture flag. The coherence is no larger. Its density can be arbitrarily small while the exact ground probability stays at least d.

For a unit vector v supported on R labels, take omega to be uniform on those labels. Then |v><v|<=R omega by Cauchy-Schwarz. The filter does not have to preserve this support. For a superposition with coefficient one-norm L1 in an arbitrary collection of stabilizer states the bound is L1² (1-4s²)^t under the second condition alone. Here the basis can be changed separately for every summand.

## 2. Rounding with relative entropy of coherence

For a block A let D_A be pinching into cosets of its X-shift space. These are diagonal projective measurements with outcome forgotten. Write F(A)=S(D_A rho)-S(rho). This is nonnegative and F(0)=C(rho).

If a coset partition is refined, the two resulting densities sigma and tau (fine and coarse, respectively) satisfy

    ||sqrt(sigma)-sqrt(tau)||_2² <= S(sigma)-S(tau).                       (B3)

For completeness sigma is the finer pinching of tau. Choose a tau eigenbasis e_i with values p_i and a sigma eigenbasis f_j inside the fine cells with values q_j. Put c_ij=|<e_i,f_j>|². This is doubly stochastic and sum_i p_i c_ij=q_j. The squared distance equals sum_ij c_ij (sqrt(p_i)-sqrt(q_j))². Use

    (sqrt(p)-sqrt(q))² <= p log(p/q) - p + q

from log x <= x-1, with the continuous convention at p=0. A zero q_j receives no positive p_i mass. Summation proves (B3), including monotonicity. For any contraction O the difference of its expectations is at most twice the distance in (B3), by two Hilbert-Schmidt Cauchy-Schwarz inequalities. This proves all the pinching estimates used here without a data-processing theorem. The Lean proof also handles degeneracies without requiring the chosen eigenbasis of the pinched state to lie in individual cells. It uses the summed identity Tr(τ f(σ))=Tr(σ f(σ)) for the coarser and finer states τ and σ, since f(σ) is unchanged by the fine pinching. Spectral projections at zero give the required support condition. See TraceFunction.lean and RootDistance.lean.

Select blocks A,B starting at zero. If some available i has F(A)-F(A+B_i)>s², adjoin its block to A and delete its neighborhood. Do likewise for B. The two blocks commute across, and at most 2g C(rho)/s² terms are deleted. Each remaining block commutes across both. For a remaining term h_i, replacing rho by D_A rho costs at most 2s because D_(A+B_i) leaves its expectation unchanged and (B3) compares the latter state to D_A rho. Further applying D_B costs at most 2s by the same argument tested against D_A h_i, a contraction still supported on shifts of B_i. Indeed the pinchings commute, are self-adjoint for trace, and only delete matrix entries.

Only words whose shifts belong to both shift spaces can contribute on the remaining terms. For such p and q take representatives p' in A and q' in B of the same shifts. Then p+p' and q+q' commute as diagonal words, while the three pairings involving a primed word vanish. Hence p and q commute. Extend all contributing words to a maximal commuting system. Delete the coefficients outside that system. A common eigenvector of no greater truncated mean is a pure stabilizer and every deleted coefficient has zero expectation there. For each of the at most 2g C(rho)/s² omitted effects the final stabilizer expectation is at most one and the original expectation at least zero. The cost per omitted effect is therefore at most one, giving the coefficient 2g in (B1).

## 3. Coherence after an arbitrary record of weak tests

Set M_i=I-s h_i, positive contractions between (1-s)I and I. For a record of j indices, with repetitions allowed, let U=M_{i_j}...M_{i_1}. Write p=Tr(U rho U*) and sigma=U rho U*/p. At j=0 take U=I. Thus

    (1-s)^(2j) <= p <= 1,     -log p <= 4s j.                             (B4)

Let A be the sum of all the blocks touched by the record. Let T be uniform Pauli conjugation over A, which projects onto its commutant. This twirl sends diagonal states to diagonal states.

A crucial operator inequality is

    T(sigma) <= (R/p) T(omega).                                               (B5)

Indeed for any positive test X, T(X) commutes with U since U is in the span of the block words. Hence U* T(X) U <= T(X). Use trace duality and the initial domination. This proof does not require U to be Hermitian. The right-hand reference T(omega) is diagonal. In particular C(T(sigma))<=log(R/p). The Lean proof maintains the inequality for all invariant density tests after each step, so it needs no explicit representation of the product U. A test of arbitrary rank may be singular. Its positive square root commutes with every new test operator whenever it does.

For an elementary proof of the last implication, take any density sigma<=c D for a diagonal density D. If sigma has eigenvalues l_i and normalized eigenvectors e_i with l_i>0, and d_x are the diagonal entries of D, then

    l_i sum_(d_x>0) |e_i(x)|²/d_x <= c.

Indeed l_i |e_i><e_i|<=cD and e_i has no component on the kernel of D. Jensen for log gives log l_i - sum_x |e_i(x)|² log d_x <= log c. Multiply by l_i and sum. The classical cross entropy with D is at least S(diag sigma). Thus C(sigma)<=log c. In this proof zero-weight summands are omitted.

At most jg terms meet the selected neighborhoods. The other terms are fixed by T, and therefore

    Tr(H sigma) >= Tr(H T(sigma)) - jg
               >= (a+16s)m - 4ms - 2g (log R + 4s j)/s² - jg
               >= (a+3s)m,                                                (B6)

for j<=t under (B2). The last step uses g(log R+4s j)<=2s³m and jg<=s² m/4. This bound holds for **every record**. It uses no growth estimate for the coherent support of the filtered state.

## 4. Ordered filtering
At one step set p_i=Tr(M_i sigma M_i) and sigma_i=M_i sigma M_i/p_i. Averaging uniformly and using h_i²<=h_i gives

    sum_i p_i/m <= 1-(2s-s²) Tr(H sigma)/m <= 1-(2s-s²)(a+3s)=b.

Let Q be the low spectral projection and c=1-sa. For any unit eigenvector x of H of eigenvalue lambda<=a m, sum the nonnegative quadratic forms of sigma on M_i x-c x. Since sum_i M_i x=(m-s lambda)x, this gives

    sum_i <M_i x,sigma M_i x> >= (2c(m-s lambda) - m c²) <x,sigma x>
                              >= m c² <x,sigma x>.

Summing over a basis of the band gives the one-step inequality

    m c² Tr(Q sigma) <= sum_i p_i Tr(Q sigma_i).

We have c²-b = s²(6+a²-a-3s) >= 4s² and c<=1. If all child states have low probability at most L, the parent has probability at most b L/c² <= (1-4s²)L. Start with the trivial bound 1 at length t and work backwards to prove (B2). This version is in Band.lean and Concentration.lean. Equivalently, the expectation of the ordered product U is (I-sH/m)^t by independence. The squared Hilbert-Schmidt norm of its product with sqrt(rho) is at most the expectation of the squared norms, which is at most b^t.

## 5. Circuit consequences

Let H be a bounded-degree bounded-locality sum of m=Theta(N) effects on N outputs. Pull it back through an arbitrary two-qubit depth D circuit on any finite width, allowing arbitrary discard. Put L=2^D. Use full binary blocks on the backward cones before a Clifford change of basis. Each cone contains O(L) wires. The forward cone of a wire meets O(L) terms. Thus g=O(L²). A Clifford change of basis preserves the commutation relation, hence g. This step does not charge the possibly large physical supports of individual conjugated words.

Let e_D be the infimum of the extensive energy over all such circuits with arbitrary stabilizer inputs. Take an extensive cut e_D-delta N with fixed delta>0. If it is nonnegative, take a=(e_D-delta N)/m and fix s>0 with 16s m<=delta N. If it is negative the low projection is zero. With t=floor(s²m/(4g)), (B2) gives

    log R <= c N/L²       implies      Pr[low energy] <= B exp(-c' N/L²).

The constants c,c',B>0 are uniform over circuits and widths. This also holds under a small enough log budget for the squared coefficient one-norm of an arbitrary stabilizer expansion. Indeed apply (B2) separately with R=1 in a basis containing each stabilizer and use the triangle inequality for the low projection. Mixtures over basis choices and circuits follow by linearity. No bound on unrestricted stabilizer rank with ill-conditioned coefficients is asserted.

[Wei, Han, Li and Liu, Corollary 18, Theorem 19 and Appendix C](https://arxiv.org/pdf/2609.40220v1#page=31) give e_D>=epsilon N on a qubit family throughout L<=c_0 N^(1/5) with some fixed positive epsilon,c_0. At that endpoint the new exponent is of order N^(3/5), compared with N^(2/5) from the support-growth proof. At fixed depth both are extensive. More generally, in any range where e_D>=epsilon N continues to hold, the same transfer holds. For example at L of order sqrt(N)/log(N+1) it would give suppression exp(-Omega(log² N)).

## 6. A finite-temperature witness

Take the family just cited with zero ground energy. Fix outputs Q=1[H<=e N] for any fixed 0<e<epsilon in the range above. Let F_D be the convex hull of outputs of stabilizer seeds followed by the allowed depth D maps. All states in F_D have Q-weight at most p=B exp(-c' N/L²). For the Gibbs state tau at inverse temperature beta,

    Tr(Q tau) >= 1 - exp[-N(beta e - log 2)].

The denominator is at least one. There are only 2^N eigenvalues on the outputs. Thus for any fixed beta>log(2)/e, any signed representation tau=sum_j c_j sigma_j with sigma_j in F_D obeys

    sum_j |c_j| >= Tr(Q tau)/p.

The same bound with the numerator lowered by eta holds for trace-distance error at most eta. For a fixed circuit, any signed stabilizer expansion of an input preparing tau must pay this cost as well. At fixed D the log cost is extensive. The witness also applies to states whose mean is at most e N/2 by replacing the numerator by 1/2. In particular a product of single-site noise channels that independently replace the identity channel with probability at most q on each site, starting in any ground state, increases the mean by at most q times the sum of the term support sizes. This gives a constant noise range.

For sufficiently high fixed temperature [Bakshi, Liu, Moitra and Tang, Theorem 1.5](https://arxiv.org/pdf/2403.16850#page=5) puts the Gibbs state in the convex hull of stabilizer product states. Indeed expanding each local effect in the Hermitian Pauli basis gives at most 4^k words with coefficients of magnitude at most one at fixed locality k, preserving bounded interaction degree. Scalar terms can be omitted. Thus the signed cost is one in that regime. The comparison addresses the thermal robustness question discussed by [Zhang, Kim, Bao and Vijay, p. 34](https://arxiv.org/pdf/2605.15150#page=34) for this bounded-degree family and arbitrary connectivity. It gives no sharp transition, geometric locality, or dissipative preparation lower bound. The finite theorem also leaves unrestricted NLSS and quantum PCP open.
