# A dimension-free spectral transfer at the interaction scale

26 December 2026. The argument here supersedes the cube-root exponent of avoiding-support.md. It also removes the number of shifts from the exponential tail in two-regions.md. All terms may fail to commute. A Pauli block can span a very large space. The only size parameter in the tail besides the number of terms is the interaction degree of these blocks.

## 1. Finite theorem

Let H be the sum of m>0 qubit effects h_i. Use coordinates in any one stabilizer basis. Each term is in the span of the Pauli words of a binary linear block B_i. Let g bound the size of each neighborhood N_i, containing i and every block with a word anticommuting with some word of B_i.

Write C(rho)=S(diag rho)-S(rho) in nats for the entropy increase upon computational measurement. For any density matrix rho and s>0 some pure stabilizer u satisfies

    E(u) <= Tr(H rho) + 4ms + 4g C(rho)/s².                               (B1)

Suppose every pure stabilizer has energy >=(a+16s)m with a>=0, a+16s<=1. Let v be a unit vector supported on R strings. For each nonnegative integer t,

    g log R <= s³ m,      4gt <= s² m
      imply     Pr_v[H<=a m] <= (1-4s²)^t.                                 (B2)

The same proof works for a general initial density with rho<=R omega for some diagonal density omega. For a superposition with coefficient one-norm L1 in an arbitrary collection of stabilizer states the bound is L1² (1-4s²)^t under the second condition alone. Here the basis can be changed separately for every summand.

## 2. Rounding with relative entropy of coherence

For a block A let D_A be pinching into cosets of its X-shift space. These are diagonal projective measurements with outcome forgotten. Write F(A)=S(D_A rho)-S(rho). This is nonnegative and F(0)=C(rho).

If a coset partition is refined, the two resulting densities sigma and tau (fine and coarse, respectively) satisfy

    ||sqrt(sigma)-sqrt(tau)||_2² <= S(sigma)-S(tau).                       (B3)

For completeness sigma is the finer pinching of tau. Choose a tau eigenbasis e_i with values p_i and a sigma eigenbasis f_j inside the fine cells with values q_j. Put c_ij=|<e_i,f_j>|². This is doubly stochastic and sum_i p_i c_ij=q_j. The squared distance equals sum_ij c_ij (sqrt(p_i)-sqrt(q_j))². Use

    (sqrt(p)-sqrt(q))² <= p log(p/q) - p + q

from log x <= x-1, with the continuous convention at p=0. A zero q_j receives no positive p_i mass. Summation proves (B3), including monotonicity. For any contraction O the difference of its expectations is at most twice the distance in (B3), by two Hilbert-Schmidt Cauchy-Schwarz inequalities. This proves all the pinching estimates used here without a data-processing theorem.

Select blocks A,B starting at zero as in two-regions.md. If some available i has F(A)-F(A+B_i)>s², adjoin its block to A and delete its neighborhood. Do likewise for B. The two blocks commute across, and at most 2g C(rho)/s² terms are deleted. Each remaining block commutes across both. For a remaining term h_i, replacing rho by D_A rho costs at most 2s because D_(A+B_i) leaves its expectation unchanged and (B3) compares the latter state to D_A rho. Further applying D_B costs at most 2s by the same argument tested against D_A h_i, a contraction still supported on shifts of B_i. Indeed the pinchings commute, are self-adjoint for trace, and only delete matrix entries.

Only words whose shifts belong to both shift spaces can contribute on the remaining terms. For such p and q take representatives p' in A and q' in B of the same shifts. Then p+p' and q+q' commute as diagonal words, while the three pairings involving a primed word vanish. Hence p and q commute. Extend all contributing words to a maximal commuting system. Delete the coefficients outside that system. A common eigenvector of no greater truncated mean is a pure stabilizer and every deleted coefficient has zero expectation there. Restoring the omitted terms costs at most twice their count, which gives (B1).

## 3. Coherence after an arbitrary record of weak tests

Set M_i=I-s h_i, positive contractions between (1-s)I and I. For a record of j indices, with repetitions allowed, let U=M_{i_j}...M_{i_1}. Let p be the squared norm of Uv, and let rho be its normalized density. Thus

    (1-s)^(2j) <= p <= 1,     -log p <= 4s j.                             (B4)

Let A be the sum of all the blocks touched by the record. Let T be uniform Pauli conjugation over A, which projects onto its commutant. This twirl sends diagonal states to diagonal states. Write omega for the uniform computational mixture on the support of v, so |v><v|<=R omega by Cauchy-Schwarz.

A crucial operator inequality is

    T(rho) <= (R/p) T(omega).                                               (B5)

Indeed for any positive test X, T(X) commutes with U since U is in the span of the block words. Hence U* T(X) U <= T(X). Use trace duality and the initial domination. This proof does not require U to be Hermitian. The right-hand reference T(omega) is diagonal. In particular C(T(rho))<=log(R/p).

For an elementary proof of the last implication, take any density sigma<=c D for a diagonal density D. If sigma has eigenvalues l_i and normalized eigenvectors e_i with l_i>0, and d_x are the diagonal entries of D, then

    l_i sum_(d_x>0) |e_i(x)|²/d_x <= c.

Indeed l_i |e_i><e_i|<=cD and e_i has no component on the kernel of D. Jensen for log gives log l_i - sum_x |e_i(x)|² log d_x <= log c. Multiply by l_i and sum. The classical cross entropy with D is at least S(diag sigma). Thus C(sigma)<=log c. In this proof zero-weight summands are omitted.

At most jg terms meet the selected neighborhoods. The other terms are fixed by T, and therefore

    Tr(H rho) >= Tr(H T(rho)) - jg
               >= (a+16s)m - 4ms - 4g (log R + 4s j)/s² - jg
               >= (a+3s)m,                                                (B6)

for j<=t under (B2). The last step uses g(log R+4s j)<=2s³m and jg<=s² m/4. This bound holds for **every record**. It uses no growth estimate for the coherent support of the filtered state.

## 4. Ordered filtering

Now take independent uniform indices at all t steps. The conditional ratio of expected squared norm after the next step to the actual current squared norm is at most

    1-(2s-s²) Tr(H rho)/m <= 1-(2s-s²)(a+3s)=b,

by h_i²<=h_i. Iteration gives E ||Uv||²<=b^t. Independence in the ordered product gives E U=(I-sH/m)^t even when the h_i do not commute. Thus

    ||(I-sH/m)^t v||² <= E ||Uv||² <= b^t.

On the low spectral interval the squared filter is at least (1-sa)^(2t). Since

    (1-sa)²-b = s²(6+a²-a-3s) >= 4s²,

(B2) follows. The proof for a dominated initial mixed state uses U sqrt(rho_initial) with the Hilbert-Schmidt norm. The last claim of Section 1 uses the triangle inequality for the spectral projection and Clifford invariance of g. No efficiency or bound on the number of Pauli coefficients in a block was used.

## 5. Circuit consequences and limits

For a bounded-degree bounded-locality sum of Theta(N) effects pulled back through arbitrary two-qubit depth D on any finite width with arbitrary discard, use full binary blocks on the backward cones. Put L=2^D. The cone sizes and incidences are O(L), so g=O(L²). For every fixed extensive gap below the true optimum over stabilizers and those depth-D circuits, (B2) gives

    log R <= c N/L²       implies      Pr[low energy] <= B exp(-c' N/L²).

This remains valid for the squared coefficient one-norm in an unrestricted stabilizer expansion with a sufficiently small constant in the log budget. The earlier support-growth proof loses one further power of L in the exponent. An expansion of a postselected adaptive Clifford and Pauli-rotation preparation in a single stabilizer basis keeps the same support budget as in two-regions.md.

Use the improved mean obstruction in first-failure.md on the bounded-degree family of Wei, Han, Li and Liu arXiv:2609.40220v1, Corollary 18 and Theorem 19. The probability of the fixed low band is <=B exp(-c log²(N+1)) even at L<=c_0 sqrt(N)/log(N+1) for sufficiently small c_0. At this endpoint log support or log squared coefficient one-norm may still be of order log² N with small constant. The restricted statements on magic and entropy do not resolve unrestricted NLSS or quantum PCP. This new derivation is a paper proof as of the date above.
