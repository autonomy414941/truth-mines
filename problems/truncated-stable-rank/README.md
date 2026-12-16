# Exact G-stable rank of truncated polynomial multiplication

Status: solved

## Target and result
[Chang, Gesmundo and Zuiddam](https://arxiv.org/pdf/2604.19872v1#page=16) expect their Theorem 3.5 upper bound for Derksen's G-stable rank of the k-fold product in K[x]/(x^d) to be sharp. They prove equality for k=2, d=4 and leave k=3, d=3 open explicitly in Remark 3.8.

Lean, [PR #710](https://github.com/tomato414941/truth-mines/pull/710), TruthMines.TruncatedRank.truncated_exact. Write m=k+1, D=d−1 and 2D=mq+r with 0≤r<m. The exact value is m(q+1)(q+2)/(m(q+2)−r) for all k,d≥1. For k=3,d=3 this gives 2 while the published border subrank is 1. General border subrank remains open.

Lean, weighted_rank_iff. For nonnegative costs α_i and t≥0, rank at least t is equivalent to t≤(D+1)α_i for each i and 2t(∑l_i−D)≤∑α_i l_i(l_i+1) for every integer vector 0≤l_i≤D+1. The proof uses the basis-infimum definition from [Derksen, Corollary 4.2 and Theorem 4.4](https://arxiv.org/pdf/2002.08435#page=14). The basis-infimum formula holds over every field, including the algebraic closure. At unit costs the extremal integer slope is q+1.

## Proof
Lean. The coefficient of x^D in a product of m inputs tests the output against the reversed dual basis. Gaussian elimination using the least expensive available vector at each degree transfers an arbitrary cover to the monomial basis without increasing cost. This reduces the lower bound to the integer simplex. Conversely, single-leg covers and normalized weights max(l_i−j,0) give the necessary constraints.

The initial plan used complementary pairs and triples only for unit costs. The weighted proof instead constructs uniform marginal couplings for all h_i≤D summing to 2D. Take a loopless multigraph with those degrees and P=∏edges(x_i−x_j). Monomial e of P, weighted by its squared coefficient times ∏ e_i!(h_i−e_i)!, has uniform marginals after normalization by adjoint raising and lowering operators. If C_i is the sum of cover weights on leg i, minimize ∑ C_i/(h_i+1) over h. This sum is at least one by averaging. Comparing one-unit transfers gives a price p between the last used and first available gains. Set l_i=h_i when t≤α_i(h_i+1) and h_i+1 otherwise to obtain t∑C_i/(h_i+1)≤∑α_i C_i.

## Checks
Lean. All 13 modules, 32 public theorem audits and the static gate passed. Computation. Checked the factorial marginal identities in 540 tests and the rank formula against 480 standard-basis linear programs. In 180 random basis changes over the fields of orders 2,3,7 the optimum never decreased and increased in 47 cases. Prior-art searches completed. No claim of novelty for the standalone coupling problem.
