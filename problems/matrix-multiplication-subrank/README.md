# Ordinary subrank of square matrix multiplication

Status: solved

## Target and result
[Kopparty, Moshkovitz and Zuiddam, §9](https://arxiv.org/pdf/2002.09472v3#page=21) ask for ordinary subrank. The target here was a better leading upper constant separating it from border subrank. Their Theorem 6.1 and Remark 6.2 give ceil(3n²/4), sharp for border subrank, and record the earlier n²−n upper bound. The general exact value remains open.

Lean, [PR #706](https://github.com/tomato414941/truth-mines/pull/706), TruthMines.MatrixSubrank.Table and Four. For every field and n>0, ordinary Q(⟨n,n,n⟩) ≤ n(n+1)/2 minus one for even n. Improves both bounds for all n≥4. Sharp at n=4 with Q=9 by nine explicit coordinate triples. Over C the limsup of the ratio to border subrank is at most 2/3 using the published border formula. All eight scoped modules and 30 public theorem audits passed. Computation checked all 2,823 nonempty coordinate matchings of sides two and three, 135 modular flag tests and the rounding through n=1000.

## Method
Lean. A diagonal restriction of size r is given by families A_i,B_i with c_t(A_iᵀ B_j)=[i=t][j=t]. Pass to the field of rational functions in the entries of G, replace A by GA and B by G⁻ᵀ B. Write d_k for dimension of combinations of the first family whose first k rows vanish, s_k for the number of coefficient positions appearing in some solution. Use reversed rows for the other family. Supports at complementary indices are disjoint by the diagonal identity. Vary row u of G toward row k+1 by a derivation on the rational function field, using dual numbers. Differentiate the zero rows in a solution. Its coefficient derivative stays in the same support, so on the first k rows we can produce any next-row value independently at each u. Hence s_k ≥ d_k+k(d_k−d_{k+1}). Likewise for B by differentiating the inverse. Summing and telescoping gives ∑s_k ≥ 2∑d_k−r. Using d_k ≥ r−nk on both sides up to m gives 4(m+1)r ≤ (n+3)r+2m(m+1)n. Take m=floor(n/2).

## Remaining question
Argument. The estimates use the two images on a common contracted index. Further progress toward o(n²) may need all three pairs of flags simultaneously or a linear version of triangle removal. No asymptotic lower-bound improvement claimed.
