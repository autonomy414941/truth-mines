---
status: obstructed
---

# Fooling-set bounds for pedigree polytope lifts

A fooling set in a slack matrix of a polytope of dimension $d$ has size at most $(d+1)^2$. This caps the lower bound that a single fooling set can certify for a fixed multicommodity-flow formulation. [Friesen, Hamed, Lee and Theis](https://arxiv.org/abs/1208.2920)

## Obstructions

- Write the slack entries as $S_{ij}=b_i-a_i^T v_j$ in affine coordinates of dimension $d$. The rows $(b_i,-a_i^T)$ and columns $(1,v_j)^T$ give an ordinary rank bound of $d+1$. A fooling set of size $r$ selects a submatrix $M$ whose entrywise product with its transpose is diagonal with nonzero diagonal. Expanding a rank factorization of $M$ gives $r\leq\operatorname{rank}(M)^2$. This also applies after a slack pullback $S_2=LSR$, since multiplication can only decrease ordinary rank. [Fooling sets and rank](https://arxiv.org/abs/1208.2920)
- The pedigree membership problem uses at most $\binom{n}{3}$ coordinates. The resulting $O(n^6)$ ceiling rules out using a single fooling set to certify an exponential constraint count. A lower bound on nonnegative rank can exceed this ceiling. To apply such a bound to a membership algorithm, one must identify a fixed extended formulation valid for every query point. To deduce a lower bound on a particular exclusion list, one must also relate total formulation size to list length. [Arthanari’s membership construction](https://arxiv.org/abs/2610.15914), [Yannakakis’s factorization theorem](https://doi.org/10.1016/0022-0000(91)90024-Y)
