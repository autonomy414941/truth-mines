# Subrank of matrix multiplication

Status: open

## Target
[Kopparty, Moshkovitz and Zuiddam, §9](https://arxiv.org/pdf/2002.09472v3#page=21) ask for ordinary subrank of matrix multiplication. Their Theorem 6.1 and Remark 6.2 bound the subrank of the n-by-n square product by ceil(3n²/4), sharp for border subrank. Seek an upper bound separating the two asymptotically.

## Candidate mechanism
Argument to verify. Suppose traces of A_i B_j C_k give the diagonal of size r. Over a rational function field take a generic k-plane U in the middle space. Among combinations of A_i annihilating U, let S be the union of coordinate supports. Define the analogous support for combinations of the B_j with image in U. The supports are disjoint by the trace identity. The first solution space has dimension at least r−nk. Its images span W with dimension at least (r−nk)/(n−k). Differentiating the equations in the free entries of a graph for U shows combinations supported on S project on restriction to U onto a space containing all maps U→W. Thus |S|≥n(r−nk)/(n−k). The other side gives the complementary bound. The balanced split suggests r≤2n²/3 in even dimension. Test the estimate and check for stronger prior art.

## Stronger flag argument
Argument, pending Lean. Instead of one k, use a generic invertible matrix of indeterminates G. Replace A_i by A_i G, B_i by G⁻¹ B_i. Write d_k for the dimension of combinations of the A_i vanishing on the first k columns, s_k for the size of their coordinate support. Vary any of the first k columns of G toward column k+1 by a derivation on the rational function field. Differentiating the vanishing equations preserves coefficient support and gives a copy of the possible column k+1 values in each selected column. Thus s_k ≥ d_k + k(d_k−d_{k+1}). Likewise for B with rows in reverse order, by differentiating G⁻¹G. The supports at complementary indices are disjoint. Summing and telescoping gives (n+1)r ≥ 2(2∑ d_k − r) with the two sums averaged between A,B. Substituting d_k ≥ max(0,r−nk) suggests 2r ≤ n(n+1). This would separate ordinary from border subrank by a factor approaching 3/2.
