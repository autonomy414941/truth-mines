# Subrank of matrix multiplication

Status: open

## Target
[Kopparty, Moshkovitz and Zuiddam, §9](https://arxiv.org/pdf/2002.09472v3#page=21) ask for ordinary subrank of matrix multiplication. Their Theorem 6.1 and Remark 6.2 bound the subrank of the n-by-n square product by ceil(3n²/4), sharp for border subrank. Seek an upper bound separating the two asymptotically.

## Candidate mechanism
Argument to verify. Suppose traces of A_i B_j C_k give the diagonal of size r. Over a rational function field take a generic k-plane U in the middle space. Among combinations of A_i annihilating U, let S be the union of coordinate supports. Define the analogous support for combinations of the B_j with image in U. The supports are disjoint by the trace identity. The first solution space has dimension at least r−nk. Its images span W with dimension at least (r−nk)/(n−k). Differentiating the equations in the free entries of a graph for U shows combinations supported on S project on restriction to U onto a space containing all maps U→W. Thus |S|≥n(r−nk)/(n−k). The other side gives the complementary bound. The balanced split suggests r≤2n²/3 in even dimension. Test the estimate and check for stronger prior art.
