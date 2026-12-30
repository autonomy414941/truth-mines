# One choice of rows for all the masks

[The circuit and the counting obstruction](README.md)

The construction is by a finite existence proof for one constant-size binary matrix. We give a deterministic specification by taking the first successful matrix in row-major lexicographic order, repeated across disjoint groups of coordinates. The specification is uniform in the number of copies. The constant search is extremely large. We do not claim to have stored a concrete successful matrix of this size.

## 1. What one chunk must satisfy

Put $\ell=1024\cdot64=65536$ and $M=1443\cdot64=92352$. Draw $2\ell$ independent uniform binary rows of length M in the order of the operands of the leaves. They form one matrix. The leaves under each tree vertex occupy a contiguous interval. A chunk consists of 64 height-10 subtrees and the complete tree connecting them.

Here are simultaneous conditions and the bounds on the corresponding failure probabilities. No independence between conditions is needed.

**Full column rank.** Every nonzero vector is killed by all rows with probability $2^{-2\ell}$. The failure probability by a union bound is at most $2^{M-2\ell}$.

**No redundant layer.** For every proper node v of the chunk tree let r be the number of rows under it. Include all these r rows, and one predetermined row from each other node of the same height. Require these rows together to be independent. Their number is

$$
 r+2\ell/r-1 \le \ell+1,\qquad 2\le r\le\ell .
$$

This follows by expanding $(r-2)(r-\ell)\le0$. For any k fixed rows, the probability of dependence is below $2^{k-M}$ by testing nonempty combinations. The probability of any failure is at most $2\ell\,2^{\ell+1-M}$.

**Many independent selections.** Consider all $C^{64}$ marking choices for the 64 height-10 trees in the chunk as in the [pattern count](README.md#3-an-integer-certificate-for-the-number-of-patterns). Each chooses exactly $2\cdot721\cdot64=M-64$ rows. The expected fraction failing independence is less than $2^{-64}$. The probability that at least half fail is below $2^{-63}$.

**All-subset rank.** For U any set of w leaves in this chunk, let A be the matrix of their $2w$ rows.

* If $w\le\ell/16$, require full row rank. Even paying for all $2^\ell$ subsets gives failure probability at most $2^{\ell+\ell/8-M}$.
* If $w>\ell/16$, set $d=\ell/32$ and $k=\min(2w,M)-d$. Exclude rank at most k. Such a matrix has a spanning list of k rows, allowed to include redundant rows. After choosing their indices and exposing their values, each other row lies in the span with probability at most $2^{k-M}$. Thus the probability for one subset is at most

$$
 \binom{2w}{k} 2^{-(M-k)(2w-k)}
 \le 2^{2\ell-d^2}.
$$

The union bound is at most $2^{3\ell-d^2}$.

The five displayed or stated failure bounds sum to less than one. Fix a successful chunk. Use the same matrix for each chunk on fresh coordinates. This permits linear full-basis size despite the large constant. It suffices to use an ordinary balanced XOR tree for each affine form. The depth is logarithmic including the top parity.

## 2. Uniform polar separation

Let J be the nonsingular alternating matrix exchanging coordinates of every pair. The polar matrix of the sum of the selected leaf products on the y variables is $A^\top J A$. The two added constants per product have no effect on it. The rank inequality for a product gives

$$
 \operatorname{rank}(A^\top J A)\ \ge\ 2\operatorname{rank}(A)-2w.
$$

If $w\le\ell/16$ this gives $2w$. Otherwise it gives at least

$$
 \min(2w,2M-2w)-\ell/16 \ \ge\ w/2.
$$

For the second inequality use $w>\ell/16$, $w\le\ell$ and $M>1.4\ell$. Adding ranks across disjoint chunks proves the all-subset estimate in the main argument. This bound is uniform, so it applies to the symmetric difference of two sets chosen **after** seeing the rows. Independence for a typical single set would be insufficient.

## 3. Degree, independent gates, and sensitivity to replacements

First regard y as independent bits. The function at a tree vertex is the indicator that every row below it vanishes. A system of rank r gives a Boolean polynomial of degree r. Invertible linear changes preserve degree in both directions, and in suitable coordinates this indicator is a product of r complemented bits.

Within a chunk every proper vertex has degree equal to its number of rows. For any nonempty sum of nodes at the same level choose one v in the sum. Restrict the one predetermined row from every other node of that level to **take value one**. This is a consistent restriction. Every other term vanishes and the rows of v still vary independently by the no-redundancy condition. Hence the degree of the sum is at least the degree of v. Lower levels have smaller degree and cannot cancel it. Across different chunks use disjoint variables. At and above the chunk roots the indicators test that entire groups of y bits are zero. The degrees start at M and double at each step. At a fixed level their leading monomials are distinct. These arguments prove linear independence modulo affine functions of y.

Every y is realized by the bottom gate layer. Substitution $y_i=x_i x'_i$ maps distinct squarefree monomials to distinct squarefree monomials of twice the degree. The top root alone has degree m in y. The sink multiplies by the fresh bit z and has degree $2m+1=N$. This proves linear independence of all AND outputs modulo primary affine functions and essentiality of every input. In particular the degree-N coefficient is one, so the accepting count is odd.

Finally consider replacing a single output by a constant. Replacing a bottom gate removes its exclusive pair of primary variables, and replacing the sink makes the answer constant. A nonroot tree node and its sibling each test membership in a proper subspace of the y cube. The first subspace is not contained in the second by the row condition, or by disjoint coordinates above a chunk. Hence some assignment has the node equal to one and the sibling zero. To give the node value zero with its sibling also zero, choose a point outside both subspaces. Two proper subspaces never cover a vector space. In each case the sibling prevents propagation up the tree, while the parity readout at $z=1$ sees the change. At the root use its two possible values directly. These are local substitution tests. They do not establish minimality under arbitrary circuit rewrites.
