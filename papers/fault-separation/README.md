# An exponential obstruction to enumerating nonzero all-wire terms

2026-12-30. [Formal claims](../../TruthMines/Results/FaultSeparation/README.md) · [Finite checks](check.py) · [Rank and proof of existence](rank.md)

## What fails

Let an XOR–AND DAG have N inputs, s binary ANDs and arbitrary affine wiring. Introduce one variable per AND output. Write E for the vector of the s gate residuals, each the XOR of that variable and the product specified by the gate. Let o be the output bit in this representation. On the full space of primary and wire bits put

    Q_λ = o + λ · E,                 Z_λ = ∑ (-1)^Q_λ.

A mask survives if the **actual integer** Z_λ is nonzero. This is stronger than consistency of the local wiring requirements. Acyclicity makes the internal assignment ↦ E a bijection at each input. The usual all-wire expansion of the output bias uses these sums.

**Theorem.** There is an infinite family of single-sink circuits with all of the following properties.

* They have s < 1.21 N, linear full-basis size, logarithmic depth, and degree N as Boolean functions. Every primary bit is essential. The AND outputs are linearly independent modulo affine functions of the primaries. Replacing any one AND output by either constant changes the computed function.
* More than $2^{1.001N}$ masks survive. Their quadratic parts are all different. The bottom layer already has full operand rank N−1 on the paired inputs and its AND outputs enter the next layer through a map of full column rank. The last primary bit enters at the sink.
* Even after partitioning **the full wire space** into affine cells of codimension at most $N/500000$, there are more than $2^{1.0008N}$ occupied pairs of a cell and a restricted polar form. Only masks with nonzero sum on that cell are counted. This counts distinct classes **before** cancellation inside a class. The bound also holds with a common affine change of all-wire coordinates and any invertible linear change of residual basis.
* If one partitions **only primary assignments**, even into arbitrary sets of unbounded codimension, distinct masks give orthogonal signs on every nonempty piece with all wire bits retained. Hence over all pieces there are more than $2^{1.001N}$ nonzero piece–mask pairs, with no two signs proportional on the same piece.

This eliminates a bound by $2^{N-\omega(\log N)}$ on the number of surviving terms to be enumerated, even with causal pruning, exact quadratic vanishing tests and the indicated changes of coordinates. It does not exclude a direct evaluation of a large sum, using the multiplicities of numerical answers, changing the nonlinear checks, or rebuilding the DAG. In particular many individual sums have the same value. There is no lower bound here on the cost of counting for this predicate or on the minimum circuit size of the predicate.

The classical ingredients are character orthogonality, evaluation of a two-bit quadratic sign and the rank inequality for a product of matrices. The recent comparison within this project is with the causal-mask bound for AND trees and the construction of nonsingular pencils with many extra sink gates. Here the gate count includes **every** sink and auxiliary AND. Our tree vertices also feed an output parity. This extra use is essential. The family is outside the single-use tree hypothesis in the causal-mask bound.

## 1. The circuit

Take B = 64 times a power of two. Put

    L = 1024 B,       m = 1443 B,       N = 2m + 1,
    s = m + 2L = 3491 B.

Use primaries $(x_i,x'_i)_{i=1}^m$ and z. The first m ANDs compute $y_i=x_i x'_i$. Use a complete binary tree with L leaves, where **leaves also denote AND gates**. At leaf j use the two operands

    1 + a_j · y,        1 + b_j · y

for binary row vectors $a_j,b_j$ of length m. At each internal vertex multiply its two children. Denote the tree outputs by $t_v$. Finally use the single sink

    w = z (∑_v t_v).

Return w. All vector sums and gate arithmetic use the binary field. There are $2L-1$ tree gates. The matrix of the $2L$ rows will be block diagonal with constant block size. Thus affine operations have linear total size, including the parity tree at the output.

The rows have three tasks. They have full column rank, so the root is the indicator of $y=0$. They give independence on a large family of subsets of leaves. They also give high polar rank on **every** subset of leaves. The [companion proof](rank.md) supplies all three properties, along with a test for affine redundancy.

## 2. Why the sums do not vanish

Write a mask as $(a,p,1)$, with $a$ on the bottom ANDs and $p_v$ on the tree. Require the root selected, $p_{\rm root}=1$. None of the assignments to the wire variables in the following sum need be consistent with the input.

* Summing the output variable w gives 2. Its two linear occurrences cancel. The root variable occurs with coefficient $1+z$, so summing it and z gives another factor 2 and fixes z to 1.
* Primary input pairs give $2^{2m-|a|}$ since the sums of $1$ and $(-1)^{xx'}$ on one pair are 4 and 2.
* Each nonroot tree variable is in exactly one sibling pair. For a vertex with children l,r, their contribution at $z=1$ is

$$
 \sum_{u,v\in\{0,1\}} (-1)^{p_{\rm parent} u v+(1+p_l)u+(1+p_r)v}
 =
 \begin{cases}
 2(-1)^{(1+p_l)(1+p_r)} & p_{\rm parent}=1,\\
 4 & p_{\rm parent}=0,\ p_l=p_r=1,\\
 0 & \text{otherwise}.
 \end{cases}
$$

Thus all these sums are nonzero exactly when no edge has both vertices unselected. Call the product of these factors $H(p)$.

* The remaining contribution on m variables is

$$
 W_p(a)=\sum_y(-1)^{a\cdot y+\sum_{j\in U(p)}(1+a_j\cdot y)(1+b_j\cdot y)},
$$

where $U(p)$ is the set of selected leaves. In particular

$$
 Z_{(a,p,1)} = 4\cdot 2^{2m-|a|} H(p) W_p(a).
$$

If the $2t$ rows at the $t=|U(p)|$ selected leaves are independent, precisely $2^{2t}$ shifts a give a nonzero $W_p(a)$. Indeed use those rows as the first $2t$ coordinates. The other coordinates force their linear coefficients to vanish, and on each pair every shift gives a sum of modulus 2. The resulting modulus is $2^{m-t}$. Distinct coefficients in the new coordinates give distinct a. Repeating a leaf can destroy the assertion, since two identical products cancel in the phase.

## 3. An integer certificate for the number of patterns

Mark a vertex by its selection bit. Let $A_h,D_h$ generate legal markings of a height-h full binary tree with root selected or unselected, respectively. The exponent of X counts selected leaves. A selected vertex allows either marking on each child. An unselected vertex forces both children selected. Consequently

$$
 A_0=X,\quad D_0=1,\qquad A_{h+1}=(A_h+D_h)^2,\quad D_{h+1}=A_h^2.
$$

Let $C=[X^{721}]A_{10}$. The exact check is

$$
 2^{23151}< C^{16} < 2^{23152}.
$$

In particular $C>2^{1446+15/16}$. The [Lean proof](../../TruthMines/Results/FaultSeparation/Solution.lean) derives the distribution from actual finite sets of ordered markings and certifies the lower inequality. Evaluate at $2^{2048}$, where no digit carries since there are 2047 vertices, and take digit 721. The [script](check.py) compares all 2050 digits of the two polynomials to ordinary convolution and checks both inequalities.

Partition the bottom of the tree into B height-10 trees. Use this C-element marking class on each and select all vertices above them. Group the B small trees into chunks of 64 consecutive trees under a common ancestor. In each chunk more than half the $C^{64}$ marking choices have independent selected rows by the [row construction](rank.md). Different chunks use disjoint coordinates. Each combined pattern selects $t=721B$ leaves. Hence there are more than

$$
 2^{1442B}\left(C^{64}/2\right)^{B/64}
 > 2^{184891\, B/64}
 > 2^{1.001N}
$$

survivors. For the last inequality use $N=2886B+1$ and $B\ge64$. No limiting estimate for a recurrence constant is required.

## 4. What remains distinct after restrictions

The polar of a binary quadratic q is

$$
 B_q(u,v)=q(u+v)+q(u)+q(v)+q(0).
$$

It ignores affine terms. For two of the selected masks, the quadratic part of their difference splits on disjoint coordinate sets.

1. A difference at a bottom gate contributes an independent pair on the primaries.
2. A difference at an internal tree vertex contributes an independent pair of child wires. Child pairs at different vertices are disjoint even when one vertex is below the other.
3. Differences at leaves contribute the pullback on y of the alternating form with one paired block per differing leaf.

The sink terms cancel. By the [rank estimate](rank.md), if d is the Hamming distance of the masks, the polar rank of the difference is at least d/2. In particular each of our survivors has its own polar among this family. The same argument including the extra sink block on z and the tree coordinates is unnecessary, as all masks here select the sink.

Restriction to an affine cell of codimension r decreases polar rank by at most 2r. Indeed, extend a basis of its direction space and delete r rows and r columns from a matrix of the polar. A class with a common restricted polar thus has diameter at most $4r$ in the original mask coordinates. If $r\le N/500000$, its size is bounded by a Hamming ball of radius $N/100000$. For $u=2^{-17}$ the binomial theorem gives

$$
 \log_2\sum_{j\le N/100000}\binom{s}{j}
 \le 17N/100000+s\log_2(1+u)<0.0002N,
$$

using $\log_2(1+u)<2u$. Every globally nonzero sum is nonzero on at least one piece. Dividing the number of such masks by this multiplicity gives more than $2^{1.0008N}$ cell–polar pairs. The argument only needs additivity over the pieces. It also works for a common weighted cover summing pointwise to one with constant weights on its affine cells. A change of affine coordinates preserves rank. Invertible recombinations of checks merely permute the masks, so measure their distance **before** that permutation.

For a partition of the primary inputs alone, there is a different argument that allows arbitrary cells. At fixed input, take two different masks. The product of their signs is a nontrivial character of the residual vector E. The map from wire assignments to E is a permutation since each successive wire value is recovered from the earlier ones and its residual. Summation over all wires gives zero. The same holds on every primary cell. Hence even unrestricted linear regrouping on a cell **within this family of signs** cannot change its expansion coefficients. This stronger statement uses the full wire cube at each input.

### Interpretation

A bound on distinct surviving polars counts the classes that would have to be considered by forming those classes explicitly. For internal-wire restrictions a class can have zero net contribution. For example, two characters that differ by a sign on a cell cancel if given equal weights. An argument that directly detects cancellations, or just returns a total without visiting the classes, is outside this lower bound. Even two different polars can have identical numerical sums. Orthogonality on primary-only cells is a statement about functions, not about their means.

The construction also cautions against a circuit lower bound based on this measure. A family with linear size and a single sink already reaches the obstruction. In natural-proofs terms this fails usefulness against small circuits already on this one family, independently of constructivity and largeness. The measure depends on the presentation by gates. The argument uses the exact truth tables of the specified local operations. It gives no separation relative to an arbitrary oracle, no claim to survive algebraic oracle extensions, and no circumvention of the relativization or algebrization barriers.
