# A smaller degree exponent for XOR log-rank

Let $p$ be a Boolean function of binary degree at most $d=k+2$. Write
$r$ for the real rank of the sign matrix $((-1)^{p(x+y)})_{x,y}$.
The theorem `TruthMines.Results.AlternatingRank.parity_tree` in [Solution.lean](Solution.lean)
(specified as `Claim.parity_tree` in [Statement.lean](Statement.lean), proved via [Bound.lean](Bound.lean))
constructs an existence proof of a deterministic parity decision tree of depth

$$
1+2(32/3)^{\lfloor k/2\rfloor} 4^{k\bmod 2}\lceil\log_2 r\rceil
$$

or less. Thus the degree dependence in the upper bound is
$O((\sqrt{32/3})^d\log(2r))$. Each query can be simulated by two
communicated bits on XOR inputs. The players exchange the values of the
same linear form and add them to select the next subtree.

## Comparison

[Shengyu Zhang, Theorem 1.3 and §4](https://arxiv.org/abs/2611.03452)
gives $O(4^d\log r)$ in the rank parameter and asks about $O(2^d\log r)$.
Here $r$ is also the Fourier sparsity of the sign function, by diagonalizing
its XOR matrix in the Walsh basis. The new bound saves an exponential
factor $(3/2)^{d/2}$ up to absolute constants. For example, taking
$d=\lfloor (9/50)\log_2 r\rfloor$ lowers the exponent of $r$ in the
degree-based bound from $0.36$ to less than $0.308$, retaining a single
logarithm. In this range the exponent also falls below the one-third in
[Song and Zhang's general communication bound](https://hexagonmath.org/pdf/2612.01226v1#page=6).

The general log-rank conjecture and the sharper base-two question remain
open. We use rank throughout. Zhang also gives bounds in terms of other
parameters such as threshold weight.

## New ingredient

[Moshkovitz and Zhu, Theorem 1.1 and Proposition 5.5](https://arxiv.org/abs/2603.11038)
compare a multilinear matrix's generic rank to the maximum evaluated
rank. Over the binary field the loss of $2^k$ is sharp for general
$k$-linear matrices. In the XOR problem the matrix is alternating in
its $k$ inputs. We exploit the alternating constraint by simultaneous
substitutions of square-zero matrices, with a price of $8/3$ per pair
instead of four. The proof uses the tensor product and filtration
methods of [OpenAI's tensor geometry](https://github.com/openai/math/blob/main/CONTENTS.md#family-379).
The rank facts about tensor products, minors and block diagonals are
from the repository's ports of that work.

* [Filtration](Filtration.lean) proves that a matrix respecting two
  filtrations has rank at least that of its associated graded map.
  A nonzero minor of the graded map lifts with identical determinant.
* [CubeRank](CubeRank.lean) and [Substitution](Substitution.lean) compare
  the mean binary rank of a linear pencil with its rank on commuting
  square-zero operators, normalized by the operator dimension. In the
  squarefree monomial basis let $C_i$ raise the $i$th bit, $D_i$ lower
  it and $P_i=C_iD_i$. Conjugate the binary diagonal action by $1+C_i$
  to replace $P_i$ by $P_i+C_i$. Keep the degree-raising part. On adding
  an auxiliary tensor factor with commuting square-zero operators $X_i$,
  conjugation by $1+D_i\otimes X_i$ translates $C_i\otimes 1$ by
  $1\otimes X_i$. Now keep the degree-preserving part.
* [Bilinear](Bilinear.lean) makes the substitution $a_i C_1+b_i C_2$
  on each of two factors of dimension four. Alternation leaves the
  matrix at $(a,b)$ tensored with $C_1\otimes C_2+C_2\otimes C_1$.
  A unit minor of size six in dimension sixteen gives a fraction $3/8$.
  This mean-rank constant for two slots is optimal already for the
  scalar determinant of two vectors in the binary plane, nonzero on
  six of the sixteen pairs. [Averaging](Averaging.lean) iterates this
  estimate and handles any leftover slot.

## From the comparison to a tree

We follow Zhang's degree-reduction plan. The proof of the tree bound
includes the rank estimate for binary inputs, the radical argument,
descent and recursion.

1. [Difference](Difference.lean) uses the vanishing of every
   $(d+1)$-fold additive difference as the definition of degree at most
   $d$. This agrees with algebraic normal form degree. A difference
   lowers monomial degree, and differentiating in the coordinate
   directions of a highest monomial gives its nonzero coefficient.
   [Operator](Operator.lean) extends the top tensor by taking linear
   combinations of coordinate differences. [Polar](Polar.lean) verifies
   agreement on binary vectors.
2. [XorRank](XorRank.lean) bounds the rank of one difference by the
   square of the old rank via a tensor restriction. After $k$ differences
   the quadratic sign matrix contains independent characters indexed by
   the image of the polar matrix, up to row and column signs. Thus
   binary polar ranks are at most $2^k\lceil\log_2 r\rceil$.
   [RankBound](RankBound.lean) applies the new comparison.
3. [Tangent](Tangent.lean) through [Vanishing](Vanishing.lean) give a
   one-parameter proof of the radical property in Zhang's Theorem 3.12.
   If $A+tB$ never has rank above that of $A$, then $B$ sends its
   kernel to the image of $A$. For $u$ in the kernel, adjoining $Bu$
   as a column costs no rank for nonzero $t$, and a minor argument
   specializes this to zero. Symmetry now lets us change any one
   anchor along the radical while preserving the radical and maximum
   rank for some nonzero parameter. Subtraction replaces anchors one by one.
4. [Residue](Residue.lean) and [Descent](Descent.lean) work in the
   fraction field of binary power series. Normalize at a coordinate
   of least valuation, take its residue as a pivot, and induct on the
   subspace with that coordinate set to zero. This preserves dimension
   and vanishing. [Subspace](Subspace.lean) obtains a degree drop on
   all cosets. [Tree](Tree.lean) queries the coset a bit at a time,
   with an ordinary binary linear functional at each internal node.

The formal conclusion concerns the existence and depth of the tree.
The Fourier interpretation and the two-party simulation above are
standard consequences.
