# Partition rank from subrank over every infinite field

For an order $n+1$ tensor over any infinite field, $n\ge1$, let
$\mathrm{PR}$ be partition rank and $Q$ ordinary subrank over that field.
[Subrank.lean](Subrank.lean) proves

$$
\mathrm{PR}(T)+2^n\ \le\ (Q(T)+2)^n.
$$

This includes imperfect fields of infinite imperfection degree. There is
a stronger restriction theorem. Write $T$ as an $n$-linear map with
vector output. A **complete box** of side $r$ consists of $r$ vectors
in each input space for which the $r^n$ outputs are linearly independent.
One choice of these vectors then realizes every target table of that
shape just by changing the linear map on the output.

* [Box.lean](Box.lean) proves that absence of such a box implies
  $\mathrm{PR}(T)\le (r+1)^n-2^n$. In particular this applies at $r=Q+1$.
  [Subrank.lean](Subrank.lean) proves the universal restriction step and
  uses the actual supremum over restrictions to unit tensors.
* The leading constant for **box completeness** is sharp. Optimality of
  the leading constant in the subrank inequality is left open. For every
  positive $r$, [Extremal.lean](Extremal.lean) gives an example of rank
  $r^n-1$ with no complete box of side $r$. It is a diagonal tensor with
  too few output coordinates. To see its full partition rank, solve the
  scalar equations of a putative shorter decomposition maintaining a
  common nonzero coordinate across all inputs.

## Multilinear Ramsey numbers

Here $n$ counts inputs, as in the multilinear map convention in
[Chen–Ye, Theorem 1.5](https://arxiv.org/pdf/2510.27387v1#page=3).
Consider the dichotomy between a totally isotropic restriction of side
$s$ and a complete restriction of side $t$. The former has zero output
on the entire product of the chosen subspaces. The latter has independent
outputs on a product basis, or on the increasing basis of the exterior
power for alternating maps. We prove, for $s,t\ge1$,

$$
\begin{aligned}
 R(K,n,s,t)&\le s+s^{n-1}\big((t+1)^n-2^n\big),\\
 R_\Lambda(K,n,s,t)&\le\max\left\{t,\,
 s+D\left(\binom{t+n}{n}-2^n\right)\right\},\\
 D&=\binom{s-1}{\min(n-1,\lfloor(s-1)/2\rfloor)}.
\end{aligned}
$$

The second formula is used for $t\ge n$. For $n=1$ both thresholds
simplify to $s+t-1$. Indeed the alternatives then ask for nullity at
least $s$ or rank at least $t$. A linear map of nullity $s-1$ and
rank $t-1$ shows sharpness by rank-nullity.

For $n\ge2$ both upper bounds are $O_n(s^{n-1}t^n)$.
For the alternating problem this matches the
order of [their Proposition 1.6](https://arxiv.org/pdf/2510.27387v1#page=3)
as both parameters grow. This external lower bound applies only to
the alternating problem. We make no matching-order claim for the
ordinary Ramsey number.

* [Boxes.lean](Boxes.lean) proves the first bound. For each cut in a
  partition decomposition, orient its scalar factor away from the output.
  At the last input slot of that factor impose the equations obtained by
  substituting basis vectors for all earlier inputs. Choose an entire
  $s$-dimensional space in the common kernel.
* [Ramsey.lean](Ramsey.lean) proves the second bound for alternating maps
  in every characteristic. The underlying ordered dichotomy works for
  arbitrary maps on one space, with the conclusions tested on increasing
  tuples. In the alternating case permutations and multilinear expansion
  give vanishing on the full product. [Isotropic.lean](Isotropic.lean)
  and [Prefixes.lean](Prefixes.lean) use increasing prefixes, with at
  most $D$ constraints per cut at each step.
* The methods do not require a separate comparison between geometric and
  partition rank. [Complete.lean](Complete.lean) bounds partition rank
  directly by $\binom{t+n}{n}-2^n$ if the dimension is at least $t$
  and no independent $t$-tuple gives independent increasing outputs.

## Why the coefficients give a partition decomposition

1. Put independent indeterminates in the input vectors. Use one column
   for each tuple of labels. Labels include the slot in the box case.
   In the ordered case use just one list of vectors and the increasing
   $n$-tuples of its labels. If the desired independence is impossible,
   [Columns.lean](Columns.lean) gives a nontrivial polynomial dependence
   $\sum_j c_j H_j=0$ among these vector-valued columns. In the ordered
   case first restrict to a nonzero coordinate minor of the input list.
   Infinitude is used to specialize while avoiding a zero denominator.
2. Choose a pivot $u$ and a point $b$ with $c_u(b)\ne0$.
   [Center.lean](Center.lean) multiplies the relation by a polynomial
   $D$ with $Dc_u=1-(1-c_u/c_u(b))^{n+1}$. Write $a_j=Dc_j$.
   Then $\sum_j a_j(b)H_j=\sum_j(a_j(b)-a_j)H_j$.
3. Differentiate once in each pivot label, in arbitrary coordinate
   directions, and evaluate at $b$. On the left this recovers exactly
   the tensor entry. Any other column omits a pivot label. On the right
   the pivot vanishes through order $n$. Every surviving summand has
   a nonempty set $S$ of derivatives on the centered scalar coefficient.
   This splits the entry into a product across the cut $S$ versus the
   remaining slots and the output. See [Patterns.lean](Patterns.lean),
   [Subsets.lean](Subsets.lean) and [Extraction.lean](Extraction.lean).
4. The column has to contain every pivot label outside $S$. In a box,
   record a blank at each forced position and one of $r$ choices elsewhere.
   Remove the $2^n$ encodings of the pivot. In the ordered case record
   the forced positions in one set of $n$ places and the remaining labels
   in a disjoint set of $t$ places. The result is an $n$-element subset.
   Again remove all pivot encodings. See [Ordered.lean](Ordered.lean).

## Comparison and scope

[Chen–Ye, Corollary 6.3(a)](https://arxiv.org/pdf/2510.27387v1#page=21)
give exponent $n^2$ for partition rank in terms of subrank over arbitrary
fields. Their Theorems 1.2 and 1.3 already give the degree-$n$ bound for
**geometric** rank, resolving the earlier
[Conjectures 8.1 and 8.2](https://arxiv.org/pdf/2506.16132v1#page=19)
in the sense explained in their follow-up. Their Theorem 1.3 also shows
the exponent $n$ is necessary since geometric rank is at most partition
rank. Over perfect fields the right exponent for partition rank follows
by combining their results with the
[linear comparisons of Chen–Ye](https://arxiv.org/pdf/2611.30721v2#page=16).
The extension to all infinite fields is substantive because
[uniform linear descent can fail](../Results/PartitionStability/README.md).
The new bounds also specify constants for perfect infinite fields.
The checked proofs here use no finite-field rank comparison.

The coordinate representation uses [PartitionRank.lean](../Core/Algebra/PartitionRank.lean)
with a common finite input index type and a separate output index type.
For unequal input dimensions the rank statements follow by padding with
zeros. Coordinate inclusion and projection preserve both ranks in opposite
directions. This padding observation for ranks is explanatory.
[Rectangular.lean](Rectangular.lean) checks the ordinary Ramsey bound
for arbitrary finite-dimensional input spaces of unequal dimensions
and arbitrary finite-dimensional output. The alternating statement
uses coordinate spaces.
