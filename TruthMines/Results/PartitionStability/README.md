# Partition and Schmidt rank over imperfect fields

[Adiprasito, Kazhdan and Ziegler, Conjecture 1.7](https://arxiv.org/pdf/2102.03659#page=2)
asks whether the Schmidt rank of a multilinear form over an arbitrary field
is at most a constant depending on the order times its rank over the algebraic
closure. [Chen and Ye, Conjecture 1.3](https://arxiv.org/pdf/2605.04859#page=3)
state the partition rank version.

**Both comparisons fail in every order $d\ge 3$, in every positive
characteristic.** Even allowing dependence on the field does not suffice in
general. One fixed counterexample field for each prime $p$ is the rational
function field in countably many variables over $\mathbb F_p$.

## Exact field criterion

Let $K$ be an infinite field of prime characteristic $p$, let $n=d-1\ge 2$,
and let $R$ be either rank. [Statement.lean](Statement.lean) and [Solution.lean](Solution.lean) proves

$$
\bigl(\exists C\in\mathbb N,\ \forall T,\quad
  R_K(T)\le C R_{\overline K}(T_{\overline K})\bigr)
\quad\Longleftrightarrow\quad
K=K^p(b_1,\ldots,b_r)\text{ for some finite list in } K .
$$

The names in the namespace `TruthMines.Results.PartitionStability` are
`classification` and `schmidt_classification`. The right side uses
[`Generates`](../../Core/FieldTheory/InseparableGeneration.lean), quantified over subfields
containing the $p$-th powers. The explicit negative results
`counterexample` and `akz` quantify over **every** proposed constant.

* [Comparison.lean](Comparison.lean) gives $C=2^n n^{r+1}$ for partition
  rank. The proof of `schmidt_classification` costs at most another $2^d$.
* For every $K$ failing the field criterion and every $m\ge 0$,
  [Gap.lean](Gap.lean) constructs an order-$d$ tensor of side $N=p^{3m}$
  with partition rank at least $N$ over $K$ and at most
  $3N(27/32)^m$ over the closure. It uses no restriction comparing $p$ to $d$.

## What is measured

[PartitionRank.lean](../../Core/Algebra/PartitionRank.lean) uses $n$ inputs with a common finite coordinate
type and a separate finite output coordinate type. A partition product
chooses a nonempty subset of the input slots. Its first array takes only
the coordinates indexed by that subset. Its second array takes the remaining inputs and the
output. Orienting a bipartition away from the output gives this format even
when both sides have size at least two. The minimum number of products
is attained. The zero tensor has an empty decomposition.

[PartitionRank.lean](../../Core/Algebra/PartitionRank.lean) defines the associated multilinear form
$\sum_{f,o} T_{f,o} Y_o \prod_i X_{i,f(i)}$ in disjoint groups of variables, and
[Statement.lean](Statement.lean) defines the Schmidt decompositions (`Products`, `schmidt`) allowing
any two factors of total degree below $d$ per product as in
[Definition 1.1](https://arxiv.org/pdf/2102.03659#page=1).
[Factors.lean](Factors.lean) and [Bridge.lean](Bridge.lean) prove
$\mathrm{Schmidt}\le\mathrm{PR}\le 2^d\mathrm{Schmidt}$.
Differentiate first in the output, then once in each input group. Center
the undifferentiated factor at zero. The discarded constant would multiply
a full derivative of a lower-degree polynomial, which vanishes.
The remaining terms split by the Leibniz rule. No factorial is inverted.
[Factors.lean](Factors.lean) (`map_multilinear`) also checks that extending the array entrywise
maps the polynomial coefficients by the field embedding.

The stated index convention suffices for arbitrary finite rectangular
formats by padding with zeros. Extend each partition factor by zero on
the new coordinates, or restrict it to the old ones. For Schmidt rank
adjoin unused variables, or substitute zero for them. This padding
observation is explanatory. The checked theorems use the index types above.

## Positive direction

1. **Mix independent copies.** A decomposition over the closure is defined
   over a tower of at most $r+1$ simple extensions by the
   [generator lemma](../../Core/FieldTheory/InseparableGeneration.lean). At a simple step
   of degree $D$ use $m=\lceil D/n\rceil$ Lagrange basis polynomials on
   $m$ distinct ground-field nodes, evaluated at the generator. If a
   contraction with the resulting mixtures vanishes, its interpolating
   polynomial has degree at most $n(m-1)<D$, hence is zero. Evaluating at
   the nodes recovers vanishing on each copy. `Copies` and `tower` in
   [PartitionRank.lean](../../Core/Algebra/PartitionRank.lean) compose these mixtures. The total degree
   of the field extension divided by the number of copies is at most
   $n^{r+1}$.
2. **Solve the cuts.** Set the factor away from the output in each
   partition product to zero. This suffices for vanishing on every output.
   Order each equation by its last input slot. With all earlier slots
   chosen, it is linear in that slot. Take the coordinates of the equation
   in an extension basis. `mix` in [PartitionRank.lean](../../Core/Algebra/PartitionRank.lean)
   constructs polynomial solutions using
   [division-free elimination](../../Core/Algebra/PartitionRank.lean) (`solve`).
   There is at most one pivot per scalar equation. In each slot all other
   coordinates equal independent variables multiplied by a common nonzero
   polynomial. `block` in [PartitionRank.lean](../../Core/Algebra/PartitionRank.lean) selects a copy
   with at most the average pivot count. Infinitude gives polynomial identities from
   pointwise vanishing.
3. **Extract a decomposition.** At a point avoiding the scales' zeros,
   translate the independent variables so that the scaled variables agree
   there with the solution. Only pivot coordinates can differ as
   polynomials. Thus the product of the scales times the translated tensor
   belongs to the [pivot-error ideal](../../Core/Algebra/PartitionRank.lean).
   Replace the multiplier by its $p$-th power normalized to be one at the
   point. All its derivatives of positive order vanish. Take one derivative
   per input at that point. On one side this [recovers](../../Core/Algebra/PartitionRank.lean)
   (`recover`) the tensor. On the other, [Leibniz expansion](../../Core/Algebra/PartitionRank.lean)
   (`split_derivatives`) yields at most $2^n$ terms per pivot. An error receiving no derivative
   vanishes at the point, and all other terms give genuine partitions.
   See `extract` in [PartitionRank.lean](../../Core/Algebra/PartitionRank.lean).

## Negative direction

Take a degree-$N$ field extension generated by $3m$ independent $p$-th
roots. With a basis $b$ and a ground-field linear functional $D$ satisfying
$D(1)=1$, use the array $D((\prod_i b_{f(i)}) b_o)$.
[The lower bound](Multiplication.lean) uses
[the same ordered linear systems](../../Core/Algebra/PartitionRank.lean) over the ground field.
Fewer than $N$ cuts leave a nonzero vector in every slot while killing the
contraction. The product of those vectors in the extension field is
invertible, so pairing with its inverse contradicts $D(1)=1$.

After scalar extension the differences between the two copies of each
root in the tensor product have $p$-th power zero. The
[high-degree subspace lemma](../../Core/Algebra/TensorStrength.lean) makes
triple products vanish there, with codimension at most the number of
digit words of sum at most $m(p-1)$. [High.lean](High.lean) and
[Slices.lean](Slices.lean) telescope on two input slots and the output.
The remaining slots stay in the other factor of each slice.
The [digit bound](../../Core/Algebra/TensorStrength.lean) gives the result.

## Scope relative to prior work

* [Baily and Lampert, Theorem 2.3](https://arxiv.org/pdf/2410.00248v3#page=4)
  give a comparison to geometric rank with a constant depending on absolute
  transcendence degree. Their Proposition 4.3 explicitly notes the bound
  is vacuous for infinite transcendence degree. The field criterion here
  covers, for example, a rational function field in finitely many variables
  over a perfect field of infinite transcendence degree.
* [Chen and Ye, Theorem 4.9](https://arxiv.org/pdf/2605.04859#page=12)
  establish stability over perfect infinite fields, and their
  [Corollary 7.4](https://arxiv.org/pdf/2611.30721v2#page=16) covers all
  perfect fields. Their direct-sum argument motivates simultaneous recovery.
  [Bik, Draisma, Lampert and Ziegler, Theorem 1.14](https://arxiv.org/pdf/2502.10007v2#page=5)
  give a polynomial bound even in terms of border partition rank. Here the
  comparison is to ordinary rank over the closure.
* [Earlier slice results](../../SliceBoundary/README.md) addressed three
  slots with a converse in characteristic two. The all-field trilinear
  claim in [AKZ Theorem 1.9](https://arxiv.org/pdf/2102.03659#page=3)
  invokes a [comparison assuming perfection](https://arxiv.org/pdf/2002.08435#page=2).
  Higher orders require handling arbitrary partition factors in the lower
  bound and in descent. [Cubic strength](../CubicStrength/README.md)
  supplies the root and nilpotence machinery. Its theorem concerns cubic
  forms in characteristic greater than three.
