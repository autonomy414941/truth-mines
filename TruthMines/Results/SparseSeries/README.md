# Linear disjointness for sparse algebraic series

The Results entry points in `TruthMines.Results.SparseSeries` are [Statement.lean](Statement.lean) and [Solution.lean](Solution.lean).

Write $A=\overline{\mathbb Q}$ in $\mathbb C$. For each series fix a
number field with a complex embedding, algebraic bases
$\alpha_1,\ldots,\alpha_r$ and coefficients $c_k$ in that field.
Assume $|\alpha_i|<1$. Use arbitrary vectors $u_k\in\mathbb N^r$ and
write $d_k=\sum_i u_{ki}$. Consider the values

$$
\sum_{k\ge 0} c_k\prod_{i=1}^r\alpha_i^{u_{ki}},\qquad
\#\{k:d_k<X\}=O(\log X),\qquad h(c_k)=o(d_k),
$$

where $h$ is absolute logarithmic Weil height. The
[counting condition](Sparsity.lean) is imposed at $X=2^t$, with
$d_k\to\infty$ explicit to ensure finiteness. It counts multiplicity.
The terms may appear in any order. [Absolute convergence](Convergence.lean)
follows from these assumptions.

## Theorem

Let $S$ be generated over $A$ by **all** these values and by the
[earlier joint field](../ContinuedFractions/README.md) of bounded
continued fractions of linear complexity, scalar Mahler values,
arbitrary Fredholm subseries, and real numbers with logarithmic prefix
errors in an integer-base expansion of linear complexity. Choices of
number fields, supports, arguments and constants are independent across
generators. Let $P$ denote the [iterated curve-period field](../../Core/NumberTheory/Transcendence/Curves/PeriodDefs.lean)
and $E$ the [strict E-value field](../EFunctions/README.md).

[**Theorems `curve_disjoint` and `e_disjoint`**](Disjoint.lean).
With relative algebraic closures in $\mathbb C$,

$$
S^{\rm alg}\ \text{and}\ P^{\rm alg}\ \text{are linearly disjoint over }A,
\qquad
S^{\rm alg}\ \text{and}\ E^{\rm alg}\ \text{are linearly disjoint over }A.
$$

For example, any family of these series algebraically independent
over $A$ stays algebraically independent over either field. Indeed,
apply linear disjointness to distinct monomials. Both assertions allow
arbitrary relations within $S$. They are separate statements about
$P$ and $E$ and make no claim for their compositum.

### Clustered supports

For each $a=1,2,4,8,\ldots$, take the $a$ integers
$d=2^a+j\,2^a/a$ with $0\le j<a$. Use, for example, the summands
$d(2/3)^d$. For $t>0$ the blocks starting below $2^t$ have $a<t$, so together
they contain fewer than $2t$ terms. Yet a single interval $[x,2x)$
can contain arbitrarily many distinct exponents. In particular these
supports need not be finite unions of sequences with Hadamard gaps.
The example illustrates the hypotheses, without requiring any test
of the value for transcendence.

### Related results

* [Krisman, Theorem 1.1 and §1](https://hexagonmath.org/pdf/2612.01588v1)
  gives individual transcendence over curve periods conditionally on
  the corresponding subspace theorem, for lacunary digit series at a
  reciprocal integer. The preprint also considers gaps with lower
  ratio limit one. Here the conclusion transfers **all** relations
  for a field, and a single value can even be algebraic by cancellation.
* [Faverjon and Adamczewski](https://arxiv.org/abs/2611.12396)
  study disjointness within Mahler values. The arbitrary supports
  and small-height coefficients here require no functional equation.
* The [lacunary series theorems](../LacunarySeries/README.md) use
  geometric gaps to study internal algebraic independence over
  periods. The [Cobham theorem](../Cobham/README.md) uses a fixed
  number field as ground field and allows morphic affine codings.
  Neither input describes the moving small-height coefficients on
  arbitrary logarithmic supports considered here.

## Proof

**Simultaneous sampling.** At horizon $2^t$ list all terms with
$d_k<2^t$. Place each at $D=d_k+1$. For a candidate dyadic scale
$n$ charge it $\min(D/n,n/D)$. [Telescoping](Density.lean) gives a
total at most four per term across all scales. Add these charges for
finitely many series and include the positions of digit errors at
that horizon, which can change with $t$. The total is $O(t)$.
[Averaging](Windows.lean) selects arbitrarily large common scales
with bounded charge and $n^2\le 2^t$. Pass to one sampling ultrafilter.

For any fixed $1\le A\le W$ the [two bounds](Estimates.lean) are

$$
\sum_{d_k<An}(d_k+1)=O_A(n),\qquad
\#\{k:An\le d_k<Wn\}=O_W(1).
$$

Thus the [prefix](Prefix.lean) has height $O_A(n)$. Set its sequence
to zero outside the good scales. For any requested precision $w$,
choose $W$ large enough that the tail is $O(e^{-wn})$. The
[intermediate terms](Interval.lean) are a fixed finite list on
the sample, with heights of the coefficients $o(n)$. This gives
[expansions](Series.lean) with a single prefix fixed across all $w$.

**Moving algebraic monomials.** A height bound growing with $w$ is
insufficient for the [rational action argument](../MahlerPeriods/ActionAlgebra.lean).
Pass to a [Galois closure](Extension.lean). Give each automorphism
its own list of multiplicities for the intermediate terms. For
each list reduce the accumulated exponents modulo $Ln$, with $L$
fixed so $|\alpha_i^L|\le e^{-1}$. Keep the resulting conjugate
products in rational [integral-basis coordinates](../../Core/NumberTheory/Arith/AlgHeight/TraceCoordinates.lean).
For every fixed multiplicity bound, the coefficients together cost
$o(n)$. The exponent ranges give a [common denominator and height
bound](Budget.lean), using the [coordinate-product budget](IntegralBudget.lean), exponential in $n$ with rate independent of the
precision and multiplicity bound.

Divide all coordinates by $B^n$ to keep the [rows](Rows.lean) bounded,
and include the unscaled constant 1. Multiplication after conjugating
by $\tau$ increments the list at $\tau^{-1}$ and gives [carries](Carries.lean)
that are powers of the small parameters $(\alpha_i^L)^n$.
Choose $p$ so that $|B\alpha_i^{Lp}|\le e^{-1}$ for every $i$.
Starting from the constant row, a sufficiently large $A$ ensures
some quotient is at least $p$. This allows the extra parameter
$(B\alpha_i^{Lp})^n$ to [cancel the scaling](Clocks.lean). Only the
chosen embedding needs to contract. The resulting [action](Table.lean)
works for a fixed finite table of sequences of controlled height.

**Fields.** [Common sampling](Sampling.lean) of any finite subset
of the generated field now suffices. The digit errors use the
[same scales](Joint.lean). Apply the existing product theorems
for $P$ and $E$ separately.
