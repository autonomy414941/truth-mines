# Arbitrarily large loss of slice rank over the algebraic closure

For a fixed field $K=\mathbf F_2(t_0,t_1,\ldots)$ and every natural number $C$
there is a trilinear form $T$ over $K$ with

$$
\operatorname{srk}_K(T) > C\,\operatorname{srk}_{\overline K}(T_{\overline K}).
$$

[Instability.lean](Instability.lean) proves this as
`TruthMines.Results.InseparableSlice.unbounded_loss`. The field, the algebraic closure
and the entrywise change of scalars are part of the statement.

## External question and scope

[Adiprasito, Kazhdan and Ziegler, Definition 1.3 and Conjecture 1.16](https://arxiv.org/pdf/2102.03659#page=4)
ask for a bound by a constant depending only on the tensor order, over
any field, for a linear space of tensors. This gives a negative answer
already in order three for the span of a single tensor. The rank in
[Core/Algebra/TensorStrength.lean](../../Core/Algebra/TensorStrength.lean) is the minimum sum of codimensions of three
subspaces on whose product the form vanishes. This is precisely their
definition for a single generator, since vanishing for the generator is
equivalent to vanishing for all its multiples. The same observation
applies after extension. Natural constants suffice because any finite
real constant can be rounded up.

[Chen and Ye, Theorem 5.11](https://arxiv.org/pdf/2409.04034#page=23)
state the positive bound $d/2+1$ for an arbitrary field in
[Discrete Analysis 2025, paper 27](https://doi.org/10.19086/da.145807).
The proof uses (22) in Remark 5.5. The cited
[Derksen comparison](https://arxiv.org/pdf/2002.08435#page=2)
explicitly assumes a perfect field. The counterexample concerns the
arbitrary-field statement. It leaves all perfect-field results intact,
including the finite-field case.

## Construction and proof

Each position has a two-dimensional space with basis $1,u_i$, where
$u_i^2=t_i$. Use the coefficient of $u_i$ in a product of three basis
elements. The local array has value one on triples of weight one,
$t_i$ on the triple of weight three and zero elsewhere. Take the tensor
product over $n=3m$ independent positions.

* Over $K$, contracting the first leg by $x$ and permuting the output
  coordinates gives an operator whose square is the scalar
  $\sum_{a\in\{0,1\}^n} x_a^2\prod_{i:a_i=1}t_i$ times the identity.
  The local multiplication operators commute, so characteristic two
  cancels all cross terms. After clearing a common denominator, the
  Euler operators $t_i\partial_{t_i}$ project onto the separate bit
  conditions. The scalar is nonzero for every nonzero $x$. This gives
  slice rank at least $2^n$ since a nonzero first input pairs the
  other two spaces perfectly. See [Parameters](Parameters.lean),
  [Anisotropic](Anisotropic.lean), [Factors](Factors.lean) and
  [Nonsingular](Nonsingular.lean).
* Over the algebraic closure replace $u_i$ by $u_i+\sqrt{t_i}$.
  [Shear](Shear.lean) checks this invertible change on all three legs.
  Now each supported triple has one set bit per position across its three words. Thus the
  subspace supported on words of weight greater than $m$ kills the
  transformed form on its cube. Its codimension $L$ satisfies
  $4^m L\le 3^{3m}$ by summing $2^{n-|a|}$ over words. This gives a
  cover of cost $3L$, as proved in [Price](Price.lean) and
  [Cover](Cover.lean). The ratio grows at least as $(32/27)^m/3$.

The proof uses the tensor product and filtration perspective of
[Euclidean and arithmetic tensor geometry](https://github.com/openai/math/blob/main/CONTENTS.md#family-379).
A related purely inseparable example appears in
[Barez, Proposition 9.1](https://hexagonmath.org/pdf/2612.01299v1#page=14),
where a tensor and its square distinguish ground-field support and
flag functionals. Repeating one quadratic factor creates nilpotents
already over the original field. Independent parameters here preserve
full rank through an arbitrarily long product, while all factors
acquire square-zero generators after extension. The separation is for
ordinary slice rank. It is consistent with field invariance of the
asymptotic slice rate of powers of a fixed tensor.
