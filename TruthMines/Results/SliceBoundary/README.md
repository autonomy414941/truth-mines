# Which fields preserve trilinear slice rank up to constants?

Fix a field $K$. Write $s_K(T)$ for the minimum sum of codimensions of
three subspaces on whose product a trilinear form $T$ vanishes. Say
that $K$ has stable trilinear slice rank if some constant $C_K$ works in

$$
s_K(T)\le C_K s_{\overline K}(T_{\overline K})
$$

for every finite trilinear array. The constant may depend on the field.
Both ranks and the entrywise scalar extension use the definitions of
[InseparableSlice](../InseparableSlice/README.md).

[Statement.lean](Statement.lean) and [Solution.lean](Solution.lean) proves two results.

* In characteristic two, stability is **equivalent** to $K$ being
  finitely generated over $K^2$. The theorem is
  `TruthMines.Results.SliceBoundary.classification`.
* In any prime characteristic $p$, if $K$ is generated over $K^p$
  by a list of length $r$, the comparison holds with $C_K=3^{r+1}$.
  The theorem is `TruthMines.Results.SliceBoundary.uniform`.

The quantified arrays in Lean have the same finite index type on each
leg. This suffices for arbitrary rectangular arrays by padding with
zeros. A cover extends by adjoining all unused directions, and a cover
of the padded array restricts by intersecting with each original
coordinate space. Neither operation increases cost. The padding
observation is explanatory. The checked classification is stated for
the common-index formats. The converse in odd characteristic is outside
this formal result.

## Why this field condition arises

[Adiprasito, Kazhdan and Ziegler, Conjecture 1.16](https://arxiv.org/pdf/2102.03659#page=4)
asks for a bound over arbitrary fields with dependence only on tensor order.
[Chen and Ye, Theorem 5.11](https://arxiv.org/pdf/2409.04034#page=23)
claims such a bound using (22), whose
[underlying comparison](https://arxiv.org/pdf/2002.08435#page=2)
assumes a perfect field. [PR #639](https://github.com/tomato414941/truth-mines/pull/639)
disproves the general claim with one fixed imperfect field. This leaves
the question of which individual fields admit any uniform comparison
for single trilinear forms. Here the positive result includes imperfect
fields of finite imperfection degree. Even on this class there is no
constant independent of the number of generators in characteristic two,
by using arbitrarily long finite lists of independent variables.

## Argument

1. **One generator.** Suppose $E=K(\alpha)$ has degree $D$ and put
   $m=\lceil D/3\rceil$. For each subspace of a slice cover over $E$
   of codimension $c$, pull it back to vectors of polynomials of degree
   below $m$ by evaluation at $\alpha$. This costs at most $Dc$ dimensions
   over $K$. Filter by degree. Some leading coefficient space costs at
   most $Dc/m\le3c$. Choose the level separately on each leg. The
   expansion of the trilinear form on lifted vectors has degree at most
   $3(m-1)<D$, so its top coefficient vanishes. This coefficient is
   exactly the form on the three selected leading vectors (`lift_space`
   and `top_term` in [Core/Algebra/TensorStrength.lean](../../Core/Algebra/TensorStrength.lean)).
2. **Finite sets of coefficients.** Only finitely many basis entries
   of a minimizing cover are needed. A common $p^e$ power sends them
   into a finite separable extension with a primitive element $z$.
   Adjoin $p^e$ roots of $z$ and the $r$ generators. By induction the
   $p^e$ powers of the resulting field contain $K$, and hence $K(z)$.
   Frobenius injectivity puts the original entries in this tower.
   Iterating the leading coefficient estimate at most $r+1$ times
   proves the bound (`bounded_generators` in
   [Core/Algebra/TensorStrength.lean](../../Core/Algebra/TensorStrength.lean) and
   `generators` in [Core/FieldTheory/InseparableGeneration.lean](../../Core/FieldTheory/InseparableGeneration.lean)).
3. **Necessity in characteristic two.** When no finite list generates
   over the squares, any finite list lies in a proper subfield containing
   the squares. Choose a new element outside that subfield. A relation
   between squarefree monomials would express the new element as a
   quotient of two old square-linear combinations, or would give an
   old relation. [Independent](Independent.lean) iterates this argument
   to supply the independent multiplication factors for the tensor and
   weight-filtration comparison of [PR #639](https://github.com/tomato414941/truth-mines/pull/639).
   Its scalar-square test is now exposed for arbitrary parameters.
