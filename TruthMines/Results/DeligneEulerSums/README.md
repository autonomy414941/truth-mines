# Numerical independence of level-two Euler sums

For a string of positive integers $s=(k_1,\ldots,k_d)$ put

$$
E(s)=\lim_{N\to\infty}
\sum_{N\ge n_1>\cdots>n_d\ge1}
\frac{(-1)^{n_1}}{n_1^{k_1}\cdots n_d^{k_d}},
\qquad E(\varnothing)=1.
$$

The sign is on the largest summation variable. [Numerical.lean](Numerical.lean)
defines these ordered sums and proves convergence, including $k_1=1$.
All the statements below concern actual complex numbers.

## Theorems

Use the alphabet of odd positive integers with $\cdots\prec5\prec3\prec1$.
A Lyndon word is nonempty and strictly smaller in lexicographic order
than each of its nonempty proper suffixes. See [Indices.lean](Indices.lean)
for the order via the prefix code $k\mapsto X^{k-1}Y$ with $X<Y$.

In the namespace `TruthMines.Results.DeligneEulerSums`,
[Results.lean](Results.lean) proves the following statements with no hypotheses.

* `algebraicIndependent_alternating` proves that $\pi$ and all $E(s)$ for
  odd Lyndon words $s$ are jointly algebraically independent over
  $\overline{\mathbb Q}$.
* `algebraicIndependent_classical` replaces the singleton values by $\log 2$
  and $\zeta(3),\zeta(5),\ldots$. The depth-two value $E(3,1)$, for
  example, occurs alongside these numbers and $\pi$ in the same family.
  The normalizations follow from $E(1)=-\log 2$ and
  $E(k)=(2^{1-k}-1)\zeta(k)$ for $k\ge 2$.
* `linearIndependent_euler` proves linear independence of $E(s)$ over
  $\overline{\mathbb Q}(2\pi i)$ for **all** odd strings $s$, including
  the empty string. `linearIndependent_products` proves linear independence
  over $\overline{\mathbb Q}$ of $\pi^a E(s)$ for the same strings and
  all integers $a\ge0$, with no fixed-weight restriction.

[Deligne, *Le groupe fondamental unipotent motivique de*
$\mathbb G_m-\mu_N$, §7, Theorem 7.2](https://numdam.org/item/10.1007/s10240-010-0027-6.pdf#page=31)
proves spanning and motivic independence for general level-two values (see also
Glanois 2016 and Brown 2012 on the motivic theory, and Broadhurst 1996 on the
numerical conjectures). Numerical independence of the monomials (7.2.2) is
there conditional on Conjecture 5.6.
The algebraic theorem proves that independence directly, allowing arbitrary
powers of $\pi$ and algebraic coefficients. The linear theorem indexes
individual sums by every odd string. For instance, $(3,1)$ is Lyndon
and $(1,3)$ is not, yet $E(3,1)$ and $E(1,3)$ both occur in the linear
family alongside $E(\varnothing)=1$. A product of Lyndon sums generally
expands into several iterated integrals. To distinguish the individual
strings, the proof uses ordered finite differences on the orbit.
[LevelTwo.lean](LevelTwo.lean) checks both orders and the empty coordinate.
The proof uses neither Deligne's spanning result nor a period conjecture.
Spanning for arbitrary sign patterns lies outside these statements.

## Relation to upstream OpenAI assemblies and prior preprints

The [Hoffman assembly](../../Core/NumberTheory/Transcendence/Proofs/HoffmanBasis.lean)
treats ordinary multiple zeta values. In the [pinned upstream OpenAI *Math*
sources](../../Core/NOTICE) (commit `0a7d702b`), the separate theorem
`MixedTate.DirichletOverOne.assembled` in
[`Proofs/CommonPeriodFields.lean`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Proofs/CommonPeriodFields.lean#L413-L416)
covers opposite-parity Dirichlet values, and `catalan_val_eq` in
[`MixedTate/Dirichlet/Index.lean`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MixedTate/Dirichlet/Index.lean#L152-L156)
identifies the Catalan coordinate. We treat both assemblies as prior work.
The advance here concerns higher-depth alternating sums; the Dirichlet assembly
is outside the proof dependencies. Compare also the unrefereed, unformalized
preprint [Goel (`hexagon:2612.01575v1`)](https://hexagonmath.org/papers/2612.01575),
which outlines a period-comparison framework building on OpenAI's monodromy
manuscript while explicitly deferring level-two and level-four independence
applications.

## Proof map

1. [PowerSeries](PowerSeries.lean), [Boundary](Boundary.lean) and
   [PathExpansion](PathExpansion.lean) compare the numerical sums with
   coefficients of a straight path. Summation by parts controls approach
   to the boundary. [TransportPath](TransportPath.lean) changes the tangent
   at zero without changing words ending in $Y$. The two paths to an
   ordinary point have the usual associator as their transition.
2. The simultaneous specialization is `Joint` in
   [Specialization](Specialization.lean#L51-L58). For each group element
   a **single graph** contains the images of the Tate period, every
   coefficient of the associator and the endpoint path, and every
   auxiliary entry. [`Mark.motion`](Arithmetic.lean#L60-L107) obtains it
   from [`Middle.ordinary_paths`](../../Core/NumberTheory/Transcendence/MixedTate/Actor/Proof.lean#L413-L429),
   [`LoopModel.Attached`](../../Core/NumberTheory/Transcendence/MixedTate/Actor/Transfer.lean#L399-L412)
   and [`joint_of_attached`](Specialization.lean#L161-L168).
   [`log_arrows`](LogArrows.lean#L137-L149) supplies the logarithm and
   the diagonal of the coefficient field in that same graph.
   In [`levelTwo`](Results.lean#L40-L62) the logarithm is $\log 2$.
   For a finite set of algebraic coefficients,
   [`parameter_field`](Parameters.lean#L27-L43) chooses a number field
   containing them and $i$. Its stabilizer fixes the coefficients,
   and [`fixes_power`](Parameters.lean#L44-L51) brings a positive power
   of each element of cyclotomic character one into the required subgroup.
   [`EndpointData.linear`](Endpoint.lean#L49-L64) uses this restriction
   when transporting a relation.
3. [Distribution](Distribution.lean) and [Generators](Generators.lean)
   extract a new displacement in each odd weight. In odd weight $n\ge3$,
   the ordinary and alternating leading terms at $X^{n-1}Y$ have a common
   nonzero scale, with respective factors $2^{n-1}$ and $1-2^{n-1}$.
   This parity difference controls the extra terms from the associator
   action. Weight one comes from the translation of a logarithm of 2.
4. [Transport](Transport.lean) iterates commutators along a Lyndon
   factorization. [Rows](Rows.lean) proves the resulting matrices have
   full rank by reduction of normalized 2-adic integer entries modulo 2.
   [Density](Density.lean) eliminates successive groups of variables of
   a polynomial vanishing on the orbit.
5. For linear relations, [Differences](Differences.lean) builds ordered
   products of finite differences in the span of a restricted orbit.
   This keeps track of non-Lyndon strings as well. [Separation](Separation.lean)
   eliminates the maximal weight and depth of a putative relation.
   [Constants](Constants.lean) permits coefficients in the Tate field.

## Verification

The [Apache-2.0 comparison library](../../Core/NOTICE) (including the six modified
`MixedTate/` modules itemized in [NOTICE](../../Core/NOTICE#L167-L176)) is
separate from the MIT proofs in this directory. From the repository root run

```sh
lake build TruthMines.Results.DeligneEulerSums.Solution
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/Results/DeligneEulerSums/*.lean
```
