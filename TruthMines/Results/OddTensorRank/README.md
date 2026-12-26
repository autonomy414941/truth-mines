# The order of the odd tensor exponent

See [the general format theorem](WEIGHTED.md) for a quadratic bound in
the subset-sum gap and an improved constant in equal odd dimensions.

For every field $F$, integer $m≥1$, and tensor $T$ of order $2m+1$ with
local dimensions at most $d≥1$, [Main.lean](Main.lean) proves

$$
\widetilde R_F(T)\le d^{m+27/m}.
$$

The theorem is `TruthMines.Results.OddTensorRank.asymptoticRank_le`. The specialization
`uniform` takes any array indexed by $2m+1$ copies of a $d$-element set.
The rank in [Format.lean](Format.lean) is the smallest number of simple tensors
over $F$ that sum to the given array. The equivalence `powerRank_le_iff`
checks this directly on coordinates, including for Kronecker powers. Asymptotic
rank is the infimum of the $n$th roots of the ranks of the positive powers.

## What this resolves

[Huanyi Zhou, Problem 8.3](https://arxiv.org/abs/2611.38525) asks for the order
of $\sigma_{2m+1}(F)-m$, where $\sigma_k(F)$ is the supremum of
$\log_d\widetilde R_F(T)$ over $d≥2$ and all nonzero tensors of order $k$
with local dimensions bounded by $d$ (Definition 3.26).
[Yilin Liu, Theorem 4.1](https://hexagonmath.org/2611.00972v1) gave an
$O(m^{-1/3})$ upper bound on this difference.

Taking that supremum in the new inequality and using Zhou's lower bound
(Theorem 5.23) gives

$$
\frac{m^2}{\sqrt{m^2-1/4}}-m
\ \le\ \sigma_{2m+1}(F)-m\ \le\ \frac{27}{m}.
$$

Thus the excess has order $1/m$ uniformly over all fields. The Lean proof
here covers the upper bound. The lower bound is cited from the literature
and is not a premise of the upper bound. The constant 27 is inessential to
this order question. The sharp value of $\sigma_3(F)$ is a separate question.

## Where the improvement comes from

For a price normalized to have joint width one, a common relay at $y$
charges at most $\log_2(d)\sum_i d(x_i,y)$ for the array, with wire
distances in a complete CAT(0) space. Take a diameter $AB$ of the sites.
Write $D=d(A,B)=1-\eta$ and let $h$ parametrize the segment by length.
The key is a family of **lower** models for squared distance along the
segment, with an upper bound on each model's perimeter.

For a site $x$ put $r(t)=d(x,h(t))$. At a dense set of interior times $t$,
there are $s\in\mathbb R$ and $V≥0$ with

$$
r(u)^2\ge (u-s)^2+V,\qquad r(t)^2=(t-s)^2+V,
$$

$$
D+\sqrt{s^2+V}+\sqrt{(D-s)^2+V}\le 2.
$$

* [Axis](Axis.lean) and [Tangent](Tangent.lean) rescale the price at a
  differentiability point of $r^2$. Blow up the diameter to a whole line,
  moving $x$ toward $h(t)$ at the same scale. Convexity at opposite points
  forces the distances of the new apex to the line to agree exactly with
  their Euclidean model.
* [FlatFan](FlatFan.lean) proves rigidity for all chords from the apex to
  the line. This supplies a convex Euclidean patch, so the flat price law
  applies. Joint convexity controls the width of the rescaled triple. The
  resulting perimeter inequality concerns the model, with no flatness
  assumption on the original triangle.
* [Ellipse](Ellipse.lean) extracts $V\le\eta$ and, more importantly near
  the first focus, $V\le4\eta(s+\eta)$. Let $c$ minimize $r$. To the right
  of $c$ one has $s\le t$. If $r(t)>t$, the diameter bound gives $s>0$
  and the touching identity gives $ts\le V$. Combining the bounds gives
  $r(t)\le t+\eta/3$ for $t\ge4\sqrt\eta$ when $\eta\le1/121$.
  Continuity extends the estimate, and reversal handles the other end.
* [Median](Median.lean) clamps the median of the minimizing times to
  $[4\sqrt\eta,D-4\sqrt\eta]$. There are $m$ sites charged to each side
  and one middle site costing at most $6\sqrt\eta$. This yields
  $m-m\eta/3+6\sqrt\eta\le m+27/m$.
* [Spread](Spread.lean) handles $\eta\ge1/121$ by the variance inequality.
  It also uses the pairwise wire inequality on a weighted triple to
  control each site's distance to its closest point on the diameter.

## Two inputs to the geometric argument

**The pairwise bound.** For independent draws with the same distribution on
sites of joint width at most one, the expected wire distance $\delta$ is
at most $1/2$. [Pairwise](Pairwise.lean) proves this version of
[Zhou's completely positive bound](https://arxiv.org/abs/2610.34273).
[Triangular](Triangular.lean) and [Blocks](Blocks.lean) isolate readable
diagonal blocks in tensor powers and apply the entropy inequality.
[Concavity](Concavity.lean) and [Tripling](Tripling.lean) construct the two
polynomial multiplication comparisons. [Convolution](Convolution.lean)
gives the interpolation bound over an infinite field. [Sampling](Sampling.lean)
averages logarithmic prices over independent placements of the inputs
and output. [Growth](Growth.lean) derives discrete concavity after
exponentiation. Together the comparisons force $2k\delta\le k+1$ for
arbitrarily many inputs $k$.

**From prices to rank.** [Transfer](Transfer.lean) realizes prices in their
CAT(0) hull, bounds every normalized price, and compares the $m$th power
of the tensor to a diagonal of size $d^{m^2+27}$. It uses the exchange and
power comparison theorems to obtain decompositions over the original
field, including finite fields. All price hypotheses are discharged in
[Main](Main.lean).

The imported arithmetic tensor geometry and entropy sources, including
the Apache 2.0 license and port details, are documented
[in the provenance note](../../Core/NOTICE).

## Verification

Run the following from the repository root.

```sh
lake build TruthMines.Results.OddTensorRank.OddSpecialization
python3 -B tools/verify_lean.py --compiled --require-compiled --allow-no-theorems \
  $(find TruthMines/Core/NumberTheory/Transcendence TruthMines/Results/OddTensorRank -name '*.lean' | sort)
```
