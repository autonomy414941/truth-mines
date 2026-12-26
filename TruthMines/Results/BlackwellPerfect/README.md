# Zero error costs rate on the binary multiplying channel

`TruthMines.Results.BlackwellPerfect.blackwell_zero_error_converse` ([Statement.lean](Statement.lean), [Solution.lean](Solution.lean)) proves that every perfectly
decoded n-use feedback code with message sets A and B satisfies

    log₂ |A| + log₂ |B| ≤ 1.246 n.

Thus the symmetric zero-error capacity is at most **0.623** bits per use.
The construction in [BlackwellInterleave](../BlackwellInterleave) attains
at least 0.6331358 with vanishing average error. The theorem
`zeroErrorCapacity_gap` proves a gap of at least **0.0101358**.

## Question and scope

Both capacities use the same fixed-length `Talk` protocols. Each terminal
knows its own message and every preceding AND output. The upper bound
requires correct decoding in both directions for every message pair.
It even allows the witnessing block lengths to form a subsequence.
The lower bound holds for every sufficiently long block.

[Bloemen (1996), end of §2.7](https://pure.tue.nl/ws/portalfiles/portal/1340998/463500.pdf#page=61)
records the conjectured loss for fixed-length zero-error strategy trees.
This establishes such a loss for the binary multiplying channel.
[Van Overveld (1991), pp. 97–98](https://pure.tue.nl/ws/files/3509975/345254.pdf#page=106)
also asks whether Shannon's independent-input region can be attained
with zero error. The new upper bound still allows the symmetric Shannon
point near 0.61695. The proof does not cover variable-length protocols
charged by expected duration. Bounds for
[nonadaptive codes](https://pmc.ncbi.nlm.nih.gov/articles/PMC8625502/)
alone would leave the effect of feedback unresolved.

## Two path weights

At each terminal introduce a nonnegative path weight, initially one.
Whenever the terminal sends zero the weight stays unchanged. When it
sends one, multiply by a factor depending on the output bit. The two
possible factors have sum of squares at most one. For each fixed local
message, summing the final squared weights over the opposite messages
gives at most one by perfect decoding (`Budget`).

Write L and R for the two weights. Cauchy–Schwarz bounds the sum of LR
over all pairs by √(|A||B|). We can choose the factors so that this sum
is at least

    (|A||B|)^(17/16) (769/1250)^n.

The comparison gives the rate bound (`Bound`, `Capacity`).

## Forcing a lower bound

At a fixed public history, also fix each terminal's history of private
inputs. The possible pairs form a rectangle. Let x be the fraction
sending one in the first local class, and y the analogous second
fraction. For d = 17/16 write

    c(x) = (1−x)^d,   r(x) = x^d,
    u(x) = r(x) times the output-zero factor,
    v(x) = r(x) times the output-one factor.

Both terminals use the same factor rule, each with its own fraction.
The crucial inequality for all x,y in [0,1] is

    c(x)c(y) + u(x)c(y) + c(x)u(y) + v(x)v(y) ≥ 769/1250.

The four terms are exactly the contributions of the four child
rectangles after removing the parent size factor. Apply induction to
each child in its appropriate output subtree. At depth zero every
nonempty perfectly decoded rectangle contains a single pair. This
proves the lower bound in `Rectangles`.

## Checking all frequencies

`Certificate` lists 32 points (c,r,u,v) with integer numerators.
They were found by intersecting nearby supporting lines to the power
curve, optimizing the two active factors at each vertex against all
pairs, and refining near the tight constraints. Only the integer data
enter the proof.

* `Geometry` and `Polygon` check that each projected segment lies
  below the curve. In unscaled coordinates a line Dc + Cr = M needs
  (M/D)¹⁶ + (M/C)¹⁶ ≤ 1 by weighted AM–GM.
* Each vertex satisfies u² + v² ≤ r². Convex interpolation preserves
  this inequality and extends the pair test by bilinearity.
* `Rule` uses the interpolated u,v divided by the available active
  mass. Excess inactive mass can only increase the pairing. The
  zero-active endpoint is included.

All comparisons, including the final logarithmic rounding, are
kernel checked.
