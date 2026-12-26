# Carrying new data while separating the two silence sets

On Blackwell's binary multiplying channel each use returns the AND of
the two inputs to both terminals. Each input may depend on the local
message and all earlier outputs. Every pair of messages must be
decoded correctly at a common deadline.

Let α be the positive root of α³ = α + 2. In [Solution.lean](Solution.lean) (specified in [Statement.lean](Statement.lean)),
`TruthMines.Results.BlackwellPayload.cubic_lower` proves that symmetric zero-error
capacity is at least **log₂ α** bits per use in each direction. It
states this as x³ ≥ x + 2 for x equal to two raised to the capacity.
The function x³ − x is strictly increasing on [1,∞).
`zero_error_lower` gives the rounded-down bound **0.60538**.

[Van Overveld (1991), pp. 97–98](https://pure.tue.nl/ws/files/3509975/345254.pdf#page=106)
asks about attaining Shannon's inner bound with zero error.
[An asymmetric point](../BlackwellShannon/README.md) rules out
attaining the full region. The symmetric point near 0.61695 remains open.
The present bound improves the [0.5972 construction](../BlackwellFeedback/README.md)
and closes nearly a third of its gap to the [0.623 converse](../BlackwellPerfect/README.md).

## Three stages

1. A message consists of an m-subset of n positions and an additional
   n bits. Each user sends zeros on the chosen set and ones elsewhere.
   The public zeros give their union U. Write |U| = m+j, so the two
   sets overlap in i = m−j positions. Each party knows its own j
   unsilenced positions inside U. The two j-sets are disjoint.
2. On U, each party marks j−k of its j positions by zeros. The choice
   of which k to leave unmarked carries data. For each j-set use an
   injection from the additional n bits to pairs of a k-subset and
   an index less than ⌊2ⁿ/binom(j,k)⌋+1. Both parties can distinguish
   the two sets of marks by removing their own from the output zeros.
   This works also when j or k vanishes.
3. Given one's own message and both outputs, the other k unmarked
   positions are a subset of the i+k positions among one's m silences
   that have no mark. These k positions and the index determine the
   entire opposite message. The list therefore has size at most

       D = binom(i+k,k) (⌊2ⁿ/binom(j,k)⌋+1).

   Use a previously available perfect exchange at rate r in nats
   to exchange colors. With n = Kt, the number of colors has logarithm
   at least ln D + 6t ln 2. The counting argument in
   [BlackwellFeedback](../BlackwellFeedback/Resolve.lean) gives one
   coloring with at most K candidates per color in every list.
   Exchanging separating coordinates and their values, and rounding
   the number of old code blocks, cost at most 5t ln 2 more in units
   of r times length. Fix K first and take t sufficiently large.

[Slots](Slots.lean), [Residual](Residual.lean) and [Protocol](Protocol.lean)
construct the first two stages and their continuation as a tree in
the original `Talk` model. [Budget](Budget.lean) prices the third.
The coloring is existential. The construction provides no efficient
encoder or practical block length.

## Optimizing uniformly over all overlaps

Let R be the supremum of finite perfect exchange rates in nats, x = exp R,
and p = ln(x(1+x)/2). Use k = max(⌊m/2⌋−i,0). For i ≤ ⌊m/2⌋,

    binom(i+k,k)/binom(j,k) = binom(m,i)/binom(m,⌊m/2⌋).

The middle coefficient is at least 2ᵐ/(m+1), while binom(m,i) xʲ
is at most (1+x)ᵐ. Hence the logarithm of the ratio plus (m+j)R
is at most mp + ln(m+1). For i > ⌊m/2⌋ the ratio is one and
(m+j)R ≤ 3mR/2 ≤ mp by the arithmetic-geometric mean inequality.
Since binom(j,k) ≤ 2ⁿ the index rounding costs at most ln 2.
[Price](Price.lean) and [Length](Length.lean) obtain one padded
continuation length u for every branch with

    r u ≤ n ln 2 + mp + 13t ln 2.

Choose m by a largest term of (1+exp(−p))ⁿ. By [Supremum](Supremum.lean),

    n ln(1+exp(−p)) ≤ ln binom(n,m) − mp + ln(n+1),
    ln binom(n,m) + n ln 2 ≤ R(n+u).

For r ≥ ln 2 / 3 we have u ≤ 48n. Taking r arbitrarily close to R
and K arbitrarily large forces ln(1+exp(−p)) ≤ R, as shown by
a finite contradiction in [Upgrade](Upgrade.lean). Equivalently
1 + 2/(x(1+x)) ≤ x, giving the cubic. Repetition transfers the
bound to the existing operational zero-error capacity.
