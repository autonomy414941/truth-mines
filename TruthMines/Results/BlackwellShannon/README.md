# An independent-input rate pair excluded by zero error

[Van Overveld (1991), p. 98](https://pure.tue.nl/ws/files/3509975/345254.pdf#page=106)
asks whether Shannon's inner bound for the binary multiplying channel
is achievable with zero error. **The answer for the region is no.**
The Lean theorem `TruthMines.Results.BlackwellShannon.shannon_inner_fails_zero_error` ([Statement.lean](Statement.lean), [Solution.lean](Solution.lean)) proves
non-inclusion of the convex hull in the zero-error region.

For independent inputs with probabilities 31/32 and 1/2 of sending
one, the two rates in bits per use are

    R_A = h₂(1/32) / 2,    R_B = 31/32.

The first input is visible exactly when the second input is one,
and conversely. This is the product-input formula in
[Bloemen (1996), §1.6.3, equations (1.59)–(1.60)](https://pure.tue.nl/ws/portalfiles/portal/1340998/463500.pdf#page=30).
The pair satisfies **3 R_A + 7 R_B > 7.082**. Yet every zero-error
feedback code satisfies **3 R_A + 7 R_B ≤ 7.073**.
The symmetric Shannon point near 0.61695 remains open.

## Operational meaning

Each encoder can adapt to the entire common AND history. Both
results use the fixed-length `Talk` model with independent messages.
`shannon_point_separation` proves both vanishing-error achievability
and exclusion with zero error for this same pair. The formal rates
are in nats. The inequalities above appear with factors of log 2.

* `Independent` applies the feedback coding theorem to one ordinary
  independent-input AND with a 32-letter left alphabet and a fair
  right bit. The payoff estimates are from the opening in
  [BlackwellCorner](../BlackwellCorner).
* `Exclusion` uses the closure of the downward-closed union over
  all positive lengths of the rates of perfectly decoded codes.
  Thus exclusion holds even if one asks only for some block length
  at each accuracy. The inner region uses the convex hull of all
  independent-input rectangles, as in
  [van Overveld, Definition 2.2.2](https://pure.tue.nl/ws/files/3509975/345254.pdf#page=20).

## Weighted converse

Use nonnegative path weights L at the left terminal and R at the
right terminal. When the local input is zero, the weight stays
unchanged. When it is one, multiply by an amplitude indexed by
the output. The two possible amplitudes have sum of cubes at most
one. Perfect decoding then bounds the sum of cubes of the weights
over opposite messages by one for each fixed local message.

For message set sizes A and B, Hölder gives

    (∑ L² R)³ ≤ (∑ L³)² ∑ R³ ≤ A² B.

The key is a lower bound for each individual left message,
uniform over its adaptive strategy. For a class of b right
messages with the same input history and n remaining steps,

    ∑ L² R ≥ b^(10/9) (29/50)^n

if the left decoder recovers every message in the class. Summing
over the A left messages at the root and comparing the two bounds
gives 3 log₂ A + 7 log₂ B ≤ −9 n log₂(29/50).

## Guarantee for either left input

Fix left amplitudes α₀ = 0.782 and α₁ = 0.805. Let y be the
fraction of right messages in the current class sending one.
Write c = (1−y)^(10/9) and r = y^(10/9). Choose right amplitudes
β₀ and β₁ using only y, satisfying

    β₀³ + β₁³ ≤ 1,
    c + r β₀ ≥ 29/50,
    α₀² c + α₁² r β₁ ≥ 29/50.

The last two inequalities correspond to the left input zero and
one. They propagate the lower bound through each use of the
protocol. At a leaf the class has size at most one.

`Polygon` lists thirteen vertices in (c,r,u,v) coordinates, where
u = r β₀ and v = r β₁. Their first two coordinates come from
intersections of neighboring tangents to the power curve, rounded
down to the grid. The last two are obtained by rounding the
nonnegative requirements on u and v up. `Envelope` checks the
linear inequalities and the convex constraint u³ + v³ ≤ r³ under
interpolation. A dual norm test places the curve above the polygon.
`Weights` normalizes the interpolated values, including at y = 0.
`Cubes` proves the Hölder estimate and its two-coordinate form for
interpolation. `Paths` and `Converse` perform the protocol induction
and comparison. All numerical checks use exact integers in Lean.
