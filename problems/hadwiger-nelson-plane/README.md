Status: open

# Hadwiger–Nelson problem in the plane

[Draft PR #518](https://github.com/tomato414941/truth-mines/pull/518) gives an exact six-colouring of M2's 105 direction pairs, not a planar colouring. The exact extension by 38 of the 42 extra direction pairs does not certify full M3.

The cyclic two-lane planar upper-bound model fails even when every lane in every column is independently assigned its own period and unequal row heights. Scope: each period has one row for each of the lane's three colours, row heights in [m,1), p>sqrt(1+lambda^2), g(v)=sqrt(1-v^2)+lambda*v positive for within-row shifts, and 24 abs(lambda)<m. Same-palette adjacent periods are forced equal by a forbidden interval and a greatest-common-divisor argument. The two different palettes' periods are then forced equal by a boundary-density or two-sided budget argument. The previously proved equal-length reduction and concavity obstruction apply.

This is not a chromatic lower bound for arbitrary plane colourings. Neither varying phases, row heights, nor periods rescues this specific model. Prioritize a distinct palette structure or an exact finite graph route.
