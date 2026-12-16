# Blackwell's binary multiplying channel

Status: open

## Target

Determine symmetric capacity of the common-output binary AND two-way channel with independent messages and vanishing joint error. In particular settle whether the Hekstra–Willems adaptive parallel-channel bound is tight, as posed in [Agentic Information Theory](https://www.gokhanmergen.com/agentic-information-theory/problems/binary-multiplier-two-way-channel.html). The converse benchmark is about 0.6462832 bits per use in each direction. The repository's #471 supplies a lower bound of 0.631837.

## Central gap

Conditioning on a suitable auxiliary transcript splits the posterior into rectangles, while each terminal sees only its local message and common outputs. The two induced entropy upper bounds are optimized separately. Can the required mixture of rectangles be sustained by a causal protocol?

## Ruled out

- Argument (prior work): plain dependence balance without an auxiliary output does not even improve Shannon's outer bound here. See Bloemen (1996), chapter 6.

## Next

Examine additional information-balance inequalities compatible with the optimal conditional split, and check stability of the candidate equality laws. Also consider converting the extremal law into an improved coding strategy.

## Branch / PR

None yet.
