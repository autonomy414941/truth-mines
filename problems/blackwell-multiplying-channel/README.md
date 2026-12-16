# Blackwell's binary multiplying channel

Status: open

## Target

Determine symmetric capacity of the common-output binary AND two-way channel with independent messages and vanishing joint error. In particular settle whether the Hekstra–Willems adaptive parallel-channel bound is tight, as posed in [Agentic Information Theory](https://www.gokhanmergen.com/agentic-information-theory/problems/binary-multiplier-two-way-channel.html). The converse benchmark is about 0.6462832 bits per use in each direction. The repository's #471 supplies a lower bound of 0.631837.

## Central gap

Conditioning on a suitable auxiliary transcript splits the posterior into rectangles, while each terminal sees only its local message and common outputs. The two induced entropy upper bounds are optimized separately. Can the required mixture of rectangles be sustained by a causal protocol?

## Ruled out

- Argument (prior work): plain dependence balance without an auxiliary output does not even improve Shannon's outer bound here. See Bloemen (1996), chapter 6.

## Next

Use both actual input histories directly. The genie from the earlier exploration is unnecessary. Condition on a pair of local histories (past local inputs and past common outputs). This fixes a Cartesian product of message subsets. Let x,y be the next local probabilities of sending one. Predict both a sender’s own next bit (loss P_x) and, when active, the other bit (loss Q_x). The predictions use only x. A table should satisfy, for all x,y in [0,1],

    η (L(x,P_x)+L(y,P_y)) + (1−η)(x L(y,Q_x)+y L(x,Q_y)) ≤ 2K,

where L averages the two natural log losses. Both types of sequential loss obey Kraft inequalities on correct decodings with the other message fixed. The own prediction uses the preceding own bits along with that fixed message to reconstruct the common history. The receiver prediction uses the common history and that same fixed message to predict the next output. No side information is added to the actual code. Bound an exponential moment conditionally on the Cartesian products for an exponential strong converse.

Numerical optimization suggests η≈0.08231 and K/log 2≈0.639083. Prove a finite table by kernel arithmetic and interpolation, and prove the protocol bound using the repository’s Talk model.

## Branch / PR

blackwell-input-history-converse (in progress).
