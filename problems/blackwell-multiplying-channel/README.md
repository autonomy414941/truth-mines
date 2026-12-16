# Blackwell's binary multiplying channel

Status: open

## Target

Determine symmetric capacity of the common-output binary AND two-way channel with independent messages and vanishing joint error. In particular settle whether the Hekstra–Willems adaptive parallel-channel bound is tight, as posed in [Agentic Information Theory](https://www.gokhanmergen.com/agentic-information-theory/problems/binary-multiplier-two-way-channel.html). The converse benchmark is about 0.6462832 bits per use in each direction. The repository's #471 supplies a lower bound of 0.631837.

## Central gap

Conditioning on a suitable auxiliary transcript splits the posterior into rectangles, while each terminal sees only its local message and common outputs. The two induced entropy upper bounds are optimized separately. Can the required mixture of rectangles be sustained by a causal protocol?

## Ruled out

- Argument (prior work): plain dependence balance without an auxiliary output does not even improve Shannon's outer bound here. See Bloemen (1996), chapter 6.

## Next

Prove and optimize a joint converse. Let U be the adaptive HW transcript, V the first sender’s past inputs with past outputs, and x the conditional probability of an active first input given V. Write (a,b) for the product probabilities given U. Conditioning additionally on U does not change x because V fixes all earlier local actions. Hence E[x|U]=a and the second input has probability E[b|V] given V. The first message needs rate at most E h(x) by disclosing the first input history. The second message needs rate at most E[x h(E[b|V])]. Use both constraints on the same coupling as HW, and symmetrize.

Computation at the candidate three-atom optimizer: tightness of the direct tangent forces E[b|V]=0.66353 whenever x>0. Then all such local states must draw significant weight from the atom b=0.39816, which has a=0.96852 and hence very little inactive mass. This leaves only about 0.19 bits for E h(x). Seek a uniform certificate using a prediction for the other bit that depends on x.

## Branch / PR

None yet.
