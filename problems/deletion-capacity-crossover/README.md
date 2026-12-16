# Crossover of the large-alphabet and high-deletion limits

Status: solved

## Target

Determine iid q-ary deletion capacity per survivor to additive o(1) nats, uniformly in the survival probability p in (0,1). This would give all transition points where the optimal constant input repetition changes in the regime p ln q of order one.

The [Cheraghchi–Ribeiro survey](https://arxiv.org/abs/1910.07199) discusses large alphabets in (19). Prior endpoints include fixed p [here](https://github.com/tomato414941/truth-mines/pull/556) and [Mergen](https://www.gokhanmergen.com/agentic-information-theory/papers/qary-deletion-large-alphabet.html) taking p to zero before q grows. The two endpoints do not determine the joint asymptotics.

## Central gap

Write L=ln q. The uniform formula is the erasure rate L minus h(p)/p plus
max over positive integers k of ln k − (k−1)pL/2.
A converse has to work for arbitrary input processes, including input letters occurring at many distances, and retain the integer constraints on multiplicities. Uniformity should include probabilities smaller than every inverse power of q.

## Ruled out

- Argument: inserting p=A/L in the fixed-p first correction leads to a factor exp(2 ln(2)/p)/q, unbounded for A<2 ln(2). That expansion cannot be applied termwise.
- Argument: recovering only the nested limit p to zero and then q large would duplicate Mergen's December result.

## Proof

In a block with expected output length about L, a letter of multiplicity k permits at most k choices per appearance in an alignment, but it produces kp−1+(1−p)^k expected repeat outputs. Charge repeats of any lag at almost L nats apiece under a single reference law, with a quadratic length cost for normalization. Optimize the resulting scalar inequality. For the lower bound repeat independent uniform letters in runs of the maximizing length. A randomized decoder guesses all but the last group length using geometric weights of mean kp. It reads a letter if the guessed group is nonempty and otherwise chooses a uniform guess. Even when neighboring surviving groups contain the same symbol, the term from the true cuts suffices. The last, possibly shorter, group needs no cut.

Lean checks the signed error bounds −6/L and 142 ln(L)/L for L≥4, ln L≥1 and L≥132 ln L, simultaneous in 0<p<1. The integer optimizer is the ceiling of 1/(exp(pL/2)−1). The gain converges to the stated maximum at every fixed pL, with ties at 2 ln(1+1/k). Capacity uses the block information formula. Its operational interpretation is external.

## Next

The uniform o(1) target is met. A sharper estimate might charge adjacent and separated repeats differently. The separated pairs cost less to describe but should also force fewer compatible alignments. Such a refinement could identify the first correction at the transitions.

## Branch / PR

[deletion-capacity-crossover, PR 577](https://github.com/tomato414941/truth-mines/pull/577).
