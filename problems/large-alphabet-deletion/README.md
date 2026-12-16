# Large-alphabet deletion capacity at fixed deletion probability

Status: open

## Target

Determine the additive large-q asymptotics of C_q(d) for the i.i.d. q-ary deletion channel at each fixed 0<d<1. Set s=1-d and H(d)=-d log d-s log s, in nats. Compare Mercier–Tarokh–Labeau (2012), Cheraghchi–Ribeiro (arXiv:1910.07199, eq. 19), Rahmati–Duman (arXiv:1301.6599) and Tavakoli–Nguyen–Bose (arXiv:2607.19559). The reverse order of limits (d to one first) is treated by Mergen (Dec. 2026).

## Central gap

The fixed-d constant and sharp order are proved in #554. The remaining question is the exact coefficient of the correction above s log q-H(d). Write p,r for the probabilities the trace of x has given letter a at its first and second positions. The ambiguity L of the first flag in input ax is bounded by the mass-weighted entropy of dp,s. An induction bounds -p log p by -p log s-(d log d/s)r. Charging these two terms to equal pairs at distances 1,2 in the output gives a Gibbs converse uniform over input laws, with partition sum at most q+O_d(1) per symbol. Adjacent equal input letters give the lower order.

## Ruled out

- Lean: corrections larger than O_d(1/q) or smaller than Ω_d(1/q) for any fixed d in (0,1), by the explicit two-sided bound in #554.

## Next

Test the prediction q(C_q(d)-s log q+H(d)) → s(exp(2d log 2/s)-1). For a single isolated duplicate at input distance k, swapping the two letters with the interior deleted earns 2sd^k log 2 in ambiguity. The corresponding adjacent equal output pair has probability s² d^(k-1). The symmetric source with transition weights s plus a bonus u=exp(2d log 2/s)-1 on repeats becomes a chain with base weight one after geometric thinning. Lean now checks the lower bound s log(q+u)-H(d)-O_d(1/q²), via the first-flag swap and a boundary correction valid at every blocklength.

Prove the matching converse. For input ax, if keeping a makes output ay more probable than dropping it and y starts with b, the excess ambiguity can be charged to a triple aaa or alternating pair abab. For distant matches charge at arbitrarily small prices to the second and third positions of the trace of x. The output score should bound the cost of the two collision patterns by a potential at repeated suffixes.

## Branch / PR

[Merged PR #554](https://github.com/tomato414941/truth-mines/pull/554), branch large-alphabet-deletion. The infimum of normalized block information suprema is the definition of capacity in Lean.
