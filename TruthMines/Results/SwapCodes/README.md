# A coding bound for consensus with swap-only bits and trits

**Binary consensus among $n\ge2$ processes requires at least
$\lceil 3(n-1)/2\rceil$ binary swap-only objects.** More generally,
with $b$ binary and $t$ ternary swap-only objects,
[**`TruthMines.Results.SwapCodes.binary`**](Lower.lean) gives

$$
2b+3t\ \ge\ 3(n-1).
$$

For $q\ge2$ possible proposals,
[**`TruthMines.Results.SwapCodes.lower`**](Lower.lean) proves

$$
b\left\lfloor\frac{(q+1)^2}{2}\right\rfloor
+ t\left\lfloor\frac{2(q+1)^2}{3}\right\rfloor
\ \ge\ (q+1)q(n-1).
$$

In particular the binary-object bound approaches $2(n-1)$ as
the proposal alphabet grows. Setting $q=n$ already gives
$b\ge 2n(n-1)/(n+1)$ for a purely binary bank.

[Ovens, *The Space Complexity of Consensus from Swap*, Theorem 10](https://arxiv.org/pdf/2305.06507v2#page=12)
gives $n-1$ for swap-only consensus without a domain restriction.
The matching algorithm there uses unbounded objects.
[Section 6](https://arxiv.org/pdf/2305.06507v2#page=23) asks about
the space needed with binary swaps. The result here strengthens the
lower bound when **every access overwrites**. It applies to
nondeterministic solo-terminating protocols, hence also to deterministic
obstruction-free protocols. It gives no lower bound for readable swaps,
where a worker can learn a bit without erasing any information.
The [readable binary upper bound](../BitConsensus/README.md) uses such
reads.

Build with `lake build TruthMines.Results.SwapCodes.Lower`.

## Model

In [Model.lean](Model.lean) a worker has its name, its input, arbitrary
private state and private choices. A step does local computation or
swaps one symbol into one of the $b+t$ locations. The location and
the symbol to post are chosen before the old symbol is returned.
There is no other shared storage. All finite executions must satisfy
agreement and input validity. Decisions persist. From every reachable
state, each worker has some finite solo execution ending in a decision.
No adversarial bound on that length or on the private state space
is assumed.

## Distance between two executions

Suppose two configurations force different outputs, each by a prior
decision or a unanimous input. If $s$ workers have identical private
states across the two configurations, then the shared words differ
in at least $s$ positions.

Pick one such worker and a solo completion in the first execution.
Use the same choices in the second execution until this worker's
states diverge. They must diverge, since a common return would
violate one of the two forced outcomes. Every step through the
divergence makes the same update to memory on both sides. At the
distinguishing step it erases an actual difference. Stop the worker
there and repeat with the remaining $s-1$ workers.

This refines the access argument of Ovens, Lemma 9, to count
differences in the two original words. [Coupling.lean](Coupling.lean)
checks the step calculation and [Separation.lean](Separation.lean)
checks the induction.

## Why the code has q+1 words

Fix one worker. For each proposal $v$, let it finish alone with all
inputs equal to $v$. It returns $v$. Its final shared word $W_v$ and
its decision are unchanged if every other worker is given any other
common input, because they take no steps.

* Compare $W_v$ and $W_z$ for distinct proposals, giving the inactive
  workers identical inputs in both executions. They force different
  decisions and $n-1$ workers have matching private states.
* Compare $W_v$ with the initial word, choosing a common input
  $z\ne v$ for the inactive workers and giving all workers $z$ in
  the initial configuration. Again the distance is at least $n-1$.

Thus **the initial word is an extra codeword**. Already for two
proposals the three words have total pairwise distance at least
$3(n-1)$. A binary column separates at most two of the three pairs,
while a ternary column separates at most three.

[Code.lean](Code.lean) constructs the full code. For general $q$,
count ordered pairs of different words. The existing
[mixed Plotkin bound](../MixedHammingCodes/BinarySections.lean)
bounds the number separated by a single column by the respective
floor in the formula above. No sufficiency of this code condition
is assumed or claimed.
