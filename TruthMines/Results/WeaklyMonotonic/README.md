# Reset words for weakly monotonic automata

If each input letter is nondecreasing or nonincreasing with respect
to the same linear order on an $n$-state synchronizing automaton, then
for $n\ge2$ its reset threshold is at most **$2n-3$**. For every $n\ge2$, a
two-letter automaton attains equality. Thus the exact maximum is $2n-3$
for both binary and unrestricted alphabets.

[Statement.lean](Statement.lean) declares `Claim.weakly_monotonic_reset_bound`
and `Claim.binary_attainment`, proved in [Solution.lean](Solution.lean) for the
ordinary complete deterministic automaton model. Both kinds of letters
may have ties, and the alphabet is arbitrary. For $n=1$ the natural
number bound is zero.

## Comparison

We use the terminology of [Volkov, B5](https://arxiv.org/abs/2508.15655).
That entry gives a general upper bound of $n(n-1)/2$ by counting inverse
intervals. [Ananichev and Volkov, Propositions 3.1 and 3.2](https://doi.org/10.1142/9789812702616_0002)
give the lower bound $2n-3$ at $n\equiv3\pmod4$ and the upper bound
$2n-3$ in the presence of a nonincreasing bijection.
The upper bound here removes that hypothesis. The construction below
attains the bound for all orders, covering the other three residue classes.

The term “weakly monotonic” has also been used for a different property
defined by a chain of stable relations. This result concerns the common
linear order in B5.

## Upper bound

A word merging the two extremes resets the automaton, since all other
images remain between them. The sink component $C$ of a synchronizing
automaton is nonempty, is closed under all letters and is reachable from
everywhere. Write $s=|C|$ and $r=n-s$.

* **Entering the sink.** If $r>0$, send both extremes into $C$ in at most
  $2r-1$ letters. If both are outside, a shortest route from either
  extreme avoids the other one, so the first entry takes at most $r-1$
  letters. If one is already inside, this costs zero. From the remaining
  state at most $r$ more letters are needed. Intermediate states of the
  original order need not enter $C$ at this stage.
* **Resetting the sink.** When $s>1$, let $l,h$ be the extremes of $C$.
  Track a state in $C$ with a sign indicating whether it is a lower or
  upper bound for the images of $C$. Reverse the sign at nonincreasing
  letters and keep it at nondecreasing ones, choosing either convention
  consistently for constant letters. Start from $(l,+)$ or $(h,-)$.
  Reaching $(l,-)$ or $(h,+)$ forces equality throughout $C$.
  A reset word followed by a path to $l$ makes both tracked states equal
  to $l$ with opposite signs, so a target is reachable. A shortest path
  between the two start and two target configurations has at most
  $2s-4$ internal vertices, hence length at most $2s-3$.

Use zero letters for the first part if $r=0$ and for the second if
$s=1$. The sum is at most $2n-3$ in all cases. Both path counts use
the same finite-set exit lemma.

## Matching examples

[Example.lean](Example.lean) uses $0,\ldots,n-1$ with $k=n-2$.

* The letter $a$ fixes 0 and 1 and decrements all larger states.
* The letter $b$ sends 0 to $n-1$, fixes 1 and sends all larger states to 0.

The word $a^k b a^k$ resets to 1. Starting with the two extreme states,
the only possible pairs before merging are $\{0,j\}$ and $\{1,j\}$,
where $1\le j\le n-1$. Assign the first type cost $k+j$ and the second
type cost $j-1$, including cost zero at the diagonal $\{1,1\}$.
The letter $a$ lowers the cost by at most one. Under $b$ a pair
$\{0,j\}$ for $j>1$ returns to the extremes, while $\{0,1\}$ goes to
$\{1,n-1\}$. A pair $\{1,j\}$ for $j>1$ goes to $\{0,1\}$. Thus $b$
also lowers the cost by at most one. The initial cost is $2n-3$.
