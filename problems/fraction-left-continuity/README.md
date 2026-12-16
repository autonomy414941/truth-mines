# Left continuity on fraction graphs

Status: open

## Target

[De Boer, Buys and Zuiddam, Problem 7.1](https://arxiv.org/abs/2404.16763)
asks whether the asymptotic spectrum distance to E(p/q) tends to zero
along rational parameters increasing to p/q. Target the first
noninteger case p/q=5/2. In particular determine whether Shannon
capacity is left continuous there, a special case of the question
in [Polak, Chapter 9](https://ir.cwi.nl/pub/30367/30367.pdf).

## Central gap

Right continuity and continuity at irrational and integer parameters
are known. The unrestricted comparison would send n letters from
E(p/q) into n+o(n) letters on the circle with strict separation >q/p.
For Shannon capacity at the pentagon it suffices to find 5^(n−o(n))
words with 2n circle coordinates and some strict separation >2/5 for
each pair. Equality is easy via pairs (x,2x) modulo 5 on the grid.

## Ruled out

- **Argument.** The [Oli Research window method](https://github.com/skishore23/Oli-Research/blob/HEAD/conjectures/graph-spectrum-accumulation/LEFT-CONTINUITY.md)
  gives at most 4^n words retained by a partial comparison into n
  circle coordinates if every coordinate stays in the corresponding
  input bin of width 1/5. Its obstruction concerns full comparisons.
  For capacity the paired grid code is much sparser.

- **Argument.** On any full constant-composition layer containing all
  five letters, an offset that is a sum of scores on the prefix, current
  symbol and suffix fails on a two-step reversal or on one traversal
  of the directed five-cycle. See the working log.

- **Argument.** The direct generalization of the integer orbit to
  modulus (5^n+1)/2 with pairs (5^i,2·5^i) fails on difference 1.
  The last normalized power is between 3/10 and 2/5, and all earlier
  ones are less than 1/5.

## Next
Investigate nonlinear perturbations of the paired grid code or
product comparisons with genuinely mixed output bins. A related
question on the theta function is being pursued separately.

## Branch / PR
No submission.


## New approach

**Argument to explore.** Use a state updated after each letter of a base-five word. At a transition with input s the two positions are near s/5 and 2s/5. For pairs not yet separated require distinct states whose difference lies in a fixed allowed set. For the directed edge s→s+d (d=1,2), the score in the relevant coordinate must increase whenever the state difference would escape or hit zero. If the forced comparison graph is acyclic then a final-state class gives a strict code. Finite regular state graphs with permutations for the transitions fail, since the current closed neighborhood is larger than the next open neighborhood and every transition has a forced outgoing comparison. Try a state graph growing only polynomially in length, for example cumulative integer scores with directed drift on comparison cycles.
