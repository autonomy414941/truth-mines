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

## Stronger obstructions to the state approach

- **Argument.** No fixed finite loopless state graph D works, even for
  noninvertible transitions. Put pairs still unresolved after a first
  difference on edges of D and include the diagonal as a possible
  starting relation. Each transition T_s sends edges to edges (two
  equal letters cannot witness). Fix a maximum clique M. For every
  q in M and next letter s, T_s(q) cannot be adjacent to every vertex
  of T_{s+1}(M), another clique of size |M|. Choosing a nonneighbor r'
  there with preimage r in M forces the score at (q,s) strictly below
  that at (r,s+1). Every transition on M thus has a forced successor,
  an impossibility in a finite strict order. For varying state graphs
  the clique number must therefore increase at every step.
- **Argument.** On an additive group with transition increments f_s,
  scores L(q)+g_s for the first five-cycle also fail, with no bound on
  state size. Write a_s=L(f_{s+1}−f_s) and h_s=g_s−g_{s+1}. A forward
  comparison of s with s+1 at score difference z=L(q'−q) fails when
  z≤h_s, and then z increases by a_s. If h_s and h_s+a_s are both
  nonnegative, one forward comparison and its reversal return to the
  same state difference without a witness. Otherwise choose i with
  h_i≥0, j with h_j+a_j≥0 by zero sums. Then a_i<0<a_j. Take many
  copies of each of the five forward comparisons, first all copies
  of i, then all remaining nonpositive increments, then all positive
  increments finishing with j. The middle comparisons pass below all
  thresholds for sufficiently many copies. The initial and final
  runs pass by choice of i,j. As the five group increments sum to
  zero, the terminal states agree on these two distinct words.

Scope here remains the unrestricted capacity question. The method
obstructions are exploratory evidence only.
