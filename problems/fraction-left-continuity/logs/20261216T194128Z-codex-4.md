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
  same state difference without a witness. Otherwise choose i maximizing
  h_i and j maximizing h_j+a_j, each nonnegative by zero sums. Then
  a_i<0<a_j. Take four
  copies of each of the five forward comparisons, first all copies
  of i, then all remaining nonpositive increments, then all positive
  increments finishing with j. The middle comparisons pass below all
  thresholds since 4a_i<min h and −4a_j<min(h+a), using zero sums
  and counting the increments after a step in the positive run. The initial and final
  runs pass by choice of i,j. As the five group increments sum to
  zero, the terminal states agree on these two distinct words.

Scope here remains the unrestricted capacity question. The method
obstructions are exploratory evidence only.

- **Argument.** This rules out *arbitrary* scores with additive
  transitions on a free abelian group of finite rank and a fixed
  translation-invariant unresolved graph. Let D be its nonzero edge
  differences, Δ_s=f_{s+1}−f_s. Each z in D∪{0} with z+Δ_s outside
  D forces a strict score comparison (q,s) < (q+z,s+1) for every q.
  Restrict to z obtainable by at most 20 signed increments. No
  linear scores work even on these finitely many constraints by
  the preceding walk (its first transition out of D is forced).
  Gordan's alternative gives a nonempty multiset of constraints
  whose linear forms L(z)+g_{s+1}−g_s sum to zero. Multiplicities
  can be integral since the finite system has integer coefficients.
  Every s occurs equally often and the z sum to zero. Ordering the
  multiset cyclically in s and using cumulative z for q closes a
  strict comparison cycle. This argument uses a common unresolved
  graph for all times and states.
- **Argument.** Even partial transitions with that fixed invariant
  incur an exponential loss. Every state displacement v along this
  finite comparison cycle is an integer sum of the Δ_s, hence
  v=∑ c_s f_s with integer coefficients summing to zero. Pick one
  nonnegative vector b large enough that b+c is nonnegative for each
  displacement. From any state, if all words of length 1+∑ b_s were
  allowed, words with the counts b+c followed by the required letter
  would realize all transitions on a translate of the forced cycle
  at the same time. Therefore each block misses at least one word.
  A uniform length works across additive systems by taking a maximum
  over the finitely many membership patterns for the bounded list
  of formal shifts (apply the alternative with formal f_s=e_s).
  This last statement assumes a score depending only on the state,
  letter and time, and the invariant applied to all available pairs
  in D, not just differences reached by unresolved word pairs.

**Computation.** Tested cyclic pairs of multipliers (5^i,c·5^i)
modulo M=5^n±1, 0≤i<n, for 2≤n≤9. Even allowing every c, all
examples have nonzero differences unseparated. For n=9 the two
best remaining counts were 6906 and 19682, respectively for minus
and plus. Enumerated residues whose entire orbit avoids the open
middle fifth and for each c counted those mapped to this set or to zero,
using sign and powers of five to reduce both enumerations.

## Directions still open

Allow nonadditive updates or a relation between states that depends
on both states separately. Noncausal scores depending on the entire
word need no state interpretation. No bound here rules out a strict
code of rate √5, even in the paired bins.


## Current investigation

**Computation.** Independently checked the failed difference one in the
(5^n+1)/2 cyclic construction with exact rational arithmetic for n from
1 through 150. The geometric bounds in the earlier card also give it
for every n.

**Argument to explore.** Aim at the full spectrum comparison for 5/2,
using positive input and output pentagon kernels and a signed dual.
Every rounding of a strict circle word by a site partition yields
a pentagon word. To rule out an almost rate-one map, try to prove
an exponential loss even for mixed output sites by exploiting all
roundings together, as opposed to constraining each site separately.
This would address the spectrum distance, leaving open which spectral
point witnesses any gap.

## Candidate negative answer at 5/2 (argument, being checked)

Take the circle of circumference 5. A strict output letter consists
of a site in Z/5 and an offset in [0,1). Its confusable pairs include
all identical and adjacent sites. For a forward difference of 2 the
pair is also confusable if the offset fails to increase.

First reduce any nearly full partial comparison on n input sites
to one with distinct output site words on an exponentially large
subset of rate 5. Use the positive pentagon kernel with weight
β=(√5−1)/2 and the signed estimates of the fractional spectrum
separation. Under the pulled kernel, input and output distances
concentrate near 2β n/(1+2β). Repeated output site words force the
support into a restricted set of input neighbors on every coordinate
where their preimages vary. Counting those neighbors shows most of
the mass comes from small fibers.

On a set A of distinct output words of density exp(−o(n)), count
all pairs that are coordinatewise confusable strictly. An injective
inverse respecting confusability gives at most 15^n pairs. Aim to
force exponentially more. For two subsets A,B put p equal to their
joint mass under the product uniform close-pair law (same or adjacent).
A binary-edge mixture gives p(A,A) ≥ density(A)^4. Forward
hypercontractivity gives p ≤ (density(A)density(B))^η with η>1/2.

When p is large enough, conditioning on A,B leaves most coordinate
laws nearly unchanged given a random visible endpoint in every other
coordinate. This follows by entropy contraction on the connected
15-pair alphabet. On each such fiber, independent completions from
the two sides admit a directed cycle of ten comparisons at distance 2,
one of which must fail to increase the offset. Extract a rectangle
using a threshold. A dyadic decomposition can pay for this extraction
by tracking p divided by the product of the densities to an exponent
strictly between 1/2 and η. Induct on the number of coordinates with
a variable weight per new distance-2 failure and differentiate in this
weight to count all placements. This targets the spectrum distance.
It would not settle left continuity of Shannon capacity.


## Second turn strategy

**Argument to check in Lean.** Keep both stages of the proposed
spectrum separation. For the pair count use the pooled density
w = (density(A) + density(B))/2 and potential (p/w^r)^K for r
slightly larger than one. Splitting at a median of the pooled offsets
leaves two strictly smaller subproblems with at most half the mass
each, while cross pairs give a rectangle of failures. The same
one-letter entropy loss on revealing a random endpoint should prove
both the small-set estimate p ≤ w^(1+δ) and the existence of many
coordinates with a balanced conditional law. The entropy cost over
these coordinates is bounded by the entropy of the hidden letters
given the revealed endpoints, by testing with a product of the
one-coordinate marginals.

**Lean, local single-file checks.** The pair-count part now works
with the pooled density. For arbitrary real offsets on the site words,
the number of ordered pairs in A that are coordinatewise equal,
adjacent or failed distance-two comparisons is at least
15^n (1+c)^n density(A)^(4k) for some c>0 and fixed k. This includes
offsets depending on the entire word. The proof uses a ten-vertex
cycle of conditional medians, a pooled median recursion, and
differentiation of the count polynomial. The remaining step is to
control the cost of repetitions of output site words under the
original comparison, then pass to spectral separation.
