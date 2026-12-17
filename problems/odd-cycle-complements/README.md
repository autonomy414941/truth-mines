# Odd cycle complements and shortest monochromatic odd cycles

Status: parked

## Target

Determine the decay of Θ(complement of C_{2k+1})−2, see
[related question (ii)](https://www.gokhanmergen.com/agentic-information-theory/problems/shannon-capacity-odd-cycle-complements.html).
Seek a polynomial upper bound in k for the first length admitting
more than 2^n words in n positions, every two words consecutive
somewhere modulo 2k+1. This would give a polynomial lower bound
for the Erdős–Graham shortest monochromatic odd cycle problem
([Janzer and Yip](https://doi.org/10.1017/S0305004125101801)).

## Progress

**Lean.** [Ready PR #664](https://github.com/tomato414941/truth-mines/pull/664)
on branch `cycle-capacity-pruning` proves that for k≥5 and
r=d(1), with d(m)=1 for m≥k and d(m)=d(m+1)+d(2m) otherwise
for m≥1, the capacity excess is at least

    k^(1/320) / (2r·2^r) ≥ k^(1/320)/4 · ((2^r+1)^(1/r)−2).

See `capacity_lower` and `capacity_comparison`. All 15 modules passed
the build, compiled proof and axiom audit, and static checks.

[Zhu, Theorem 1.1](https://arxiv.org/abs/2402.10025) gives the excess
in parentheses. Here r counts partitions of 2(k−1) into powers of 2
and grows like exp(Θ(log² k)). The quasi-polynomial estimate is
for r itself. The starting point was the single free subtree from
[Mergen's December 2026 preprint](https://www.gokhanmergen.com/agentic-information-theory/papers/shannon-capacity-odd-cycle-complements.html),
which gives a bounded gain in excess. See the second turn log and
proof README for the new method.

**Lean.** Assign mass 2^(−f) to each pattern with f fixed letters.
Their total mass is one. When splitting side m via bit b use x+2b
on the left and 2x−b on the right. On the right keep a distinguished
chain of left children with a signal from the last two right leaves.
For inputs increasing by two the high signal persists unless the
patterns separate. The low signal persists for decreasing inputs.
With b=1 and a high signal, at the next split of the left child keep
just its lower left value and free its entire right subtree. With b=0
and a low signal do the reverse. Every layer with 2m+3≤k gets at
least 1/16 probability of such a saving, by pairing complementary
chain choices. Recursive savings in the other subtrees give mean
f ≤ 2r/k^(1/320). Add the all-zero word and fill the other patterns'
free slots with optimal codes to obtain the recurrence.

## Central gap

The new lower bound retains 2^(−r). A shorter route to the exceptional
all-zero word, or exponentially many exceptions, could change this
scale. The existing recurrence gains through the mean number of fixed
letters only. Mergen's preprint reports optimality of the width r
for ordinary two-output expansions, which motivates other routes.

## Ruled out
- **Argument.** A code contained in a proper consecutive subpath in
  each coordinate has at most 2^r words, by recording position parities.
  Some coordinate of a larger code must use the full alphabet.

- **Computation.** A Boolean satisfiability encoding found no
  one-input three-output expansion of a into three sides a+3 for
  a=3,5,7,10 with four words per fiber. Each consecutive pair of
  fibers uses all eight parity vectors exactly once. Up to output
  reflections and permutations and reversal of the input, the first
  fiber has six possible parity sets, all tested. Also negative for
  unequal alternating fiber sizes at a=3,6,9. This only tests those
  finite parameters.

- **Computation.** A two-coordinate lift by two separated words
  per symbol cannot shorten the odd cycle at q=5,7,9,11,13,15.
  Breadth-first search in the graph of pairs found odd girth q
  at each of these alphabet sizes.
- **Computation.** For q=9 and length three, the common separation
  neighborhood of any six separated words has no odd cycle of length
  below nine. This rules out a fixed six words plus a varying C7 as
  a way of embedding a shorter cycle at full binary rate.
- **Argument.** A Fourier rank bound gives r ≥ (1−o(1))q/π for
  q=2n+1. The log describes it, the finite tests, and related work.

- **Computation.** Further searches on the nine-cycle, without proof
  certificates, found no 33-word code of length five invariant under
  (a,b,c,d,e) ↦ (b,c,a,d+3,e+3t) with t=0,1. No separated triple
  sets of sizes 2,h,8−h,h,8−h around a pentagon with all successive
  unions disjoint and separated for 2≤h≤6. The second log also
  describes additional SAT tests of three-output expansions.
- **Argument.** In an integral affine expansion valid on all nonzero
  ternary differences, if all absolute input coefficients are ≥3
  except a single 1, the row of this unit coefficient depends only
  on the input. See the second log.

## Next

Try to replace the all-zero word by a whole family, using correlated
hit positions rather than a fixed set of indispensable coordinates.
Alternatively try multiple coupled inputs or long nonuniform gadgets.
[Tomar, Question 10.7](https://hexagonmath.org/pdf/2612.00226v5)
asks in particular for 33 words over the nine-cycle in five coordinates.
The finite tests leave the unrestricted question open. A different
approach is to sharpen the Fourier obstruction by joint control of
the events of leaving the binary cube.


## Shortest-overfull frequency branch
**Hand identities only.** Let n be the first overfull length and a code at that length have 2^n+s words. Fix any coordinate with symbol frequencies f_a and put M=2^(n-1), A_a={a+1,a+3,...,a+2k-1} modulo q=2k+1. The projections of the words with symbols in A_a remain separated after puncturing, so d_a=M-sum_{j in A_a} f_j is a nonnegative integer. A_a and A_(a+1) partition all symbols other than a, hence d_a+d_(a+1)=f_a-s. In particular all symbols occur at least s times in every coordinate, and twice d_a is the cyclic alternating sum of (f_(a+j)-s). Whenever d_a=0 the projection gives an extremal shorter code. Next test consistency of such extremal projections across different coordinates and removed symbols. These single-coordinate constraints do not give a new width or capacity bound; no PR claim.


**C9 fifth power, simultaneous-inversion restriction.** A 33-word code invariant under x->-x contains the unique fixed word zero and 16 antipodal orbits. Candidate representatives must contain a coordinate +-1 (separation from zero) and a coordinate +-4 (within-orbit separation), giving 14,280 candidates. Two orbits are compatible iff both x-y and x+y have a coordinate +-1. A bounded greedy search reached 15 orbits (31 words including zero), not 16. A local exchange search was stopped before completion; neither is a certificate of impossibility. Representatives: 22084,10464,07140,10524,01044,80463,08140,03851,78243,11244,07841,80343,88243,81144,88854. Reopen the branch for a 16-orbit witness, a sound symmetry-reduced global certificate, or a construction that also reaches non-inversion-symmetric codes. The full 33-word problem and the asymptotic width target remain open.

## Symmetry-reduced B&B and C++ dynamic local search on $C_9^5$ (Tomar Question 10.7)

- **[argument]** Pure translation coset codes of order divisible by $3$ in $\mathbb{Z}_9^5$ (analogous to the Tomar order-$7$ cyclic subgroup construction of size $35 = 5 \times 7$ in $\mathbb{Z}_7^5$) cannot exist: for every $g \in \mathbb{Z}_9^5$, $3 g \in \{0, 3, 6\}^5$ has no coordinate $\equiv \pm 1 \pmod 9$, so $0$ and $3 g$ are never separated.
- **[computation]** Exact C++ branch-and-bound over $\mathbb{Z}_4 \times \mathbb{Z}_2$ (4-cycle on four coordinates plus $x \mapsto -x$) gives maximum independent set sizes $1 + 28 = 29$ (untwisted, 422 valid self-separated orbits) and $1 + 24 = 25$ (negation-twisted, 730 orbits). Fast `-O3` bitset dynamic local search with $(1, 2)$-swap plateau expansion across 400 restarts on the full $14{,}280$-orbit antipodal graph ($x \mapsto -x$) and 60 restarts on the unrestricted $59{,}049$-vertex graph $(\overline{C_9})^{\boxtimes 5}$ saturated at $31$ (antipodal, $1 + 2 \times 15$) and $32 = 2^5$ (unrestricted), finding no $33$-word code.

