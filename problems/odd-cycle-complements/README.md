# Odd cycle complements and shortest monochromatic odd cycles

Status: open

## Target
Improve the asymptotic construction of [Zhu](https://arxiv.org/abs/2402.10025)
for the Shannon capacities of complements of odd cycles. Seek a polynomial
upper bound in n for the first length r admitting more than 2^r words
over a cyclic alphabet of order 2n+1 with every pair consecutive somewhere.
This would also give a polynomial lower bound for the Erdős–Graham
shortest monochromatic odd cycle problem
([Janzer and Yip](https://doi.org/10.1017/S0305004125101801)).

## Central gap
Zhu's length r counts binary partitions of 2(n−1), hence grows like
exp(Θ(log² n)). The resulting excess above two in capacity is only
of order 2^(−r)/r. The quasi-polynomial estimate is for r itself.
A much faster way of making all the coordinates long is needed.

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

## Next
Try multiple coupled inputs or long nonuniform gadgets, or target
[Tomar, Question 10.7](https://hexagonmath.org/pdf/2612.00226v5)
on 33 words over the nine-cycle in five coordinates. Tomar rules out
a particular class of such words. A heuristic search with one bad
pair left over does not decide the unrestricted question. The
seven-cycle part already has a
[reported solution](https://www.gokhanmergen.com/agentic-information-theory/problems/shannon-capacity-odd-cycle-complements.html).
The Fourier argument might sharpen by joint control of the events of
leaving the binary cube.

## Branch / PR
No submission. Finite tests are exploratory, without proof certificates.
