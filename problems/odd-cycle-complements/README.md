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

## Next
Move beyond small fixed-size expansions. Explore coupling several
input coordinates and codes that reuse auxiliary coordinates across
stages. Compare with the Erdős 609 bounds and distinguish the
arbitrary-colouring problem from cyclic word codes.

## Branch / PR
No submission yet.
