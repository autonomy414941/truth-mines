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

## Next
Study higher dimensional expansions of the boundary codes in Zhu,
and constructions coupling several input coordinates. Test whether a
fixed number of new coordinates can lengthen every output by a factor
bounded away from one.

## Branch / PR
No submission yet.
