# Cubes of side two and triangular graphs

Status: open

## Target

The independence number H(d,n) of the d-th strong power of the
triangular graph T_n (complement of KG(n,2)) is the maximum number
of disjoint boxes in [n]^d with two symbols per side.
[Mathew, Östergård and Popa, Table 1](https://doi.org/10.37236/3214)
leave gaps in dimension three for n=13,15,21 and in dimension four.
The associated capacity question is also the two-subset case of
[Luchnikov, Wittebol and Zuiddam, Section 10, Kneser problem (2)](https://arxiv.org/abs/2512.05357).

## Central gap
The volume bound ignores integrality of every slice. The basic
upper recurrence H(d+1,n) ≤ floor(n H(d,n)/2) is exact through d=2
for several n. Can we attain it for all odd n in dimension three?
An explicit uniform construction could settle the full third-power
problem. Also seek an asymptotic construction or a strict capacity
obstruction for the complementary Petersen graph.

## Ruled out
- **Argument.** Taking Cartesian products of optimal packings of
  dimensions one and two loses the one-dimensional rounding in
  every slice, so cannot generally attain the nested upper bound.

## Next
Seek extension patterns based on a small odd core, an even block
and a Latin square of holes. Check the first missing cases directly
and look for general constructions.

## Branch / PR
No submission yet.
