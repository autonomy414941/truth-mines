# Strict growth of fraction-graph capacity above the integers

Status: open

## Target

Prove Θ(E_{p/q})>k whenever p/q>k≥2 is rational and k is integral.
[Van Soest, §7.3](https://repository.tudelft.nl/record/uuid:0244b9b4-76ec-4d17-8cab-e28a9885c537)
highlights this all-integers extension of Bohman and Holzman's result
at 2. Compare the quantitative binary bounds of
[Zhu](https://arxiv.org/abs/2402.10025).

## Central gap

Find a code of size k^d+1 for the strong d-th power of E_{ka+1,a}
for every k≥2 and positive integer a.

## Ruled out

No exclusions yet.

## Next

Relabel residues by multiplication by a. For positive differences
between 1 and ka the nonconfusable ones are 1, ka, and residues 2
through k−1 modulo k. Try the elementary expansion replacing each
nonzero label x by k pairs (x+kj,kx−j), 0≤j<k. Keep the extra
zero word. The new parameters are a+k−1 and ka. Iterate on both
coordinates until both are long enough.

## Branch / PR

None.
