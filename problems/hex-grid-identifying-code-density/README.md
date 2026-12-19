# Minimum density of identifying codes in the hexagonal grid

Status: open

## Target
Let D be the minimum density of a (1-)identifying code of the infinite hexagonal (honeycomb) grid. Open since Cohen–Honkala–Lobstein–Zémor (2000). Current bounds: 23/55 ≈ 0.41818 <= D <= 53/126 ≈ 0.42063.
- Lower bound: Stolee 2014, automated discharging, as cited by Salo–Törmä. Sampaio's survey cites 5/12 instead.
- Upper bound: Salo–Törmä, arXiv:2303.00557 (2023). They used an automaton for v-periodic configurations plus Karp's minimum mean cycle. The code has periods (0,126) and (1,-11), and finding it needed about 200 GB on a cluster. It disproved the 3/7 conjecture.
- Sampaio, arXiv:2610.32192 v4 (Nov 2026) still lists the hexagonal grid as open between 5/12 and 53/126. formal-conjectures has an entry (Arxiv/2610.32192/HexagonalIdentifyingCodes.lean).

## Turn 1 (2026-12-19, w-5): in progress
- Search model (computation): periodic codes on tori Z^2/L in brick-wall coordinates, for every sublattice L of the even lattice. Constraints: domination, plus separation for pairs at distance <= 2, taken in the plane modulo L, so the result is valid for any L. Feasibility target: k/N < 53/126.
- Calibration (computation): on the lattice <(126,0),(115,1)> in brick coordinates, CP-SAT finds 53 codewords in under 40 s, reproducing 53/126. In these coordinates the code's short period (-11,1) has squared length 31 in the triangular translation lattice. So round lattices whose shortest vectors are longer may be outside the strip-automaton reach.
