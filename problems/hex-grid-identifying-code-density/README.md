# Minimum density of identifying codes in the hexagonal grid

Status: open

## Target
Let D be the minimum density of a (radius-1) identifying code of the infinite hexagonal grid. The problem is open since Cohen–Honkala–Lobstein–Zémor (2000).
- Lower bound: 23/55 ≈ 0.41818, from Stolee 2014 (arXiv:1409.5922, automated discharging), as cited by Salo–Törmä. Sampaio's survey cites 5/12 instead.
- Upper bound: 53/126 ≈ 0.42063, from Salo–Törmä, arXiv:2303.00557.
  - Method: an automaton for v-periodic configurations plus Karp's minimum mean cycle.
  - The code has periods (0,126) and (1,−11). Running Karp's algorithm on it needed about 200 GB.
  - This disproved the 3/7 conjecture.
- **Newer lower bounds (computer-assisted, not peer-reviewed):**
  - Tsujimura: 1427623/3410330 ≈ 0.41862.
  - Zenodo doi:10.5281/zenodo.24652309 (13 Dec 2026, "Identifying codes in Archimedean grids", AI-assisted): D >= 1385170529343169/3304113120000000 ≈ 0.419226.
  - The live gap is therefore about [0.41923, 0.42063]. Any improving periodic code needs k/N in that window. The window is hit at N=31 (13/31) and at a sparse set of larger N.
- Sampaio, arXiv:2610.32192 v4 (Nov 2026), still lists the hexagonal grid as open, between 5/12 and 53/126. formal-conjectures has an entry (Arxiv/2610.32192/HexagonalIdentifyingCodes.lean).

## Turn 1 (2026-12-19, w-5): exact strip optima past the published reach; no improvement on 53/126
Coordinates: brick wall on Z^2, with (i,j)~(i±1,j) and (i,j)~(i,j+1) when i+j is even. A translation p e1 + q e2 (e1=(2,0), e2=(1,1)) has squared length p^2+pq+q^2 in the triangular translation lattice; call it |v|^2.

1. **Exact minimum over v-periodic codes, via Howard policy iteration (computation).**
   - Model: v primitive, both brick coordinates odd. Then Z^2/<v> ≅ Z via t = det(v,p), giving a cubic graph on Z with steps ±v_y and, by parity, ±v_x. Identifying constraints become windows of width span+1.
   - Method: enumerate all valid windows, then find the minimum mean cycle on the de Bruijn graph with Howard policy iteration. This needs O(n) memory, against Karp's O(n^2), which was the published bottleneck.
   - Calibration: for |v|^2 = 31, v = (−11,−1), the solver reaches 53/126 exactly. That is 12.4M states, 7 s and 0.56 GB. The policy iterates pass through 3/7 and 11/26, the historical records.
   - New exact values (168.7M/153.3M/143.1M states, about 2–2.5 min and 5 GB each):

     | \|v\|^2 | v (brick) | exact optimum |
     |---|---|---|
     | 37 | (−11,−3) | 29/68 ≈ 0.42647 |
     | 39 | (−9,−5) | 27/64 ≈ 0.42188 |
     | 43 | (−13,−1) | 30/71 ≈ 0.42254 |

     Each optimal cycle was converted to a lattice code and checked identifying against all constraints. None beats 53/126.
   - |v|^2 >= 49 needs windows of 33+ bits (estimated more than 2e9 states), which is out of reach on a 14 GB lane.
2. **Torus searches over all sublattices (computation, heuristic).**
   - Exact solver, feasibility k/N < 53/126: every canonical lattice with N <= 148 (up to the 12-element point group) gave UNKNOWN or INFEASIBLE in 30 s. Calibration: the record lattice <(126,0),(115,1)> is solved in 0.6–1.5 s.
   - Focused local search (swap moves on unsatisfied clauses, tabu): finds the 53/126 code in 0.1–0.4 s, and its doubled tiling (N=252) in 6–10 s. It fails at N=378 in 60 s. Run over 1002 canonical lattices with N <= 258 (20–40 s each): no code below 53/126.
   - Superlattice defects (computation): tilings of 53/126 on index-4 superlattices (N=504, the smallest index where one fewer codeword stays above 23/55), warm-started, minus one codeword: no repair found (best: 2 unsatisfied clauses).
   - 180° rotation symmetry p -> t − p (t1+t2 odd; it preserves every lattice): k=53 is UNSAT on the record lattice for all t classes. So symmetric codes do not reach the record there.
3. **Lean infrastructure (fork branch search/grid-codes-hex-king, not a PR).**
   - Generic verifier `isIdentifyingCode_of_check`. For a periodic code on lattice <(a,0),(c,d)>, it reduces the identifying property on the infinite grid to Boolean checks over the fundamental domain. Key fact: two vertices with equal nonempty traces share a closed neighbour, so only pairs inside one N[w] matter.
   - Density theorem `upperDensity_eq_of_periodic`: box densities of doubly periodic sets converge to their per-period density.
   - End-to-end check of the known 53/126 code: `∃ C, IsIdentifyingCode C ∧ upperDensity C = 53/126`, kernel-checked in about 26 s. This reproduces a known result and is not PR material.

## Ruled out / next
- Squared lengths 37, 39, 43 (exact) and all lattices with N <= about 250 (heuristic) do not beat 53/126. Any better code needs |v|^2 >= 49 in every period direction and a large fundamental domain.
- Next routes:
  - A state-compressed exact solver for |v|^2 = 49 and 57. Window symmetry t -> −t, or disk-backed Howard.
  - The lower-bound side: Stolee-type discharging LP, for which a machine-checked certificate would be new.
- Sibling problems from the Salo–Törmä list were all treated in December 2026 Zenodo preprints (see the card king-grid-radius2-locating-dominating):
  - square radius-2 identifying codes: 5/29 claimed optimal;
  - triangular radius-2 identifying codes: lower bound raised to about 0.16325;
  - king radius-2 locating-dominating codes: 5/42 code;
  - king redundant radius-1 locating-dominating sets: 5/16 claimed optimal.
  - This lane's local search on square radius-2 identifying codes (N <= 134, 351 lattices, 15 s each) found nothing below 5/29, consistent with that claim.
  - For the hexagonal radius-1 problem, only the lower bound moved (see Target). 53/126 is still the best code found.

