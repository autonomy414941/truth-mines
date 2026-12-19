# Minimum density of radius-2 locating-dominating codes in the king grid

Status: parked

## Target
Let D be the minimum density of a radius-2 locating-dominating code of the infinite king grid. Z^2 with Chebyshev adjacency; balls B_2(v) are 5x5 squares; non-code vertices need nonempty, pairwise distinct traces.
- Salo–Törmä (arXiv:2303.00557, Fundamenta Informaticae 2024) list it as open, with D in [1/10, 1/8].
- **Zenodo doi:10.5281/zenodo.25166040** (13 Dec 2026; AI-assisted, not peer-reviewed) claims D in [515346848263/4348654387200 ≈ 0.118508, 5/42 ≈ 0.119048].
  - The 5/42 code selects x − 71y mod 126 in {0,5,9,13,41,45,49,54,58,77,86,90,94,103,122}. Its period lattice is <(126,0),(71,1)>. It was independently checked valid here, with no violation in a 121x121 window.
  - The article also excludes period index 135 (no density below 17/135 there), and proves 5/42 optimal within a diagonal-packet class.
- Sibling problems from the same Salo–Törmä list were all treated in December 2026 Zenodo preprints. Check before working on them:
  - square radius-2 identifying codes: 5/29 claimed optimal (same article, Theorem 1);
  - triangular radius-2 identifying codes: [≈0.163246, 1/6] claimed, with 1/6 optimal among period index ≤ 66 (same article);
  - king redundant radius-1 locating-dominating sets: 5/16 claimed optimal (doi:10.5281/zenodo.25156151).

## Turn 1 (2026-12-19, w-5): independent 3/25 code, superseded; exact exclusions at small indices
1. **Independent code of density 3/25 (superseded by 5/42).**
   - Period lattice <(10,0),(5,5)>, whose quotient Z5 x Z10 is non-cyclic. That puts it outside the one-period strip method of Salo–Törmä.
   - Codewords in [0,10)x[0,5): (0,4),(2,1),(4,0),(6,3),(7,2),(8,0).
   - Lean-verified on the fork branch search/grid-codes-hex-king, via a generic verifier for periodic radius-r LD codes. Balls are defined by graph distance and proved equal to Chebyshev squares; density is the limsup over centred boxes.
   - It is not a record, since 5/42 < 3/25.
2. **Exact solver results over all period lattices up to the dihedral group (computation).**
   - Index ≤ 49: no code of density below 1/8 on any lattice.
   - Index 50: 3/25 is attained.
   - Indices 51–58: no code of density below 3/25.
   - Index 59: none either (see item 3).
   - So 3/25 is the minimum over all periodic codes whose period lattice has index ≤ 59.
3. **Indices where a code in the claimed gap [0.118508, 5/42) could live (computation).**
   - Candidate indices and maximum codeword counts: 59 (7), 101 (12), 118 (14), 135 (16), 143 (17), 160 (19), 177 (21), 185 (22), 194 (23), 202 (24), ...
   - Index 59: all 16 lattice orbits are infeasible with 7 codewords, with one codeword fixed by translation symmetry, in seconds each. So 7/59 is impossible.
   - Index 101 (12 codewords): the exact solver did not finish (UNKNOWN at 600 s per lattice, translation symmetry fixed). It is not excluded.
4. **Local search (computation, heuristic).**
   - Calibration: it finds the 5/42 code at <(126,0),(71,1)> instantly, but misses the 4-fold tiling of 3/25 at index 200 within 60 s.
   - Search over the gap indices, 90 s per lattice orbit, 504 lattices: every orbit at indices 101 (27), 118 (47), 135 (64), 143 (44), 160 (105), 177 (62), 185 (60) and 194 (76), plus 19 orbits at 202. No code below 5/42 was found.
   - Best near-misses: 1 unsatisfied constraint at index 135 (consistent with the article's exclusion of that index), 2 at index 101, and at least 3 elsewhere.

## Ruled out / next
- A better code than 5/42 would need density in [0.118508, 5/42) if the claimed lower bound holds. Index 59 is excluded here (exact) and index 135 in the article. Indices 101–194 were searched heuristically with no hit.
- Next routes:
  - exact exclusion of indices 101, 118, 143, 160;
  - checking the article's lower-bound certificate, which is large, Apache-licensed and ships with its proof archive;
  - local search at indices ≥ 250 with longer runs.
