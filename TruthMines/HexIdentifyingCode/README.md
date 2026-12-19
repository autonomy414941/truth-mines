# Identifying codes of the hexagonal grid (search branch, no new result)

Open problem: the minimum density `D` of an identifying code of the infinite hexagonal grid.
Known bounds are `23/55 ≤ D ≤ 53/126`. The upper bound is from Salo–Törmä
(arXiv:2303.00557).

## Lean modules

- `Defs.lean`: the hexagonal grid in brick-wall coordinates, identifying codes, and upper
  density over the centred boxes `[-n, n]²`.
- `Periodic.lean`: `isIdentifyingCode_of_check`. For a code with period lattice
  `⟨(a, 0), (c, d)⟩`, two Boolean checks over the fundamental domain certify the
  identifying property on the infinite grid.
- `Density.lean`: box densities of doubly periodic sets converge, so the upper density
  equals the density over one period.
- `Known53.lean`: kernel check of the known 53/126 code of Salo–Törmä. This reproduces the
  published record and is not new.

## Search tools (`search/`)

- `strip.py`, `strip_masks.py`, `howard_strip.c`, `strip_convert.py`: exact minimum density
  of codes periodic along one translation `v`. The method is a de Bruijn window graph with
  Howard policy iteration for the minimum mean cycle, using O(n) memory.
  - It reproduces 53/126 at squared length 31.
  - New exact optima: 29/68 at squared length 37, 27/64 at 39, 30/71 at 43. None beats
    53/126.
- `torus.py`, `lattices.py`: CP-SAT torus encoding and lattice canonicalisation.
- `ls.c`, `ls2.c`: focused local search over clause sets with a cardinality bound.
- `radius_grid.py`: radius-`r` encodings for the square and triangular grids.
- `gen_witness.py`: writes a Lean witness file for a periodic code.
