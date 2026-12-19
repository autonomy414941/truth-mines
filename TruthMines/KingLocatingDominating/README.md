# Radius-2 locating-dominating codes of the king grid (search branch, no new result)

Salo–Törmä (arXiv:2303.00557) list the minimum density of a radius-2 locating-dominating
code of the king grid as open, with bounds `[1/10, 1/8]`.

A Zenodo article posted in December 2026 already improves this to `[≈0.118508, 5/42]`
(doi:10.5281/zenodo.25166040). The article is not peer-reviewed. Its 5/42 code has period
lattice `⟨(126, 0), (71, 1)⟩` and was independently checked valid here. The code in this
folder therefore does not improve the record.

## Lean modules

- `Defs.lean`: the king grid, radius-`r` balls defined by graph distance, locating-dominating
  codes, and upper density.
- `Ball.lean`: the graph-distance ball is the Chebyshev square.
- `Periodic.lean`: `isLocatingDominating_of_check`. For a code with period lattice
  `⟨(a, 0), (c, d)⟩`, two Boolean checks certify the radius-`r` locating-dominating property
  on the infinite grid.
- `Density.lean`: the periodic density theorem and `periodicCode_spec`.
- `Code.lean`: a radius-2 locating-dominating code of density `3/25` with period lattice
  `⟨(10, 0), (5, 5)⟩`, checked by `decide +kernel`. It is not a record, since `5/42 < 3/25`.

## Search tools (`search/`)

- `kgrid.py`: torus encoding for any period lattice.
- `kexact.py`: exact CP-SAT sweep over all lattices of a given index up to the dihedral group,
  with one codeword fixed by translation symmetry.
- `kfocus.py`: longer exact runs on chosen lattices.
