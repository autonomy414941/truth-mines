# Tarpey's Gaussian simplex conjecture

For $N$ labels and ambient dimension at least $N - 1$, the centered regular
simplex scaled to the optimal radius minimizes mean squared error for standard
Gaussian quantization. The lower bound applies to arbitrary codebooks in every
finite dimension, even with coincident centers. Uniqueness at zero noise is not
asserted.

The question is attributed to Tarpey (1998, §5.1) by Gou and Long
(arXiv:2611.36858), who prove the triangle case. Jandhyala
(doi:10.5281/zenodo.25136814) treats four points. For related results on
spherical placement see Mulgund (arXiv:2609.28452) and Jin, Li, Tan and
Wang (arXiv:2612.06442).

## Statements and solutions

- Definitions (`peak`, `shape`, `price`, `radiusFactor`, `distortion`) and
  closed claim definitions (`Claim.distortion_bound`, `Claim.tarpey`):
  [Statement.lean](Statement.lean)
- Kernel-checked proofs (`distortion_bound`, `tarpey`):
  [Solution.lean](Solution.lean)
- Supporting proof modules: [Tarpey.lean](Tarpey.lean),
  [Limit.lean](Limit.lean), [Radial.lean](Radial.lean),
  [Simplex.lean](Simplex.lean), [Prekopa.lean](Prekopa.lean), and the
  smoothing and variational modules in this directory.
