# Source and license of the Peng–Wu modules

The sixteen Lean files in this directory adapt the formal proofs by **Qian Peng and Peiwei Wu** in [*Sphere packing and a strict asymptotic bound for the Hermite constant*, version 1.2.0](https://doi.org/10.5281/zenodo.25408059), 19 December 2026. The [Zenodo deposit](https://zenodo.org/records/25408059) includes the Lean sources in its [source archive](https://zenodo.org/records/25408059/files/strict-hermite-bound-beyond-one-over-pi-squared-v1.2.0.tar.xz).

These files retain the [Creative Commons Attribution 4.0 International license](https://creativecommons.org/licenses/by/4.0/), SPDX `CC-BY-4.0`. The [legal code](https://creativecommons.org/licenses/by/4.0/legalcode.en) includes the disclaimer of warranties and limitation of liability. The repository's default MIT license applies to the original work in the parent directory. The authors of the cited release did not write the new argument for unrestricted packings. No endorsement is implied.

The archive has SHA-256 `1372a00c8d4275d890d6561d8be8fe48d3605afd9c586f9a53f10550c3e56d0b`, as in the [authors' checksums](https://zenodo.org/records/25408059/files/SHA256SUMS.txt). The original inputs are in `lean/HermiteBeyondPiSqLean/`. Before adaptation, all sixteen matched the files at [the corresponding public revision](https://github.com/zxcipo753/strict-hermite-bound-beyond-one-over-pi-squared/tree/e71527a6c6e1d9c5ea5a7ccb42c4b62cce7b0c86/lean/HermiteBeyondPiSqLean) byte for byte.

## Changes

The port renames the namespace to `SpherePackingPW`, uses local module imports, revises comments and removes definitions and proofs that are unnecessary for the strict exponent theorem. The original file names are retained except for the last four entries in this table. Numbered sections refer to [the original paper](https://zenodo.org/records/25408059/files/main.pdf).

| Here | Source and scope of the changes |
| --- | --- |
| [Spec](Spec.lean) | Packing, lattice, Laplace and crossing-pair definitions. The specifications of the authors' separate results are omitted. |
| [ComplexTools](ComplexTools.lean), [StripCore](StripCore.lean), [StripSigns](StripSigns.lean), [SaddlePoint](SaddlePoint.lean) | Analytic infrastructure for the strip, saddle estimates and ball volumes. |
| [CrossingPair](CrossingPair.lean), [KernelLow](KernelLow.lean), [DualEnvelope](DualEnvelope.lean), [Reconstruction](Reconstruction.lean), [OneSidedGap](OneSidedGap.lean) | The proof of the fixed-gap version of Proposition 1 for positive measures. |
| [GaussianPoisson](GaussianPoisson.lean) | Poisson summation and the periodic crossing pair. A basis vector witnesses nonzero mass. The separate lattice estimates and the linear programming comparison are omitted. |
| [PackingDensity](PackingDensity.lean) | Periodic approximation, bounds on the density and the elementary power limit. The non-strict rate proof and numerical comparisons are omitted. |
| [Profile](Profile.lean) | Adapts `AnalyticTilt.lean` (§12). The cancellation arcs now have endpoints 257 and 259 in absolute height. The peaks move to ±258. The pole-free strip, rational estimates and positive derivative are proved for these data. |
| [Primal](Primal.lean) | Adapts `TiltedPrimal.lean` (§13). The contour theorem now takes the saving for an arbitrary normalized crossing pair on these arcs, with an arbitrary positive rate. The original lattice-specific hypotheses and constants are removed. |
| [High](High.lean), [Low](Low.lean) | Adapt `TiltedHighEnergy.lean` and `TiltedLowEnergy.lean` (§§14–15) to the new profile through their imports. |

All modules compile from the checked-in Lean source. The archive and its checksum document provenance. They are unnecessary for a build.
