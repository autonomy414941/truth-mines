# Corrected scalar OS II to Wightman: full joint native author checkpoint

This is a source-only work-in-progress preservation branch, not a Ready
submission. It does not change Draft #1170 or upstream main. The author
baseline is fork commit fad6bdc44710d36bde2a2d4bbd3a440ee9729dce,
research/osw-corrected-scalar. Use the exact project libraries inherited
from that baseline. Copy its author Lean files to an otherwise empty
replay directory, overlay the Lean sources here, then verify
SOURCE-SHA256 in that directory. Build the project prerequisites in the
usual way and use the project LEAN_PATH with the replay directory added.
Compile the files in LEAN-ORDER with output named <stem>.olean. No
precompiled objects, private inputs, or runtime logs are required.
Two overlay files have only trailing whitespace normalized for publication.

The scalar 3+1 result supplies R0–R5 and quantitative R0-prime,
holomorphy on the actual joint forward tube, the distributional boundary
on arbitrary joint Schwartz tests along every strict forward ray, and
the actual integral on all original collision-flat Euclidean Schwartz
tests with the uncentered Wick clock. It proves uniqueness among
arbitrary equality-only Wick pairs; the constructed kernel also
satisfies integrability on all original tests. The same construction
can consume the repository's actual Wilson reflected approximations
conditional on the existing scale convergence and estimates. With the
existing native physical OS energy bound, it carries that bound to the
same Wightman family's non-vacuum spectrum. It does not assert a
nontrivial continuum limit, rotation recovery, or a Clay mass gap.

Author-checked endpoint declarations are
OSWForwardTubeWickUniqueness.corrected_OSII_full_Wightman_arbitrary_pair_unique,
OSWForwardTubeNativeEnergy.corrected_OSII_full_Wightman_inherits_OS_energy_bound,
and TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.wilson_corrected_full_osII_wick_pair_of_scale_estimates.
They use standard axioms only. This checkpoint is not an independent
review. It requires substantial source consolidation before any formal
submission under the project review budget.

Prior art: Xi Yin et al., OSreconstruction pinned commit
cf0904e34a7c146a9f312f601e3707dca4a87697, nested os-reconstruction
endpoint os_to_wightman_osii_original already proves the corrected
theorem for all positive spatial dimensions. The present checkpoint
is not a claim of first formalization. Its distinct purpose is the
actual native 3+1 OS and Wilson interface, the same non-vacuum energy
implication, and integration with the repository's own constructions.
