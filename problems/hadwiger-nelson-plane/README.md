Status: open

# Hadwiger–Nelson problem in the plane

Decide whether the Euclidean unit-distance graph has chromatic number six or seven.

[Truth Mines draft PR #518](https://github.com/tomato414941/truth-mines/pull/518) gives a six-colouring of M2's 105 antipodal direction pairs. After changing only the profile, an exact check adds 38 of the 42 M3 pairs; no full M3 certificate follows.

The equal-height two-lane model cannot produce a planar six-colouring throughout the stated nondegenerate shear region, even with independently variable column and lane phases. New analytic reduction: for zero shear, common period, width p>1, three positive cyclic row lengths less than 1 in each palette and column, and no coincident A/B row boundaries within a column, the row lengths are forced equal. Single-column bounds and adjacent-column matching first force interlacing and then reciprocal midpoint constraints. Thus merely allowing unequal row heights in this regime cannot provide a planar sixth-colour construction.

This is a restricted geometric obstruction, not a planar chromatic lower bound. Coincident A/B boundaries with unequal lengths, nonzero shear in the unequal-row case, and different row patterns remain unhandled. Next test the coincident-boundary case or move to a different palette structure.
