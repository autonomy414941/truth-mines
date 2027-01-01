# Exact three-cube phase-blind obstruction

These two certificates evaluate the full integer independent-set partition
of the specified **open** four-dimensional boxes. The omitted coordinate
of each elementary three-cube ranges from zero through the corresponding
side length, inclusive; the three unit directions range from zero through
that length minus one. A boundary cell is specified by its lower corner
and its set of positive unit directions. The six 2-cells or twelve
1-cells of each three-cube are enumerated exactly. The graph has edges
between distinct cubes sharing such a cell. In particular these are not
periodic boxes with identified boundary cells.

For n vertices and negative activity -p/q, the checked expression is

    q^n Xi(-p/q) = sum_{I independent} (-p)^|I| q^(n-|I|).

The checker constructs the entire graph by cell incidence, then orders
its vertices by a deterministic greedy frontier rule. At elimination
step i the key for a prefix independent set is the union of its selected
vertices' future-neighbor sets. The associated integer weight is the
sum of (-p)^|I| q^(i-|I|) over exactly those prefix sets. Initially it is
1 at the empty key. Excluding the next vertex shifts the key and
multiplies by q; including it is legal precisely when the first bit is
clear, then adds its future neighbors and multiplies by -p. Summing
equal keys preserves this invariant, so the final weight at key zero
is exactly the displayed numerator. This is also checked against a
brute subset sum for every labelled four-vertex simple graph at three
integer activities. The certificate inputs pin the box parameters and
hash of the final signed integer. Both full computations check strict
negativity, not just the hash. Each negative test sets the activity to
zero, for which the numerator is positive.

The accompanying Lean modules in `TruthMines/Results/YangMills4DMassGap/PhaseBlindCubes/`
define the same open cube geometry and integer expression, prove both
cube counts, the conversion from the integer numerator to the native
phase-blind partition, incompatibility refinement monotonicity (via
deletion ratios), real/complex polydisc and ambient-subsystem obstruction,
and the exact Wilson character activity lower bounds at 1.761 and 2.279.
The numerical signs are independently certified, **not** Lean axioms or
asserted as unconditional Lean declarations. The obstruction applies to
a criterion guaranteeing zero-free partition functions throughout the
activity polydisc on every finite restriction. In particular it applies
to the native Dobrushin and Kotecky--Preiss conditions. It does not rule
out signed/phase-sensitive expansions, establish the physical mass gap,
or treat arbitrary small periodic volumes as if they were these open
boxes. The relative character coefficients are the native SU(2) Wilson
coefficients; no new independent theorem identifying arbitrary spin-foam
activities with these coefficients is claimed.

Run the independent exact sign checks, including tamper rejection, with

    python3 -E -B tools/verify_certificates.py certificates/ym4d-phaseblind-cubes --tier all --require-all-tiers

The checker requires only the Python standard library.
