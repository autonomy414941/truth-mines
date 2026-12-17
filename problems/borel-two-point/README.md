# Borel two-point sets in the real plane

Status: open

**Target.** Can a Borel subset of the plane meet every affine line
in exactly two points? [He, Problem 5.1](https://arxiv.org/pdf/2608.26628#page=8)
and [Mauldin, Problems 3.1–3.2](https://sites.math.unt.edu/~mauldin/papers/no123.pdf#page=6)
include the Gδ case.

**Lean verified.** [PR #745](https://github.com/tomato414941/truth-mines/pull/745),
`TruthMines.TwoPoint.no_sigmaFinite_twoPoint`. Such a Borel set must have
non-σ-finite one-dimensional Hausdorff measure. Stronger,
`no_sigmaFinite_core` excludes every σ-finite Borel part of an
arbitrary two-point set S for which S minus the part has null
projection under (x,y) ↦ y−mx for almost every m ∈ [−1,1].
All 23 modules built and passed compiled verification. Main theorems
use only propext, Classical.choice and Quot.sound.

**Literature check.** Larman excludes Fσ sets. [Mauldin 1998](https://doi.org/10.1112/S0024609397004268)
excludes σ-rectifiable sets. The general analytic obstruction in
Mauldin's Theorem 3.4 in the survey assumes an additional collinearity
conjecture for purely unrectifiable compact 1-sets. The new proof
requires no such conjecture. The separate extension problem for
small partial two-point sets has different hypotheses.

**Strategy and evidence (Lean).** The category approach left exceptional
directions uncontrolled. Instead, select countably many Lipschitz graph
pieces and paste them injectively on an open union of parameter
intervals restricted to a Borel subset of differentiability. A direct
proof of the sparse case of Besicovitch–Federer removes the purely
unrectifiable part on almost every line. Rational cuts isolate one
intersection. Angular density of good slopes with bounded projected
measure density gives small conical densities at every scale. Two
cones at the ends of a long chord control a thin strip. A second
Vitali argument then gives null projection off Lipschitz graphs.
See [Tasso, §§1.6–1.8](https://arxiv.org/pdf/2511.12636#page=10)
for background on the classical conical alternatives.

**Strip argument (Lean).** For p ∈ S, integrate over lines of
slope |m|≤1 and intercept within r of the line through p. Double
coverage by the curve requires at least 8r. Writing X=x−p₁,Y=y−p₂,
the weight is |Y'−mX'|. On |X|≥8r the allowable slopes are within
r/|X| of Y/X and |Y/X|≤5/4. This costs at most 5r from the injective
radial projection Y/X, plus at most r from inversion 1/X with
multiplicity at most two. The curve has variation ≥r in a box of
radius 10r about p. Disjoint balls show that its complement in S
has null projection in every direction. Projection from points
of S tending to infinity and Fatou's lemma give at most one sheet
in a limiting direction, contradicting double coverage there.

**Remaining gap (argument).** An arbitrary Borel candidate would have
dimension one by Mauldin's Corollary 3 and would need non-σ-finite
length carrying non-negligible line incidences. Local finiteness of
the measure obtained by averaging projected counts over directions
does not by itself let Fubini transport exceptional points to
exceptional levels in each direction. Investigate whether the exact
two-point condition forces absolute continuity of typical level
counts relative to a single σ-finite measure, or forces a direct
analogue of the strip estimate for that average. Neither is proved.

**Prior-art correction after review (literature).** [Mira, Corollary
1.2](https://github.com/Mira-Cult/math/blob/44be71fb362c08654b3280fdbece605ba0db4583/notes/geometry/borel-two-point-sets/paper/paper.tex)
already states the σ-finite obstruction including the arbitrary
ambient set formulation for almost every line across all directions.
I had missed the matching hit. The integral identity there uses all
angles. The aim of revision is a quantifier strengthening, that the
omitted set must project to positive outer measure for almost every
individual direction. This would exclude full coverage even on
an arbitrarily small positive-measure family of slopes. Plan
(argument) to use the 2r slack in the strip bound on high-density
directions, after anisotropic change of coordinates.
