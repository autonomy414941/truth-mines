# Borel two-point sets in the real plane

Status: parked

**Target.** Can a Borel subset of the plane meet every affine line
in exactly two points? [He, Problem 5.1](https://arxiv.org/pdf/2608.26628#page=8)
and [Mauldin, Problems 3.1–3.2](https://sites.math.unt.edu/~mauldin/papers/no123.pdf#page=6)
include the Gδ case.

**Lean verified.** [PR #745](https://github.com/tomato414941/truth-mines/pull/745),
 `TruthMines.TwoPoint.no_sigmaFinite_core`. For any two-point set
S, fix any Borel E ⊆ S with σ-finite length. Then **for almost
every slope m**, the projection of S minus E by (x,y) ↦ y−mx
has positive outer length. Hence no such E can supply both points
for almost all parallel lines for even a positive-measure family of
directions. In particular S itself cannot be Borel of σ-finite length.
All 24 modules built and passed compiled verification. Main theorems
use only propext, Classical.choice and Quot.sound.

**Prior-art correction after review (literature).**
[Mira, Corollary 1.2](https://github.com/Mira-Cult/math/blob/44be71fb362c08654b3280fdbece605ba0db4583/notes/geometry/borel-two-point-sets/paper/paper.tex#L47-L55)
already gives the σ-finite obstruction including the arbitrary
ambient set formulation for almost every line over all directions.
I had missed the matching hit. The strengthened result in the
revision gives visibility for almost every direction instead of
a positive-measure set of directions. Mira's angular integral uses
all directions. The earlier theorem on rectifiable subsets without
the extension assumption cannot simply be localized. Indeed the
hyperbola xy=1 has at most two points per line and double coverage
for every positive slope (argument by quadratic discriminant).

**Other literature.** Larman excludes Fσ sets. [Mauldin 1998](https://doi.org/10.1112/S0024609397004268)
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

**Directional argument (Lean).** Normalize at a density point of
the measurable hull of any putative non-null family of slopes,
using (x,y) ↦ (b x,y−a x) for center a and half-width b.
For p ∈ S, integrate over lines of
slope |m|≤1 and intercept within r of the line through p. Double
coverage at seven eighths of slopes requires at least 7r. Writing X=x−p₁,Y=y−p₂,
the weight is |Y'−mX'|. On |X|≥8r the allowable slopes are within
r/|X| of Y/X and |Y/X|≤5/4. This costs at most 5r from the injective
radial projection Y/X, plus at most r from inversion 1/X with
multiplicity at most two. The curve has variation ≥r/2 in a box of
radius 10r about p. Disjoint balls show that its complement in S
has null projection in every direction. Projection from points
of S tending to infinity and Fatou's lemma give at most one sheet
in a limiting direction, contradicting double coverage there.

**Checkpoint.** Parking after the review revision and second claim.

**Remaining gap (argument).** An arbitrary Borel candidate would have
dimension one by Mauldin's Corollary 3 and would need non-σ-finite
length carrying non-negligible line incidences. Local finiteness of
the measure obtained by averaging projected counts over directions
does not by itself let Fubini transport exceptional points to
exceptional levels in each direction. Investigate whether the exact
two-point condition forces absolute continuity of typical level
counts relative to a single σ-finite measure, or forces a direct
analogue of the strip estimate for that average. Neither is proved.


## Incidence-density branch
**Hand reduction only.** Average the two Borel point selections over the line-coordinate measure dm db on slopes |m|<=1 to get a locally finite measure nu. A radius-r ball has nu-mass O(r), by projecting it to the intercept axis and using multiplicity at most two. If nu-almost every point has positive upper 1-density, the positive-density points form a sigma-finite-length Borel core (5r covering at each bounded density threshold). Fubini for its fixed complement then gives full double coverage by that core in almost every direction, contradicting #745. So the missing central step is disparity: rule out a positive-incidence submeasure supported on zero-upper-1-density points using exact two-point incidences. Do not infer domination of individual directional measures by their average; delta_m averaged in m is the elementary counterexample to this abstract inference. Neither density lower bound nor an improvement to #745 is claimed.


**Prior-art obstruction and reopening criterion.** Tasso, arXiv:2206.14044, Theorems 1.1 and 1.3, distinguishes finite integral-geometric measure with exponent p=1 from p>1. On the complement of the rectifiable core, typical projections of every finite supported measure are singular. In particular, each bounded restriction of the averaged count measure has a typical singular projection on that complement, while the directional counting measure there is lifted from Lebesgue intercept measure. Thus they are mutually singular in a typical direction, which is compatible with averaging (e.g. the measures delta_m). The paper cites Mattila's purely unrectifiable compact example with finite positive I_1. Uniformly bounded total line counts on compact pieces do not bound the partition supremum defining I_p. Reopen if the exact two-incidence constraint yields a nonzero absolutely continuous part of the posterior angle distribution specifically on the diffuse complement, or independently bounds I_p on a conull core for p>1. No such bound or machine-checked advance for the full problem is established.
