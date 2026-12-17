# Borel two-point sets in the real plane

Status: open

**Target.** Can a Borel subset of the plane meet every affine line
in exactly two points? [He, Problem 5.1](https://arxiv.org/pdf/2608.26628#page=8)
and the older Mauldin problems include the Gδ case.

**Literature check.** Larman excludes Fσ. [Background](https://mathoverflow.net/questions/272527/can-two-point-sets-be-borel)
reports that a dense Gδ subset of an arc cannot occur. Elementary
dimension estimates therefore leave an especially difficult
totally disconnected case.

**Strategy change (argument).** The category approach does not
control endpoint directions on the exceptional fibers. Instead target
the sharp incidence obstruction. [Mauldin, Theorems 3.3–3.4](https://sites.math.unt.edu/~mauldin/papers/no123.pdf#page=7)
rules out covering by countably many rectifiable sets up to length
zero and gives a conditional result via a collinearity conjecture.
Aim to exclude even a rectifiable subset R supplying both points
on almost every line. This would apply via the classical
Besicovitch–Federer projection theorem to all Borel sets of
σ-finite length. Distinguish this external application from what
is proved in Lean.

**New argument to check.** For p in the two-point set, integrate
over lines of slope |m|≤1 and intercept within r of the line
through p. Double coverage by R makes the integral 8r. Writing
X=x−p₁,Y=y−p₂ along R, the weight is |Y'−mX'|. On |X|>8r
the allowable slopes are within r/|X| of Y/X and |Y/X|≤5/4.
This part costs at most 5r from the injective radial projection
Y/X, plus at most r from inversion 1/X with multiplicity at most
two. The remaining contribution forces length ≥r in a box of
radius 10r about p. A disjoint ball covering then makes the
complement of R project to a null set in every direction.
But projecting R from points of the two-point set tending to
infinity and applying Fatou gives at most one sheet in a limiting
direction. This contradicts double coverage there.
