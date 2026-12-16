# Pestov's conjecture on the greatest ambit

Status: open

**Target.** For any nonprecompact Hausdorff topological group G,
must the canonical map from the greatest ambit to the enveloping
semigroup of the universal minimal flow fail to be injective?
[Bartošová and Zucker, Conjecture 1.1](https://arxiv.org/abs/1802.02513).
A first goal is to handle nondiscrete locally compact groups, especially
connected ones, where clopen shift coding is unavailable.

**Prior argument checked.** [Glasner, Tsankov, Weiss and Zucker,
Corollary 1.4](https://arxiv.org/abs/1901.03406) settle all infinite
discrete groups by Bernoulli disjointness and Furstenberg's restricted
Boolean ring. [Bernshteyn](https://arxiv.org/abs/1907.08507) proves
the trapping step using the local lemma for finite-alphabet shifts.

**Strategy, argument to check.** Use separated finite patterns with
binary labels in the group. Seek a compact flow of such patterns
disjoint from every minimal flow. Develop the restricted-ring
argument for coding only on separated sets. Replace clopen binary
tests on a minimal flow by closed covers with nowhere dense overlaps.
When disjointness fixes a minimal coordinate, avoid its boundary on
the finitely many test locations. For trapping a prescribed pattern,
discretize the group by a net and estimate the complexity under
conjugation by the return elements. First try groups admitting
arbitrarily large separated sets with uniformly controlled conjugation,
then seek a more general geometric argument.

## Turn 1

**Change of direction, argument to check.** The covering argument
may fail for nondiscrete groups because conjugation of small
neighborhoods by the return elements can make the common tolerance
shrink too fast. Try a counterexample instead. Use vertices (n,k)
for n,k natural, parent (n+1,⌊k/2⌋), and the group of all level
permutations preserving parents, with pointwise convergence. Each
finite set has a common ancestor. Consider binary vertex colorings
that distinguish the two children of each parent. This compact
right flow should be minimal by matching colors recursively from
a sufficiently high level downwards, starting with the identity
permutation upstairs.

Comparing a fixed coloring with one flipped exactly at the parents
in a chosen subset detects arbitrary subsets of all positive levels.
For each finite tuple, the image of its common ancestor together
with the colors along the paths to the tuple determines the entire
image. Split according to the finitely many path colors. This should
recover all clopen tests on each finite-tuple orbit by evaluating
finitely many colorings. Thus the Ellis flow of the coloring space
should already be the greatest ambit. Show the extension property
directly by closing orbit graphs in compact products and proving
uniqueness in every fiber by finite-point stabilizers. The group is
nonprecompact by the infinite leaf orbit.
