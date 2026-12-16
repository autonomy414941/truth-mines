# Pestov's conjecture on the greatest ambit

Status: solved

**Target.** For any nonprecompact Hausdorff topological group G,
must the canonical map from the greatest ambit to the enveloping
semigroup of the universal minimal flow fail to be injective?
[Bartošová and Zucker, Conjecture 1.1](https://arxiv.org/abs/1802.02513).
See also [Pestov, Conjecture 11.5 and Corollary 11.3](https://arxiv.org/pdf/funct-an/9705003#page=13).

**Prior argument checked.** [Glasner, Tsankov, Weiss and Zucker,
Corollary 1.4](https://arxiv.org/abs/1901.03406) settle all infinite
discrete groups by Bernoulli disjointness and Furstenberg's restricted
Boolean ring. [Bernshteyn](https://arxiv.org/abs/1907.08507) proves
the trapping step using the local lemma for finite-alphabet shifts.

## Turn 1

**Strategy change, argument.** A direct extension of the discrete
covering argument encounters uncontrolled shrinkage of identity
neighborhoods under simultaneous conjugation by many return elements.
This suggested looking for nondiscrete groups where the symmetries
encode arbitrary tests in a minimal flow.

**Lean.** [PR 734](https://github.com/tomato414941/truth-mines/pull/734)
disproves the conjecture. TruthMines.Pestov.pestov_counterexample
constructs a nonprecompact second-countable locally compact Hausdorff
group, its greatest ambit and a universal minimal flow, and identifies
the canonical pointed map as a homeomorphism. canonical_iso also
works for arbitrary choices of the two objects. Fourteen selected
modules passed the compiled audit and static checks.

The binary canopy tree has vertices (n,k) for n,k natural and
parent (n+1,⌊k/2⌋). Take all level permutations preserving parents
with pointwise convergence. The leaf orbit is unbounded, the leaf
stabilizer compact and open. Binary colorings distinguishing each
sibling pair form a minimal right flow X under pullback. Match
the colorings on any finite set by lifting the identity above it
downwards, matching children by color.

Two orderings differing just at a prescribed subset of parents
test membership of an arbitrary parent image in that subset. Every
finite tuple has a common ancestor. Its image and a finite table of
path labels determine the tuple image. Near a point of E(X), fix
this table and test the set of ancestor images realized by elements
of B with that table, for any B ⊆ G. Thus for any neighborhood U of
identity, one cannot see both translates from B and translates
outside BU arbitrarily close to the same point. Closing the graph
of an orbit map now gives a single-valued continuous extension.
Even E(X) is already greatest. For any compact flow factoring onto X,
evaluation on fixed lifts of the individual orderings recovers
the same tests. This applies to every universal minimal flow.
