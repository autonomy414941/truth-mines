# Strict Mycielski increase for Shannon OR-capacity

Status: open

## Target

Resolve the nonattainment case of [Lavi and Sason, Section 8,
Question 2](https://www.aimspress.com/aimspress-data/math/2026/1/PDF/math-11-01-111.pdf#page=40).
Does C(M(G))>C(G) for every finite simple distinguishability graph?
[Csonka and Simonyi, Theorem 1](https://arxiv.org/abs/2312.09224)
prove this for C attained at a finite length. The fractional Haemers
formula is separate.

## Progress

**Lean** in [PR #713](https://github.com/tomato414941/truth-mines/pull/713),
theorems `TruthMines.CapacityLift.strict_of_local`, `join_gain` and
`Wheel.example_5_1`. All 13 modules passed the build, compiled proof
audit and static checks.

The Mycielskian of a complete join G of nonempty alphabets with
length-d codes of sizes v(a)^d has capacity strictly above the sum
of the v(a). In particular there is strict increase if this sum
equals C(G), without attainment for G. The wheel on a pentagon is a
fully checked nonattainment example, including its original capacity
1+√5 and ruling out every finite attaining length.

**Argument using published evaluations.** For Lavi and Sason
Theorem 5.6 expand their polynomial as a disjoint union of monomials
in confusability notation, hence a complete join in distinguishability
notation. Each Kneser factor has an optimal star and each
self-complementary factor has a two-symbol code at square root of
its order using a complementing isomorphism. Products give
two-symbol codes on the monomials. The paper proves capacity equals
the sum of rates, so this family exhibits strict increase.

## Mechanism

**Argument.** A projected code on one coordinate has no problem with
nonidentical confusable symbols. In that case the outside coordinates
already separate the two codewords. Thus a checksum on |V| copies
can give one clone in this column without reducing size. Doing this
independently in many columns can destroy the outside witnesses,
which is the difficulty in the unrestricted case.

**Lean.** Suppose a graph has separating labels (different labels
always distinguish), and approaches capacity using codes such that
in each fixed label pattern the positions can be partitioned into
bounded size blocks whose local projections are themselves cliques.
The partition may depend on the pattern. This includes products and
complete joins of arbitrary attained components when their capacities
give an exact sum. It also permits different types of components to be
used together in one local code.

Make b = |V| d q independent copies of such a code, with block bound
d and q labels. In each column and each q-row group, a checksum on the
labels selects a candidate whose symbol can be recovered from the
others in that group. From d candidates select one, assigning no local
block twice. This is Hall's theorem since each local block touches at
most d positions. There are |V| disjoint sets of rows making such a
choice. A checksum on the actual letters of those |V| candidates
selects a single clone per column. If two patterns differ, an outer
checksum preserves a label difference. If the patterns agree and
an edge in a local block is lost at a shared clone, the inner checksum
forces a difference in a second local block without shared clones.
Thus all columns have a clone and an all-apex column can be inserted
at any position of a longer group. This gives a uniform multiplicative
gain.

## Remaining question

For an arbitrary near-optimal code there need not be a known
bounded partition controlling changes inside each pattern. A
full solution would need such a structural property, a method
of assigning clones avoiding the circular loss of witnesses, or
a different way of obtaining a uniform gain. No failure of strict
increase is known here. Leaving this problem available and
moving to a different area.
