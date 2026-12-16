# Strict Mycielski increase for Shannon OR-capacity

Status: open

## Target

Resolve the nonattainment case of [Lavi and Sason, Section 8,
Question 2](https://www.aimspress.com/aimspress-data/math/2026/1/PDF/math-11-01-111.pdf#page=40).
Does C(M(G))>C(G) for every finite simple distinguishability graph?
[Csonka and Simonyi, Theorem 1](https://arxiv.org/abs/2312.09224)
prove this for C attained at a finite length. The fractional Haemers
formula is separate.

## Approach

**Argument to explore.** Seek a block length n and an assignment
of one coordinate i to every word over V(G), such that tuples getting
the same coordinate i never have their only distinguishable pair at i.
Then lifting exactly that letter to the clone layer gives a homomorphism
of the OR power of G into the OR power of M(G) with the all-apex word
adjacent to the whole image. This would give C(M(G))^n ≥ C(G)^n+1
without an attainment assumption, and the same inequality for every
spectral point. For complete graphs the modular checksum assignment
in the cited paper works. General G has nonidentical confusable pairs
outside the chosen position, so a modular checksum need not work.

## New strategy

**Argument.** A projected code on one coordinate has no problem with
nonidentical confusable symbols. In that case the outside coordinates
already separate the two codewords. Thus a checksum on |V| copies
can give one clone in this column without reducing size. Doing this
independently in many columns can destroy the outside witnesses,
which is the difficulty in the unrestricted case.

**Argument to check in Lean.** A positive solution for the nonattained
polynomial family in Lavi and Sason Theorem 5.6 should follow from a
stronger criterion. Suppose a graph has separating labels (different
labels always distinguish), and approaches capacity using codes such
that in each fixed label pattern the positions can be partitioned
into bounded size blocks whose local projections are themselves
cliques. The partition may depend on the pattern. This models
products and complete joins of arbitrary attained components when
their capacities give an exact sum. It also permits different types
of components to be used together in one local code.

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
