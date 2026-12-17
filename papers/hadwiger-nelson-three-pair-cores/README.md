# Local finiteness of complete three-pair transition cores in weak six-colourings

**Scope.** Let (c) be a weak measurable proper six-colouring of the Euclidean unit-distance graph in the sense of OpenAI [158]. With the maximal angular palettes and transition graphs of that paper, the set of centers whose transition graph contains (K_{2,2,2}) on the six labels is locally finite. In particular this set has locally finite covers by disks of arbitrarily small total radii. This covers one dense six-colour transition core, not all cyclic transition graphs and not the six-versus-seven question. The proof is analytic; it is not a Lean develo±ent. The finite word calculation provided below is independently reproducible.

The closest antecedent is [158, Theorem 6.5], which proves local finiteness for **all** cyclic transition graphs under a weak **five**-colouring hypothesis. Its binary-state and at-most-two-label palette arguments do not give the three-complete-pair case below. This note uses [158]'s transfer and trace machinery and proves a six-label local-finiteness theorem in its original analytic model. The proofs for locally finite map-type colourings do not apply to an arbitrary weak measurable colouring. See [158] and its bibliography for those geometric antecedents.

## Setup and the three-state code

Write (κ=π/3), (S=S^1), and (P_x(e)) for the maximal palette of [158, Section 5]. We use these facts from [158]: trace closure under moving centers; palette transfer (independent angle exclusion, spatial density exclusion at angular density-one points, and smooth transport into another angular palette); disjoint palettes at separation (κ); uniform separation of centers binary for a fixed pair of labels; and the transition-edge avoiding trace and closed transition-edge loci of Section 6. The proofs of these facts use only a finite label set and, for binary separation, the two designated labels. Thus they apply unchanged with six labels. Here and below, circle sums use two nonparallel summands, except on null sets. Weak properness holds for almost every translation of each fixed unit direction: the spatial same-colour overlap is continuous as a function of direction by local (L^1) continuity of translations, and is zero for almost every direction by weak properness. This also justifies simultaneous translations of any fixed finite unit graph.

For six labels, (|P_x(e)| ≤ 3) for almost every (e) at every (x). In fact, if four fixed labels occur on a positive-measure set of angles, independent-angle transfer confines almost every corresponding circle centered at (x+e) to the complementary pair. Let T be the conull set of spatial density-one points of the colour classes used for typical samplings in [158, Section 5]. In angular coordinates the map (e,v) ↦ x+e+v has Jacobian of absolute value |sin(arg(v)−arg(e))|, nonzero off a product-null set. Local change of variables and Fubini give x+e+v ∈ T for almost every v at almost every such e. Thus (x+e,1) is itself an admissible typical sample: the constant sequence of this center and radius gives a trace at x+e supported on the complementary pair. Every maximal palette at that center consequently meets the pair almost everywhere, and κ-disjointness makes it binary for that fixed pair. This contradicts uniform separation on a compact circle. Also, two complementary triples cannot both occur on positive angular sets at the same center: their product has positive measure and leaves no possible colour for the sum.

Fix a matching of the six labels into three pairs (A,B,C). Let (X) be the locus whose transition graph contains every edge across the pairs. It is closed. For each cross-pair edge, an avoiding trace excludes the possibility that the palette is contained in its two endpoints, almost everywhere. Thus no singleton is allowed, and a two-label palette must be one of the pairs. A transversal triple cannot meet (κ)-disjointness: it meets every pair, and a disjoint triple would be complementary. Every palette therefore contains exactly one full pair. Denote its state (f_x(e) ∈ {A, B, C}). Adjacent states on a (κ)-orbit differ almost everywhere.

We will use that (f_y → f_x) in angular (L^1) for (y → x) within (X). For each cross edge choose an avoiding trace at (y). For each (i) in a state pair (I), on the set (f_y=I) at least one selected trace puts full weight on (i): in a triple palette use the edge formed by the other pair member and the extra label, and in a pair palette use an edge incident to the other member. Thus the state indicator is bounded by the sum of the (i)-coordinates of this fixed finite number of traces. Take weak-star limits of all indicators and traces along a subsequence. By trace closure, positivity of the limiting (I)-indicator forces both labels of (I) in the limiting maximal palette at almost every relevant angle. Distinct state indicators cannot overlap positively there, by the cap of three. Since the limiting indicators sum to one, the partition is pure and equals (f_x); weak-star convergence to indicators implies (L^1) convergence. The argument applies along every subsequence.

## Masks and an overlap test

For one center let (M_2,M_3) be the unordered **distinct** state pairs which occur on positive angular measure at separations (2κ,3κ), respectively. We first claim that a center which is an accumulation point of (X) must have (M_2 ∩ M_3=∅).

Suppose (AB) (for example) occurs in both. Translate the center to zero, write a proposed sequence of other centers as (h_n → 0), put (d_n=|h_n|), and pass to a limit of (h_n/d_n). From (M_2) choose a density direction (e_0) of the event that the summands at directions (e_0±κ) have states (A,B). From (M_3) choose a density angle (t_0) of the (A,B) antipodal event and let (n_0) be its unit normal. Choose (e_0) away from the finitely many directions perpendicular to (n_0) or to the limiting displacement. On a small arc (I) about (e_0), the two inverse summand angles of (p=h_n+e) are smooth maps tending in (C^1) to (e±κ). Thus for a positive-measure subset of (I) they still take states (A,B), by (L^1) pullback continuity. Smooth palette transport and the full-pair condition give (P_{h_n}(e)=C) there.

Choose the sign of (n_0) so that, for (e ∈ I), the dot product with (p) has the sign of (|p|^2-1). In a fixed small arc of directions (w) about this signed normal set (q=r w), taking the small positive root of

$
 2r p· w-r^2=|p|^2-1.
$
This parametrizes a part of the unit circle about (p), with (r) comparable to (d_n) and (r'=O(d_n)) uniformly. Its two inverse summand angles at zero are (arg(w) ± arccos(r/2)), tending in (C^1) to the two antipodal angles. On a positive subset they have states (A,B), uniformly for (e ∈ I), again by (L^1) pullback continuity. The parametrization from (w) to (q-p) is a local diffeomorphism: (r>0) and the small root is transverse. The resulting product set in ((e,q-p)) has positive measure. Independent-angle transfer puts the actual colour of (q) in (C) when based at zero and forbids it when based at (h_n). For the former assertion the change of variables to (q), then to the inverse summands at zero, pulls null sets back to null sets off the usual product-null nontransverse locus. This is a contradiction.

Here we use the elementary pullback fact that, on a bounded interval, compositions of a bounded measurable function with smooth maps converging in (C^1) to a diffeomorphism converge in (L^1) whenever inverse derivatives are uniformly bounded. Approximation by continuous functions and change of variables prove the fact; the same argument applies with an additional compact parameter if the bounds and convergence are uniform.

For completeness, the finite check below constructs all 66 ordered proper three-state words on a cyclic six-orbit, and prints their ((M_2,M_3)) masks, with bits (AB,AC,BC):

$
(0,1),(0,2),(0,4),(1,6),(2,5),(3,4),(4,3),(5,2),(6,1),(7,0).
$
The last seven entries have complementary masks and are precisely the words that use all three states. Consequently, if (M_2,M_3) are disjoint and there is any positive measure of three-state words, the global masks are complementary. Up to relabeling they are ((1,6),(3,4),(7,0)).

No center has only two-state words almost everywhere. Those words alternate in each orbit. Take (γ= arccos(5/6)). Compare the words at (t) and (t+γ), and sum directions with index (i) from the first word and (i+3) from the second. For either fixed parity of (i), the three sums form a unit equilateral triangle (their radius is (|1-exp(iγ)|=1/√3)). If the two states sampled on that parity differ, all vertices are forced into the same remaining pair. This assertion at the fixed relative angle follows from the density-point form of palette transfer: for almost every (t) all finitely many sampled angles are density points of the state occurrences, both summands are transverse, and each vertex has spatial density zero for the other four colours. One common small translation of the triangle then contradicts properness. Thus the two words must be exact swaps. The word is invariant almost everywhere under (2γ), which is an irrational rotation (a rational multiple of π has (2 cos γ) algebraic integral; here it is (5/3)). Ergodicity makes the word constant almost everywhere, inconsistent with the swap. In particular all three states occur on positive measure at every center in (X).

## The first two disjoint masks: conical rigidity

For ((1,6)), take (M_2={AB}) and (M_3={AC,BC}). The allowed words have (C) on one whole parity and (A) or (B) on the other. Thus antipodal angles always carry (C) and one of (A,B). For ((3,4)), take (M_2={AB,AC}) and (M_3={BC}). Antipodal angles fix (A) and exchange (B,C). The word check verifies both properties.

In each case, near zero consider the indicator (g(z)) of the actual spatial two-label group (A). The inverse unit summands for a point at small radius (ρ) and direction (θ) have angles (θ± arccos(ρ/2)). For ((1,6)) the two limiting states are (C) and one of (A,B). They force membership in the other of (A,B), so the indicator has a specified conical limit. For ((3,4)), when the limiting antipodal states are (A,A), the indicator is zero; when they are (B,C), it is one. These conical limits are antipodally symmetric and nonconstant because all three states at zero have positive angular measure. Here is the uniform estimate for the rescaling, including mismatched masks at nearby centers. Let m_n be the angular measure where f_{h_n} differs from f_0, and let ω(s) be the supremum over |t| ≤ s of the angular measure where f_0(θ+t) differs from f_0(θ). Thus m_n → 0 and ω(s) → 0. At rescaled radius r ≤ R the origin summands at h_n are θ ± arccos(d_n r/2). The measure where either state differs from its target f_0(θ ± π/2) is at most 2m_n + 2ω(arcsin(d_n R/2)), by comparing first at the same angle and then shifting the angle of f_0. Outside those errors, the two actual states force or forbid the spatial A-pair exactly as in the limiting cone, regardless of the masks at h_n. Palette transfer makes these exclusions spatial-almost-everywhere by the transverse sum change of variables; integrating r dr gives an L¹ error on the rescaled radius-R disk of at most R²[m_n + ω(arcsin(d_n R/2))]. At the fixed center the same estimate has m_n = 0. In particular both convergences are strong local L¹.

Hence (g(d_n z)) converges in local (L^1) both to the conical limit (G(z)) and, after passing to a limiting unit direction (v=h_n/d_n), to (G(z-v)). A homogeneous cone invariant under (v) is invariant under all its real multiples; it depends almost everywhere only on the sign of the coordinate transverse to (v). For example, translation invariance for every real multiple implies independence of the longitudinal coordinate by convolution; positive dilations then give constancy on each transverse half-line. Antipodal symmetry gives the same constant on both sides. This contradiction rules out accumulation in either mask class.

## The last mask: a common-support triangle and an endpoint test

Assume ((M_2,M_3)=(7,0)), so (f=f_0) is antipodally invariant. First, if a projective angular open interval has only states (A,B) almost everywhere and both have positive measure, then zero is isolated in (X). Choose a point (t_0) in the common essential boundary within that interval. Use the (M_2) event (AB) and the construction of (p,q) in the overlap test, at a normal of (t_0), choosing (e_0) and the sign in the same way. Write the origin summand maps modulo π on a fixed interval about (t_0) as (T_n^±(t)=t± arcsin(r_n(t)/2)). If neighboring centers existed, independent-angle transfer would imply that the two sampled states cannot differ on positive measure, for almost every good (e), since the only states here are (A,B). Choose a good (e_n) for each (n), pass to a limit, and write (T_n^±=id± d_n v/2+o_{C^1}(d_n)) with (v) smooth and positive on this interval (from the small-root formula). For (b=1_{f=A}) one has (b(T_n^+)=b(T_n^-)) almost everywhere. Testing against smooth compactly supported (φ), changing variables, subtracting and dividing by (d_n) gives (∫ b(vφ)' = 0). Thus (b'=0) as a distribution there, contrary to the common essential boundary.

Let (U) be the union of open intervals on which the state is essentially constant and (K) its closed complement on the projective circle. In the nonisolated case every angle of (K) lies in all three essential supports by the preceding test. The (κ)-disjointness implies (U), hence (K), is (κ)-invariant: shifting a constant interval excludes its former state, so the shifted interval must be constant too.

We show that (K) has no interior. If it did, take an orbit of directions ({e_j}_{j=0}^5) inside that interior (using the antipodal lift). The points (e_0,e_1,e_0+e_1) are a unit triangle, each a sum of two nonparallel orbit directions. For a fixed leftover state (C), the forced-(C) set (D_C) where the two inverse unit summands have states (A,B) has full essential support in small open neighborhoods of all three vertices. Indeed, the inverse sum map is a local diffeomorphism and each required angular state has positive measure in every subinterval there.

For clarity, full essential support alone is not used as if it were an open forced region. Translate the chosen triangle slightly within the three neighborhoods to avoid finitely many exceptional circles. The relevant degeneracies for sampling a vertex (z) as a point on a unit circle of fixed edge direction (e) are (|z-e|=1) or (|z+e|=1): an inverse angle has zero derivative in the sampling angle only when the other summand is parallel to that sampling edge. After avoiding these circles, shrink the three vertex balls and the angle interval. For first vertex (p) and near-reference edge (q=p+exp(iθ)), the angle integral of (1_{D_C}(q)) is continuous in (p). This is the pullback fact for each of the two individual inverse summand maps and their product. To obtain positivity, take a smaller angle interval J and a ball V about the reference second vertex contained in every translate P+exp(iθ), θ ∈ J, of the chosen first-vertex ball P. This is possible by shrinking J and V about the reference configuration. For each such θ the map p ↦ p+exp(iθ) preserves planar area; thus the integral in p over P is at least the strictly positive area of V ∩ D_C. Integrating over J gives strictly positive product measure. The continuous angle integral therefore is positive on a nonempty open set of first vertices. Intersecting with the full support at (p) gives positive product measure of edges (p,q ∈ D_C). Take the consistent equilateral completion z = p + exp(i(θ+π/3)), reversing the sign if needed for the chosen reference triangle. In the preceding construction choose P,V,J small enough that all completions lie in the chosen third-vertex neighborhood, and the inverse-angle derivative bounds hold there for both incident endpoint maps. The transformation from ((p,θ)) to ((z,θ)) has Jacobian one. The integral of the product (1_{D_C}(p)1_{D_C}(q)) over (θ) is continuous in (z), by the same nondegenerate pullbacks for both endpoints. Its positive set contains an open subset of the third neighborhood; intersect it with the full support of (D_C) at (z). This gives positive product measure of triangles in (D_C). All spatial null exceptions pull back using the translation variable, and fixed-direction properness and Fubini prohibit these triangles. This proves empty interior of (K).

The set (K) is nonempty since a globally constant state is impossible. Pick the endpoint (t_0) of a component of (U), with state (A) essentially constant to the left (reflect if necessary). Every interval immediately to the right of (t_0) contains (B) on positive measure, since (t_0 ∈ K) and the left interval contains only (A). Use the positive (AB) event from (M_2) and repeat the near-origin polar construction at a normal to (t_0). The lift of (T_n^+(t)=t+δ_n(t)) maps a short interval just above ((T_n^+)^{-1}(t_0)) onto ((t_0,t_0+c d_n)), with (c>0) fixed and small. Here (δ_n) is comparable to (d_n) with derivative (O(d_n)). Throughout that preimage, (T_n^-(t)=t-δ_n(t)) stays strictly inside the left constant interval. The two maps therefore take states (A,B) on positive measure for each good (e), contradicting the two independent-angle exclusions exactly as before. No right-hand density rate is required.

This proves that the closed set (X) has no accumulation points. Taking the finite union over matchings establishes the theorem. In the graph-valued-map construction of [158, Section 7], a cyclic center cannot be filled through a local forest. The theorem makes this entire three-pair family locally finite, allowing distinct disjoint core disks of arbitrarily small total radius around these centers on compact subregions. In particular the union of unit-circle offsets of these disks has area tending to zero by the annulus estimate in that section. This supplies the small-core-hole input for this family only: other cyclic transition graphs still need control, and the subsequent five-colour angular exclusion has not been replaced.

## Finite word verification

Run this standard-library Python fragment; it checks just the finite part, not the analytic proof.

~~~python
from itertools import product

words = [
    w for w in product(range(3), repeat=6)
    if all(w[j] != w[(j + 1) % 6] for j in range(6))
]
assert len(words) == 66

def mask(w, step):
    pairs = {
        frozenset((w[j], w[(j + step) % 6])) for j in range(6)
    }
    return sum(
        1 << i for i, pair in enumerate(((0, 1), (0, 2), (1, 2)))
        if frozenset(pair) in pairs
    )

masks = {(mask(w, 2), mask(w, 3)) for w in words}
assert masks == {
    (0, 1), (0, 2), (0, 4), (1, 6), (2, 5),
    (3, 4), (4, 3), (5, 2), (6, 1), (7, 0),
}
for w in words:
    a, b = mask(w, 2), mask(w, 3)
    assert (len(set(w)) == 3) == (a | b == 7)
    if not (a & ~1 or b & ~6):
        assert all((w[j] == 2) != (w[(j + 3) % 6] == 2)
                   for j in range(6))
    if not (a & ~3 or b & ~4):
        swap = (0, 2, 1)
        assert all(w[(j + 3) % 6] == swap[w[j]] for j in range(6))
print("66 words; all mask and antipodal checks passed")
~~~

## A sparse spanning-cycle extension

A palette *type* is a value of the maximal palette occurring on a set
of positive angular measure. Fix a simple transition six-cycle through
all six labels. Consider these classes of centres:
* those with at most three palette types;
* those with exactly four palette types, at least one of them a triple.

The first class is locally finite (even across different six-cycles).
The union of the second classes has zero one-dimensional Hausdorff
measure. More precisely, after fixing the cyclic order and the exact
family of types, the second class is discrete in its relative topology;
the binary cases, and the nonbinary family of type
`(5,7,18,40)` below, are locally finite even at limits outside the class.
This does not give local finiteness of the entire cyclic-centre locus,
and by itself it does not provide the isolated core disks used by the
interface extraction of [158, Section 7].

### Finite angular-family reduction

The global cap of three and the avoiding traces for all six cycle
edges imply that every palette is either a nonedge pair of that cycle
or a triple. Two types cannot have full union by independent-angle
transfer. Every type has a disjoint neighbour type because palettes
are disjoint at angular separation κ. A type is *strict* if its
union with some other type has size five. Its essential angular
support is strictly separated from its own shifts by ±κ by [158]'s
strict-state lemma: if the groups overlap, remove the overlap from
one of them before invoking the lemma. This does not change the union.

At almost every starting angle, read its palette word at all six
positions spaced by κ. Each consecutive pair, including the wrap,
is disjoint. Consider the closed essential angular supports of these
words; their finite union is the circle. If two word supports touch,
no strict type in one word can occur in the other at an adjacent
position. Indeed, the corresponding two shifted support points of
that type would have angular difference κ. Consequently, the graph
on all combinatorially admissible words with this necessary contact
condition has a component containing every actually used word.
Otherwise the disjoint unions of word supports by components would
disconnect the circle. This component is invariant under cyclic shift:
the graph is shift-invariant and the shift takes any supported word
to another supported word. Its words together use every type.

The finite verifier below enumerates the candidate families that
contain a triple and have at most four types. Of 36 two-type families
and 216 three-type families none passes. Of 1,406 four-type families,
984 pass; 936 of these have a pair of labels hitting every type and
therefore give binary centres. The 48 exceptions are represented,
up to dihedral relabelling of the fixed six-cycle, by
`(5,7,18,40)`, `(5,13,18,40)`, `(5,18,19,40)`,
`(5,18,21,40)` and `(9,11,18,36)`,
where a mask is the sum of 2^i for the zero-based labels it contains.
Each exceptional family is three disjoint pairs partitioning the
colours and one extra triple containing one of these pairs.

For families with no triple and at most three types, the graph of
disjoint pair types has no isolated vertex. One type alone is
impossible. With two types the centre is binary. With three, either
the graph is a path, whose two endpoint pairs intersect and whose
middle pair is disjoint from both (giving a binary witness), or the
three pairs are disjoint and partition the labels. The latter is
the same three-pair code but without any augmented state.

### Continuity on a fixed family

The binary centres are locally finite by [158]'s uniform separation,
taking the finite union over possible hitting pairs. For each
nonbinary family, call the partition pairs its groups, and, if a
triple is present, call its contained pair the augmented group.
Each palette contains exactly one full group, defining the code
used above. The transition edges need not include all cross-pair
edges. In a two-label palette, both labels of its pair can individually
be forced by avoiding traces for incident cycle edges. At a triple
palette, a trace avoiding a cycle edge incident to the extra label
has total weight one on the augmented pair.

Take a sequence of centres in the fixed family converging to another
centre of the same family. Choose one avoiding trace per cycle edge
at each centre and take simultaneous weak-star limits of these
traces and of the group indicators. Where a limiting indicator
for a nonaugmented group is positive, both labels of that group
belong to the limiting maximal palette: each coordinate dominates
the group indicator after summing finitely many traces, as in the
complete three-pair argument. Where an augmented indicator is
positive, at least one label of the augmented pair belongs to
the limiting palette, by the same domination using the sum of the
two coordinates. No two indicators can both be positive:
two full pairs exceed the cap of three, and a nonaugmented full
pair together with any augmented label is absent from the fixed
family. The pure limiting indicators agree with the group code
of the limiting centre: a full pair specifies its group, and the
presence of an augmented label alone still specifies the augmented
group within this particular family. Hence the group indicators
converge in angular L1.

This is exactly the continuity hypothesis used by the separation
argument above. That argument after the continuity step uses
only the three-pair code, disjointness at angular step κ, angular
L1 convergence and palette transfer; it does not use the transition
graph. Thus no point of a fixed exceptional family is an accumulation
point of other points of that family. A discrete subspace of the
plane is countable, by choosing for each point a member of a countable
base that intersects the subspace only at that point. The finite
union over labelled cycles and families remains countable.

In the pair-only case, both labels of each group are forced by
traces, so the code and L1 convergence are obtained even if an
ambient limit was not specified to have the same family. The same
works for `(5,7,18,40)`: the triple mask 7 has pair mask 5
and the extra label is adjacent in the six-cycle to both members
of that pair, so each pair label is individually forced. At any
such limit, positivity of a group indicator again forces both
its labels, and the cap of three makes the limit a pure code.
Every palette at the limit consequently contains exactly one of the
three partition pairs, enough to apply the unchanged separation
argument. This proves the stated local finiteness, including limits
outside the specified families.

Run the exact finite check with
`python3 -B papers/hadwiger-nelson-three-pair-cores/verify_sparse_families.py`.
It checks the classification, not the analytic transfer or separation
arguments.

## Four pair-only types: accumulation requires a rough angular boundary

There is one further zero-Hausdorff-measure class. Fix again a spanning
transition six-cycle. Among centres whose angular palettes take exactly
four types, all pairs, the subclass whose angular palette word has bounded
variation is countable. Here the word at an angle records the six palette
types on its 60-degree orbit; bounded variation of its finitely many
indicator functions is sufficient. More generally, the proof uses
one-sided approximate word limits across a particular type of switch.
Neither the result above for triples nor this result assumes bounded
variation of the spatial colour classes.

### Bipartite type families

Use the graph on palette types whose edges mean disjointness. If this
graph is bipartite, any two types on the same side have a common label.
A fixed bipartition accordingly gives a sign at every angle for centres
with this family. Under a shift by κ the sign reverses. Smooth palette
transport between two nearby centres also reverses the sign, for each
of the two summand-angle maps: same-side palettes could not be disjoint.
Thus the sign equation and maps are precisely those in
the binary-center separation lemma of [158, Section 5]. Its contradiction uses only
these equations and nonsingularity of the angle maps; it does not
require a single label common to every type on one side. Each fixed
bipartite family therefore gives a uniformly separated set of centres.

The four-pair enumeration gives 96 candidate families with no isolated
type. Of these 66 have a hitting pair of labels, and six more have
bipartite disjointness graphs. In each of the other 24, three types
A,B,C partition the six labels into pairs; the extra type D intersects
A and C and is disjoint only from B.

### Two accumulation tests

At a relative accumulation point x of a fixed four-pair family,
two angular masks constrain the orbit words. The first mask lists
the unordered disjoint pairs of types occurring on positive angle
measure at separation 2κ; the second lists all unordered pairs of types
occurring at separation 3κ, allowing the same type twice. The masks
cannot intersect. Indeed, suppose disjoint pairs U,V occur in both.
Use the overlap argument above: the 2κ occurrence transported to
a nearby centre y leaves its angular palette inside the complementary
pair. It must equal that pair, now simply because every palette of y
has two labels. The 3κ occurrence at x then makes a positive product
measure of unit-circle points about those y-samples lie in that same
pair, contradicting independent-angle transfer. This argument does
not require the other palettes of y to have any three-pair code.

For the second test define the angular home list by removing the two
types at opposite angles. The antipodal shift preserves this list.
Along any sequence y_n→x in the fixed family, the palette-type
indicators converge in angular L1 to those at x: both labels of every
pair are forced by avoiding traces, and positivity of the weak-star
limits of two distinct type indicators would put at least three
labels in a limiting palette which has only two. The limits must
therefore be the pure indicators at x. Put d_n=|y_n−x| and pass to a
subsequence with h_n=(y_n−x)/d_n→h of norm one. On any bounded plane
disk, the colour at x+d_n z asymptotically belongs both to the home
list at the direction of z and to that at the direction of z−h.
More precisely the measures of the two failure sets tend to zero.
Use the inverse unit summands at radius d_n r, whose angles are
the polar angle plus or minus arccos(d_n r/2). Angular L1 convergence
and continuity of shifts give convergence of both excluded palette
types in polar-coordinate area on bounded disks, as in the conical
argument above. For the moving centre also use continuity of
translations in plane L1 to replace z−h_n by z−h. Independent-angle
transfer gives the restrictions plane-almost-everywhere before
taking these limits.

It follows that two home lists occurring on positive angular measure
must intersect. Otherwise choose density-one directions for the two
list states, nonparallel to each other and to h. Each list is
antipodally symmetric. Choose the signs of the two directions so the
rays from 0 and h meet with positive radii; this is possible by writing
h in their linear basis. Near their intersection the map taking a
point to its two angular directions is a local diffeomorphism.
The two angular list states thus meet there on positive area, where
the rescaled colours would have to belong to disjoint lists.
This contradicts the vanishing failure measures.

Among the 24 nonbinary, nonbipartite families, the first test leaves
24 possible pairs of global masks per family (enumerate unions of
single-word masks whose words together use every type). The second
test leaves exactly one per family. Its allowed words are the two
alternations of D and B and the six repetitions of a permutation
of A,B,C. Call the centres with these masks residual. Other centres
are isolated relative to their fixed family, by the preceding
accumulation tests.

### Mixed angular jumps exclude residual accumulation

Suppose at a residual centre the angular word has one-sided
approximate limits of different kinds at some angle θ₀: one is
a DB alternation and the other is a repetition of ABC. Let other
residual centres approach it, with displacement length d and
direction converging to a fixed vector. Use polar-angle coordinates
relative to that displacement direction. The two transported
summand angles from slot j are
```
t+jκ ± κ − (2d/√3) sin(t+jκ ± π/6) + O(d²).
```
This is the first-order expansion of the argument of d+exp(i(t+jκ))
plus or minus arccos(|d+exp(i(t+jκ))|/2).
Near θ₀ put t=θ₀+λd, interpreting θ₀ in the current rotated coordinates.
The plus pull from j and the minus pull from j+1 have the same
first-order threshold in λ (after subtracting their respective
original slot offsets). For generic limiting direction, a small
open interval of λ around zero makes exactly three consecutive
edge thresholds pull from the right-hand word. If two opposite
thresholds are zero in the limit, small strictly negative and
strictly positive λ yield nested consecutive blocks of lengths
two and four. In both cases shrink the λ intervals to ensure a
strict margin at every threshold and uniform bounded inverse
derivatives for the angle maps. The approximate word limits then
give the stated left/right pullbacks except on o(d) angle measure:
all transported angles lie in O(d) one-sided intervals and the
maps pull back their exceptional sets with bounded distortion.

The integer check tests the necessary disjointness of a residual
word at the approaching centre from these two pulled palette
types at each slot. All three-slot blocks for mixed limits fail
(the check covers both directions of the mixed jump). In the
tied-zero case at least one of its two nested blocks fails.
On the corresponding interval of length proportional to d this
contradicts palette transport almost everywhere. Hence such a
centre is isolated **relative to the residual class**. This part
does not assert isolation from the nonresidual centres.

A finite-valued function of bounded variation on the angular
circle is, up to a null set, constant on finitely many intervals:
each change between different values costs at least the minimum
positive distance between values. In a residual family both
word kinds occur on positive measure (all four types occur), so
there is a mixed jump. The BV residual subclass is therefore
discrete, hence countable. The nonresidual subclass is already
relatively discrete in the full fixed family; taking the finite
union over labelled families and cycles proves the claim.
Arbitrary measurable residual words without a mixed approximate
jump remain unhandled.

The independent integer check is
`python3 -B papers/hadwiger-nelson-three-pair-cores/verify_four_pair_types.py`.

## Three additional spanning cores with uniform separation

The bipartite-family argument also gives a direct local-finiteness
statement without any bound on the number of palette types. In a weak
six-colouring the centre locus is locally finite for each of these
spanning transition subgraphs, and hence for their finite union over
labelings:

1. the complete bipartite graph K(3,3);
2. a K5 on five labels, with an edge from the sixth label to the K5;
3. the complement of a three-leaf star disjoint from a single edge
   (all six labels used).

These are statements about containing the specified subgraph.
Adding transition edges can only restrict the candidate pair types.
All the listed subgraphs have no isolated label, so the avoiding
traces rule out singleton palettes. The upper bound of three still
holds, and two complementary triple types cannot both occur at a
centre by independent-angle transfer.

For K(3,3), classify a palette by the side containing at least two
of its labels. A pair cannot cross the bipartition, while a triple
has exactly one side with two or more labels. Two palettes with the
same side share a label, because each uses at least two labels of
the same three-element side. Therefore the palette disjointness
graph is bipartite.

For a K5 with a pendant edge, write h for the sixth label.
Every permissible pair contains h. A triple has a disjoint
neighbouring palette, which cannot itself be a triple (it would be
complementary); the neighbouring palette is thus a pair containing h,
so the triple avoids h. The pair types mutually intersect, and the
triple types mutually intersect, giving a bipartition.

For the third graph, denote the star centre by h, its leaves by L,
and the two labels of the disjoint edge by M. The only permissible
pairs are the h--leaf pairs and M. Put h--leaf pairs on side one
and M on side two. Put a triple on side one when it contains h or
equals L, and on side two otherwise. A side-one triple intersects
every h--leaf pair, and a side-two triple must contain some label of
M. Two triples of either side cannot be disjoint, since complementary
triples are forbidden. Again each side consists of mutually
intersecting types.

For each fixed labelled core there are finitely many exact type
families; any of the bipartitions just described may be fixed within
one family, so the two-sign transport proof gives uniform
separation, and the finite union is locally finite. This controls
these spanning cores only, not all graphs containing a cycle.

## Nonspanning cores: local labels and a countable cone subclass

The spanning-core arguments do not control a centre at which some
labels are locally absent. In fact, at any centre x the labels of
positive area in every neighbourhood belong to a single connected
component of its transition graph. To prove this, fix a component
and its complement. For every pair crossing this cut, absence of
the transition edge gives a neighbourhood in which its translated
crossing mass is o(|h|). Intersect these finitely many neighbourhoods
and sum the estimates. The indicator of the union of the labels in
the component has translation difference o(|h|) there in local
L1. Testing difference quotients against compactly supported smooth
functions gives zero distributional gradient. The indicator is thus
constant almost everywhere on a smaller ball. Applying this to every
component shows that precisely one of them is locally active.
Every vertex in a nontrivial component is an endpoint of an edge,
so every such label has positive area in every neighbourhood of x.

Fix an open ball U in which the colouring uses only labels from a
fixed set I, almost everywhere. Consider centres x in U and a
label i in I. Impose the following two conditions:

* The union of the palettes at a direction and its antipode covers
  I minus i on a set of directions of positive angular measure.
* The angular set D(x,i) on which the palette contains i has positive
  measure.

The set of these centres is countable. This applies for instance
to an active three- or four-label centre with two different angular
palettes each containing all but one of its locally active labels.
No regularity of the angular states or continuity in the centre
parameter is assumed.

Here is the proof. First, two palette states whose union contains I
cannot have essential supports close to antipodal. Pick independent
nonparallel directions from those supports, as close as desired to
such an opposite pair. If their sum lies in U after adding x,
independent-angle transfer excludes all of I there. The sum map is
locally invertible, so positive angular product measure would give
positive spatial measure in U, a contradiction. In particular the
home list after removing both antipodal palettes from I is exactly
the singleton i almost everywhere on the angle set in the first
condition.

Stratify the proposed centres by a positive lower bound 1/m on
the measure of D(x,i); show relative isolation in each stratum.
If y_n in this stratum tends to a fixed x in the stratum, put
d_n=|y_n−x| and pass to a subsequence with (y_n−x)/d_n converging
to a unit vector H. The indicators of D(y_n,i) have a weak-star
limit f with positive integral. On the rescaled bounded plane
patches, the colours at x+d_n z equal i on the singleton home
directions about x, except on a set of measure tending to zero.
Indeed the two inverse summand angles are the polar angle plus
or minus arccos(d_n|z|/2). The fixed angular palette indicators
are continuous in L1 under rotations, so as d_n tends to zero
the exact exclusions converge in measure to those from the two
antipodal palettes. All points on the bounded patches lie in U
for large n, and the transverse sum map gives the exact
restrictions off a plane null set.

On the other hand, if one inverse summand direction about y_n
lies in D(y_n,i), independent-angle transfer forbids colour i at
that rescaled spatial point. Choose an angular density direction
of the singleton home sector of x, and a density direction of
a positive superlevel set of f rotated by 90 degrees. They can
be chosen nonparallel to each other and to H. The home sector
is antipodally symmetric; both signs of the second direction
can be used, by taking the appropriate inverse summand branch.
Choose signs so that the rays from 0 and H in the two selected
directions intersect at positive radii. Around this intersection,
use as local coordinates the polar direction about x and the chosen
inverse summand angle about y_n. The angle-pair map converges in
C1 on a sufficiently small patch to a local diffeomorphism:
the limiting polar rays are not parallel and neither radius
vanishes. Choose a fixed small product of angular intervals
contained in the images for all large n. The Jacobians of the
inverse maps are bounded below on this product. The first
interval has positive measure of singleton home directions;
the second has integrals of the D(y_n,i) indicators bounded
away from zero by weak-star convergence. Thus on a uniformly
positive area of this patch both the home requirement and the
forbidden-colour condition apply, apart from the vanishing
home approximation error and the spatial null sets for transfer.
This contradiction proves relative isolation. Each stratum is
a discrete subspace of the plane, hence countable. Countably
many rational active-only balls suffice to cover all centres
at which a locally active set is specified.

### A pentagonal nonspanning core with a small exceptional palette

Suppose the transition graph at a centre is a five-cycle on active
labels I, and the sixth label X is isolated. The disjointness graph
of nonedge pairs of I is another five-cycle. Consider the following
class of centres:

* Every palette not containing X is one of the nonedge pairs of I.
  Call such a palette ordinary.
* A palette containing X is a singleton, a pair, or X together with
  the endpoints of an active transition edge.
* Every label of I occurs in ordinary palettes on positive angular
  measure.

At a relative accumulation point x in this class, let S be the
angular set of palettes containing X, and W the subset where such a
palette has at most two labels. Then
`2π/3 ≤ |S| ≤ π` and `π − |S| ≤ |W|`. In particular the subclass
with `|S| < 2π/3` is relatively discrete within the displayed class.
This is only a restriction on one nonspanning core.

**Passage to the limit.** The active-label argument above gives a
fixed ball around x where only labels I occur almost everywhere.
Along a sequence of class members approaching x, the ordinary-pair
indicators and the single coarse indicator of S converge in angular
L1 to their values at x. To see this, choose avoiding traces for
each of the five active edges. Each label of an ordinary pair is
forced by a trace avoiding the other label; X is forced in a pair
by a trace avoiding the other label, and in a triple by the trace
for the edge of its two active labels. In the weak-star limit,
positive ordinary-pair mass therefore puts both labels in the
maximal palette at x, and positive coarse S mass puts X there.
Distinct ordinary states cannot overlap: their union is either
too large or an excluded ordinary triple. Nor can an ordinary
state overlap with S, since an X-triple cannot contain an active
nonedge. The masses sum to one, hence give the pure partition at
x. No continuity of the individual X-palette indicators is needed.

For an antipodal pair of ordinary states define its home list to
be their union's complement in I. Two such lists with positive
angular measure must intersect: apply the two-centre home-list
argument in “Two accumulation tests,” with the just-proved ordinary
state convergence. Its two polar wedges lie inside the fixed
active-only ball after scaling. The transfer estimates concern only
angles with two ordinary states, not the other home lists.

In fact every positive-measure ordinary/ordinary home list has at
least two members. Otherwise its sole label i occurs in ordinary
palettes at x by assumption, and by L1 convergence its occurrence
is bounded below at the approaching centres. The moving-centre
singleton argument of the preceding subsection gives a contradiction.
An empty list is impossible, since two pairs do not cover I.
Thus opposite ordinary states cannot be disjoint.

**Orbit count.** Write κ=π/3 and consider a typical six-position
orbit. Two consecutive positions are disjoint, hence there are at
most three positions of S. If there are none, the orbit is a
six-step closed walk on the ordinary-pair disjointness five-cycle.
The six signed steps sum to zero (an even multiple of five of
absolute value at most six), so some sliding block of three steps
has mixed signs. Its endpoints are adjacent on the five-cycle:
opposite ordinary states would then be disjoint.

If there is exactly one S position, the remaining five states
give a four-step chain of ordinary pairs. The two opposite
ordinary/ordinary comparisons are its overlapping three-step
subchains. Their signed steps must be constant in each subchain,
for otherwise their endpoints are disjoint; hence all four
steps have the same sign. Up to dihedral symmetry the chain is
01,23,40,12,34 (pairs written without braces). Its opposite
home lists are 34 and 01, contradicting their required intersection.

Finally, an allowed X-triple has only one ordinary state disjoint
from it. Indeed its two active labels are a diagonal of the
ordinary-pair pentagon, and deleting them leaves exactly one
pentagon edge. If there are two S positions at distance two and
both are triples, number them 0 and 2. Positions 1, 3 and 5 are
then the same ordinary pair, so positions 1 and 4 are disjoint
ordinary antipodes because 3 and 4 are adjacent. If the S positions
are opposite, even one X-triple at position 0 makes positions 1
and 5 equal, so positions 1 and 4 are again disjoint ordinary
antipodes. Thus if the orbit has only two S positions, at least
one must belong to W. Almost every orbit therefore has two or
three S positions and satisfies `3 − n_S ≤ n_W`. Integrating
on a fundamental κ-arc proves both bounds. The case of positive
weak X-angle mass and the extraction of this transition core
from a general weak six-colouring are not resolved here.

### A purely local obstruction for nonspanning triangles

The above result does not treat a triangle of locally active
labels whose angular palettes are wholly outside those labels.
That case cannot be ruled out by merely using a small disk and
its immediate unit shell. There is a pointwise proper six-colouring
on the disconnected open domain consisting of the disk |z|<.01
and the annulus .98<|z|<1.02, with an uncountable set of triangle
transition centres in the disk. The circle palettes at those
centres use only the three annular colours.

For the disk, take a scaled middle-third Cantor set in the horizontal
coordinate. On the vertical strip of each complementary gap assign
the four consecutive sub-strips colours 0,1,2,0, all of positive
width, with arbitrary values on the residual vertical lines. For
any point over the Cantor set in the open disk, every small ball
contains a positive-height rectangle through all four sub-strips
of some gap. For small horizontal h each consecutive interface
has crossing area at least a positive constant times |h| in that
ball. Therefore the local transition graph contains all three
triangle edges at every such point. No pair inside the disk
has unit distance.

In the annulus use the other three labels on nine consecutive
half-open sectors of width 40 degrees, repeating the three
labels. Two points in one sector have squared distance at most
.04²+4(1.02)² sin²(20 degrees)<1. In different sectors of the
same label their angular separation is at least 80 degrees,
giving distance at least 2(.98) sin(40 degrees)>1. Across the
two open regions the labels are disjoint. Every circle sampling
with centre tending to a point of the disk and radius tending
to one lies entirely in the annulus once sufficiently close.
Thus no active disk label enters its angular palette. The
example is not a six-colouring of the full plane: it identifies
the need for a further spatial input in controlling these
nonspanning centres.

## Countability suffices for common-exclusion extraction

Let a weak measurable proper colouring use any fixed finite number
k of labels, with the transition graphs of [158]. Assume its whole
cyclic-centre locus (centres where the transition graph has any cycle)
is countable. Then the common-exclusion-cycle conclusion of
[158, Section 7] holds, with a simple label cycle of length at most k.
In particular, in this step of a six-colour argument one need not prove
local finiteness of the whole locus. The countability of the *whole*
locus, not merely of the classes considered in the preceding sections,
is a hypothesis here.

### Fixed nested covers and graph maps

The cyclic locus S is closed, since it is a finite union of
intersections of the closed transition-edge loci. Work in a
side-ten square Q and a slightly larger compact square Q' with
boundaries avoiding S; countability lets us choose the four
coordinate values of each boundary outside the corresponding
coordinate projections. Write S' for the compact countable set
S intersect Q'. It has zero one-dimensional Hausdorff measure.

Construct a tree of fixed finite disk covers of S', one cover at each
level. Within each level the disks have disjoint closures, their
interiors cover S', and each disk meets S'. The sum of radii at level
m is less than 2^(-m) (after increasing the initial index if needed).
Every child closure lies in its parent interior. First separate the
points in Q from those outside Q so every disk closure is either
contained in the interior of Q or disjoint from Q. To make each
level, cover each compact portion of S' in a parent disk by finitely
many disks of arbitrarily small total radii. This follows by covering
the countably many points with summable radii and taking a finite
subcover. Merge intersecting closed disks by enclosing them in a
strictly larger open disk of radius at most their summed radii
plus a prescribed summable error, as in [158]. The final merged
disk still meets the relevant compact portion. By choosing the total
small compared with the distance of that portion from the parent
boundary, every final closure remains within the parent. Empty
portions require no disks. This construction can make the first
level likewise avoid the boundaries of Q and Q'.

For level n take these fixed disks as the original core disks in
[158]'s graph-map construction. On the compact complement of their
interiors in Q' the transition graphs are forests. Cover by finitely
many forest neighbourhoods and remove the missing-edge violation
disks. For fixed n their total radii tend to zero with the averaging
radius, by the missing-edge estimate. Choose the averaging radius
ε_n sufficiently small, tending to zero, and merge disks as in
[158]. It can be chosen so that the final core disks are in
one-to-one correspondence with the original level-n disks and,
for n>1, each lies strictly inside the corresponding level-(n−1)
parent disk. For the former assertion use the minimum positive
gap between distinct original closures; for the latter use the
minimum gap to parent boundaries. To see the required size control
in merging, an enclosing disk of radius at most R+r for two
intersecting disks of radii R,r extends beyond the larger original
disk by at most 2r (choose the standard enclosure with centre on
the line of centres). While adding noncore disks to a core, the
sum of these outward extensions is bounded by twice the summed
original noncore radii plus twice the total enlargement errors.
No two different cores can therefore merge if these quantities
are small compared to the minimum gap. Choose the errors before
performing the finite merges.

All final noncore disks that meet Q have their closures in forest
neighbourhoods, by the Lebesgue-number argument in [158], and their
boundary maps extend through the corresponding trees. We thus
obtain continuous graph maps g_n on Q minus the interiors of the
final core disks. They agree with the thresholded disk-average map
outside the final disks. The final disk family has summed radii
tending to zero. In particular g_n is defined on every fixed
level's disk boundaries in Q for all sufficiently large n, and the
core disks at level n lie in the interiors of the fixed disks of
any earlier level.

### Stabilized nontrivial loops

There are countably many fixed disks contained in Q. Pass to a
diagonal subsequence so the null/non-null status of the g_n loop
on each of their boundaries is eventually constant. Call a disk
charged when the eventual loop is non-null. A charged disk has a
charged child: for sufficiently large n, the region between its
boundary and its child boundaries has a continuous graph map
(and no remaining core holes), so if all child loops were null
one could fill them to make the parent loop null.

There is at least one charged disk in Q. Otherwise at each fixed
level m all its disk loops in Q are null for all sufficiently
large indices on the subsequence. Take a further sequence of
indices n(m)>m with this property. Fill each level-m disk
continuously into the graph using its null boundary loop. The
resulting graph maps on Q agree with the thresholded averages
outside a disk cover of summed radii tending to zero (the
level-m disks and the original modification disks of g_n(m)).
If disjoint closures are needed in the mesh proof, merge these
two disk families after the maps have been defined: no map is
changed, and the merged boundaries are outside all old disk
interiors. The summed radii still tend to zero. [158]'s component
cover argument then gives an open cover of Q of multiplicity at
most two and mesh at most two, a contradiction.

Let C be the intersection, over m, of the closures of the unions
of all charged disks of levels at least m. A charged disk has an
infinite descendant chain of charged disks, giving a point of C
inside it. Consequently C is nonempty, compact, and contained
in S intersect Q. For containment use the shrinking diameters
and the fact each disk meets S'. As a nonempty countable compact
metric space, C has an isolated point x: if every singleton had
empty interior, Baire's theorem would preclude the countable
union of those nowhere dense singletons.

Take a fixed disk about x in the tree small enough to contain no
other point of C. This disk contains some charged descendant:
by definition of C there are charged disks at arbitrary levels
arbitrarily close to x, and their diameters tend to zero.
Any charged descendant inside this isolating disk contains x
because it meets C. Thus choose a charged disk V containing x
such that at every finer level there is exactly one charged
descendant of V, namely the one containing x.

### Return to a single shrinking annular core

At each level m beyond V choose an index n(m)>m on the
stabilized subsequence such that all level-m boundary statuses
inside V agree with their eventual statuses. Fill all the
noncharged descendant disks at level m by continuous graph maps
preserving boundary values. On V only the charged disk B_m
containing x remains as a hole. These fills may cross original
noncore modification disks, which is harmless: the map still
agrees with the thresholded averages off the union of both disk
families, and their summed radii tend to zero. There are no
unfilled original core holes outside B_m within V, by the
nesting and the choice n(m)>m.

Fix a small round closed disk about x in V. For large m, B_m lies
strictly inside it, and the resulting map on their closed annulus
has a non-null inner boundary loop. Apply the reduced-word and
connected-midpoint lemmas of [158]. A simple label cycle occurring
in this reduced loop can be chosen along a subsequence, since the
label set is finite. For each of its edges the connected
midpoint preimage crosses from the shrinking inner circle to
the fixed outer circle. Pass to simultaneous Hausdorff limits
as in [158]; the resulting continua contain x and meet the
outer circle. The strict two-distance inequalities defining a
straddling region give a crossing of unit distance on the
approximating continuum. The only places where the modified
graph map may disagree with the thresholded averages are the
disks of summed radii tending to zero, whose unit-distance
neighbourhoods have area at most four pi times the summed radii.
The disk-average argument of [158] therefore gives exclusion of
both endpoint essential supports from the open straddling region.
This is precisely the common-exclusion conclusion, with no
local-finiteness hypothesis on the countable cyclic locus.

### A perfect charged support is possible in a local BV model

The small-disc extraction above uses countability to isolate a
charged point. One-dimensional Hausdorff nullity alone does not give
this isolation by a local argument. The following variant of the
partial colouring has a perfect Hausdorff-one-null charged support
and even locally finite perimeter for each colour. It does not
rule out a different extraction from the same support, and it is
not a full-plane colouring.

Take a closed disk strictly inside the radius-.01 disk, and put
two smaller disjoint closed disks in its interior, each with radius
ratio λ, where 0<λ<1/3 (use λ=1/10, for example). Repeat using the
same scaled configuration inside every child. The limiting Cantor
set C is perfect and has zero one-dimensional Hausdorff measure
because the summed radii at level m are r₀(2λ)^m.

The region between a parent and its two children is a pair of pants.
On the reference pair of pants fix a smooth circle-valued map with
degrees 1 on the parent and 2, −1 on the children, taking all
boundary circles counterclockwise in the plane. Such a map is
explicitly obtained from the product of the normalized directions
from the child centres, raised to the powers 2 and −1. Its degrees
are the desired ones. In a collar of each boundary, adjust it by a
smooth angle of degree zero so that it equals exp(ikθ) in a thinner
collar, with θ the angular coordinate about that circle and k its
degree. For this adjustment, divide by the desired collar map;
the ratio has degree zero and a smooth real angle on the collar.
Multiply that angle by a cutoff that is one on the thinner collar
and zero near the other edge. The three collars can be chosen
disjoint.

Start with degree 1 at the initial disk. In a parent of degree n
place the scaled reference map raised to the nth power. The children
now have degrees 2n and −n, so the maps glue smoothly across their
boundary collars. Outside the initial disk inside the small domain
use the radial degree-one map, consistent at that boundary.
This yields a smooth map F on the small disk minus C. At level m
the sum of the absolute degrees is exactly 3^m. Scaling the
reference gradient integral in two dimensions gives a total L1
gradient bound by a constant times
```
r0 * sum_{m >= 0} (3 lambda)^m .
```
Extending by arbitrary values on C gives a W(1,1) map on the disk.
For example, integrate by parts off the level-m closed disks:
the sum of their boundary lengths tends to zero, the map is
bounded, and the derivatives off C are integrable. This identifies
its distributional derivatives with those off C.

Choose three regular level values of F in cyclic order, each with
finite total level length. For regularity use Sard's theorem on the
countably many smooth pieces (on the circle collars every level
crossing is transverse), and for the lengths use the coarea formula
and the L1 gradient bound. Colour by the three arcs they cut on
the target circle. The colour classes have finite perimeter in the
small disk: their boundary lengths away from C are finite, and
integrating by parts off the level disks incurs only the vanishing
sum of boundary lengths of those disks. A point off C has a
neighbourhood with at most two colours. Every neighbourhood of a
point of C contains a sufficiently small descendant boundary collar;
in that collar the degree is nonzero, and its smooth interfaces
give all three pair transitions with positive linear crossing
rates in a suitable translation direction for each transition.
Thus the cyclic transition locus in the disk is exactly C.

On each *fixed* descendant boundary circle, the thresholded
disk-average map gives a loop in the three-label graph for all
sufficiently small averaging radii. Between the finitely many
crossings of the chosen levels only its one label occurs locally.
Close to each crossing only the two adjacent labels occur, and
the loop connects their vertices through their edge. Its
cyclic degree is therefore the nonzero prescribed degree of
that disk, regardless of any backtracking in the single-edge
pieces. In particular every node disk is eventually charged in
the preceding stabilization procedure, so its charged support
is the entire perfect C and has no isolated point.

Attach the same thin annulus of the other three colours as in
the preceding local obstruction. The disconnected domain is
pointwise properly six-coloured for exactly the same distance
reason. This preserves the charged-support construction in the
small disk, and shows that local finite perimeter and nullity
of the cyclic locus cannot by themselves supply the isolated
charged point used in the countable proof.

For context, the general theory of circle-valued Sobolev singularities is classical. In particular, Alberti--Baldo--Orlandi, [*Functions with prescribed singularities*, Corollary 3.10](https://ems.press/content/serial-article-files/31509), gives an integral zero-dimensional current when the planar distributional Jacobian has locally finite mass. That extra assumption is not supplied by the colour perimeters here: the absolute windings on the disjoint level-m disks sum to 3^m. The role of the construction is its realization in the actual thresholded disk-average loops of a partial proper colouring, rather than novelty of low-regularity circle-map singularities.

### One marked edge can be extracted without an isolated point

Suppose instead that the cyclic locus in the working square is
compact with zero one-dimensional Hausdorff measure, possibly
uncountable. The nested-cover and forest-filling construction above
still gives the graph maps on complements of small core disks.
For any fixed disk V whose boundary avoids the cyclic locus,
the reduced length of its boundary loop in these graph maps is
bounded, even as the smoothing scale tends to zero. Cover its
boundary by finitely many short arcs in fixed forest neighbourhoods.
Pick the subdivision points in overlaps outside the small
modification disks; their total intersection length with the circle
tends to zero, so this is possible for each fine scale. A noncore
disk meeting one of these short arcs lies entirely in the associated
forest neighbourhood at sufficiently fine scale. Its boundary is
mapped into the forest and can be filled in that forest. Replacing
its actual filling by this one gives a homotopy relative to its
boundary, since a graph has trivial second homotopy group. On the
short circle arc these replacements give a homotopy relative to
the subdivision endpoints into a single fixed forest. The arc thus
reduces to a simple path of bounded length. This bounds the reduced
length for the entire circle. A diagonal subsequence can therefore
stabilize the actual cyclic word on each fixed boundary, not only
the null/non-null indicator.

Assume an oriented label edge e has nonzero integer coefficient
in the homology class of the boundary of such a V along a
subsequence. This assumption is stronger than a non-null loop.
Then there is a common-exclusion continuum for the endpoint labels
of e, containing a point of the cyclic locus inside V and
meeting the boundary of V. No isolated cyclic point is needed
for this one-edge conclusion.

For a fixed fine scale consider the graph map on V with its
finitely many core holes, and the closed preimage Z of the
midpoint of e. If none of its connected components meets both the
outer boundary and some inner boundary, compact separation
([158]'s annular midpoint proof, now taking the union of all inner
contact sets) partitions Z into disjoint compacts for the inner
and outer contacts. Thicken the inner disks and the inner-contact
part by a finite union of grid squares whose closure stays inside
V and avoids the outer-contact part. The resulting polygonal
boundary avoids Z altogether. In the region between this polygonal
boundary and the boundary of V the graph map is defined. The
edge coefficient of the outer loop is the sum of the coefficients
of the polygonal boundary loops, by the integer homology
identity of this planar cobordism; each is zero because its image
avoids the midpoint. This contradicts the nonzero coefficient.
Thus a connected midpoint component meets the outer boundary and
some inner hole. Take a Hausdorff subsequential limit: the holes
have radii tending to zero and approach the cyclic locus.
The usual modification-annulus estimate gives the two essential
support exclusions for this continuum.

The argument neither detects a null-homologous non-null loop
nor guarantees that two different marked edges go to the same
inner hole or the same limiting centre.

Existence of a fixed disk with a non-null boundary still follows under
the zero-measure assumption: the construction through the Baire step
uses only zero one-dimensional measure. Countability entered there
only in isolating one point of the charged support.

The homology assumption can be removed if different destinations
are allowed. On each fine-scale punctured V, call an edge crossing
if one connected component of its midpoint preimage meets both
the outer boundary and some inner boundary. Apply the same compact
separation to the union of midpoint preimages of all
*noncrossing* edges. The marker sets of distinct edges are disjoint
compacts, so a connected component of their finite union belongs
to one marker and cannot cross. As above, a finite polygonal
neighbourhood of all core disks and the inner-contact part has
boundary avoiding every noncrossing marker. The outer loop is a
product of conjugates of these polygonal boundary loops, computed
in the region where the graph map is defined. One can use a
regular polygonal neighbourhood, or round any grid corner
contacts inside the open separation margin, so that its boundaries
are finitely many Jordan curves.

If the subgraph of crossing edges were a forest, deleting the
noncrossing markers from the full graph would leave a space
deformation retracting onto that forest (contract the open
half-edges ending at deleted midpoints). Each polygonal loop
would be null, and thus the outer loop would be null. Therefore
a non-null outer loop has a simple cycle of crossing edges.
Pass to a subsequence with the same cycle and extract simultaneously
a common-exclusion continuum for each of its edges exactly as
above. Each continuum reaches the fixed boundary of V and
contains some point of the compact cyclic locus. **These points
need not be the same.** This conclusion handles commutator
loops as well.

Each continuum for an edge ij also lies in the intersection
H_i and H_j of the two essential supports. To see this at a point
p of the limiting continuum, choose any small radius with some
other continuum point farther away. At fine scales, connectedness
of the approximating midpoint component gives crossings through
a radial interval about p of positive length. All the modified
disks together cover radial intervals of total length at most
their summed diameters, which tends to zero. Some nearby crossing
is therefore outside them, and the genuine thresholded averages
there give both i and j disk masses greater than the threshold.
Let the radius tend to zero and use support detection. In
particular, if the entire fixed V lies in a neighbourhood
using only a prescribed set of labels, the extracted cycle
uses only those labels. This support property does not identify
a common cyclic point for the cycle.

### Direct marker tracking can separate the three destinations

A variant of the local Cantor model above shows why one cannot
simply apply the one-edge construction three times at a charged
three-colour boundary. Embed the ordinary cube graph on the
sphere, colour its edges by the three differing coordinates, and
remove a small disk at each vertex. Regard one removed disk as
the exterior and the other seven as child disks of a planar parent.
The three edge classes are matchings, with the three exterior
arcs going to different children.

On the remaining punctured parent construct a circle-valued
map with the three vertex-disjoint marked levels following exactly
these truncated cube edges. Here is a direct description.
Take three markers on the target circle. Each cube face has edges
alternating between two coordinate labels. Map its interior into
the open target arc between those two markers that avoids the
third. Across a narrow strip about a coordinate-k edge, interpolate
transversely through marker k between the two adjacent open arcs.
The strips have disjoint interiors and each marker preimage in a
strip is one arc joining its two endpoint boundaries. Extend over
the remaining face interiors by interpolating within their
open target intervals. At each vertex collar the three strips
are met in the cyclic order of the incident coordinate edges,
so the boundary map has degree +1 or −1 and each marker
occurs once. The two cube parity classes have opposite rotations.
Equivalently, with even vertices ordered cyclically as (0,1,2)
and odd vertices in reverse order, following successive darts
gives exactly the six quadrangular faces of the standard cube.
Consequently four children have the same degree as the parent
and three the opposite degree, consistent with additivity.
The collar crossings can be placed at the three canonical
angles by a smooth change of boundary parameter and interpolation
in the collars, so scaled copies glue along them. Reversing the
circle map gives the template for the opposite sign.

Iterate the template in every child, using ratios bounded above
by λ<1/7. Round the three target arcs to the three disk colours,
and attach the same independently three-coloured thin annulus.
As before this is a pointwise proper partial six-colouring, its
cyclic set is a perfect set of zero one-dimensional Hausdorff
measure, and each fixed boundary's averaged loop has nonzero
eventual degree. The same scaled-template coarea estimate gives
finite colour perimeter (there are seven children of absolute
degree one per parent). The marker arcs themselves give regular
threshold interfaces on every fixed punctured parent.

On any fixed punctured parent, the midpoint preimages of the
thresholded averages are confined, for all sufficiently small
averaging radii, to arbitrarily small neighbourhoods of the
corresponding fixed marker arcs. Off these arcs there is locally
no interface for that pair of colours. The same confinement
holds for subsequential limits of midpoint components after
the forest fills, since any modification disk meeting such a
compact piece has diameter tending to zero. Distinct arcs of a
matching remain separated there. In a limiting connectivity
test one may even declare every child closed disk available to
the marked inverse image. The component that meets the outer
boundary can then enter only its designated child, since that
child has only the one incidence of this edge class. The
designated children are distinct for the three markers.

Indeed, if limiting midpoint continua for the three markers
reached positive distance from a common point of the Cantor
set, choose a sufficiently small fixed node containing that
point. For each continuum the component inside the node
containing the point must meet the node boundary, by the
boundary-bumping property of continua. It must therefore
enter the child designated for its marker. No point belongs
to all three of these disjoint children. This barrier concerns
the direct use of marker components from the graph maps.
The open straddling exclusions can hold for other continua
without those midpoint constraints; this does not disprove
common-exclusion extraction by a different method, and does
not give a six-colouring of the full plane.

### Pair-interface density and finite length in the BV case

There is a direct interpretation of the transition graph when every
colour has locally finite perimeter. Let J(i,j) be the reduced
interface between labels i and j, and let μ(i,j) be its length
measure. The standard structure theorem for a finite Caccioppoli
partition makes the measures for distinct unordered pairs mutually
singular (see [Ambrosio and Braides, *Functionals defined on
partitions*, Part II](https://cvgmt.sns.it/media/doc/paper/1820/AmbrosioBraidesII.pdf)).
The edge-presence locus for ij is precisely the closed support of
μ(i,j). Locally, on a ball B whose boundary has zero perimeter
measure, the pair-transition mass divided by t in direction v,
with |v|=1 and t→0 positive, tends to
```
integral over J(i,j) intersect B of |v · nu(i,j)| dH^1 .
```
Indeed the pointwise transition indicator for that pair is half
the sum of the absolute differences of the two colour indicators
minus the absolute difference of their union indicator. Apply
the directional BV translation limit to these three terms; at
an i,j interface the first two contribute and the last does not.
The translation limit on B follows from convergence of the signed
difference quotients and the upper bound by directional variation
on the t-neighbourhood of B. The result is uniform over the unit
directions by local continuity of BV translations in direction:
changing v to w changes the normalized transition mass by at
most a local perimeter constant times |v−w|. This also verifies
the implication from zero interface measure to a missing edge
despite the unrestricted direction in its definition.

It follows that the centres carrying two different edge measures
of positive upper one-density form a Hausdorff-one-null set.
For each measure μ, the five-radius covering lemma gives
absolute continuity of Hausdorff one-measure with respect to μ
on the set where limsup μ(B(x,r))/r>0: stratify a positive lower
bound for the limsup, choose covering radii arbitrarily small in
an open set of arbitrarily small μ-measure, and sum the radii
using the lower bound. Now use the mutual singularity of the two
interface measures. The transition definition alone, which only
asserts positive interface mass in every neighbourhood, does
not give this density hypothesis.

For any limiting midpoint continuum K(i,j) obtained in the
extraction above, positive lower one-density of its own interface
measure does hold at every point of the continuum. Assume the BV
hypothesis on an open neighbourhood of the closure of the
extraction region. For a fixed small ball near p in K(i,j),
the disk-average overlap estimate improves to
```
limsup as epsilon -> 0 of
    (1/epsilon) integral over B' of p_i^epsilon * p_j^epsilon
    <= 2 mu(i,j)(B)
```
where the closure of B' is inside the perimeter-boundary-null
ball B. Expand the product using two independent disk
translations as in [158]; their difference has norm at most
2 epsilon. Apply the uniform directional transition bound just
proved on B. In the grid-square argument of [158], squares
meeting the simultaneous exceedance set then have summed
diameters at most C(alpha) times μ(i,j)(B) in the limit:
on each such square the product is at least alpha squared
over four, and the square side is a fixed multiple of epsilon.

For r small enough compared with the diameter of K(i,j), the
connected approximating midpoint component crosses every radial
value in [r/4,r/2] about p. Choose B with radius between r/2 and
r and boundary of zero perimeter, and choose B' smaller but still
containing these crossings. The modification disks delete radial
values of total length tending to zero. The remaining radial
values are covered by the simultaneous-exceedance squares,
whose summed diameters are bounded as above. Consequently
μ(i,j)(B(p,r)) is bounded below by a positive constant times r,
uniformly for all sufficiently small r. By the same covering
argument, Hausdorff one-measure on K(i,j) is bounded by a
constant times the interface measure. The continuum has finite
length and lies in the reduced interface up to a length-null set,
so it is rectifiable; two extracted continua for distinct
pairs meet in a Hausdorff-one-null set. This does not imply
the whole cyclic locus has zero length or that the different
continua meet at a common point.

### Local BV can have a cyclic locus of positive area

For another limitation, in the small disk of the partial-colouring
example choose a compact nowhere-dense set E of positive planar
area, for example a suitably scaled product of two fat Cantor
sets. Place pairwise disjoint closed disks away from E, with
summable radii, so that every neighbourhood of every point of E
contains one of the disks. This can be done by visiting rational
balls meeting E: at each step there is room arbitrarily close
to E outside the finitely many previous disks, which have
positive distance from the chosen point of E. Use a three-sector
partition in each inserted disk and the first of the three
colours elsewhere in the small disk. The sum of all perimeters
is finite by summability of the radii. Each point of E sees a
positive length of all three pair interfaces in every
neighbourhood, so its transition graph has a triangle. As before,
attaching the thin unit annulus in the other three colours
gives a pointwise proper partial six-colouring. This time even
the Hausdorff-one-null premise for the entire cyclic locus
fails locally; it is not a statement about a globally proper
six-colouring.

## Generic mirrored finite-shell supports are bipartite

A limitation on radial certificates against saturated triple palettes
is that for almost every choice of m parameters x_j in (0,4), the
unit-distance graph on the concentric circles with squared radii
x_j and 4−x_j is bipartite. In particular every finite weighted graph
on this support has an independent set of at least half its weight.
A certificate demanding a higher chromatic number on a finite
collection of mirror radii must use an exact resonance.

Discard repeated radii and tangent chord cases, which form null sets.
Within an open region of parameter space with fixed active angle types,
an edge stays on a circle and changes angle by ±α, or crosses between
two circles and changes angle by ±β. For squared radius X,
α=acos(1−1/(2X)); for distinct squared radii X,Y, write
Δ(X,Y)=4XY−(X+Y−1)^2 and
β=acos((X+Y−1)/(2√(XY))). Each angle type is included only when
the corresponding unit edges exist.

The active angles are generically integer-independent modulo 2π.
Differentiate in a fixed generic parameter direction. The resulting
derivatives are a/√P with a a nonzero rational function. For α the
radicands are 4x_j−1 and 15−4x_j, by
dα/dX=−1/(X√(4X−1)). For a same-parameter mirror pair the radicand
is 4x_j(4−x_j)−9, with derivative
3(2−x_j)/(x_j(4−x_j)√(4x_j(4−x_j)−9)).
For distinct parameter pairs the radicands are the four affine
reflections of Δ(x_i,x_j), by replacing either variable by four
minus that variable. The partial in X before reflection is
−(X−Y+1)/(2X√Δ). A generic differentiation direction makes all the
finitely many numerator functions nonzero.

The radicands have independent squareclasses over the complex
rational function field in the x_j: for each radicand there is
an odd irreducible factor unused by any other radicand. The
cross-parameter quadratic is irreducible (as a quadratic in Y its
discriminant is 16X, which is not square), and affine reflections
preserve irreducibility. The four reflections on a parameter
pair are non-associated, as is seen from their linear terms
and their equal squared terms. Different parameter pairs use
different variables. The two simple linear factors of the
same-parameter mirror quadratic are distinct from both
within-circle linear factors. Thus in the multiquadratic field
one can flip the sign of any one radical while fixing all others.
In an identity among angle derivatives this isolates its
nonzero coefficient, so there is no nontrivial integer identity.
Any particular integer relation modulo 2π is therefore a
nonidentically-zero real analytic equation and holds on a
null set. Take the countable union over relations.

For parameters outside that union, an odd closed walk would give
a signed sum of the edge angles in 2πZ with every coefficient
zero. It would then use every angle type an even number of times,
a contradiction. This does not assert a measurable bipartition
or exclude resonant supports or continuous radial mixtures with
dependencies between radii.

### A single balanced radius pair never yields the required weight bound

The exceptional parameters can also be excluded **for one pair only**.
Let r²+s²=4. At least one of the two individual circle graphs is
bipartite. Hence, for a finite weighted graph supported on the
two circles, there is an independent set of at least half of the
total vertex weight *on that bipartite circle*. In particular if
the total shell weights are equal, as required for a balanced
two-shell certificate, this is at least one quarter of the total
weight. Without that balancing condition the quarter bound does
not follow from this argument. If the two shells coincide there
is just one bipartite circle and one can combine their weights.

A radius less than one half has no internal unit edges. On any
other circle the unit graph is a disjoint union of rotation
orbits for the unit chord angle. It is nonbipartite only if the
rotation is a root of unity of odd order. Suppose both circles
are nonbipartite and let their nontrivial odd-order rotations be
ζ and η. The two squared radii are
`r²=(2−ζ−ζ⁻¹)⁻¹` and `s²=(2−η−η⁻¹)⁻¹`.
Reduce at any prime above 2 in the cyclotomic compositum.
Distinct odd-order roots of unity remain distinct under such
reduction: if their ratio was an odd-order root congruent to 1,
the linear term of its odd-power binomial expansion would have
strictly lower positive valuation than every higher term.
In particular both denominators are units, since in the residue
field of characteristic 2, z+z⁻¹=0 forces z=1.

Now r²+s²=4 implies that the two inverse denominators have equal
reductions, and thus that ζ+ζ⁻¹ and η+η⁻¹ have equal reductions.
The residues of η and η⁻¹ must be the same two roots of the
quadratic as the residues of ζ and ζ⁻¹. Injectivity on the
odd-order roots implies η=ζ or η=ζ⁻¹. It follows that r²=s²=2.
But at squared radius 2 the value ζ+ζ⁻¹ would be 3/2, a rational
noninteger and hence not an algebraic integer, contrary to being
a sum of roots of unity. This proves the single-pair obstruction,
including all angle resonances. Multiple radius pairs with
edges between their bipartite shells are not covered.

### Many balanced pairs with even rational squared radii

There is also a multipair exclusion, without any genericity
assumption, when every squared radius is rational with positive
2-adic valuation (its reduced numerator is even; zero is
allowed). Suppose that each product pair X,4−X has equal
total vertex weight on its two shells. Then every finite graph
on these shells has an independent set of at least one quarter
of the total weight.

Use algebraic coordinates, which can be imposed by real-closed-field
transfer preserving the listed unit edges and rational squared
radii. Fix an extension of the valuation with v(2)=1 to the
resulting complex coordinate field. For an edge from a point z
of squared radius X>0 to w of squared radius Y>0, set t=w/z.
The unit-edge equation becomes
`X t² − (X+Y−1)t + Y = 0`.
For v(X),v(Y)>0 the middle coefficient is a unit. Its Newton
polygon has two slopes giving
`v(w)−v(z) in {v(Y), −v(X)}`.
Equivalently the two possibilities follow by cancellation of the
terms of minimum valuation in this quadratic.

Retain both circles of each mirror pair of valuation one. Any
other mirror pair has a member of valuation exactly two: if
one member has valuation bigger than two, its mirror has
valuation two; if both have valuation at least two, they cannot
both be bigger than two since their sum is four. Retain just
a valuation-two member in each such pair, omitting the origin
if present. The retained graph has types 1 and 2.
Along a connected component all v(z) lie in a fixed coset of
the integers. Choose an origin for the integer levels in each
component and shift it by a uniform random element of Z/4Z.
Keep vertices of type 1 at level 0 modulo 4 and vertices of
type 2 at levels 0 or 1 modulo 4. This is independent: same-type
edges change levels by ±1 or ±2 respectively; a type-1 to type-2
edge changes level by +2 or −1 and therefore leaves a retained
type-1 vertex at a forbidden type-2 level.

Type-1 vertices are kept with probability one quarter. Each
valuation-two mirror pair contributes half its original
weight to the retained graph and that weight is kept with
probability one half. Thus the expected independent weight is
one quarter of the original total. This proof permits cross
edges between different pairs, unlike the single-pair argument.
It does not treat pairs with odd rational numerator or arbitrary
algebraic radii without the stated valuation conditions.

### Adding squared radii of valuation minus one

The preceding multipair result extends to any mixture of rational
squared radii of positive valuation and valuation −1, with the
same balance condition. Both shells in a valuation-minus-one
pair have that valuation; retain both and call them type N.
Keep the preceding choices of types 1 and 2 on the other pairs.

The ratio equation supplies two attributes per vertex. First,
within a connected component choose an origin for the integer
levels v(z). For an N-to-N edge the ratio t has valuation zero.
In fact putting t=1+δ gives
`Xδ²+(X−Y+1)δ+1=0`, where X−Y+1 is 2-adically integral
since 2X,2Y are odd rational units. The Newton polygon gives
v(δ)=1/2, and reduction after writing δ=√2·u shows
`bar(u)²=1`, hence `bar(u)=1`: the residue of 2X is one.
Enlarge the coordinate field by √2 when needed.

For an N-to-positive edge with positive type p, multiply the
ratio quadratic by two and reduce, getting the polynomial
t²+t with two simple roots. Its roots are in Q_2, one a unit
and one of valuation p+1 by the product of the roots. The
coordinate level thus changes by 0 or p+1. Similarly a
positive-to-positive edge has ratio in Q_2 and changes level
as before: after setting t=2^v(Y)·u and dividing the equation
by that power of two, the polynomial in u has a simple unit
root modulo two; the other root follows by their product.
Consequently every edge changes coordinate valuation by an
integer. On every edge except N-to-N, normalizing its ratio
by that integer power of two gives an odd rational 2-adic
unit, congruent to one modulo two.

For the second vertex attribute normalize z by the component
base point and its integer level power of two, obtaining a
unit near one. Along paths its reduction modulo terms of
valuation strictly greater than 1/2 has the form
`1+b√2`, with b in F_2. This follows by multiplying
normalized edge ratios; in this first fractional digit the
coefficients add. Thus N-to-N edges flip b at the same integer
level, and every other edge preserves b.

Pick a uniform shift r modulo four. In bit class b keep
positive type 1 vertices of level r+b (modulo four), and
positive type 2 at levels r+b or r+b+1. These sets are
independent within the positive types as before, and distinct
bit classes do not have positive-to-positive edges.
In bit class b keep N at level r+b+3. N-to-N edges flip the
bit at the same level, and cannot have both endpoints kept.
An N-to-positive edge of type 1 changes level by zero or two:
neither lands at the kept type-1 level. For type 2 it changes
level by zero or three, neither landing at a kept type-2 level.
This proves independence. Each N vertex, like each type-1
vertex, is retained with probability one quarter; type-2
vertices are retained with probability one half, compensating
for dropping one shell of their pair. This gives the claimed
one-quarter bound and leaves valuation zero and valuations
less than minus one unhandled.

### Two further rational-shell regimes

If every rational squared radius has valuation 0 or −1, the
whole finite unit graph on these shells is three-colourable,
without a balancing assumption. Indeed the ratio quadratic
on a valuation-zero edge has two unit roots reducing to the
nontrivial cube roots in characteristic two: its coefficients
reduce to 1,1,1. On an edge from valuation −1 to valuation
zero, the roots have valuations 0 and 1 and both lie in Q_2:
after multiplying the equation by two its unit root is simple
modulo two, and the product gives the other root. On a
valuation-minus-one edge the ratio is a unit with residue
one, as shown above. All coordinate levels therefore differ
by integers within a component. Normalize by a base point and
these integer powers of two. The residues in a component lie
in one coset of the cube roots (enlarge the residue field if
needed), so label them by c in Z/3. Edges within valuation-zero
shells change c; mixed edges and edges within the minus-one
shells preserve it. Colour the valuation-zero vertices by c.
On the minus-one subgraph choose a bipartition bit b using its
first fractional digit as in the preceding subsection; colour
these vertices by c+1+b modulo three. This separates all
three kinds of edges. The resulting one-third independent
weight bound deals with the unit-valuation case by itself,
not its mixture with positive or lower valuations.

For a different regime, suppose all rational squared radii
have one fixed 2-adic valuation −k where k=2 or 3, and mirror
pairs are balanced. In each mirror pair select the shell with
2^k X congruent to 1 modulo 4; the normalized odd residues of
the two shells are opposite modulo four. The resulting graph
is bipartite. For an edge between selected shells, the ratio
has valuation zero and residue one (reduce the ratio
quadratic after multiplication by 2^k). For t=1+δ the
middle coefficient of
`Xδ²+(X−Y+1)δ+1=0`
has valuation at least 2−k, strictly greater than −k/2.
Thus v(δ)=k/2 and reduction after division of δ by 2^(k/2)
gives leading residue one, since 2^kX has residue one.
In each component the first fractional or integer digit at
this fixed depth therefore flips on every edge, giving a
bipartition. One can thus again take an independent set with
at least one quarter of the original weight. This argument
uses a common k; it does not allow those two negative
valuations to be mixed with each other.

### Two independent angular relations still do not suffice

Consider finitely many distinct positive radii, with no unit edge
having angular displacement zero. Use one angle generator for every
active unordered pair of shells, allowing the same shell twice.
If the integer relation lattice of these angles modulo 2π has
rank at most two, the entire shell graph is four-colourable.
In particular no weighted certificate with independent weight
strictly below one quarter can use these shells, even without
radial symmetry. This makes the generic no-relation obstruction
robust to one or two exact resonances.

For each angular coset, map vertices to their angles in the
subgroup generated by the chord angles. Its Cayley graph with
generators the signed chord angles is a supergraph of the
angular constraints. Its presentation is a Heuberger matrix:
the rows are the angle types and its columns are a basis of the
relation lattice. There are no loops under the hypothesis.
The rank-one classification and the rank-two results in
[Krebs–Leyva, Theorems 1.1, 1.9, 2.3–2.4, 2.7 and 2.10](https://arxiv.org/html/2511.03028)
give at most four colours, with a single possible exception
after deleting zero rows: two relation rows generating a
Cayley graph K5 on Z/5. For clarity, zero rows here mean angles
that enter no relation; the corresponding copies of Z are
Cartesian factors and do not increase the chromatic number.
For a rank-zero lattice the angular graph is bipartite.

In the exception the two dependent angle generators are the
two fifth-turn step sizes, up to sign, and every other angle
is an independent free generator. Both fifth-turn steps cannot
be within-shell types: their two squared radii would be
`1/(2−2cos(2π/5))` and `1/(2−2cos(4π/5))`, with sum one.
Those shells necessarily have cross angle π/2, giving a third
independent integer relation, contrary to the hypothesis.
Nor can either fifth-turn step occur on an additional shell
pair, since equality of two such angle types would involve a
further row.

It remains to colour the actual shell graph in this exception,
not the angular supergraph. Call either within-shell fifth-turn
step the primary step; if neither is within a shell, take either
as primary. On the five phases choose a function g into Z/4 by
reading the colours 0,0,1,2,3 in cyclic order along the other
step. Then g changes under the primary step, since its only
repeated pair is adjacent along the other step. Its changes
along the other step lie in {0,1,−1} modulo four. Assign a
constant shift a_i to each shell: across a primary cross edge
type require shift difference zero; across the other cross
type require shift difference two. There are at most two such
unordered shell pairs and hence no cycle of shift constraints.
The resulting g(phase)+a_i separates all torsion step edges.

Finally use an independent integer coordinate n_e for each free
angle e. Add Σ b_e n_e modulo four to this colouring. Each free
generator occurs on just one unordered shell pair (else it would
be in an equality relation). Choose its coefficient b_e avoiding
the two values ±(a_i−a_j), so both signs of its displacement
change colour; for a within-shell free type this just means
b_e is nonzero. This completes the four-colouring, equally on
each coset. Zero angular displacement and a centre vertex are
not covered by this proof.

### An arithmetic filter on outward shells with rational squares

For balanced mirror pairs with rational squared radii choose the
outward shell of each pair (squared radius at least 2), giving
half the total weight, or all the weight at a fixed shell of
squared radius 2. Any certificate with independent weight
strictly below one quarter must make the outward graph
nonbipartite. The following restricts where this can happen:
some imaginary quadratic field must contain two or more
non-torsion squared angular multipliers of the outward graph
that are multiplicatively dependent modulo roots of unity.

To prove this, let X,Y be squared outward radii. A possible
angle θ is positive (the two radii differ by less than one),
and its cosine is
`(X+Y−1)/(2√(XY)) >= 1−1/(2√(XY)) >= 3/4`.
The squared angular multiplier `z=exp(2iθ)` lies in the
imaginary quadratic field generated by
`sqrt(−(4XY−(X+Y−1)^2))`, since X,Y are rational.
If z is torsion, the roots of unity in a quadratic field have
orders among 1, 2, 3, 4 and 6. The strict range
`0 < 2θ < π/2` therefore forces θ=π/6.
Thus a rational-angle-only outward graph is bipartite: a
signed sum of its 30-degree steps around a closed walk must
be a multiple of twelve, so the walk cannot be odd.

More generally, an angular relation, after squaring, is a
multiplicative relation among the z values. Put their
quadratic fields in one multiquadratic compositum. For a
given field with sign character χ of its Galois group,
apply the operation that multiplies the images of the
relation under all automorphisms σ, each to the power χ(σ).
A generator in another quadratic field contributes exponent
zero by orthogonality of the two sign characters, and the
generators in the selected field acquire exponent equal to
the group order. Torsion factors remain torsion. Consequently
the non-torsion factors within each field, with their original
relation coefficients, already multiply to a root of unity.
If in every field the non-torsion factors are independent
modulo torsion (in particular if there is at most one distinct
non-torsion angle per field), all those coefficients must
vanish after aggregating identical angles. The remaining
30-degree walk steps have signed sum a multiple of twelve.
Every angular type then occurs an even number of times, so
there is no odd cycle and the outward graph is bipartite.

This arithmetic filter applies to exact rational squared
radii and balanced mirror weights; it neither prohibits such
dependencies nor bounds continuous radial laws.

### A local squareclass sieve for rational-shell certificates

There is a second arithmetic filter, independent of balanced weights.
Given a finite unit-distance graph on rational squared radii, form
the list of positive discriminants Δ(X,Y) for its active edge types
between nonzero radii. If no odd sublist of the numbers −Δ(X,Y)
has product square in Q_2, then the graph is four-colourable.
Thus it cannot furnish a finite weighted independent-set certificate
with ratio strictly below one quarter. One may apply the condition
componentwise, or simply use all available edge types in a proposed
collection of radii.

To prove it let K be the complex multiquadratic field generated by
the square roots of −Δ in the edge list. For nonzero endpoints z,w,
the ratio w/z belongs to K: it is a root of
`X t²−(X+Y−1)t+Y=0`, with X=|z|² and Y=|w|².
Discriminant zero gives a rational ratio and adds no generator.
Divide every point in a connected nonzero component by a fixed
base vertex. By multiplying the ratios along paths the resulting
coordinates belong to K, and all unit-edge differences u have
the same rational norm u·bar(u).

Choose a place of K over two and realize the associated completion
by adjoining the same square roots to Q_2. The hypothesis is
exactly that there exists a linear functional on the span of
their local squareclasses assigning one to every generator:
such an assignment is well-defined if and only if each binary
relation has even length. By quadratic Galois theory the
functional gives a Q_2-automorphism changing the sign of all the
imaginary square roots. On K it is complex conjugation. In
particular conjugation preserves this place. Hence v(u)=v(bar(u))
and the fixed norm shows all unit-edge differences have the
same valuation. After dividing by any one unit-edge difference,
all differences are units; by translating the base vertex to
zero, all vertex coordinates are integral. Reduction in the
local residue field is then a proper colouring. That field has
size at most four: its extension over F_2 is cyclic, and is a
quotient of an elementary abelian group of exponent two.

A centre vertex contributes no additional constraint to the
sieve. Apply the construction separately to each component
after deleting it. For a component attached to the centre
choose a base vertex of radius one, divide by that original
coordinate without translating, and give the centre coordinate
zero. All unit differences including the centre edges now
have norm one; the same reduction argument works. Colour
permutations allow components to agree at the centre.

The supplementary exact checker implements the three-bit test
for Q_2 squareclasses of rational numbers (valuation parity
and the odd unit modulo eight). This is only a sufficient
four-colour criterion. A failed test does not prove a large
chromatic number; for instance the squared radius 2 alone
gives the local square −7 but still has a bipartite circle.

### Uniform area on the radius-two disk is not a certificate

The uniform radial law in the radius-two disk is mirror-symmetric,
but the ordinary measurable independence ratio for that law is
strictly greater than one quarter. Put open disks of radius one
half at the vertices of a regular pentagon of side length two,
and intersect them with the radius-two disk about the pentagon's
centre. Each component has all distances less than one; points
in distinct components have distance strictly greater than one,
since their centres have distance at least two.

Let d be the circumradius of the pentagon. Then
`d²=2+2√5/5<2.895` and `d<1.702`.
In a small disk write u for the coordinate relative to its
centre in the outward radial direction. The whole part with
u≤1/4 lies in the large disk, since its squared distance from
the common centre is at most `d²+d/2+1/4<4`.
Discarding the outer circular cap above u=1/4 leaves area
`π/6+√3/16` in each small disk, by the circular segment formula.
The total retained area is at least
`5(π/6+√3/16)>π` (for example use π<22/7).
Thus the fraction of the radius-two disk exceeded by this
independent set is strictly larger than one quarter.

This also excludes a rotational-average certificate whose
aggregate radial distribution is exactly uniform area on that
disk. Rotate the displayed independent set by a uniform angle.
Against any such aggregate measure, its expected retained
weight equals its area fraction, and in each individual
embedded graph its restriction is independent. Therefore
no uniform bound of independent weight below one quarter can
hold across that mixture. This does **not** bound independent
weight after additionally restricting to the two-summand region
of a specific angular palette, and it does not exclude a
different symmetric radial law.

### Graphs whose unit edges survive the radial orbit map

In the saturated-angle argument the map
`T(r,θ)=(sqrt(4−r²), θ+π/2)` on 0<r<2 has four-point
orbits, with one point missing from the two-summand region
in each orbit. A way to exploit that symmetry might be to make
the unit edges themselves invariant under T. This cannot yield
a weighted certificate with independent ratio below one quarter:
the graph consisting of all unit edges that remain unit after
applying T to their endpoints is four-colourable.

Indeed let r,s be the endpoint radii, let a=r²+s², p=rs, and
p'=sqrt((4−r²)(4−s²)). Let θ be their angular separation.
The two unit equations say `a−2p cosθ=1` and
`8−a−2p' cosθ=1`. Squaring their eliminated form
`(7−a)p=(a−1)p'` and using
`p'²=p²+16−4a` gives
`(4−a)(3p²−(a−1)²)=0`.
Thus a retained edge either joins complementary squared radii
(a=4) or has cos²θ=3/4, so θ is ±π/6 or ±5π/6 modulo 2π.
Only this necessary condition is used.

Split the vertices into r<sqrt(2) and r>=sqrt(2), using disjoint
two-colour palettes. The edges within either part have odd
multiples of π/6 as angle steps, except for edges entirely in
the central circle r=sqrt(2). The latter have step ±α where
`cosα=3/4`; α is not a rational multiple of π because
`2cosα=3/2` is not an algebraic integer. On each coset of
the angular subgroup generated by π/6 and α use the parity
of the sum of the two integer coefficients. It is well-defined
since the only relation is the twelvefold period of π/6, and
flips across both kinds of within-part edges. This gives four
colours even without any invariance assumption on the vertex
set. Balanced weight entirely on the outer part plus the
central circle consequently also has a bipartite outward
subgraph for these retained edges.

This is only a barrier to a fully edge-symmetric certificate.
It neither restricts unit edges that T fails to preserve,
nor decides three-colourability after deleting one point per
orbit.

## Exclusion of saturated triple palettes with at most three switches

At a centre in a weak six-colouring, suppose that one fixed triple
A is contained in the angular palette on a measurable set B satisfying
`1_B(θ+κ)=1−1_B(θ)` almost everywhere, where κ=π/3.
Suppose further that, up to null sets, the phase has at most three
switches per κ, counting the switch at a period boundary when present.
Then this configuration cannot occur. No bound on angular switches at
an arbitrary weak six-colour centre is claimed.

Here normalize each κ-arc to length one. A three-switch pattern is
specified by three successive lengths l₁,l₂,l₃ summing to one, with
alternating signs and the following κ-arc having reversed signs.
By shifting the origin to a switch, reflecting if needed, and shifting
by κ to choose the sign, the lengths can be put in decreasing order
and the first sign made positive. Cyclic permutation and reversal
generate all permutations of the three successive lengths.
For one switch, use the degenerate lengths (1,0,0).
Set a=l₁, b=l₁+l₂. On the even κ-arcs B contains phases (0,a)
and (b,1), and on odd arcs it contains (a,b), up to the null
exception set. The geometric witnesses below are invariant under
the initial rotation or reflection.

Round the three lengths to multiples of 1/120, keeping their sum
one and their decreasing order. This is done by flooring all three
scaled lengths and giving the remaining units to the largest
remainders, breaking ties in order. Each length changes by at most
1/120; since b=1−l₃ the same bound holds for each of the two
phase cut positions. There are 1,261 sorted rounded triples.

For each rounded triple the verifier
`verify_three_switch_palettes.py` supplies one of twelve translated
and rotated copies of the following exact Moser spindle. With its
common tip at zero, take outer tips (√3,0) and
(5√3/6,√33/6). The first diamond has its other vertices
(√3/2,±1/2); the second has the outer-tip midpoint plus or minus
its perpendicular displacement of size 1/2, giving the two
coordinates listed in the checker. Each diamond consists of two
equilateral triangles sharing one edge. In a three-colouring
its two tips must agree, but the two distinct outer tips are at
unit distance: their squared difference is (3+33)/36.
Hence the seven vertices cannot be three-coloured. The rotation
parameters are rational tangent half-angles and the translations
are rational.

For every vertex z of the chosen copy the checker establishes
0<|z|<2 and selects one of its two unit summands whose angle is
strictly in a positive phase interval of the rounded B after
shrinking both endpoints by 1/120. Consequently the summand
remains in a positive interval for the original lengths. The
checker uses outward-rounded rational interval operations, Machin's
formula with alternating-series bounds for π, Taylor enclosures
for the angular rays, and cross-product signs to check arc
membership. It never tests a floating approximation to an angle.

For completeness, unit summands at such a point are nonparallel,
and the local inverse from their sum to the two angles is a
diffeomorphism on the relevant branch. The palette transfer of
[158, §5] excludes A from the actual colour of the sum almost
everywhere when at least one summand direction is in the indicated
triple set. Because the seven memberships are strict, a common
small translation of the spindle preserves them; by the
diffeomorphism the exceptional translations have area zero, and
the same is true of the translations hitting a nontypical
colouring point. Choose a translation outside this finite union.
The spindle would then be properly coloured using only the
three labels outside A, a contradiction. This argument permits
angular null exceptions and does not treat angular endpoints as
pointwise restrictions.

### The spindle cannot be anchored at the saturation centre

This restricts a different way of searching for an unconditional
saturated-palette certificate. Let B be any measurable set with
`1_B(θ+κ)=1−1_B(θ)` almost everywhere, κ=π/3, and define D_B
in the punctured radius-two disk to consist of points with at
least one inverse unit summand in B. If z is on the unit circle,
z and its κ-rotation cannot both be planar density-one points
of D_B. This holds even at non-Lebesgue angular boundary points,
so a pointwise convention on the angular exceptional set does
not evade it.

Write the inverse angles of z as a,b with b=a+2κ. On small
equal-sized intervals about a and b, the two restrictions of
1_B are translates of the same function up to a null set.
Under the two-angle sum map their product rectangle becomes a
neighbourhood of z, with Jacobian bounded above and below:
the two unit vectors at a,b are transverse. If p is the average
of 1_B on the interval around a, the fractions of the product
rectangle where both summands are outside B, respectively both
inside B, are (1−p)² and p². The first event lies outside D_B;
the second event maps outside D_B after a κ-rotation. Their
combined fraction is at least one half. These shrinking rectangles
map to sets of area comparable to the square of their angular
width and inside plane disks of radius comparable to that width.
Consequently density one at both z and its rotation would make
both fractions tend to zero, a contradiction.

In contrast the origin itself is a density-one point of D_B:
at radius r tending to zero the two inverse angles differ by
2 acos(r/2), which tends to π. Antipodal alternation and angular
L1 continuity of translations make the fraction with neither
summand in B tend to zero; integrate in polar coordinates.
Still, every Moser spindle vertex lies in a unit equilateral
triangle, so placing any vertex exactly at the origin puts the
other two vertices of that triangle on the unit circle at
relative angle κ. They cannot both satisfy the density-one
requirement needed for a common-translation extraction.
This is a limitation on anchoring, not a restriction on
translations away from the centre.

## Every measurable saturated mask contains a balanced diamond

Let B be any measurable 60-degree alternating angular set, and
let D_B consist of the points in the punctured radius-two disk
with at least one inverse unit direction in B. There is a
positive-measure set of rotations of the following diamond
with all four vertices in D_B. This imposes no bound on the
number of angular switches. It does not yet give a
four-chromatic configuration: the two tips of a diamond
are forced to agree in any proper three-colouring.

Take the diamond with tips at ±√3/2 on the horizontal axis
and the other vertices at ±i/2. Translate it by
`t=(√6+3i√2)/4`. Its four squared radii are
`(9±3√2)/4` and `(7±3√2)/4`, paired to sum four.
If the angular difference of the inverse summands is γ,
the probability under uniform rotation that a vertex is
missing from D_B is the autocorrelation of the complement
of B at shift γ. On the mirror radius this shift is π−γ.
Since antipodal angles reverse membership, the two missing
probabilities have sum one half. Thus the expected number of
missing vertices is exactly one.

Suppose there is no set of successful rotations of positive
measure. Exactly one vertex must then be missing almost
everywhere, because the missing number is an integer at least
one with mean one. Apply this also after rotating by κ=π/3.
The original missing count is the number of inverse-angle
pairs with both membership bits zero; the shifted count is
the number with both bits one. Equality of the two counts
implies that the sum of the eight original membership bits
is four almost everywhere. If u₁,…,u₈ are the exact inverse
unit directions, Fourier expansion gives
`b̂(n) Σ_j u_j^n=0` at each nonzero frequency, where b=1_B.
The nonconstant part of b has only frequencies n≡3 mod 6.

Here the power sum is nonzero for every odd n≥3, by a
31-adic calculation. Write z for a vertex, X=z·bar(z) for
its squared radius. Its two inverse directions have sum z
and product P=z/bar(z), by the unit-circle quadratic.
Among our four squared radii, the two numerators 7±3√2 have
norm 31 in Q(√2), whereas the two numerators 9±3√2 have norm
63. Choose a place over 31 where the selected side radius
X=(7+3√2)/4 has valuation one, normalized by v(31)=1.
All other squared radii are units at this place. Such a
place exists because the two factors 7±3√2 sum to a unit
and their product is 31; extend the valuation to a common
field containing all the directions. Both z and bar(z)
are integral there. At least one is a unit, as their sum
at this side vertex is √6/2, a unit. By replacing the
place with its complex conjugate if necessary, assume
v(z)=0 and v(bar(z))=1. Therefore v(P)=−1 at this vertex.
The inverse directions of all other vertices are integral,
being roots of monic quadratics with integral coefficients.

For n=2k+1 the sum of the nth powers of the two directions
of the exceptional vertex is
`Σ_{j=0}^k (−1)^j [n/(n−j)] binom(n−j,j) z^(n−2j) P^j`.
For example this follows by taking the nth coefficient of
`−log(1−z t+P t²)` and multiplying by n.
The term j=k has valuation v(n)−k. For j=k−l with l≥1
the coefficient is n times (k+l)! divided by
(k−l)! (2l+1)!, so the term has valuation at least
`v(n)−k+l−v((2l+1)!) > v(n)−k`;
use `v((2l+1)!) ≤ (2l+1)/30 < l`.
The uniquely lowest valuation is negative as 31^k>2k+1
for k≥1. Hence this power sum cannot cancel the integral
contributions of the other vertices. Since b has a nonzero
positive admissible Fourier coefficient, the identity
obtained from exactly one missing vertex was impossible.

The chosen angles can also be taken to be density directions
for all eight memberships, by deleting a null set of rotations.
Transverse inverse-angle coordinates then make all four
vertices spatial density-one in D_B. In a weak six-colouring
with the corresponding saturated triple palette, a common
small translation gives a properly coloured diamond on its
three complementary labels, using palette transfer as above.
Thus equality of the two tips follows for this extracted
configuration. Connecting such equalities to a unit edge,
or extracting an appropriate saturated palette from a
general weak six-colouring, remains open.

## Reference

[158] OpenAI, [The Euclidean plane is not five-colorable](https://github.com/openai/math/tree/main/preprints/The-Euclidean-plane-is-not-five-colorable-September-23-2026), 23 September 2026, especially Sections 5 and 6.

### A finite low-frequency obstruction for all saturated masks

Write \(B_k\) for measurable alternating masks, with indicators \(b_k\),
and \(D_k\) for the corresponding two-summand regions. In this section
a weak proper three-colouring means that the three measurable indicators
partition the region almost everywhere, and that almost every pair
\((x,e)\) of a planar point and unit direction has no equal-colour edge.
All three indicators are extended by zero outside the region.

**Proposition.** Suppose that each \(D_k\) admits a weak proper
three-colouring and that \(b_k\) converges weak-* in \(L^\infty(S^1)\)
to \(b\). Then \(b\) cannot be positive almost everywhere. In
particular there exist a finite integer \(N\) and \(\eta>0\), independent
of the mask, such that any alternating mask whose region admits a weak
proper three-colouring has
\[
  \max_{1\le n\le N}|\widehat{\mathbf{1}_B}(n)|\ge\eta.
\]

For \(z=r e^{i\theta}\), \(0<r<2\), let
\(\phi_\pm(z)=\theta\pm\arccos(r/2)\). The pushforward of any
\(L^1\) test on the disk under the ordered pair of inverse angles is
absolutely continuous on \(S^1\times S^1\): in local coordinates the
Jacobian of the two-summand map is nonzero when \(0<r<2\).
The tensor products \(b_k\otimes b_k\) converge weak-* to
\(b\otimes b\), first on finite sums of product tests and then by
\(L^1\) approximation and the common \(L^\infty\) bound.
Consequently \(\mathbf{1}_{D_k}\) converges weak-* to
\[
 H(z)= b(\phi_+(z))+b(\phi_-(z))-b(\phi_+(z))b(\phi_-(z)).
\]

On the radius-two disk \(U\), pass to simultaneous weak \(L^2\) limits
\(g_i\) of the zero-extended colour indicators. Then \(g_i\ge0\)
and \(\sum_i g_i=H\) almost everywhere. With \(\sigma\) normalized
unit-circle measure, \(T:f\mapsto\mathbf{1}_U(f*\sigma)\) is
compact on \(L^2(U)\), where the input is extended by zero. In fact the
Fourier multiplier of \(\sigma\) tends to zero at infinity (it is the
order-zero Bessel function, up to the Fourier normalization).
Cutting off the multiplier on a finite frequency ball gives an
\(L^2\) convolution kernel, whose restriction to \(U\times U\) is
Hilbert--Schmidt; the omitted multiplier tends uniformly to zero in
operator norm. It follows that \(\langle g_i,Tg_i\rangle=0\)
because this is true of each colour indicator in the sequence.

For every unit vector \(e\) the overlap
\(\int g_i(x) g_i(x+e)\,dx\) is zero. Indeed it is nonnegative and
continuous in \(e\) by \(L^2\) translation continuity, and its integral
against \(\sigma\) is zero. Thus, for any finite unit-distance graph
with a positive-measure family of common translations into
\(\{H>0\}\) up to null sets at individual vertices, choose a
translation avoiding the finitely many exceptional sets at its edges
and vertices. At each translated vertex choose a colour \(i\) for
which \(g_i>0\). This is a proper three-colouring of the graph.

If \(b>0\) almost everywhere, then \(H>0\) almost everywhere by the
same angular change of variables. The radius-two disk contains a
Moser spindle strictly inside it (both diamond tips have distance
\(\sqrt{3}\) from their common vertex), so its sufficiently small
translations contradict the preceding assertion. Finally, if the
Fourier conclusion were false, one could choose masks with the first
\(k\) nonconstant coefficients bounded by \(1/k\). All these masks
have angular mean \(1/2\) by alternation. They would converge weak-*
to \(1/2\), by density of trigonometric polynomials in \(L^1(S^1)\),
which is impossible.

This hand argument gives a necessary low-frequency bias with no
Fourier-complexity bound on the mask. It does not exclude an
individual mask with nontrivial low-frequency bias, does not give
numerical values of \(N,\eta\), and does not show that an arbitrary
six-colouring has a saturated triple centre. The compact
circle-convolution input is consistent with the spectral rigidity
methods of [158]; the angular tensor limit supplies the additional
conditional obstruction here.

**Strong compactness of admissible alternating masks.** Let
\(\mathcal A\) be the class of measurable alternating masks whose
two-summand regions admit weak proper three-colourings, modulo null
sets. Then \(\mathcal A\) is compact in angular \(L^1(S^1)\).
In fact every weak-* limit of indicators from \(\mathcal A\) is
again the indicator of a mask in \(\mathcal A\).

To see the new point, let \(b\) be a weak-* limit and set
\(S=\{b>0\}\), \(\kappa=\pi/3\), and
\(O=S\cap(S+\kappa)=\{0<b<1\}\) up to null sets.
Here \(b(\theta+\kappa)=1-b(\theta)\) almost everywhere, so \(S\)
is \(2\kappa\)-periodic and \(O\) is \(\kappa\)-periodic.
The support in the preceding argument is \(\{H>0\}=D_S\) up to
a planar null set. Whenever one inverse angle of a nondegenerate
point is a density point of \(S\), that point is a planar density
point of \(D_S\). This follows from the local two-angle change of
coordinates, whose Jacobian and inverse Jacobian are bounded after
shrinking the neighborhood of the point. The origin is also a
density point: on a circle of radius \(r\) the angular measure
missing from \(D_S\) is at most
\(\|\mathbf{1}_S(\cdot+2\arccos(r/2)-\pi)-\mathbf{1}_S\|_1\).
This uses \(S\cup(S+\pi)=S^1\) almost everywhere; the bound tends to
zero as \(r\downarrow 0\) by translation continuity in \(L^1\),
and can be integrated in polar coordinates.

We use the following exact spindle placement on the six unit circles
with regular hexagon centres. Set
\[
 \zeta=e^{i\pi/3},\qquad a=\zeta^{-1},\qquad c=\zeta,\qquad
 u=(5+i\sqrt{11})/6.
\]
The first diamond has tips \(a,c\) and common-edge vertices \(0,1\).
Indeed \(|a|=|c|=|1-a|=|1-c|=|1-0|=1\).
The second diamond is its image by \(F(w)=a+u(w-a)\). The shared
tip is \(a\) and the outer tips \(c,F(c)\) are unit distance apart
because \(|c-a|^2=3\) and \(|u-1|^2=1/3\). The seven vertices are
distinct: the rotation angle of \(u\) is strictly between \(0\) and
\(\pi/3\), the two side vectors based at \(a\) are unit vectors
separated by \(\pi/3\), and the tip vectors based at \(a\) have
length \(\sqrt{3}\). In any proper three-colouring each diamond
forces its two tips to have the same colour, contrary to the edge
between the outer tips.

All vertices except the origin lie on at least one of the unit
circles centred at \(1,\zeta,a\): \(a,c\) lie on the circle about
\(1\), \(1\) lies on the circle about \(a\), \(F(0),F(1)\) lie on
the circle about \(a\), and \(F(c)\) lies on the circle about \(c\).
All of these points have modulus strictly less than two. At each
circle only the point twice its centre has modulus two. The first
three vertices already have modulus one; \(F(0)=2a\) would mean
\(u=-1\), and \(F(1)=2a\) would mean \(u=\zeta^{-2}\); both are
impossible. Lastly \(F(c)=2c\) would give
\(u=(2c-a)/(c-a)\), whose squared modulus is \(7/3\), not one.
Only the first diamond includes the origin: \(F(c)\ne 0\) since
its distance to \(a\) is \(\sqrt 3\), and \(F(0),F(1)\ne0\) by
the distinctness already checked.

If \(O\) had positive measure, choose a density point \(\beta\).
All six angles \(\beta+j\kappa\) are density points of \(S\).
Rotate the placement just described by \(\beta\). The selected
centres now give density of \(D_S\) at every nonzero vertex, and
the origin also has density one. Therefore the spindle fits into
\(D_S\) for a positive-measure set of sufficiently small common
translations, contradicting the preceding finite-graph argument.
This proves \(b\in\{0,1\}\) almost everywhere.

When \(b\) is an indicator, the original indicators converge to it
in \(L^1\), by testing weak-* convergence against the limiting
indicator. The limits \(g_i\) from the proposition supply a weak
proper colouring of \(D_S\): at almost every point of \(D_S\)
choose the smallest index with \(g_i>0\). The zero unit-circle
interactions guarantee that the selected labels have no
positive-measure monochromatic unit-edge set. Thus the limiting
mask is again in \(\mathcal A\). Bounded weak-* sequential
compactness, or Banach--Alaoglu and separability of the predual,
now gives sequential compactness in \(L^1\) and hence compactness.

As a consequence the class has a uniform angular translation
modulus: \(\sup_{B\in\mathcal A}
\|\mathbf{1}_B(\cdot+h)-\mathbf{1}_B\|_1\to0\) as \(h\to0\).
Equivalently, partitions into sufficiently small equal arcs give
uniform \(L^1\) approximation by their step-function averages.
Neither this modulus nor a bound on the partition size is made
effective here. Compactness does not establish that
\(\mathcal A\) is empty, or that arbitrary six-colourings must give
a mask in this class.

### No approximate jump in an admissible saturated mask

**Proposition.** An alternating measurable mask \(B\) whose region
admits a weak proper three-colouring cannot have one-sided angular
densities 0 and 1 at the same point. In particular, all finite-switch
masks and all masks of bounded variation are excluded, without a
bound on the number of switches.

Rotate a putative jump to angle zero and first assume the density on
the right is 1. Use the spindle from the preceding section, now
rotated by \(\pi\) about \(1/2\); this exchanges \(a,c\) and \(0,1\).
Its second diamond is given by \(G(w)=c+u(w-c)\), and its
vertices are \(0,1,a,c,G(a),G(1),G(0)\). Give it a small motion
\[
 q_t(w)=e^{3it/20}w-it,\qquad t>0.
\]
For a nonzero vertex \(p\) supported by a selected unit centre \(z\),
write \(d=p-z\). Implicitly differentiating
\(|q_t(p)-e^{i\phi(t)}|^2=1\) at \(t=0\) shows that the inverse
angle derivative is
\[
 \phi'(0)=3/20-\frac{\operatorname{Im}d}
                         {\operatorname{Re}(\overline d\, i z)}.
\]
The following table gives valid centres and exact ratios; write
\(R=\sqrt3\), \(L=\sqrt{11}\).

| Vertex \(p\) | Centre \(z\) | Ratio |
| --- | --- | --- |
| \(c\) | \(\zeta^2\) | \(0\) |
| \(a\) | \(\zeta^4\) | \(0\) |
| \(1\) | \(c\) | \(1\) |
| \(G(a)\) | \(a\) | \(2R/(R+3L)\) |
| \(G(1)\) | \(c\) | \((5R-L)/(5R+L)\) |
| \(G(0)\) | \(c\) | \((5R+L)/(2L)\) |

The denominators in the derivative formula are nonzero. Each
nonzero ratio in the table exceeds \(3/20\), by squaring the
corresponding positive radical inequalities. Thus at even hexagon
directions both chosen angles move right, and at odd directions all
four chosen angles move left. Alternation gives density 1 on exactly
those required sides. The opposite initial jump is handled by
reversing all three pose velocities.

For details of the measure argument, use the three parameters
\((\operatorname{Re} h,\operatorname{Im} h,s)\) of the placement
\(p\mapsto e^{is}p+h\). Around \((0,-t,3t/20)\) choose a rectangular
box of side lengths \(2\lambda t\), with fixed sufficiently small
\(\lambda>0\). Smoothness of the six inverse-angle branches and
the strict derivative signs imply that each stays on its specified
side of the supporting angle throughout the box, within angular
distance \(O(t)\). The inverse-angle derivative in the \(s\)
variable is exactly 1 at the reference pose and bounded away from
zero on the small boxes. For each fixed \(h\), the one-sided
density assumption therefore excludes only \(o(t)\) of the \(s\)
interval for each of the six branches: here we may replace \(B\)
by its density-one points without changing any angular measure.
Fubini makes the total bad pose volume \(o(t^3)\). At \(p=0\)
the vertex position is \(h\); the density-one property of the
origin in \(D_B\), proved above, likewise makes its bad pose volume
\(o(t^3)\). The remaining pose set has positive volume.
Its six nonzero vertices are density points of \(D_B\) by the
two-angle change of variables, and its origin vertex belongs to
\(D_B\) up to a null set. Fix a rotation with a positive-measure
set of good translations, using Fubini. For those translations
the weak proper colouring, or the zero fixed-direction overlaps
proved above, would give a proper three-colouring of the spindle.
This is impossible.

A nonconstant 0--1 function of bounded variation on the circle has
a jump (equivalently, a nontrivial finite-perimeter subset of the
circle is a finite union of intervals modulo null sets). Alternation
forces nonconstancy. This proves the bounded-variation exclusion,
but places no finite-switch assumption on arbitrary measurable
masks; masks with no one-sided approximate jump remain to be
analyzed.

### Sharp-orbit density constraint and attained extremum without saturation

**Proposition.** Let \(B\) be any measurable angular mask whose
two-summand region admits a weak proper three-colouring. No angular
periodicity, alternation, or disjointness assumption is required.
For almost every angle \(\theta\), at most three of the six
directions \(\theta+j\pi/3\), \(0\le j<6\), belong to \(B\).
In particular \(|B|\le\pi\). The bound is necessary, not asserted
to be attained at \(\pi\).

First, if \(|B|>0\), then the origin has positive lower planar
density in \(D_B\): on every circle of radius \(0<r<2\), just the
single inverse-angle condition \(\phi_+\in B\) selects angular
measure \(|B|\). Thus every centred disk of radius at most two
has \(D_B\) area fraction at least \(|B|/(2\pi)\). To transfer a
spindle with one vertex at the origin, it suffices that all its
other vertices have planar density one in \(D_B\). In a small
common-translation ball the origin condition then allows a
fixed positive fraction of translations, while the other finitely
many vertices discard an asymptotically vanishing fraction.

The hexagon-centre spindle used above actually needs only the
three consecutive supporting centres \(\zeta^{-1},1,\zeta\).
Therefore the pattern of three consecutive occupied directions
cannot occur on a positive-measure angular set. Otherwise a
density point of the set of placements of those three angles
makes all three selected directions density points of \(B\).
Every nonzero spindle vertex then has planar density one in
\(D_B\) by the inverse-angle change of variables, giving the
contradiction described above.

For a second exact placement put \(q=\zeta\), \(p=-1\), and
\(w=q+p=\zeta^2\). The first diamond has tips \(q,p\) and
common-edge vertices \(0,w\). Rotate it about \(q\) by
\(u=(5+i\sqrt{11})/6\), as before, writing
\(J(v)=q+u(v-q)\). The far tips \(p,J(p)\) are unit distance
apart, and the placements form the usual Moser spindle.
The supporting centres are the four directions
\(\{1,\zeta,-1,-\zeta\}\): \(q\) lies on the circle about
\(1\), \(p\) on that about \(-\zeta\), \(w,J(0),J(w)\) on
that about \(q\), and \(J(p)\) on that about \(p\).
All nonzero vertices have radii below two: this is immediate
for \(q,p,w\), while reaching \(2q\) at either rotated side
would require \(u=-1\) or \(u=q/p\), and reaching \(2p\) at
the rotated far tip would require \(u=(2p-q)/(p-q)\),
whose squared modulus is \(7/3\).
This forbids the four-direction pattern just listed and its
cyclic rotations, by the identical density-point argument.

Any four chosen positions in the cyclic six-position sequence
contain three consecutive positions, unless the two unchosen
positions are opposite: without a run of three, the four chosen
positions must form two runs of length two. The latter is the
second forbidden pattern. Any larger set contains a four-set.
This gives the pointwise orbit bound almost everywhere; integration
gives \(6|B|\le 3(2\pi)\).

**Attainment.** The supremum angular measure among all such masks is
attained, and every maximizing sequence has a subsequence converging
in \(L^1\) to a maximizing mask. The same holds if one restricts to
masks with period \(2\pi/3\), even if one also imposes disjointness
from their \(\pi/3\) translates.

Indeed the weak-limit calculation above did not require alternation
until the discussion of purity. Starting with a maximizing
sequence take a weak-* limit \(b\). Its support \(S=\{b>0\}\)
has \(D_S=\{H>0\}\) almost everywhere. The limiting nonnegative
colour functions of zero unit-circle interaction supply a weak
proper three-colouring of \(D_S\) by choosing, at almost every point,
the first colour function that is positive. Any angular period
survives in \(S\). With period \(2\pi/3\), overlap with a
\(\pi/3\) translate on a positive-measure set would generate six
occupied directions, which is forbidden by the orbit bound.
Consequently \(S\) remains admissible under the stated restrictions.
Its measure is at least \(\int b\), which is the supremum by
maximization. Equality forces \(b=\mathbf{1}_S\) almost everywhere.
Testing weak-* convergence against this limiting indicator gives
\(L^1\) convergence along the chosen subsequence. In particular,
within the periodic class, excluding all saturated masks is
equivalent to a strict gap between the attained maximum and
\(\pi\); the existence or size of such a gap is open.

**Equality forces alternation.** If an admissible mask in the
unrestricted class has \(|B|=\pi\), then it is alternating under
rotation by \(\pi/3\) almost everywhere. In particular the strict
angular density gap for the unrestricted class is equivalent to
nonexistence of an admissible saturated alternating mask.

Here is a further geometric constraint. Use the same
\(\zeta,u\) as above, set \(\kappa=\pi/3\), and put
\(\alpha=\arg(u)/2\). Within the six directions at angular
phase \(\theta\), suppose that position \(j\) is occupied, one of
\(j-1,j+1\) is occupied, and one of \(j+1,j+3\) is occupied
(indices modulo six). Then position \(j+4\) at phase
\(\theta+\alpha\) must be unoccupied almost everywhere on this
pattern set. There is an analogous constraint with the third
requirement replaced by occupancy of one of \(j-1,j-3\):
in that case position \(j-1\) at phase \(\theta+\alpha\)
must be unoccupied.

For the first constraint factor out the common rotation and let
\(q=\zeta^j\), \(p=q\zeta^2\). The first diamond has tips
\(q,p\) and common-edge vertices \(0,q+p\); in particular
\(q+p=q\zeta\) is a unit vector. Each of \(q,p\), a unit vector,
can be supported by either of its two angular neighbours at
distance \(\kappa\). The vertex \(q+p\) is supported by the
selected centre \(q\). Rotate this diamond about \(q\) by \(u\);
the new side vertices remain supported by \(q\). The new far tip
is \(p+(u-1)(p-q)\). Its second summand has unit modulus and
argument \((j+4)\kappa+\alpha\), since
\(\arg(u-1)=\pi/2+\alpha\) and \(\arg(\zeta^2-1)=5\pi/6\).
Occupying that direction would support the new far tip and
give a spindle. For \(p=q\zeta^{-2}\), the argument of the
second summand is instead \((j-1)\kappa+\alpha\), giving the
second constraint.

The centres and all nonzero vertices of these placements are
nondegenerate for density transfer. The original three nonzero
vertices have radius one. A rotated side could have radius two
only by becoming \(2q\), which would require \(u=-1\) or
\(u=q/p\). The rotated far tip is the sum of the two unit
vectors just given, which are neither equal nor opposite
since \(\alpha/\pi\) is irrational. Thus a positive-measure
occurrence of a forbidden pattern would again give density one
at every nonzero vertex and lower positive density at the
origin for a common translated spindle, an impossibility.

At equality \(|B|=\pi\), the orbit bound forces exactly three
positions almost everywhere. Besides the two alternating
patterns, a three-set with no consecutive triple is, up to
cyclic rotation, \(\{0,1,3\}\) or \(\{0,2,3\}\): the cyclic
gaps are a permutation of \(1,2,3\). In the first case the
preceding constraints forbid \(0,4,5\) at the next phase
\(\theta+\alpha\): use pivot \(1\) with the negative case,
and pivot \(0\) with both cases. The remaining three positions
\(1,2,3\) are consecutive. In the second case use pivot \(2\)
with the positive case, and pivot \(3\) with both cases:
positions \(0,1,2\) are forbidden, again leaving a consecutive
triple. Since the next phase must also have exactly three
positions and cannot have a consecutive triple, neither
nonalternating case occurs on a set of positive measure.
This proves alternation. The equivalence with the strict
gap now follows from attainment; neither side of that
equivalence is established here.
