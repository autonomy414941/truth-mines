# Martin's conjecture, Part I for Borel maps

Status: parked

**Target.** For any Borel self-map F of Cantor space respecting Turing
equivalence, must there be a cone on which either the degree of F is
constant or x ≤T F(x)? No uniform invariance or order preservation.

**Literature check.** [Lutz and Siskind](https://arxiv.org/abs/2305.19646)
treat measure-preserving maps. [Steifer, §3](https://arxiv.org/pdf/2612.13960#page=4)
proves range cofinality for Borel countable-to-one homomorphisms by
decoding shuffled random inputs. The finite prefix attached to F(x)
there distinguishes members of a fiber. That step fails on an
uncountable fiber. A [registered formalization](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-11-000059&version=2)
addresses the countable-to-one case.

**Plan (argument, unverified).** On each fixed base b, consider
F(b ⊕ z) with random z. For each computable coordinate permutation,
the transformed output, conditional on the original output, is
supported on a countable Turing degree. Try to turn this restricted
information loss into a decoder for b, or prove that failure forces
a single output degree on a cone. In particular distinguish
atomlessness of an output law from recovery of input points.

**Strategy change (argument, unverified).** Repeated local decoding
with hidden labels has an unresolved accumulation of selector errors.
A different route may force countability of fibers for random inputs.
View three independent binary streams as triples over the compact
ring of power series over F₂. Act by elementary shears, with constants
and shifts, and translations. These preserve Turing degrees. Given
a Borel map into any countable orbit relation, sample two inputs
independently conditional on the common output and their first M
digits. This joining becomes approximately invariant in total
variation under each fixed generator. Indeed the countable forward
and reverse output selectors can be approximated in measure by
functions of the prefix. On a large set the two conditioning maps
then generate the same partition.

**Proposed gap argument.** Approximate invariance should be uniform
over all truncated series coefficients by relative spectral gap
for two shears at a time. On their Fourier side, near-invariant mass
away from the trivial character must avoid first bits by translation
invariance. Shearing by high fixed shifts then gives incompatible
disjoint images according to the first nonzero bit. Averaging over
arbitrary series coefficients should smooth every off-diagonal pair
to an absolutely continuous law relative to the product. If the
output law is diffuse, the conditional joining has to concentrate
on the diagonal. This would give essential countability on random
extensions without any hypothesis on fiber size.

**Remaining gap.** Even success on all random extensions leaves the
possibility that for each high base the output degree is almost surely
constant over that base, yet the constants vary with the base.

**First finite step (Lean).** Proved the relative gap estimate for
every finite action of pairs of truncated polynomials with the eight
indicated shear conjugations. If the squared ℓ² displacement is
bounded by δ for each shift shear of order 1 through 4 and each
monomial translation of orders 0 through 3 in either row, it is
bounded by 96δ for every translation. Parseval gives the frequency
mass. On the part where both rows vanish through bit 3, shear the
earlier row into the other in the dual action. The order difference
recovers the shift and its sign recovers the source, so the four
families have disjoint images. No assumption on orbit size is used.

**Next steps (argument).** Apply this frame to simultaneous affine
changes on a pair of triples, then pass to Borel sets via cylinders.
For comparing two conditional resamplings given D and D′, draw y
and z independently given the original x using their respective
kernels. The law of (y,z) is close to each joining by symmetry,
the prescribed marginals and the probability that the other
label changes. For smoothing, average independent pairs of
coefficients (a,b) in row updates u ↦ u+a·v+b. If the two values
of v differ, this law on the two updated rows has finite index
translation invariance, hence is absolutely continuous. Update the
two remaining rows and then the original source.

**Completed step (Lean).** Proved the full measurable classification
above, with explicit Haar probability and no relative property T
assumption, in `affine_dichotomy`. For a Borel map into a countable
equivalence relation presented by a sequence of measurable class
enumerators, respecting just the elementary generators, either the
output is in a single class almost surely or it is countable-to-one
on a conull Borel set. The joining gives more information. With
diffuse output and large prefix length n, the probability of unequal
samples conditional on output and prefix tends to zero. The smooth
off-diagonal law follows by division by the first nonzero term
of the stream difference followed by three random row updates.

**Next direction (argument).** Seek the actual almost-sure Martin
alternative, using the comparison of tagged outputs in Steifer §3.
Use three streams, set the first apart for the signal, and act on
the other two by the elementary generators. Add one shear from
the second row into the signal row. This action preserves signal
differences but still has a uniform gap, by the two-row estimate
and conjugation of translations. A fixed high power of the averaging
operator should then give the requisite family of shuffles. Drop
the first column after a shuffle. Decode row two by comparing with
the input having row two added to row one. Compare after each
shuffle recursively and use a strict majority of valid reports.
Plan to use primitive recursive finite-prefix transformers as the
standard oracle computation model. This is still a Lebesgue result,
leaving the stated cone gap.

**Completed step (Lean).** Proved `lebesgue_martin` for all Borel
Turing-invariant self-maps with no fiber hypothesis. Either the output
degree is constant almost everywhere or x ≤T F(x) almost everywhere,
for fair coins. Turing computation is presented by primitive recursive
finite-string maps producing correct initial segments with lengths
tending to infinity on the given oracle. The proof uses the proposed
branching decoder, with strict majority of all children required before
reporting a bit. The conditional diagonal estimate produces tags
injective on arbitrarily large sets, so a single fixed finite table of
program indices per child suffices outside a small error set. On the
safe part each input has fewer than a quarter of its children outside
the safe part, uniformly in depth. This gives both correctness of
every finite report and eventual termination for each digit. Recover
the other rows by permutation.

**Next direction (argument).** For F(b ⊕ x) we can also compare
inputs by adding any row of b to the signal row. This should recover
b along with x from diffuse output. In the remaining constant case
the output degree may still depend on b. Fubini and associativity of
join up to degree should identify this degree with that of F(b)
for cofinally many bases when the above-identity branch fails on a
cone. This still leaves constancy across such bases to establish.


**Prior art correction and change of direction.** Lean now checks
`martin_over`, the full fixed-base statement above, and the equivalence
of the finite-string definition with Mathlib's Turing reducibility
on the letter oracles. However, the broader second prior-art check
located [Kjos-Hanssen's random-slice PR](https://github.com/bjoernkjoshanssen/martin/pull/5)
and [its extension](https://github.com/bjoernkjoshanssen/martin/pull/8).
I checked the statements and proof guide. They already prove this
same random-slice dichotomy, via conditional block information and
expanding permutations. They also give the Fubini reduction to the
stable case. No novelty claimed for either conclusion here.

**Potential distinction (argument).** The conditional joining and
the recursive comparisons only need a finite family of elementary
finite-state operations. No arbitrary computable reordering, rescaling
of blocks, or prefix search transformations are needed in the
invariance hypothesis. Investigate whether this supplies new
information on the stable case, or a stronger rigidity theorem that
directly addresses the external problem.

**Follow-up (argument).** The finite signal decoder can be detached
from Turing-invariance of the input action entirely when the map has
countable fibers. This points to Marks's conjecture about the universal
treeable relation and Turing equivalence. Move that work to a distinct
card. The stable case of the original cone problem remains open.



**Resumption (argument).** Rechecked the Fubini reduction. Once the almost-everywhere degree K(x) on the random slice at x exists for every x above a base, associativity and pairing two independent randoms give K(x join r) = F(x join r) in degree for almost every r. Equality is a Borel invariant condition on the enlarged base, hence cofinality gives a cone. Focus on the stable case, in contrast with the distinct treeability question on another card. Try iterated random forcing and generic changes of coding to make equality of countable classes propagate farther than single random extensions.

**New obstruction (argument, no machine verification).** Category tests on even a prescribed countable family of perfect sets cannot force constancy from stability. Given nonempty closed perfect P_n in Cantor space, there is a Borel Turing-invariant, degree-regressive map Π with Π(z join r) equivalent to Π(z) for every z and almost every fair r, yet Π(x) equivalent to x on a comeager subset of each P_n. Thus composing any Borel degree-invariant map with Π gives a stable map realizing its behavior in degree on these same generic slices. This includes arbitrary countably many fixed bases b with P_b = {b join x}. No claim that these generic subsets are cofinal. A regressive example does not refute Martin's conjecture.

*Diagonal argument.* Use the Borel subprobability kernel K_x given by the sum with weights 2^(-e-1) of the output laws of all oracle programs e on x join r, counting only total outputs. Its atoms are exactly the reals computable from x. One direction uses programs ignoring r. For the other, fix a program giving that atom with positive probability, restrict r to a cylinder on which success exceeds half by density, and compute each output bit by searching for finite computation certificates on more than half of that cylinder. This also applies with x replaced by any h below.

There is a Borel set W of pairs (h,x), K_h-null in x for every h, such that for relatively comeager x in each P_n and K_x-almost all h, either x is computable from h or (h,x) belongs to W. Here are details for one P. Put B = {(h,x) : K_h({x})=0}. Restrict to a dense G-delta D in P on which each of the countably many Borel functions
x ↦ K_x{h : (h,x) in B and K_h([u])≥δ}
is continuous relative to D, for finite u and positive dyadic δ. Fix ε=2^(-j). Enumerate nonempty basic relative open sets V_l, l≥0. In each choose a∈D and put δ_l=ε 2^(-l-1). For long enough prefix u_l of a the displayed function at a is below ε by continuity from above of measures. This persists in D on a relatively open neighborhood of a inside V_l intersect [u_l]. Union these neighborhoods over l to obtain dense open U_j. Take W_j to be the union over l of {(h,x): x in [u_l], K_h([u_l])<δ_l}. Every section has K_h-mass at most ε. For x in D intersect U_j, the K_x-mass of the section of B outside W_j is below ε. The limsup over j works by summability in the first direction and by the bounds on the residual in the second, on D intersect all U_j. Union the resulting W over P_n.

*Recovering an ancestor.* For z, consider all h computable from z such that (h,w) is outside W for every w computable from z. This is a countable Borel test on program indices and always includes z since K_z gives its computable points positive mass. Set H(z) to a representative of its least Turing degree if one exists (first witnessing index), or a computable real otherwise. For any of the good x above and z=x join r, almost surely x is a candidate since W_x is null for K_x. Simultaneously any candidate h computes x since w=x is among the tests and K_x charges all the program output laws. Hence H(z) is equivalent to x almost surely.

*Stabilization.* For arbitrary z, if H(z join r) is almost surely of a single degree, this degree is below or equal to z by the atom lemma, since H is regressive and a Turing degree is countable. Let Π(z) be the first z-program realizing that degree, with a computable default otherwise. This is Borel by integration and Turing-invariant in degree by invariance of H. For independent fair r,s the almost-sure-single-class test for Π(z join r) is the test of constancy in s of the degree of H(z join r join s). It succeeds for either almost all or almost no r by finite-change invariance. If it succeeds almost everywhere, symmetry in r,s shows that the resulting degrees agree for almost every pair of rows, hence there is one almost sure degree on the product. Conversely a common product degree gives this outcome by Fubini. Pairing two random oracles gives the same test as for Π(z). Thus the defaults also match and Π is stable. This step does not use a dichotomy theorem.

**Remaining gap.** The countably many dense neighborhoods and thresholds in the diagonal argument consume a summable probability budget. They do not give a single test covering arbitrary bases. The argument also blocks an attempted two-way random coupling on a fixed Cohen slice. For generic x and random r, if h is computed from x join r and x is computed from h join s for an s passing the reverse null test, then x is already computable from h. Future attempts need genuine cone information beyond Cohen-generic and random slices. No PR for this obstruction.
