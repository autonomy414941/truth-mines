# Picard and codimension-one Chow groups

Sources:

* [Stacks, Lemma 10.157.6(2) (031T)](https://stacks.math.columbia.edu/tag/031T):
  normal Noetherian domains are the intersection of their height-one
  localizations.
* [Stacks, Lemma 31.28.6 (0BE8)](https://stacks.math.columbia.edu/tag/0BE8)
  and [Lemma 31.28.7 (0BE9)](https://stacks.math.columbia.edu/tag/0BE9):
  the Picard-to-Weil-class homomorphism is injective for normal
  integral schemes, and its surjectivity on a normal scheme is
  equivalent to local factoriality.
* [Stacks, Section 59.28 (03PK)](https://stacks.math.columbia.edu/tag/03PK),
  the Kummer sequence; J. S. Milne, [Lectures on Étale Cohomology,
  §23, preliminaries and the codimension-one cycle map](https://jmilne.org/math/CourseNotes/LEC.pdf#page=138).

The scheme statements use integral Noetherian schemes equipped with
the existing dimension function, rather than locally Noetherian
schemes of arbitrary size. In this setting the codimension-one Weil
class group is the actual top-minus-one Chow group, with the source
cycle multiplicities and rational equivalences already in Core.

| Declaration | Meaning |
|---|---|
| `RingTheory.NormalHeightOne.mem_range_iff_height_one` | Height-one intersection theorem for elements of the actual fraction field of an arbitrary Noetherian integrally closed domain. |
| `PicardChow.rationalEquivalences_top_sub_one` | Relations in top-minus-one degree equal the principal Weil divisors of the actual function field. |
| `PicardChow.picardChowHom` | On native isomorphism classes of rank-one scheme modules, the first Chow class of the fundamental cycle. |
| `PicardChow.picardChowHom_injective` | Normal-case injectivity, by removing the principal divisor of an actual rational frame and gluing the resulting local generators. |
| `PicardChow.primeDivisorIdeal_chowClass` | The actual ideal line of a prime divisor has class minus the reduced prime cycle. |
| `PicardChow.factorial_iff_normal_picard_surjective` | Both directions of the local-factoriality criterion, with arbitrary height-one primes in the actual scheme stalks. |
| `PicardChow.picardChowAddEquiv`, `PicardChow.chowAddEquivEtaleH1` | Canonical additive isomorphisms from the genuine Picard group to the codimension-one Chow group, and from there to small-étale first multiplicative cohomology. |
| `PicardChow.chowKummerChern`, `PicardChow.chowKummerMod_injective`, `PicardChow.chowKummerMod_exact` | The Kummer boundary, injection modulo coefficient-integer multiples, and exactness in degree two. |
| `PicardChow.rationalGeometricChowChern` | Geometric rational first Chern class on the actual rational Chow group, valued in native twist-one Galois invariants. |

Normality means integral closedness of every actual local ring;
local factoriality means unique factorization in each actual local
ring. No regularity-to-factoriality theorem is taken as an axiom.
The second direction of the criterion uses surjectivity to produce a
line module whose rational frame divisor differs from a given prime
divisor by a principal divisor. Correcting the frame and applying the
height-one intersection theorem produces an actual local equation;
nonnegative orders of quotients establish divisibility. Localization
then shows each height-one prime of the stalk is principal.

The cohomological maps use the already existing Kummer short exact
sequence and the actual first Chern class of rank-one modules. The
finite map agrees with the small-étale Kummer boundary on each
line-bundle class. The geometric rational map uses the existing
pro-étale Tate coefficient construction and its native invariant
module. The latter does not assert a general comparison theorem
between the finite small-étale and pro-étale constructions, purity,
higher-codimension cycle classes, the Tate conjecture, or descent
through numerical equivalence.
