# Tate classes in higher codimension

Research handoff for the family and obstruction results of w-3f6c, 2026-12-30 to 2026-12-31. **Both general conjectures remain open.** The work consists of mathematical arguments, finite computations and closed statement declarations. The declarations elaborate. They do not contain proofs of the research claims. No priority or review decision is implied. See [prior work and scope](Prior.md) and the [guide to the declarations](Blueprint.md).

## Lifting and symmetric fourfolds, 2026-12-31

These are research arguments with finite checks and closed declarations. They await independent mathematical review and proof formalization. See the [scope and literature audit](LiftingPrior.md).

* **Arbitrary projective models.** [Lifting at one reduction](Lifting.md) gives a common exceptional integer for exact lifts of geometric subvarieties up to degree $D$, with $\log B_D\le\exp(CD^{s+1}\log(2D))$ for dimension $s$. It uses the [cutting estimate](Content.md) and has [precision and singularity controls](LiftingControls.md). An invariant class with a bounded-degree presentation at one admissible place lifts by trace. The theorem does not supply the presentation.
* **What finite detection misses.** For [fixed good fibers of fourfolds](FixedFibers.md), exact two-place detection and prescribed finite precision allow arbitrarily high least global testing degree. The number field and the global equations can vary. The inputs are [nested deformations](Deformation.md) and [two tori](Tori.md).
* **A whole number-field family.** The [symmetric quartic argument](SymQuartic.md) gives rational Tate on a single fourfold in all codimensions, all finite extensions and all coefficient primes on one density-one set over each fixed number field. The geometric finite-orbit rank in degree four is 68. [Two del Pezzo quotients](QuadricTests.md) give tests of degree at most four. [Block correspondences](BlockTransfer.md) resolve the seven-dimensional multiplicity space even at exceptional parameters. Every smooth symmetric reduction of characteristic greater than three has at least 77 geometric algebraic classes and 82 geometric finite-orbit classes. The extra five are not asserted algebraic.
* **Local generators.** At the marked Fermat reductions of this family [four planes](PlaneBasis.md) suffice per basis element of the 67-dimensional primitive liftable space, and three give no nonzero member. A specified quadric needs six. The [individual minimum](PlaneCost.md) in higher dimensions is $((d-1)!)^a$ for the displayed cycles, with the ambient class free. [Block cycles](Symmetric.md) supply the rectangular component and its character in odd and even degrees.

| Topic | Finite checks | Closed targets |
|---|---|---|
| Global degree obstruction | [Deformations](DeformationCheck.py), [fixed fibers](FixedCheck.py) | [Fixed fibers](Fixed/Statement.lean), [interpretation](DegreeBridge.md) |
| Effective lift | [Singular cycles and losses](LiftingCheck.py) | [One reduction](Lifting/Statement.lean) |
| Whole quartic | [Lie brackets and nodes](SymQuarticCheck.py), [block dimensions](BlockTransferCheck.py) | [Density and tests](SymQuartic/Statement.lean) |
| Plane counts | [Individual](PlaneCostCheck.py), [basis](PlaneBasisCheck.py) | [Two minima](PlaneCosts/Statement.lean) |

## Starting point for general varieties

[One system of Frobenius representatives](Universal.md) proves a uniform finite detection statement for arbitrary smooth projective varieties over a number field. It treats the original Galois groups, including possible unipotent radicals. The representatives can be chosen once per field, before choosing the varieties. The finite places depend on the varieties and work for every coefficient prime and every power. The exact obstruction to lifting the detected classes to global cycles is described in §6. Compare [the counterexample for arbitrary representatives](Markings.md) and [the dense trace obstruction](TraceGap.md). The quantifiers on representatives and the information about products are essential.

## Results to check first

| Family or question | Result in the arguments | Qualification |
|---|---|---|
| [Quintics from dimension 2 through 9](Polar.md) | One specified system of congruences modulo 44100 gives rational Tate on all mixed powers over $\mathbf Q$ and every odd-degree number field. Strong Tate on all powers of the reductions at a common set of primes of density $1/16$, even after arbitrary residue extension. | The general three-place argument works in every even dimension in degree $p^a+1$ beyond the cubic surface. Over extensions killing signs there can be volume classes. |
| [All odd quintic coefficients](Boxes.md) | Modulo 180, all mixed powers in dimensions $3,5,7,9$ over every number field. Every coefficient can vary, and no other reductions are tested. An additional congruence gives an exact order-five integral failure in codimension two on the threefold. | The standard plane condition instead gives integral surjectivity everywhere. The general loop and chain criteria apply far beyond quintics. |
| [Explicit equations in every odd dimension](Circuits.md) | Integral and rational Tate, including coefficient primes dividing the degree, on every power over every number field. Degree $p^a+1$ for $p=2,3,5$. Arbitrarily long independent lists and products with old factors. | Covers individual sparse equations. At a density-one set of reductions strong rational Tate persists over every finite residue extension. |
| [Prime covers of arbitrary bases](Towers.md) | For every smooth projective geometrically integral base of dimension at least two, an all-powers Tate equivalence for its general prime covers. The argument can be iterated and also gives all mixed powers. | Number-field cover primes are good and unramified. The fixed-characteristic calculation uses odd label orbits, with no need for the base to lift to characteristic zero. |
| [Explicit scroll surface](Scroll.md) | All powers in one coefficient class modulo 91 over any number field, and strong Tate on every power of the reduction at seven. In codimension two on the square the respective splitting-field ranks are eight and 38. | The 22 residues specify the full arithmetic condition. The example is a surface of Kodaira dimension one with geometric genus two. |
| [Prime cyclic covers](Unitary.md) | For a density-one set of all branch coefficients over each number field, rational Tate on all mixed powers, all finite extensions and all coefficient primes. Integral surjectivity away from the cover orders. | Independent slots have distinct odd prime orders. Repetitions of a given cover are arbitrary. The finite-field version specifies the permitted prime and orbit conditions. |
| [Full quintic cohomology](Wild.md) | A whole coefficient congruence class of smooth quintic threefolds and fivefolds has simultaneous full symplectic groups and rational Tate on all products over every number field. The wild place resolves the four-dimensional gap in rank 204. | The local congruence at two is explicit. Other congruences include an existence argument. The even-dimensional fourfold case needs a determinant condition at large tensor length. |
| [General-type surfaces](Surfaces.md) | Absolutely irreducible primitive Galois cohomology and Tate on all Hilbert scheme products over the prescribed number field. A quintic surface gives an all-extension range through length 1377 for one Hilbert scheme. | Over extensions, §4 gives the exact list of remaining determinant lines. The mod-two obstruction at 54 ordinary copies concerns generation by lower tensors. |
| [Full Dwork sextic fourfolds](Powers.md) | Density-one arithmetic and finite-field results on all mixed powers and all residue extensions. The [explicit pair and reductions](Certificates.md) include $13,17$ in characteristic zero, $2$ over $31$, and $13$ over $97$. | The [rank 1171](Sextic.md) is the stabilized rank on one full fourfold after finite base change. The power argument requires the separate correspondence and determinant proofs. |
| [Genuine Frobenius transport](Markings.md) | On a fixed sextic fourfold there are simultaneous choices of lifts for which every finite cut has dimension at least 1201 for a positive-density set of coefficient primes, against global rank 1171. Different lifts at two places give the correct rank. | This rules out uniform finite detection independent of transport. It respects arbitrary specified finite precision at each place. It does not disprove existence of suitable transports. |
| [Dense trace gap](TraceGap.md) | A dense sample on two actual geometric representations can have identical characteristic polynomials at different coefficient primes and different fixed ranks. Product traces are essential. | This exposes the missing inference in the proposed use of Brauer–Nesbitt across coefficient topologies. The samples are not asserted to be compatible actual Frobenii. |

## Proof dependencies and limits

For the explicit congruences, first read [Hermitian reduction](Hermitian.md) for the common wild computation. Continue with [explicit circuits](Circuits.md) for the transvection and permutation lemma, then [the odd-dimensional congruences](Boxes.md) for the tame test and characteristic-five Bézout calculation, then [the orthogonal calculation](Polar.md). The latter compares discriminants at one coefficient prime, proves the reflection argument and attains independent orientation signs in the explicit eight-member family.

1. [Hypersurface sections](Sections.md) proves the simultaneous middle fixed-space result by a two-node calculation. [Orthogonal spectra](Spectra.md) gives the rank and finite relation arguments and the distinction between marked and unmarked spectra. [The quartic control](Negative.md) shows exactly why the local condition needs the global monodromy input.
2. [Tame orthogonal powers](Tame.md) computes signed dimensions. [Wild quintic hypersurfaces](Wild.md) adds odd dimension, the missing wild place and an arithmetic integral counterexample. [Surfaces](Surfaces.md) uses both. [Two-ended pencils](Pencil.md) supplies actual algebraic volume cycles on its narrower class of equations.
3. [Prime cyclic covers](Unitary.md) uses the compact specialization and spectral tools of the first item. Its determinant-weight calculation is separate from the volume constructions. The dimension bound on an auxiliary factor there can be removed under the good-prime hypotheses of [cover towers](Towers.md). For a specific congruence family use [the scroll](Scroll.md), where two reductions give monodromy at a common coefficient prime before transfer to all primes.
4. [Dwork mirrors](Mirrors.md) uses the [flag volume construction](Volume.md). [Rank five](RankFive.md) treats integral parameters without imposing poles and gives a rank-one transfer argument. The quotient and the full hypersurface are different models.
5. For the **full sextic**, start with [the character table and rank](Sextic.md) and the [finite-field decomposition](FullField.md). Continue with [algebraic cancellation](Cancellation.md), [transfer at all primes](AllPrimes.md), [matched volumes](MatchedVolumes.md) and [joint groups](Joint.md). [Mixed powers](Powers.md) and [explicit fibers](Certificates.md) use those ingredients. Earlier single-fiber results are intermediate statements.
6. [Uniform Frobenius detection](Markings.md) uses the explicit sextic pair calculations. [Dense trace comparison](TraceGap.md) uses general hypersurfaces. An unmarked spectrum, a joint embedding of conjugacy classes in one coefficient topology and a common choice of absolute Galois representatives at all primes supply different data.

## Verification materials

The first column names the mathematical topic. Checks are finite exact arithmetic and include negative controls where indicated in the proofs. Statements involving cohomology use the project definitions. The lifting and plane counts also have purely algebraic targets. The [declaration guide](Blueprint.md) proves the mathematical equivalence used for the restriction test and separates the encoding from the remaining formal proof obligations.

| Topic | Computation | Closed declarations |
|---|---|---|
| Uniform Hermitian reduction | [HermitianCheck](HermitianCheck.py) | [Hermitian](Hermitian/Statement.lean) |
| All-prime circuits | [CircuitCheck](CircuitCheck.py) | [Circuits](Circuits/Statement.lean) |
| Odd congruences | [BoxCheck](BoxCheck.py) | [Odd powers](Boxes/Statement.lean) |
| Orthogonal and mixed congruences | [PolarCheck](PolarCheck.py), [BoxCheck](BoxCheck.py) | [Even and mixed powers](Polar/Statement.lean) |
| Hypersurface sections and quartic | [NodalCheck](NodalCheck.py) | [Sections](Statement.lean) |
| Tame and wild hypersurfaces | [TameCheck](TameCheck.py), [WildCheck](WildCheck.py) | [Tame](Tame/Statement.lean), [Wild](Wild/Statement.lean) |
| Orthogonal surfaces | [SurfaceCheck](SurfaceCheck.py) | [Surfaces](Surfaces/Statement.lean) |
| Arbitrary bases | [TowerCheck](TowerCheck.py) | [Towers](Towers/Statement.lean) |
| Explicit scroll | [ScrollCheck](ScrollCheck.py) | [Scroll](Scroll/Statement.lean) |
| Prime covers | [UnitaryCheck](UnitaryCheck.py) | [Covers](Unitary/Statement.lean) |
| Two-ended pencils | [PencilCheck](PencilCheck.py) | [Pencils](Pencil/Statement.lean) |
| Dwork quotients | [MirrorCheck](MirrorCheck.py), [RankFiveCheck](RankFiveCheck.py) | [Mirrors](Mirror/Statement.lean) |
| Full fourfold, single | [SexticCheck](SexticCheck.py), [FullFieldCheck](FullFieldCheck.py), [TransportCheck](TransportCheck.py) | [Full sextic](Sextic/Statement.lean) |
| Full fourfold, mixed | [KummerCheck](KummerCheck.py), [CyclicCheck](CyclicCheck.py), [PowerCheck](PowerCheck.py) | [Products](Products/Statement.lean) |
| Uniform generation | [UniversalCheck](UniversalCheck.py) | [Universal](Universal/Statement.lean) |
| Frobenius lifts | [MarkingCheck](MarkingCheck.py) | [Transport](Transport/Statement.lean) |
| Cross-prime trace | [TraceGapCheck](TraceGapCheck.py) | [Dense trace](Dense/Statement.lean) |

The computation labels in this table are the module names used by the companion checks. Keep those names together when reconstructing a suite from the individual topic files. The separate records of exact output are included beside the computations in the research bundle. The numerical tests do not certify the geometric arguments.

## Open after these arguments

The missing steps for the parent problems include algebraicity of arbitrary fixed primitive classes in even middle degree, existence of global cycles realizing the exceptional determinant lines after orientation is killed, and algebraic lifting of globally compatible special-fiber classes in the general Frobenius theorem. The general fourfold problem over finite fields and all-codimension surjectivity over arbitrary number fields are not reduced to the families in this collection.
