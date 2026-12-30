# Native local minimal free resolutions

For a commutative Noetherian local ring and a finite module, the modules in this directory construct the actual minimal free resolution, starting with a basis of the residue head and Nakayama's lemma.

* `Betti` defines local Betti lengths using the native module-category Tor functor and the Betti number as the corresponding natural number.
* `MinimalCover` constructs the finite-rank residue-head cover, proves surjectivity and the base-change bijection, and detects vanishing rank.
* `MinimalResolution` iterates the actual syzygy kernels, proves the resulting free complex is an augmented projective resolution, proves zero differentials after residue-field tensoring, identifies all Tor lengths with the finite free ranks, and proves rank-zero termination. The input `FiniteMod` is an abbreviation for Mathlib’s existing `FGModuleCat` full subcategory; the underlying module, constructors and finiteness property are its actual native data. No new finite-module carrier or duplicate instance is introduced.

This is a consolidation of the corresponding established constructions from `Results.LocalBettiGrowth`. Existing result modules use the same mathematical constructions and claim definitions through direct Core imports or thin compatibility imports and abbreviations. The earlier minimal-resolution API retains the prior explicit compatibility boundary; the newly moved internal proof modules use their canonical Core import paths. Definitional aliases may require explicit unfolding in a proof. No new result or weakened verification is claimed.

## Connective complexes, Koszul length and local Betti growth

The existing native growth argument is also shared here:

- `ComplexTensor`, `ComplexExact`, `ComplexSum`, `ComplexTruncation`, `TensorSingle`, `HomologyBasics` and `ResolutionComplex` give the actual connective degreewise-finite/free complexes, tensor totalization, finite sums, exactness, truncation, homology comparison, and their comparison with the native minimal resolution.
- `KoszulLength`, `BaseLength`, `LengthTheory`, `ResidueComparison`, `ZeroDifferential` and `Averaging` implement the actual maximal-ideal Koszul complex, finite homology lengths, residue comparison and length inequalities.
- `WeightedMean`, `GeometricWeights`, `GeometricMoments`, `RateMean`, `ShiftEnvelope`, `BettiMean`, `ProfileRecurrence`, `Iteration` and `GrowthBound` supply the positive normalized averages and combinatorial iteration of the native Betti argument.

The established general theorem `uniformPolynomialMultiplicity` in `GrowthBound` gives, for each commutative Noetherian local ring, a uniform polynomial exponent for every finite module after removing an exponential upper rate. This is the already adopted proof of Avramov, *Infinite Free Resolutions*, Problem 4.3.7; the Result package now invokes exactly this Core theorem. No additional theorem or weakening is claimed. The existing complexity–codepth and curvature-spectrum results use the shared complex, length and averaging machinery directly. The original MinimalCover and MinimalResolution Result modules remain as import/name compatibility shims for users of the earlier adopted package. The geometric averages are grouped here with their concrete local Betti-growth consumers. The actual coordinate covector, contraction identity and indexed Koszul complex are reused from the existing Core HKR API.


## Complexity–codepth and native ghost filtration

The adopted complexity–codepth proof of Avramov, *Infinite Free Resolutions*, Problem 4.3.4 (#1818), uses the shared local homological API directly. Its full proof chain is in the `Codepth` subpackage:

- `Complexity` defines ordinary polynomial complexity, including eventual vanishing at degree zero.
- `TensorComponents`, `BoundaryLift`, `MaximalTensorMaps`, `GhostFiltration` and `GhostNilpotence` give actual tensor totalization projections, maximal-ideal-image maps, filtration lowering and the native homology composite vanishing theorem `Codepth.homologyIter_zero`.
- `MinimalGenerators` and `KoszulGrade` bound the actual maximal-ideal Koszul homology amplitude from native embedding dimension and depth; in particular `Codepth.depth_witness_koszul_vanish`.
- `MinimalComplex`, `ResolutionCuts`, `Connectors`, `ProductCuts`, `TopTerm`, `KernelLengths`, `GhostInequality`, `MomentBounds` and `AverageLoss` supply the genuine resolution cuts, iterated connecting morphisms, length estimates and positive averaging used by the adopted proof.

Import `TruthMines.Core.RingTheory.LocalHomological.Codepth.ComplexityBound` for the general theorem `TruthMines.Core.RingTheory.LocalHomological.Codepth.complexity_le_codepth`. It has exactly the original claim's quantifiers, native Tor-defined Betti numbers, cotangent-space embedding dimension and local depth. The existing Result invokes this Core theorem without changing its Claim, including the eventual-vanishing conclusion when codepth is zero. This is a consolidation, not a new result.

The shared `LengthTheory.nestedFreePoint` and `nestedCutBound` use one genuine two-sided finite-filtration proof; the existing one-sided `freePoint` and `cutBound` are its left-unit specializations. The actual base Koszul length vanishing on a free resolution is shared by the three already adopted growth, complexity and curvature proofs through `MaximalGenerators.base_resolution_vanish`.

The ghost and Koszul arguments also share the scalar-null-homotopy annihilator calculation in `KoszulLength` and the right/left residue-symmetry test in the shared `MaximalImage` module. General tensor upper support and degreewise free terms are in the existing generic complex modules, rather than duplicated in the problem-specific argument.

The canonical `MaximalImage` module also serves the existing `CanonicalBettiPrefix` proof: its radical-image tests for syzygies and differentials, and residue-map vanishing now invoke the same native lemmas. The generic left/right tensor-vanishing symmetry is adjacent in `TensorSingle`.

## Finite local curvature spectrum

The adopted proof of Avramov, *Infinite Free Resolutions*, Problem 4.3.8
(#1800) is available directly from
`TruthMines.Core.RingTheory.LocalHomological.Curvature.Finiteness`.
The general theorem `Curvature.finiteCurvatureSpectrum` uses the original
native Tor-defined Betti numbers and their limsup roots. It asserts
finiteness of the set of curvature values of all actual finite modules
over each commutative Noetherian local ring, with no additional hypothesis.

The `OrdinaryRateMean` module supplies the existing normalized positive mean
at an exact growth rate (without a polynomial-moment assumption).
`Curvature.Definition` and `CurvatureRate` handle the curvature and rate
comparison; `Descending` gives the genuine decreasing-rate homological
length iteration, and `Homogeneous` and `SpectrumBound` give the finite-list
geometric convolution and the ring-only bound. The list recursion concerns
actual numerical convolution coefficients; Mathlib's `MvPolynomial.hsymm`
is a polynomial representation and does not supply the consecutive
coefficient inequalities used here.

The native `LengthTheory.residue_successor_bound` in `Iteration`
is shared by the established local Betti-growth and curvature-spectrum
arguments. It is the actual finite residue resolution estimate at the
specified vanishing degree of the unit `e+1`. Both consumers use exactly this one
length-theory proof, replacing the parallel residue filtration calculations.
The decreasing-rate proof also directly reuses `syzProfile_controlled`
and `envelope_SubexpUpper` in place of its separate finite filtration
and growth-bound calculation.
The Result retains its Claim and existing named solution, reusing the
same theorem directly. This is consolidation, not a new result.
