# Native local minimal free resolutions

For a commutative Noetherian local ring and a finite module, the modules in this directory construct the actual minimal free resolution, starting with a basis of the residue head and Nakayama's lemma.

* `Betti` defines local Betti lengths using the native module-category Tor functor and the Betti number as the corresponding natural number.
* `MinimalCover` constructs the finite-rank residue-head cover, proves surjectivity and the base-change bijection, and detects vanishing rank.
* `MinimalResolution` iterates the actual syzygy kernels, proves the resulting free complex is an augmented projective resolution, proves zero differentials after residue-field tensoring, identifies all Tor lengths with the finite free ranks, and proves rank-zero termination. The input `FiniteMod` is an abbreviation for Mathlib’s existing `FGModuleCat` full subcategory; the underlying module, constructors and finiteness property are its actual native data. No new finite-module carrier or duplicate instance is introduced.

This is a consolidation of the corresponding established constructions from `Results.LocalBettiGrowth`. Existing result modules use the same mathematical constructions and claim definitions through direct Core imports or thin compatibility imports and abbreviations. The earlier minimal-resolution API retains the prior explicit compatibility boundary; the newly moved internal proof modules use their canonical Core import paths. Definitional aliases may require explicit unfolding in a proof. No new result or weakened verification is claimed.

## Tensor products of augmented local rational algebras

The adopted canonical Betti-prefix result also uses the general native tensor-resolution machinery directly:

- `AugmentedRationalAlgebra` constructs the finite-dimensional augmented local rational algebras, proves their local/Noetherian structures and identifies the tensor product augmentation and nilpotence.
- `RationalDualModule`, `RationalRestriction` and `RationalCanonicalModule` identify the actual coextension-of-scalars canonical module with the rational dual, its residue field and minimal-resolution ranks.
- `ExternalTensor`, `ExternalTensorTotal` and `ExternalTensorModules` construct the genuine external tensor bifunctor of modules over distinct rational algebras using the existing tensor-algebra module and native tensor symmetry, compare its total complexes with rational restriction, and give the free and canonical-dual tensor isomorphisms.
- `TensorHomotopy` shares the native signed-tensor homotopy equivalence with the existing `ResolutionComplex` cochain proof, and `TensorResolution` constructs the actual minimal projective tensor resolution; `BettiConvolution` proves `tensor_bettiLength` and `canonicalBetti_tensor`, the all-degree native Tor convolution (equivalently multiplication of the canonical Poincaré series).

The square-zero family and the reciprocal-moment counterexample belong to the Result package. No new mathematical claim or weakened verification is involved.


## Connective complexes, Koszul length and local Betti growth

The existing native growth argument is also shared here:

- `ComplexTensor`, `ComplexExact`, `ComplexSum`, `ComplexTruncation`, `TensorSingle`, `HomologyBasics` and `ResolutionComplex` give the actual connective degreewise-finite/free complexes, tensor totalization, finite sums, exactness, truncation, homology comparison, and their comparison with the native minimal resolution.
- `KoszulLength`, `BaseLength`, `LengthTheory`, `ResidueComparison`, `ZeroDifferential` and `Averaging` implement the actual maximal-ideal Koszul complex, finite homology lengths, residue comparison and length inequalities.
- `WeightedMean`, `GeometricWeights`, `GeometricMoments`, `RateMean`, `ShiftEnvelope`, `BettiMean`, `ProfileRecurrence`, `Iteration` and `GrowthBound` supply the positive normalized averages and combinatorial iteration of the native Betti argument.

The established general theorem `uniformPolynomialMultiplicity` in `GrowthBound` gives, for each commutative Noetherian local ring, a uniform polynomial exponent for every finite module after removing an exponential upper rate. This is the already adopted proof of Avramov, *Infinite Free Resolutions*, Problem 4.3.7; the Result package now invokes exactly this Core theorem. No additional theorem or weakening is claimed. The existing complexity–codepth and curvature-spectrum results use the shared complex, length and averaging machinery directly. The original MinimalCover and MinimalResolution Result modules remain as import/name compatibility shims for users of the earlier adopted package. The geometric averages are grouped here with their concrete local Betti-growth consumers. The actual coordinate covector, contraction identity and indexed Koszul complex are reused from the existing Core HKR API.
