# Graph spectrum in the distinguishability convention

Shared, already verified graph-spectrum mathematics from the GraphSpectrum result;
see de Boer, Buys and Zuiddam, [arXiv:2404.16763](https://arxiv.org/abs/2404.16763),
Sections 2 and 4. A bundled `Graph` stores the complement of a confusability graph.
Homomorphism existence, join, OR product, arbitrary finite palettes, and spectral
functions preserve the original definitions. The OR product uses the native
Mathlib graph supremum and pullbacks; both induced-graph callers use `Graph.induced`
over Mathlib's `SimpleGraph.induce`.

- Definitions and Basic: bundled graphs, graph comparison, eligibility, spectral points,
  and fractional colouring.
- Factor and Extension: finite-target factorization, greatest extension, and
  restriction/extension adjunction.
- Palette, Operations, Powers and Estimates: finite palette costs, arithmetic,
  shared zero/successor-power homomorphisms, rounding via colour trials, and removal of the polynomial overhead.
- Maximum: the simultaneous maximum of the infinite graph spectrum, using finite palettes.

The original GraphSpectrum result retains its two Claim wrappers. GraphCompleteness
and LexicographicSpectrum directly import the shared Core modules;
FractionalSpectrum and StrictCircle directly import Definitions for the same vocabulary. This is a consolidation
of existing results, with no new mathematical headline.
