-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
module

public import TruthMines.Core.NumberTheory.Transcendence.TensorRate.PriceLaws
public import TruthMines.Core.NumberTheory.Transcendence.TensorRate.Patch
public import TruthMines.Core.NumberTheory.Transcendence.TensorRate.CopyLaw
public import TruthMines.Core.NumberTheory.Transcendence.TensorRate.Space
public import TruthMines.Core.NumberTheory.Transcendence.TensorRate.Placement
public import TruthMines.Core.NumberTheory.Transcendence.TensorRate.Comparison
public import TruthMines.Core.NumberTheory.Transcendence.TensorRate.Normalization

/-!
# Spectral-space inputs

The class `SpectralPrice` collects the spectral comparison and geometry laws.

Tensor rates use binary logarithms. Plane prices use natural logarithms.
We set the rate of the zero tensor to zero, so comparisons of logarithmic
values concern nonzero tensors unless specified otherwise.
-/

public section

namespace TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis
open TruthMines.Core.NumberTheory.Transcendence.TensorRate

/-- Shared parameters. The class fields can be used as instances via
`open scoped SpectralPrice` when given an instance of `SpectralPrice`. -/
class SpectralPrice : Prop where
  canon : PriceCorrespondence
  world : PriceHull
  placements : Placements
  flat : FlatLaw
  copy : CopyLaw
  joint : JointConvexity
  triangle : TriangleWidthLaw
  cloning : LabelCopyBound
  widthScale : WidthScale
  spectral : Spectral

namespace SpectralPrice

attribute [scoped instance] canon world placements cloning widthScale spectral

end SpectralPrice
end TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis
